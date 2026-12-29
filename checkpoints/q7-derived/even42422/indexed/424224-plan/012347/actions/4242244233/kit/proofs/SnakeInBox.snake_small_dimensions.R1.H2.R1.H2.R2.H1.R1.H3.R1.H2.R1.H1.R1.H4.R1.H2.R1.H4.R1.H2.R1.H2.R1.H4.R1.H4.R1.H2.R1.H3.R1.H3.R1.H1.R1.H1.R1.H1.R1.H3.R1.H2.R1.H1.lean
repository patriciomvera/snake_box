import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32922 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 66451179) (lf 16380765699132) (lf 3589)) (node (lf 10767881) (lf 33337176160) (lf 10767881) (lf 10767881)) (node (lf 67207870) (lf 27405621276) (lf 67207870) (lf 67207870)) (node (lf 118501) (lf 11425701448712) (lf 118501) (lf 118501))) (node (node (lf 27015844485) (lf 204041) (lf 27015844485) (lf 27015844485)) (node (lf 29130287) (lf 52465692) (lf 29130287) (lf 29130287)) (node (lf 54368971) (lf 6767929756511278) (lf 54368971) (lf 54368971)) (node (lf 32407669449) (lf 13075507345420) (lf 32407669449) (lf 32407669449))) (node (node (lf 4464137) (lf 216393) (lf 4464137) (lf 4464137)) (node (lf 8202250773) (lf 32260022326) (lf 8202250773) (lf 8202250773)) (node (lf 15192072783) (lf 14594324080704) (lf 15192072783) (lf 15192072783)) (node (lf 34288819943) (lf 34398564372) (lf 34288819943) (lf 34288819943))) (node (node (lf 5119330265992800268) (lf 215423) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8740173341) (lf 14177439071260) (lf 8740173341) (lf 8740173341)) (node (lf 102039) (lf 14523744937002) (lf 102039) (lf 102039)) (node (lf 6705586425683814452) (lf 8315766725174314) (lf 6705586425683814452) (lf 6705586425683814452)))) (node (node (node (lf 68101) (lf 34021432029) (lf 16799258171452) (lf 68101)) (node (lf 31317118629) (lf 28491950096) (lf 31317118629) (lf 31317118629)) (node (lf 30791801541) (lf 17350626701340) (lf 30791801541) (lf 30791801541)) (node (lf 28625477) (lf 34395418632) (lf 28625477) (lf 28625477))) (node (node (lf 44906123) (lf 212253) (lf 44906123) (lf 44906123)) (node (lf 32123997839) (lf 27421874206) (lf 32123997839) (lf 32123997839)) (node (lf 28105348805) (lf 12531129150516) (lf 28105348805) (lf 28105348805)) (node (lf 29153899) (lf 8601223407130636) (lf 29153899) (lf 29153899))) (node (node (lf 19498866824) (lf 212315) (lf 19498866824) (lf 19498866824)) (node (lf 24340154516) (lf 27699223616) (lf 24340154516) (lf 24340154516)) (node (lf 32401366673) (lf 16520084242508) (lf 32401366673) (lf 32401366673)) (node (lf 8953355324464302) (lf 8174478674646052) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 25461279) (lf 51207214) (lf 25461279) (lf 25461279)) (node (lf 16793233949) (lf 14042147085340) (lf 16793233949) (lf 16793233949)) (node (lf 63059) (lf 28366633010) (lf 63059) (lf 63059)) (node (lf 34021419701) (lf 34404333610) (lf 34021419701) (lf 34021419701)))) (node (node (node (lf 43326085) (lf 34560929519) (lf 17623922301032) (lf 43326085)) (node (lf 61429386) (lf 17061789054992) (lf 61429386) (lf 61429386)) (node (lf 60661447) (lf 21231596574) (lf 60661447) (lf 60661447)) (node (lf 29150759) (lf 8313288797461516) (lf 29150759) (lf 29150759))) (node (node (lf 27417449604) (lf 208167) (lf 27417449604) (lf 27417449604)) (node (lf 33297) (lf 24204830766) (lf 33297) (lf 33297)) (node (lf 8318658068976836) (lf 17341768319030) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32825965) (lf 19074674702) (lf 32825965) (lf 32825965))) (node (node (lf 11416119813) (lf 201065) (lf 11416119813) (lf 11416119813)) (node (lf 5588619561984085014) (lf 53526604) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 15344344246284) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557255405) (lf 15964957603876) (lf 34557255405) (lf 34557255405))) (node (node (lf 24203315844) (lf 66160252) (lf 24203315844) (lf 24203315844)) (node (lf 8471207455) (lf 13768341875740) (lf 8471207455) (lf 8471207455)) (node (lf 128667) (lf 31703744060) (lf 128667) (lf 128667)) (node (lf 66973427) (lf 8601364872617002) (lf 66973427) (lf 66973427)))) (node (node (node (lf 43851399) (lf 34560406209) (lf 43851399) (lf 43851399)) (node (lf 55869) (lf 13213492084752) (lf 55869) (lf 55869)) (node (lf 31327621831) (lf 17475986571294) (lf 31327621831) (lf 31327621831)) (node (lf 16270021193) (lf 8314938064915468) (lf 16270021193) (lf 16270021193))) (node (node (lf 27829019279) (lf 198969) (lf 27829019279) (lf 27829019279)) (node (lf 32528492723) (lf 26890768436) (lf 32528492723) (lf 32528492723)) (node (lf 32132404935) (lf 33855422522) (lf 32132404935) (lf 32132404935)) (node (lf 17349179197644) (lf 8596276678510612) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 48049811) (lf 211321) (lf 48049811) (lf 48049811)) (node (lf 16257413685) (lf 62972000) (lf 16257413685) (lf 16257413685)) (node (lf 42567) (lf 28358768660) (lf 42567) (lf 42567)) (node (lf 64875251) (lf 8385585177187366) (lf 64875251) (lf 64875251))) (node (node (lf 31052354215) (lf 17068644167710) (lf 31052354215) (lf 31052354215)) (node (lf 34275679903) (lf 14044563013660) (lf 34275679903) (lf 34275679903)) (node (lf 33880910028) (lf 5990982246471688) (lf 33880910028) (lf 33880910028)) (node (lf 34559355609) (lf 25517652024) (lf 34559355609) (lf 34559355609))))) (node (node (node (node (lf 4650039322884967428) (lf 129661) (lf 16244131530812) (lf 4650039322884967428)) (node (lf 14103629321) (lf 17350645315704) (lf 14103629321) (lf 14103629321)) (node (lf 102083) (lf 14596199980060) (lf 102083) (lf 102083)) (node (lf 120551) (lf 8314937528044552) (lf 120551) (lf 120551))) (node (node (lf 7048438653193348) (lf 199949) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14910510607) (lf 49180) (lf 14910510607) (lf 14910510607)) (node (lf 54367883) (lf 23379080238) (lf 54367883) (lf 54367883)) (node (lf 31332864681) (lf 16236615333900) (lf 31332864681) (lf 31332864681))) (node (node (lf 4463113) (lf 210255) (lf 4463113) (lf 4463113)) (node (lf 15718443541) (lf 50364474) (lf 15718443541) (lf 15718443541)) (node (lf 10891858449) (lf 17480549974080) (lf 10891858449) (lf 10891858449)) (node (lf 34288819887) (lf 8598063384919060) (lf 34288819887) (lf 34288819887))) (node (node (lf 21381328527) (lf 26210220048) (lf 21381328527) (lf 21381328527)) (node (lf 16793237045) (lf 17338547059740) (lf 16793237045) (lf 16793237045)) (node (lf 25473621) (lf 14525355555882) (lf 25473621) (lf 25473621)) (node (lf 33484564149) (lf 13079533875242) (lf 33484564149) (lf 33484564149)))) (node (node (node (lf 18092549) (lf 17626208786652) (lf 17620153180222) (lf 18092549)) (node (lf 31182900388) (lf 33860679696) (lf 31182900388) (lf 31182900388)) (node (lf 7473132551373956) (lf 11978410581022) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62247653) (lf 15961199507464) (lf 62247653) (lf 62247653))) (node (node (lf 10342373899) (lf 203041) (lf 10342373899) (lf 10342373899)) (node (lf 16378768215182) (lf 32253730846) (lf 16378768215182) (lf 16378768215182)) (node (lf 27567950477) (lf 13218323922996) (lf 27567950477) (lf 27567950477)) (node (lf 65919723) (lf 5991532807596046) (lf 65919723) (lf 65919723))) (node (node (lf 27955371144) (lf 213345) (lf 27955371144) (lf 27955371144)) (node (lf 32796657812) (lf 33336389696) (lf 32796657812) (lf 32796657812)) (node (lf 32401363601) (lf 17482429022286) (lf 32401363601) (lf 32401363601)) (node (lf 15195757161) (lf 12254093272100) (lf 15195757161) (lf 15195757161))) (node (node (lf 25461265) (lf 50364451) (lf 25461265) (lf 25461265)) (node (lf 8740697647) (lf 16516057685020) (lf 8740697647) (lf 8740697647)) (node (lf 114397) (lf 31193878584) (lf 114397) (lf 114397)) (node (lf 8883537143507124) (lf 7331841249937450) (lf 8883537143507124) (lf 8883537143507124)))) (node (node (node (lf 51726981) (lf 9024756340350174) (lf 17624997095532) (lf 51726981)) (node (lf 22029) (lf 10877029858320) (lf 22029) (lf 22029)) (node (lf 102985) (lf 7050089782607902) (lf 102985) (lf 102985)) (node (lf 64869095) (lf 8313701114325004) (lf 64869095) (lf 64869095))) (node (node (lf 10611335695) (lf 198961) (lf 10611335695) (lf 10611335695)) (node (lf 29655569) (lf 26889195566) (lf 29655569) (lf 29655569)) (node (lf 8318657665534092) (lf 17343110479930) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 6561611630829422668) (lf 14312731080718) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 28635900563) (lf 200045) (lf 28635900563) (lf 28635900563)) (node (lf 13081309170838) (lf 34144844876) (lf 13081309170838) (lf 13081309170838)) (node (lf 32940337813) (lf 15347297047564) (lf 32940337813) (lf 32940337813)) (node (lf 34557255377) (lf 34402760740) (lf 34557255377) (lf 34557255377))) (node (node (lf 30648912516) (lf 51147804) (lf 30648912516) (lf 30648912516)) (node (lf 17062194735) (lf 24452819996) (lf 17062194735) (lf 17062194735)) (node (lf 25475661) (lf 32804497468) (lf 25475661) (lf 25475661)) (node (lf 64868023) (lf 16791473516594) (lf 64868023) (lf 64868023)))) (node (node (node (lf 6977933276680327) (lf 17695063011520) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 28592653) (lf 7262018771392528) (lf 28592653) (lf 28592653)) (node (lf 31329718981) (lf 13216704918568) (lf 31329718981) (lf 31329718981)) (node (lf 6489413298765219880) (lf 6907838048785420) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27829026447) (lf 210235) (lf 27829026447) (lf 27829026447)) (node (lf 92725) (lf 47235124) (lf 92725) (lf 92725)) (node (lf 8389164252632262) (lf 7191381591232576) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17075330607) (lf 11702191019028) (lf 17075330607) (lf 17075330607))) (node (node (lf 12528190825606) (lf 219513) (lf 12528190825606) (lf 12528190825606)) (node (lf 10985779033827368) (lf 33348972656) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 111315) (lf 15347303339044) (lf 111315) (lf 111315)) (node (lf 64874163) (lf 34403282982) (lf 64874163) (lf 64874163))) (node (node (lf 31050256007) (lf 28505319482) (lf 31050256007) (lf 31050256007)) (node (lf 17480567053470) (lf 16518473613340) (lf 17480567053470) (lf 17480567053470)) (node (lf 48671) (lf 8313150821636104) (lf 48671) (lf 48671)) (node (lf 17625670871272) (lf 31703726136) (lf 17625670871272) (lf 17625670871272))))) (node (node (node (node (lf 99973) (lf 13378667731269692) (lf 16245742149692) (lf 99973)) (node (lf 7661177353) (lf 23391656976) (lf 7661177353) (lf 7661177353)) (node (lf 5840188786643076100) (lf 17482429013020) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120515) (lf 6907837511914504) (lf 120515) (lf 120515))) (node (node (lf 11279883) (lf 204047) (lf 11279883) (lf 11279883)) (node (lf 25681548967) (lf 66649116) (lf 25681548967) (lf 25681548967)) (node (lf 14651005509) (lf 7472304398303278) (lf 14651005509) (lf 14651005509)) (node (lf 33481396905) (lf 8316999649232908) (lf 33481396905) (lf 33481396905))) (node (node (lf 21242381) (lf 211285) (lf 21242381) (lf 21242381)) (node (lf 15717386773) (lf 55617594) (lf 15717386773) (lf 15717386773)) (node (lf 13040390673) (lf 14045642004552) (lf 13040390673) (lf 13040390673)) (node (lf 32139746991) (lf 11429459545124) (lf 32139746991) (lf 32139746991))) (node (node (lf 15281266963598) (lf 26210254864) (lf 15281266963598) (lf 15281266963598)) (node (lf 17070645) (lf 14041341775900) (lf 17070645) (lf 17070645)) (node (lf 31765065) (lf 15352405205034) (lf 31765065) (lf 31765065)) (node (lf 34022484709) (lf 16790399774762) (lf 34022484709) (lf 34022484709)))) (node (node (node (lf 9710085) (lf 13449173917031518) (lf 17624986609732) (lf 9710085)) (node (lf 87595) (lf 11976528377872) (lf 87595) (lf 87595)) (node (lf 101959) (lf 8948808938970142) (lf 101959) (lf 101959)) (node (lf 64346853) (lf 8316999112361992) (lf 64346853) (lf 64346853))) (node (node (lf 20199949) (lf 204069) (lf 20199949) (lf 20199949)) (node (lf 33327) (lf 23397948456) (lf 33327) (lf 33327)) (node (lf 28105345677) (lf 13218583966774) (lf 28105345677) (lf 28105345677)) (node (lf 62772939) (lf 8314938333350926) (lf 62772939) (lf 62772939))) (node (node (lf 39660179) (lf 220075) (lf 39660179) (lf 39660179)) (node (lf 8470687271) (lf 28506630216) (lf 8470687271) (lf 8470687271)) (node (lf 16520779501712) (lf 17486992433248) (lf 16520779501712) (lf 16520779501712)) (node (lf 29679209) (lf 22027464740) (lf 29679209) (lf 29679209))) (node (node (lf 20003) (lf 53577292) (lf 20003) (lf 20003)) (node (lf 8740695583) (lf 13218315528220) (lf 8740695583) (lf 8740695583)) (node (lf 113307) (lf 28371355708) (lf 113307) (lf 113307)) (node (lf 126583) (lf 8177090820087850) (lf 126583) (lf 126583)))) (node (node (node (lf 10231303) (lf 8989227831901374) (lf 10231303) (lf 10231303)) (node (lf 28595749) (lf 6766963657297936) (lf 28595749) (lf 28595749)) (node (lf 11964549641) (lf 8457464676646942) (lf 11964549641) (lf 11964549641)) (node (lf 62770887) (lf 6696319497816076) (lf 62770887) (lf 62770887))) (node (node (lf 21378702987) (lf 199987) (lf 21378702987) (lf 21378702987)) (node (lf 7933290003) (lf 45662254) (lf 7933290003) (lf 7933290003)) (node (lf 14919441935) (lf 16519547359290) (lf 14919441935) (lf 14919441935)) (node (lf 34020383461) (lf 16786641680398) (lf 34020383461) (lf 34020383461))) (node (node (lf 28501420690) (lf 211313) (lf 28501420690) (lf 28501420690)) (node (lf 16930540702870) (lf 33340059726) (lf 16930540702870) (lf 16930540702870)) (node (lf 7755433910044820) (lf 16246153205772) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557252305) (lf 8177090014781476) (lf 34557252305) (lf 34557252305))) (node (node (lf 5298136284355380230) (lf 51167260) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25954184863) (lf 25786610716) (lf 25954184863) (lf 25954184863)) (node (lf 32815701) (lf 67157564) (lf 32815701) (lf 32815701)) (node (lf 16267915833) (lf 16379155085362) (lf 16267915833) (lf 16267915833)))) (node (node (node (lf 4758337232222555140) (lf 199939) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 12342823) (lf 17474107523088) (lf 12342823) (lf 12342823)) (node (lf 8177645701663940) (lf 8457466018824232) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298764681256) (lf 8385581687526412) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7259959083474570) (lf 220475) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15718443571) (lf 34138553396) (lf 15718443571) (lf 15718443571)) (node (lf 8389164117101710) (lf 7262025213843520) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17074789935) (lf 12251946837012) (lf 17074789935) (lf 17074789935))) (node (node (lf 15482395) (lf 212349) (lf 15482395) (lf 15482395)) (node (lf 8471209515) (lf 34156379256) (lf 8471209515) (lf 8471209515)) (node (lf 111255) (lf 15971281588260) (lf 111255) (lf 111255)) (node (lf 16808995443) (lf 16240104994854) (lf 16808995443) (lf 16808995443))) (node (node (lf 15829951401606) (lf 16518897262656) (lf 15829951401606) (lf 15829951401606)) (node (lf 33343) (lf 14045636759580) (lf 33343) (lf 33343)) (node (lf 25475665) (lf 5851894024521736) (lf 25475665) (lf 25475665)) (node (lf 17625670340824) (lf 16243326221368) (lf 17625670340824) (lf 17625670340824))))) (node (node (node (node (lf 75403) (lf 34023009005) (lf 16248963387452) (lf 75403)) (node (lf 27554345) (lf 25807585296) (lf 27554345) (lf 27554345)) (node (lf 30789702341) (lf 33317503004) (lf 30789702341) (lf 30789702341)) (node (lf 30724709) (lf 17615038731272) (lf 30724709) (lf 30724709))) (node (node (lf 53287563) (lf 206101) (lf 53287563) (lf 53287563)) (node (lf 32128196267) (lf 24469072926) (lf 32128196267) (lf 32128196267)) (node (lf 5984586550283113540) (lf 14042152343598) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 8741766846058664) (lf 17620140072972) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 19499129481) (lf 210263) (lf 19499129481) (lf 19499129481)) (node (lf 24340417173) (lf 66123834) (lf 24340417173) (lf 24340417173)) (node (lf 32401366733) (lf 14595397822536) (lf 32401366733) (lf 32401366733)) (node (lf 34288279215) (lf 11704337454116) (lf 34288279215) (lf 34288279215))) (node (node (lf 17055261) (lf 34332) (lf 17055261) (lf 17055261)) (node (lf 32801341) (lf 12530312829980) (lf 32801341) (lf 32801341)) (node (lf 33342990536) (lf 16385210637354) (lf 33342990536) (lf 33342990536)) (node (lf 33484556981) (lf 15965762910250) (lf 33484556981) (lf 33484556981)))) (node (node (node (lf 39129733) (lf 6885977045520137278) (lf 17623916009552) (lf 39129733)) (node (lf 5372024291182003210) (lf 14038120544272) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20745735) (lf 6767927609027614) (lf 20745735) (lf 20745735)) (node (lf 64342693) (lf 17623897135112) (lf 64342693) (lf 64342693))) (node (node (lf 19364385924) (lf 200999) (lf 19364385924) (lf 19364385924)) (node (lf 29655599) (lf 28498241576) (lf 29655599) (lf 29655599)) (node (lf 31867640517) (lf 7261199237939254) (lf 31867640517) (lf 31867640517)) (node (lf 8812479994762410) (lf 8315213211259918) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 47001235) (lf 207203) (lf 47001235) (lf 47001235)) (node (lf 8470160935) (lf 33875359816) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 28355620872) (lf 124627) (lf 124627)) (node (lf 29678161) (lf 34402758692) (lf 29678161) (lf 29678161))) (node (node (lf 13914661) (lf 49219) (lf 13914661) (lf 13914661)) (node (lf 17062723103) (lf 17341499861020) (lf 17062723103) (lf 17062723103)) (node (lf 128723) (lf 31193878588) (lf 128723) (lf 128723)) (node (lf 65400563) (lf 8600952555753514) (lf 65400563) (lf 65400563)))) (node (node (node (lf 39654023) (lf 34560930545) (lf 39654023) (lf 39654023)) (node (lf 31269) (lf 6767375974161424) (lf 31269) (lf 31269)) (node (lf 5911824443228325896) (lf 14177443814430) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 8314800625960972) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 23526186631) (lf 219445) (lf 23526186631) (lf 23526186631)) (node (lf 24609384083) (lf 34136980526) (lf 24609384083) (lf 24609384083)) (node (lf 6020121941324106766) (lf 16520352668730) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8882986311862476) (lf 8390117441460238) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 14433815) (lf 199029) (lf 14433815) (lf 14433815)) (node (lf 16255315509) (lf 32267886676) (lf 16255315509) (lf 16255315509)) (node (lf 45651) (lf 14522663851022) (lf 45651) (lf 45651)) (node (lf 17624595026128) (lf 8601226628356132) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 24607806119) (lf 34142485532) (lf 24607806119) (lf 24607806119)) (node (lf 34276212383) (lf 33317483548) (lf 34276212383) (lf 34276212383)) (node (lf 32815645) (lf 16383609986128) (lf 32815645) (lf 32815645)) (node (lf 34559356661) (lf 17617734106162) (lf 34559356661) (lf 34559356661)))) (node (node (node (lf 22720877191) (lf 209815) (lf 22720877191) (lf 22720877191)) (node (lf 16539175) (lf 47212572) (lf 16539175) (lf 16539175)) (node (lf 8177645701663880) (lf 16515252404264) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481412297) (lf 18806239244) (lf 33481412297) (lf 33481412297))) (node (node (lf 2285640201) (lf 202053) (lf 2285640201) (lf 2285640201)) (node (lf 7126927893) (lf 27428165686) (lf 7126927893) (lf 7126927893)) (node (lf 15187877453) (lf 7473268886903872) (lf 15187877453) (lf 15187877453)) (node (lf 6597710796859939886) (lf 17616115622932) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 7612941) (lf 221565) (lf 7612941) (lf 7612941)) (node (lf 5660817894048289818) (lf 21221620764) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114375) (lf 28363487270) (lf 114375) (lf 114375)) (node (lf 16808995413) (lf 8317827772620838) (lf 16808995413) (lf 16808995413))) (node (node (lf 7661178405) (lf 17069861826636) (lf 7661178405) (lf 7661178405)) (node (lf 33337) (lf 16519547359260) (lf 33337) (lf 33337)) (node (lf 54887) (lf 8174062599686152) (lf 54887) (lf 54887)) (node (lf 33355323) (lf 13494536666172) (lf 33355323) (lf 33355323)))))) (node (node (node (node (node (lf 5637) (lf 66975475) (lf 34409577532) (lf 5637)) (node (lf 27546151) (lf 33874049120) (lf 27546151) (lf 27546151)) (node (lf 131265) (lf 17069842143260) (lf 131265) (lf 131265)) (node (lf 120549) (lf 11425702497288) (lf 120549) (lf 120549))) (node (node (lf 27022140041) (lf 206089) (lf 27022140041) (lf 27022140041)) (node (lf 29122063) (lf 53516316) (lf 29122063) (lf 29122063)) (node (lf 61709003) (lf 12530323844142) (lf 61709003) (lf 61709003)) (node (lf 32407669417) (lf 13487825778700) (lf 32407669417) (lf 32407669417))) (node (node (lf 10876100105) (lf 211277) (lf 10876100105) (lf 10876100105)) (node (lf 15719494197) (lf 33333768246) (lf 15719494197) (lf 15719494197)) (node (lf 15187877393) (lf 16518473629760) (lf 15187877393) (lf 15187877393)) (node (lf 32409243343) (lf 16237689075732) (lf 32409243343) (lf 32409243343))) (node (node (lf 81439) (lf 217471) (lf 81439) (lf 81439)) (node (lf 16794286651) (lf 21231582236) (lf 16794286651) (lf 16794286651)) (node (lf 126615) (lf 28364533802) (lf 126615) (lf 126615)) (node (lf 6705727163172169780) (lf 8386135469876266) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 3412485) (lf 9024618900871388) (lf 34421659708) (lf 3412485)) (node (lf 31317118601) (lf 37797904) (lf 31317118601) (lf 31317118601)) (node (lf 28642216581) (lf 17488066179100) (lf 28642216581) (lf 28642216581)) (node (lf 28625445) (lf 13074970474504) (lf 28625445) (lf 28625445))) (node (node (lf 53302923) (lf 218397) (lf 53302923) (lf 53302923)) (node (lf 32128196239) (lf 27690310686) (lf 32128196239) (lf 32128196239)) (node (lf 31864494795) (lf 13218315531316) (lf 31864494795) (lf 31864494795)) (node (lf 28628523) (lf 17623898183692) (lf 28628523) (lf 28628523))) (node (node (lf 14313150027912) (lf 218459) (lf 14313150027912) (lf 14313150027912)) (node (lf 32796664996) (lf 28504533056) (lf 32796664996) (lf 32796664996)) (node (lf 32401365705) (lf 17482160586828) (lf 32401365705) (lf 32401365705)) (node (lf 8953355323415726) (lf 8315216164049956) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 17054225) (lf 51210292) (lf 17054225) (lf 17054225)) (node (lf 32799261) (lf 14179586563100) (lf 32799261) (lf 32799261)) (node (lf 63051) (lf 16246163167282) (lf 63051) (lf 63051)) (node (lf 32943483573) (lf 8316591358901290) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 51714693) (lf 34560929471) (lf 17624190737512) (lf 51714693)) (node (lf 31452649098) (lf 17336668010512) (lf 31452649098) (lf 31452649098)) (node (lf 54365831) (lf 17063668118558) (lf 54365831) (lf 54365831)) (node (lf 27037223) (lf 17611281669132) (lf 27037223) (lf 27037223))) (node (node (lf 27418237572) (lf 199979) (lf 27418237572) (lf 27418237572)) (node (lf 57921) (lf 24473267246) (lf 57921) (lf 57921)) (node (lf 7754883078391948) (lf 17479207796790) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 29678157) (lf 16374323245070) (lf 29678157) (lf 29678157))) (node (node (lf 11422415381) (lf 202089) (lf 11422415381) (lf 11422415381)) (node (lf 25683650215) (lf 32265789516) (lf 25683650215) (lf 25683650215)) (node (lf 6128138514200037396) (lf 14521858017292) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409246417) (lf 16239836559396) (lf 32409246417) (lf 32409246417))) (node (node (lf 30648914085) (lf 66684542) (lf 30648914085) (lf 30648914085)) (node (lf 17062196783) (lf 14043220831260) (lf 17062196783) (lf 17062196783)) (node (lf 8811378329097370) (lf 31733897276) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 64874167) (lf 23906512946) (lf 64874167) (lf 64874167)))) (node (node (node (lf 52240007) (lf 34560402113) (lf 52240007) (lf 52240007)) (node (lf 55821) (lf 8457462797598736) (lf 55821) (lf 55821)) (node (lf 31325523593) (lf 6767379195386920) (lf 31325523593) (lf 31325523593)) (node (lf 16270021161) (lf 11701116228620) (lf 16270021161) (lf 16270021161))) (node (node (lf 23529856651) (lf 201017) (lf 23529856651) (lf 23529856651)) (node (lf 16654588274322) (lf 27427641396) (lf 16654588274322) (lf 16654588274322)) (node (lf 27836386959) (lf 34124382266) (lf 27836386959) (lf 27836386959)) (node (lf 17349582637260) (lf 17614236567572) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 41758343) (lf 213369) (lf 41758343) (lf 41758343)) (node (lf 16255314473) (lf 65073248) (lf 16255314473) (lf 16255314473)) (node (lf 60999) (lf 29969381396) (lf 60999) (lf 60999)) (node (lf 65923827) (lf 22295900198) (lf 65923827) (lf 65923827))) (node (node (lf 31048683143) (lf 17343522076702) (lf 31048683143) (lf 31048683143)) (node (lf 13219822918814) (lf 14182002491420) (lf 13219822918814) (lf 13219822918814)) (node (lf 49759) (lf 9638995040264) (lf 49759) (lf 49759)) (node (lf 33484559065) (lf 26324531256) (lf 33484559065) (lf 33484559065))))) (node (node (node (node (lf 69253) (lf 16807942717) (lf 16381571008572) (lf 69253)) (node (lf 14963237) (lf 37763088) (lf 14963237) (lf 14963237)) (node (lf 104131) (lf 27674057756) (lf 104131) (lf 104131)) (node (lf 124647) (lf 11700579357704) (lf 124647) (lf 124647))) (node (node (lf 13766479907972) (lf 203021) (lf 13766479907972) (lf 13766479907972)) (node (lf 14914706983) (lf 62971932) (lf 14914706983) (lf 14914706983)) (node (lf 8247326714725514) (lf 17065815602222) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33483510473) (lf 16374054811660) (lf 33483510473) (lf 33483510473))) (node (node (lf 4463113) (lf 216399) (lf 4463113) (lf 4463113)) (node (lf 8201194005) (lf 52465722) (lf 8201194005) (lf 8201194005)) (node (lf 15192072781) (lf 8882980243169344) (lf 15192072781) (lf 15192072781)) (node (lf 32409231023) (lf 17617726241812) (lf 32409231023) (lf 32409231023))) (node (node (lf 25677346447) (lf 13421542128656) (lf 25677346447) (lf 25677346447)) (node (lf 16021021) (lf 17475986537500) (lf 16021021) (lf 16021021)) (node (lf 31765077) (lf 15349989276714) (lf 31765077) (lf 31765077)) (node (lf 34021435093) (lf 13491852308522) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 5511685) (lf 17419646130396) (lf 8601367556971582) (lf 5511685)) (node (lf 15965644998792) (lf 34129116176) (lf 15965644998792) (lf 15965644998792)) (node (lf 8036082504795268) (lf 6767377853209630) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64344805) (lf 16236078462984) (lf 64344805) (lf 64344805))) (node (node (lf 7610893) (lf 205089) (lf 7610893) (lf 7610893)) (node (lf 16380782793870) (lf 33327476766) (lf 16380782793870) (lf 16380782793870)) (node (lf 31863445133) (lf 8879680097648692) (lf 31863445133) (lf 31863445133)) (node (lf 62248651) (lf 10189557213198) (lf 62248651) (lf 62248651))) (node (node (lf 27955370120) (lf 215393) (lf 27955370120) (lf 27955370120)) (node (lf 93751) (lf 33873262656) (lf 93751) (lf 93751)) (node (lf 16520780028104) (lf 8883532683341908) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195757137) (lf 12254094320676) (lf 15195757137) (lf 15195757137))) (node (node (lf 19799807113232) (lf 50366016) (lf 19799807113232) (lf 19799807113232)) (node (lf 8740697631) (lf 17478134029340) (lf 8740697631) (lf 8740697631)) (node (lf 113363) (lf 31730751544) (lf 113363) (lf 113363)) (node (lf 8742593090398388) (lf 8176266186360874) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 6907426824589445) (lf 9024756340341950) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 55851) (lf 8736601314180112) (lf 55851) (lf 55851)) (node (lf 14112034313) (lf 7190827272011806) (lf 14112034313) (lf 14112034313)) (node (lf 61198023) (lf 17612086978572) (lf 61198023) (lf 61198023))) (node (node (lf 10615529999) (lf 201009) (lf 10615529999) (lf 10615529999)) (node (lf 10703754298413072) (lf 27426068526) (lf 10703754298413072) (lf 10703754298413072)) (node (lf 8318658068973708) (lf 17480549957690) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34020383467) (lf 15962004813838) (lf 34020383467) (lf 34020383467))) (node (node (lf 28635900549) (lf 197999) (lf 28635900549) (lf 28635900549)) (node (lf 16930540709030) (lf 28508203086) (lf 16930540709030) (lf 16930540709030)) (node (lf 32941386389) (lf 28356671500) (lf 32941386389) (lf 32941386389)) (node (lf 34557254377) (lf 7331840444631076) (lf 34557254377) (lf 34557254377))) (node (node (lf 85543) (lf 26222821404) (lf 85543) (lf 85543)) (node (lf 17062194719) (lf 17066889341980) (lf 17062194719) (lf 17062194719)) (node (lf 32817757) (lf 32807643196) (lf 32817757) (lf 32817757)) (node (lf 8953906156129462) (lf 34406428722) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 70153) (lf 17695063007424) (lf 70153) (lf 70153)) (node (lf 28604941) (lf 16512031178768) (lf 28604941) (lf 28604941)) (node (lf 31325522569) (lf 22573773864) (lf 31325522569) (lf 31325522569)) (node (lf 6489131342348980264) (lf 7330050516997132) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 6132957785691270) (lf 212283) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8202250803) (lf 32259498036) (lf 8202250803) (lf 8202250803)) (node (lf 7825252091006094) (lf 7261750335934528) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195741743) (lf 8315214016566292) (lf 15195741743) (lf 15195741743))) (node (node (lf 79387) (lf 199555) (lf 79387) (lf 79387)) (node (lf 8471737907) (lf 33885845616) (lf 8471737907) (lf 8471737907)) (node (lf 114393) (lf 28362960932) (lf 114393) (lf 114393)) (node (lf 65922739) (lf 13491315439654) (lf 65922739) (lf 65922739))) (node (node (lf 12530342776454) (lf 51167290) (lf 12530342776454) (lf 12530342776454)) (node (lf 17480430476446) (lf 17068231524380) (lf 17480430476446) (lf 17480430476446)) (node (lf 114383) (lf 9776435043336) (lf 114383) (lf 114383)) (node (lf 17625670871256) (lf 31972685880) (lf 17625670871256) (lf 17625670871256))))) (node (node (node (node (lf 71303) (lf 6849877879488034876) (lf 16383181627452) (lf 71303)) (node (lf 14107824677) (lf 24196966416) (lf 14107824677) (lf 14107824677)) (node (lf 5840189336398889988) (lf 28479367196) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 7330049980126216) (lf 124611) (lf 124611))) (node (node (lf 37558923) (lf 206095) (lf 37558923) (lf 37558923)) (node (lf 23533014671) (lf 22590017566) (lf 23533014671) (lf 23533014671)) (node (lf 10891856397) (lf 13217518616622) (lf 10891856397) (lf 10891856397)) (node (lf 8742248285587656) (lf 17618529454092) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 8713) (lf 212309) (lf 8713) (lf 8713)) (node (lf 5552520258781471764) (lf 49210) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 15192072721) (lf 8458294947518536) (lf 15192072721) (lf 15192072721)) (node (lf 34288291535) (lf 11429460593700) (lf 34288291535) (lf 34288291535))) (node (node (lf 15281266961550) (lf 17068640497680) (lf 15281266961550) (lf 15281266961550)) (node (lf 8740170269) (lf 14178781253660) (lf 8740170269) (lf 8740170269)) (node (lf 56994505) (lf 15971283161130) (lf 56994505) (lf 56994505)) (node (lf 34022484693) (lf 13079533877290) (lf 34022484693) (lf 34022484693)))) (node (node (node (lf 18098693) (lf 13449173917023294) (lf 8319482677219408) (lf 18098693)) (node (lf 15490603) (lf 12526286288912) (lf 15490603) (lf 15490603)) (node (lf 20746823) (lf 6415946446563358) (lf 20746823) (lf 20746823)) (node (lf 62245573) (lf 17618528405512) (lf 62245573) (lf 62245573))) (node (node (lf 4830534739116168196) (lf 207141) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 24081) (lf 44069928) (lf 24081) (lf 24081)) (node (lf 31867642573) (lf 24452822070) (lf 31867642573) (lf 31867642573)) (node (lf 62772907) (lf 8385307078052878) (lf 62772907) (lf 62772907))) (node (node (lf 40708755) (lf 197987) (lf 40708755) (lf 40708755)) (node (lf 8470687255) (lf 52478024) (lf 8470687255) (lf 8470687255)) (node (lf 43603) (lf 17488066179168) (lf 43603) (lf 43603)) (node (lf 29679185) (lf 15964957601828) (lf 29679185) (lf 29679185))) (node (node (lf 22051) (lf 54101582) (lf 22051) (lf 22051)) (node (lf 17062723127) (lf 24184383516) (lf 17062723127) (lf 17062723127)) (node (lf 128735) (lf 29981968444) (lf 128735) (lf 128735)) (node (lf 33354359) (lf 8317828309491754) (lf 33354359) (lf 33354359)))) (node (node (node (lf 10235399) (lf 34560932601) (lf 10235399) (lf 10235399)) (node (lf 16012813) (lf 7048438636105744) (lf 16012813) (lf 16012813)) (node (lf 14112033289) (lf 8738939655454750) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 6907425731921932) (lf 62770855) (lf 62770855))) (node (node (lf 23526186635) (lf 208179) (lf 23526186635) (lf 23526186635)) (node (lf 15450533427) (lf 32257925166) (lf 15450533427) (lf 15450533427)) (node (lf 14918915599) (lf 17069305270330) (lf 14918915599) (lf 14918915599)) (node (lf 32408718029) (lf 34396993550) (lf 32408718029) (lf 32408718029))) (node (node (lf 14592727393412) (lf 216433) (lf 14592727393412) (lf 14592727393412)) (node (lf 8668436843023510) (lf 33876932686) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530516) (lf 16795909023756) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17624595028200) (lf 8317827504185380) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 5299825684777029154) (lf 32263430172) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34276212407) (lf 27400369180) (lf 34276212407) (lf 34276212407)) (node (lf 24422941) (lf 67223100) (lf 24422941) (lf 24422941)) (node (lf 13237654830239832) (lf 16791473518642) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 9293627404848132) (lf 203659) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 16539179) (lf 41434140) (lf 16539179) (lf 16539179)) (node (lf 7614145052117128) (lf 8950047231737896) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33483510503) (lf 8596687921632268) (lf 33483510503) (lf 33483510503))) (node (node (lf 7259959083474566) (lf 209815) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8201201189) (lf 47739958) (lf 8201201189) (lf 8201201189)) (node (lf 107089) (lf 14044568262720) (lf 107089) (lf 107089)) (node (lf 6597710796861000750) (lf 6697282644239380) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 41760403) (lf 213919) (lf 41760403) (lf 41760403)) (node (lf 5658706694147429402) (lf 34157427836) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108231) (lf 16246159497252) (lf 108231) (lf 108231)) (node (lf 16271074869) (lf 16377544472614) (lf 16271074869) (lf 16271074869))) (node (node (lf 15829952974470) (lf 17068653080640) (lf 15829952974470) (lf 15829952974470)) (node (lf 17070649) (lf 14183076237340) (lf 17070649) (lf 17070649)) (node (lf 12391577405141072) (lf 11288262494216) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 128635) (lf 16244131530808) (lf 128635) (lf 128635))))) (node (node (node (node (lf 99979) (lf 34560404205) (lf 16386402865212) (lf 99979)) (node (lf 27546121) (lf 26881331216) (lf 27546121) (lf 27546121)) (node (lf 27567426181) (lf 33855422492) (lf 27567426181) (lf 27567426181)) (node (lf 27576901) (lf 18269368328) (lf 27576901) (lf 27576901))) (node (node (lf 40705675) (lf 208149) (lf 40705675) (lf 40705675)) (node (lf 32123999887) (lf 41448478) (lf 32123999887) (lf 32123999887)) (node (lf 5984022775292528652) (lf 14179591298094) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8742248285573288) (lf 8319473550413836) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 28089589389) (lf 214359) (lf 28089589389) (lf 28089589389)) (node (lf 32930883237) (lf 66649146) (lf 32930883237) (lf 32930883237)) (node (lf 28105874065) (lf 16519547371592) (lf 28105874065) (lf 28105874065)) (node (lf 8953355324476622) (lf 11704338502692) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 25443869) (lf 99868) (lf 25443869) (lf 25443869)) (node (lf 16794286621) (lf 23369112604) (lf 16794286621) (lf 16794286621)) (node (lf 47691) (lf 16795916888106) (lf 47691) (lf 47691)) (node (lf 33484548789) (lf 16240641865770) (lf 33484548789) (lf 33484548789)))) (node (node (node (lf 43324037) (lf 34560931575) (lf 17624184446032) (lf 43324037)) (node (lf 45700746) (lf 14175560022032) (lf 45700746) (lf 45700746)) (node (lf 54366919) (lf 12528176360478) (lf 54366919) (lf 54366919)) (node (lf 60132005) (lf 17624970881032) (lf 60132005) (lf 60132005))) (node (node (lf 14038137640068) (lf 202023) (lf 14038137640068) (lf 14038137640068)) (node (lf 33321) (lf 44089384) (lf 33321) (lf 33321)) (node (lf 29715958413) (lf 13218592358454) (lf 29715958413) (lf 29715958413)) (node (lf 121453) (lf 8596688190067726) (lf 121453) (lf 121453))) (node (node (lf 47003283) (lf 209251) (lf 47003283) (lf 47003283)) (node (lf 5586648824694721558) (lf 34143796296) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108179) (lf 28355622920) (lf 108179) (lf 108179)) (node (lf 29676113) (lf 13078728570916) (lf 29676113) (lf 29676113))) (node (node (lf 5263726380768838660) (lf 99936) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471211567) (lf 17478939338780) (lf 8471211567) (lf 8471211567)) (node (lf 108187) (lf 31197024316) (lf 108187) (lf 108187)) (node (lf 66974455) (lf 17623369175082) (lf 66974455) (lf 66974455)))) (node (node (node (lf 43848327) (lf 34560930497) (lf 43848327) (lf 43848327)) (node (lf 18957) (lf 12526297312272) (lf 18957) (lf 18957)) (node (lf 5912387943877872648) (lf 16513910226974) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 17614234470412) (lf 119401) (lf 119401))) (node (node (lf 27821153927) (lf 210231) (lf 27821153927) (lf 27821153927)) (node (lf 32662973107) (lf 24474840116) (lf 32662973107) (lf 32662973107)) (node (lf 6020685853485732878) (lf 17070110579770) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17349582640356) (lf 6274108103346196) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 14429703) (lf 205173) (lf 14429703) (lf 14429703)) (node (lf 8739122729) (lf 33341632596) (lf 8739122729) (lf 8739122729)) (node (lf 45639) (lf 28357195790) (lf 45639) (lf 45639)) (node (lf 17624594501840) (lf 17623904475172) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 23532490375) (lf 13426109218846) (lf 23532490375) (lf 23532490375)) (node (lf 25683648159) (lf 33855403036) (lf 25683648159) (lf 25683648159)) (node (lf 58043085) (lf 16386966215788) (lf 58043085) (lf 58043085)) (node (lf 33485089513) (lf 17623371272242) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 27015844487) (lf 198921) (lf 27015844487) (lf 27015844487)) (node (lf 12340751) (lf 47737884) (lf 12340751) (lf 12340751)) (node (lf 8177645701662856) (lf 17477328748584) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481412265) (lf 13075507343372) (lf 33481412265) (lf 33481412265))) (node (node (lf 4464141) (lf 206149) (lf 4464141) (lf 4464141)) (node (lf 15717393957) (lf 27696602166) (lf 15717393957) (lf 15717393957)) (node (lf 10892384785) (lf 14182007217216) (lf 10892384785) (lf 10892384785)) (node (lf 34288819947) (lf 19879981076) (lf 34288819947) (lf 34288819947))) (node (node (lf 16005653) (lf 210303) (lf 16005653) (lf 16005653)) (node (lf 5660817756472759322) (lf 13215362726940) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 126687) (lf 29974100006) (lf 126687) (lf 126687)) (node (lf 16808995381) (lf 8319477040074790) (lf 16808995381) (lf 16808995381))) (node (node (lf 5513169417) (lf 17070935568468) (lf 5513169417) (lf 5513169417)) (node (lf 99006) (lf 17069305270300) (lf 99006) (lf 99006)) (node (lf 58983) (lf 8314800089090056) (lf 58983) (lf 58983)) (node (lf 32298555) (lf 14319173532732) (lf 32298555) (lf 32298555)))))) (node (node (node (node (node (lf 9733) (lf 66975467) (lf 14319978842172) (lf 9733)) (node (lf 7661178377) (lf 34142485600) (lf 7661178377) (lf 7661178377)) (node (lf 35395) (lf 17344721098780) (lf 35395) (lf 35395)) (node (lf 124645) (lf 6696456399899656) (lf 124645) (lf 124645))) (node (node (lf 11564235426948) (lf 208137) (lf 11564235426948) (lf 11564235426948)) (node (lf 6319525391) (lf 54041628) (lf 6319525391) (lf 6319525391)) (node (lf 53843595) (lf 8949360842271790) (lf 53843595) (lf 53843595)) (node (lf 33481411273) (lf 14312462645260) (lf 33481411273) (lf 33481411273))) (node (node (lf 8719) (lf 212301) (lf 8719) (lf 8719)) (node (lf 7664323093) (lf 33870641206) (lf 7664323093) (lf 7664323093)) (node (lf 13040392777) (lf 17068231540800) (lf 13040392777) (lf 13040392777)) (node (lf 32409243311) (lf 16787446986772) (lf 32409243311) (lf 32409243311))) (node (node (lf 16530959) (lf 219519) (lf 16530959) (lf 16530959)) (node (lf 16021045) (lf 16513910193180) (lf 16021045) (lf 16021045)) (node (lf 8670640303869078) (lf 28364535850) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34022484723) (lf 8597241703982122) (lf 34022484723) (lf 34022484723)))) (node (node (node (lf 5509637) (lf 17626208790764) (lf 34422185020) (lf 5509637)) (node (lf 31317117577) (lf 32250060816) (lf 31317117577) (lf 31317117577)) (node (lf 30791797381) (lf 6766965536346142) (lf 30791797381) (lf 30791797381)) (node (lf 30722629) (lf 13487288907784) (lf 30722629) (lf 30722629))) (node (node (lf 7118946179815563) (lf 210207) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 13080233331854) (lf 28495620126) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105348749) (lf 24184386612) (lf 28105348749) (lf 28105348749)) (node (lf 29152811) (lf 17624166620172) (lf 29152811) (lf 29152811))) (node (node (lf 14313150027912) (lf 207763) (lf 14313150027912) (lf 14313150027912)) (node (lf 32796664980) (lf 50380864) (lf 32796664980) (lf 32796664980)) (node (lf 28105347729) (lf 14596203128910) (lf 28105347729) (lf 28105347729)) (node (lf 8953285932850350) (lf 8596691142857764) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 25442833) (lf 51211318) (lf 25442833) (lf 25442833)) (node (lf 97855) (lf 14591904996380) (lf 97855) (lf 97855)) (node (lf 63003) (lf 55343160) (lf 63003) (lf 63003)) (node (lf 8883537143515348) (lf 8598066337709098) (lf 8883537143515348) (lf 8883537143515348)))) (node (node (node (lf 43330181) (lf 34560925375) (lf 17624996046952) (lf 43330181)) (node (lf 22053) (lf 17474107488272) (lf 22053) (lf 22053)) (node (lf 60657287) (lf 17338547074078) (lf 60657287) (lf 60657287)) (node (lf 6453313995429153830) (lf 5991532539160588) (lf 6453313995429153830) (lf 6453313995429153830))) (node (node (lf 73231) (lf 211245) (lf 73231) (lf 73231)) (node (lf 57873) (lf 45642798) (lf 57873) (lf 57873)) (node (lf 8317833031813260) (lf 25795002426) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32823909) (lf 13075775780878) (lf 32823909) (lf 32823909))) (node (node (lf 9714463872918532) (lf 207209) (lf 9714463872918532) (lf 9714463872918532)) (node (lf 25683644055) (lf 33339535436) (lf 25683644055) (lf 25683644055)) (node (lf 6128983214411523092) (lf 15346491738124) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34557255401) (lf 16377276037156) (lf 34557255401) (lf 34557255401))) (node (node (lf 30645766788) (lf 26213891100) (lf 30645766788) (lf 30645766788)) (node (lf 17062196767) (lf 14180660309020) (lf 17062196767) (lf 17062196767)) (node (lf 113245) (lf 31999188028) (lf 113245) (lf 113245)) (node (lf 66973415) (lf 13080607617074) (lf 66973415) (lf 66973415)))) (node (node (node (lf 43855495) (lf 34559353537) (lf 43855495) (lf 43855495)) (node (lf 16009741) (lf 7191375148781584) (lf 16009741) (lf 16009741)) (node (lf 31327621829) (lf 11979762719784) (lf 31327621829) (lf 31327621829)) (node (lf 15194165801) (lf 11701117277196) (lf 15194165801) (lf 15194165801))) (node (node (lf 27824823947) (lf 205113) (lf 27824823947) (lf 27824823947)) (node (lf 32527967890) (lf 27696077876) (lf 32527967890) (lf 32527967890)) (node (lf 32132404879) (lf 17350626701370) (lf 32132404879) (lf 32132404879)) (node (lf 122479) (lf 6274520420209684) (lf 122479) (lf 122479))) (node (node (lf 48053911) (lf 214393) (lf 48053911) (lf 48053911)) (node (lf 10981929802819624) (lf 66123872) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 60951) (lf 16795911120916) (lf 60951) (lf 60951)) (node (lf 64349875) (lf 15965226037286) (lf 64349875) (lf 64349875))) (node (node (lf 24607805063) (lf 13426111840296) (lf 24607805063) (lf 24607805063)) (node (lf 17480567057582) (lf 14594320924700) (lf 17480567057582) (lf 17480567057582)) (node (lf 48719) (lf 9638996088840) (lf 48719) (lf 48719)) (node (lf 34559349465) (lf 27938289720) (lf 34559349465) (lf 34559349465))))) (node (node (node (node (lf 71301) (lf 13378667733375068) (lf 34411153468) (lf 71301)) (node (lf 10766857) (lf 21244165136) (lf 10766857) (lf 10766857)) (node (lf 100933) (lf 16520352668700) (lf 100933) (lf 100933)) (node (lf 118467) (lf 11700580406280) (lf 118467) (lf 118467))) (node (node (lf 71179) (lf 197903) (lf 71179) (lf 71179)) (node (lf 14910508559) (lf 65073180) (lf 14910508559) (lf 14910508559)) (node (lf 105037) (lf 17478134035502) (lf 105037) (lf 105037)) (node (lf 33483510441) (lf 16786373244940) (lf 33483510441) (lf 33483510441))) (node (node (lf 10876099081) (lf 203089) (lf 10876099081) (lf 10876099081)) (node (lf 15719492133) (lf 53516346) (lf 15719492133) (lf 15719492133)) (node (lf 13040392721) (lf 8953348987871296) (lf 13040392721) (lf 13040392721)) (node (lf 34288293583) (lf 17618531551252) (lf 34288293583) (lf 34288293583))) (node (node (lf 15277104901262) (lf 13426105548816) (lf 15277104901262) (lf 15277104901262)) (node (lf 32799291) (lf 11979749609500) (lf 32799291) (lf 32799291)) (node (lf 25473609) (lf 14526160865322) (lf 25473609) (lf 25473609)) (node (lf 34021435061) (lf 16240641863722) (lf 34021435061) (lf 34021435061)))) (node (node (node (lf 9705989) (lf 17626207213788) (lf 8390124689217604) (lf 9705989)) (node (lf 31182900360) (lf 10877012555792) (lf 31182900360) (lf 31182900360)) (node (lf 8036632260609156) (lf 7259959066123294) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196997) (lf 16373517940744) (lf 61196997) (lf 61196997))) (node (node (lf 20193805) (lf 198949) (lf 20193805) (lf 20193805)) (node (lf 16380782791822) (lf 33864349726) (lf 16380782791822) (lf 16380782791822)) (node (lf 29717011141) (lf 16516863017012) (lf 29717011141) (lf 29717011141)) (node (lf 62248619) (lf 11289068849166) (lf 62248619) (lf 62248619))) (node (node (lf 75283) (lf 217441) (lf 75283) (lf 75283)) (node (lf 8470687283) (lf 34141699136) (lf 8470687283) (lf 8470687283)) (node (lf 14390073069712) (lf 8954176305952852) (lf 14390073069712) (lf 14390073069712)) (node (lf 29679213) (lf 8597240898675748) (lf 29679213) (lf 29679213))) (node (node (lf 19804110994448) (lf 51216448) (lf 19804110994448) (lf 19804110994448)) (node (lf 17062723131) (lf 12531118139420) (lf 17062723131) (lf 17062723131)) (node (lf 113355) (lf 25523158076) (lf 113355) (lf 113355)) (node (lf 8883330578753716) (lf 8317003675764778) (lf 8883330578753716) (lf 8883330578753716)))) (node (node (node (lf 3936775) (lf 9024756338244798) (lf 3936775) (lf 3936775)) (node (lf 16012837) (lf 6133644954980368) (lf 16012837) (lf 16012837)) (node (lf 14114132549) (lf 7261196016713758) (lf 14114132549) (lf 14114132549)) (node (lf 61197991) (lf 5992632050796556) (lf 61197991) (lf 61197991))) (node (node (lf 4865508142411944966) (lf 203057) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 91699) (lf 27694505006) (lf 91699) (lf 91699)) (node (lf 106063) (lf 14183076237370) (lf 106063) (lf 106063)) (node (lf 32408721101) (lf 16236883769358) (lf 32408721101) (lf 32408721101))) (node (node (lf 24198325380) (lf 205711) (lf 24198325380) (lf 24198325380)) (node (lf 16930540709014) (lf 54050894) (lf 16930540709014) (lf 16930540709014)) (node (lf 32939281045) (lf 29967284236) (lf 32939281045) (lf 32939281045)) (node (lf 32408720081) (lf 8176265381054500) (lf 32408720081) (lf 32408720081))) (node (node (lf 7394316839) (lf 27431573532) (lf 7394316839) (lf 7394316839)) (node (lf 17062190623) (lf 17341768297500) (lf 17062190623) (lf 17062190623)) (node (lf 25475613) (lf 67151420) (lf 25475613) (lf 25475613)) (node (lf 127609) (lf 13080607619122) (lf 127609) (lf 127609)))) (node (node (node (lf 9291425160367108) (lf 17695061958848) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 10562741394229260) (lf 17061789089808) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 31329723081) (lf 7261197358891048) (lf 31329723081) (lf 31329723081)) (node (lf 6489412817325690920) (lf 8174475453420556) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7258857692533894) (lf 215355) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 7664330277) (lf 33333243956) (lf 7664330277) (lf 7664330277)) (node (lf 8389164252632206) (lf 13769690353728) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17074802255) (lf 8596688995374100) (lf 17074802255) (lf 17074802255))) (node (node (lf 8141339) (lf 201607) (lf 8141339) (lf 8141339)) (node (lf 8471737899) (lf 34154282096) (lf 8471737899) (lf 8471737899)) (node (lf 111303) (lf 28362962980) (lf 111303) (lf 111303)) (node (lf 8813030826419378) (lf 14315952306214) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15829952975015) (lf 33337176122) (lf 15829952975015) (lf 15829952975015)) (node (lf 98881) (lf 17343110479900) (lf 98881) (lf 98881)) (node (lf 130783) (lf 8313288260590600) (lf 130783) (lf 130783)) (node (lf 17144231350488) (lf 32779565112) (lf 17144231350488) (lf 17144231350488))))) (node (node (node (node (lf 75399) (lf 34560407285) (lf 16795500060732) (lf 75399)) (node (lf 14103628297) (lf 24465402896) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336935760900) (lf 17483234322460) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 16661580728514) (lf 8174474916549640) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 40704651) (lf 199957) (lf 40704651) (lf 40704651)) (node (lf 32123999911) (lf 23395327006) (lf 32123999911) (lf 32123999911)) (node (lf 14651005453) (lf 8457466824130606) (lf 14651005453) (lf 14651005453)) (node (lf 8742248285587624) (lf 8177086793555980) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 21242377) (lf 214357) (lf 21242377) (lf 21242377)) (node (lf 5552520258378024980) (lf 62971962) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 6056784125626454032) (lf 14183080959048) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34288291503) (lf 8174203796737060) (lf 34288291503) (lf 34288291503))) (node (node (lf 7824008685366414) (lf 17343518406672) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16794286645) (lf 22573764636) (lf 16794286645) (lf 16794286645)) (node (lf 65385173) (lf 16246161070122) (lf 65385173) (lf 65385173)) (node (lf 34022484661) (lf 13491852310570) (lf 34022484661) (lf 34022484661)))) (node (node (node (lf 18106885) (lf 13449173914926142) (lf 8389851421921360) (lf 18106885)) (node (lf 15488523) (lf 19342571536) (lf 15488523) (lf 15488523)) (node (lf 27038279) (lf 8456640042919966) (lf 27038279) (lf 27038279)) (node (lf 62245541) (lf 8317823746088968) (lf 62245541) (lf 62245541))) (node (node (lf 27552717451) (lf 208165) (lf 27552717451) (lf 27552717451)) (node (lf 57903) (lf 25813876776) (lf 57903) (lf 57903)) (node (lf 29717011085) (lf 17341768299574) (lf 29717011085) (lf 29717011085)) (node (lf 65918635) (lf 11701385712654) (lf 65918635) (lf 65918635))) (node (node (lf 47000211) (lf 202083) (lf 47000211) (lf 47000211)) (node (lf 15988453943) (lf 32264740936) (lf 15988453943) (lf 15988453943)) (node (lf 109267) (lf 17488603052128) (lf 109267) (lf 109267)) (node (lf 15195230801) (lf 16239836557348) (lf 15195230801) (lf 15195230801))) (node (node (lf 26147) (lf 55674452) (lf 26147) (lf 26147)) (node (lf 8740691487) (lf 16516862994460) (lf 8740691487) (lf 8740691487)) (node (lf 114331) (lf 28374507580) (lf 114331) (lf 114331)) (node (lf 31780407) (lf 17620147937322) (lf 31780407) (lf 31780407)))) (node (node (node (lf 18632199) (lf 34560932593) (lf 18632199) (lf 18632199)) (node (lf 28604971) (lf 7189176125509648) (lf 28604971) (lf 28604971)) (node (lf 14114132489) (lf 8950045889560606) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 7329638200133644) (lf 64868007) (lf 64868007))) (node (node (lf 27821153931) (lf 211253) (lf 27821153931) (lf 27821153931)) (node (lf 5514450355327091730) (lf 33331671086) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 14918913551) (lf 17069842143290) (lf 14918913551) (lf 14918913551)) (node (lf 34020383437) (lf 8316999917668366) (lf 34020383437) (lf 34020383437))) (node (node (lf 28501420676) (lf 218023) (lf 28501420676) (lf 28501420676)) (node (lf 8739122741) (lf 34145369166) (lf 8739122741) (lf 8739122741)) (node (lf 8599858840176788) (lf 34396481036) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16593399697616) (lf 8319476771639332) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 5299825134215644166) (lf 33337176092) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25954180767) (lf 28476208156) (lf 25954180767) (lf 25954180767)) (node (lf 32815693) (lf 16247776925758) (lf 32815693) (lf 32815693)) (node (lf 13237654830231608) (lf 34406430770) (lf 13237654830231608) (lf 13237654830231608)))) (node (node (node (lf 9293627406684678) (lf 206083) (lf 9293627406684678) (lf 9293627406684678)) (node (lf 12342799) (lf 44060700) (lf 12342799) (lf 12342799)) (node (lf 8177095005538440) (lf 8458015774642216) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32407670473) (lf 17615039779852) (lf 32407670473) (lf 32407670473))) (node (node (lf 7259959083209862) (lf 222127) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8201201173) (lf 25817546806) (lf 8201201173) (lf 8201201173)) (node (lf 10892384841) (lf 8458293873776704) (lf 10892384841) (lf 10892384841)) (node (lf 6597218146260130862) (lf 8315763772384276) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 41760395) (lf 215421) (lf 41760395) (lf 41760395)) (node (lf 5660817894048293930) (lf 11566088993820) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126675) (lf 16247770109988) (lf 126675) (lf 126675)) (node (lf 16807945813) (lf 34403285030) (lf 16807945813) (lf 16807945813))) (node (node (lf 86569) (lf 26894712904) (lf 86569) (lf 86569)) (node (lf 17070649) (lf 14595394670620) (lf 17070649) (lf 17070649)) (node (lf 52837) (lf 11288263542792) (lf 52837) (lf 52837)) (node (lf 33356411) (lf 16248963387448) (lf 33356411) (lf 33356411))))) (node (node (node (node (lf 99987) (lf 34560404189) (lf 34420609084) (lf 99987)) (node (lf 14107824649) (lf 27418204176) (lf 14107824649) (lf 14107824649)) (node (lf 30791799493) (lf 34124382236) (lf 30791799493) (lf 30791799493)) (node (lf 27576869) (lf 15961199505416) (lf 27576869) (lf 27576869))) (node (node (lf 44899979) (lf 205079) (lf 44899979) (lf 44899979)) (node (lf 25681546895) (lf 25811255326) (lf 25681546895) (lf 25681546895)) (node (lf 5984586550283113484) (lf 17340694577198) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8742248285049000) (lf 17623361310732) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 28089589385) (lf 218455) (lf 28089589385) (lf 28089589385)) (node (lf 32930883221) (lf 26893914176) (lf 32930883221) (lf 32930883221)) (node (lf 32401366729) (lf 14183617829964) (lf 32401366729) (lf 32401366729)) (node (lf 8953355324476590) (lf 6696735035905060) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 17055249) (lf 51199006) (lf 17055249) (lf 17055249)) (node (lf 16017949) (lf 13217510218780) (lf 16017949) (lf 16017949)) (node (lf 63069) (lf 34415137834) (lf 63069) (lf 63069)) (node (lf 34021427925) (lf 16378081343530) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 51712645) (lf 34560931567) (lf 8390129521055848) (lf 51712645)) (node (lf 61430955) (lf 19352533008) (lf 61430955) (lf 61430955)) (node (lf 60658375) (lf 8949358694788126) (lf 60658375) (lf 60658375)) (node (lf 29151847) (lf 5991120222297100) (lf 29151847) (lf 29151847))) (node (node (lf 14038137640068) (lf 204071) (lf 14038137640068) (lf 14038137640068)) (node (lf 21009) (lf 33330098216) (lf 21009) (lf 21009)) (node (lf 31863442061) (lf 8950049110786102) (lf 31863442061) (lf 31863442061)) (node (lf 32823915) (lf 12251141530638) (lf 32823915) (lf 32823915))) (node (node (lf 7400970914441363) (lf 216423) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5588619561984091174) (lf 27702369356) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 109141) (lf 15971274248200) (lf 109141) (lf 109141)) (node (lf 12955629021876304) (lf 13491047004196) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 24337795717) (lf 63014512) (lf 24337795717) (lf 24337795717)) (node (lf 8471211551) (lf 24442858524) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 31703737916) (lf 128715) (lf 128715)) (node (lf 65400551) (lf 8601227433662506) (lf 65400551) (lf 65400551)))) (node (node (node (lf 52236935) (lf 34560926401) (lf 52236935) (lf 52236935)) (node (lf 55845) (lf 19352548368) (lf 55845) (lf 55845)) (node (lf 31325523653) (lf 17063668138014) (lf 31325523653) (lf 31325523653)) (node (lf 16270021223) (lf 11426239368204) (lf 16270021223) (lf 16270021223))) (node (node (lf 23529857679) (lf 213303) (lf 23529857679) (lf 23529857679)) (node (lf 32662447763) (lf 47215668) (lf 32662447763) (lf 32662447763)) (node (lf 6020685853485730830) (lf 32241664058) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16524545476812) (lf 11289873106964) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 9784970325009414) (lf 209269) (lf 9784970325009414) (lf 9784970325009414)) (node (lf 16257413687) (lf 33878505556) (lf 16257413687) (lf 16257413687)) (node (lf 61017) (lf 29967808526) (lf 61017) (lf 61017)) (node (lf 30729779) (lf 11704606938150) (lf 30729779) (lf 30729779))) (node (node (lf 31050257063) (lf 14044987168798) (lf 31050257063) (lf 31050257063)) (node (lf 34275684015) (lf 34124362780) (lf 34275684015) (lf 34275684015)) (node (lf 66435797) (lf 5005819820644360) (lf 66435797) (lf 66435797)) (node (lf 34559356649) (lf 8601228507404338) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 27022135943) (lf 200969) (lf 27022135943) (lf 27022135943)) (node (lf 29122087) (lf 29724) (lf 29122087) (lf 29122087)) (node (lf 104011) (lf 12392884889646) (lf 104011) (lf 104011)) (node (lf 31333388969) (lf 16236615331852) (lf 31333388969) (lf 31333388969))) (node (node (lf 4464141) (lf 209221) (lf 4464141) (lf 4464141)) (node (lf 15717393941) (lf 28501911606) (lf 15717393941) (lf 15717393941)) (node (lf 13040393801) (lf 8458431312731200) (lf 13040393801) (lf 13040393801)) (node (lf 32409245391) (lf 16237689073684) (lf 32409245391) (lf 32409245391))) (node (node (lf 16005645) (lf 211867) (lf 16005645) (lf 16005645)) (node (lf 8740173365) (lf 13765120637980) (lf 8740173365) (lf 8740173365)) (node (lf 114327) (lf 16240105006630) (lf 114327) (lf 114327)) (node (lf 16271059509) (lf 12254898578474) (lf 16271059509) (lf 16271059509))) (node (node (lf 14103629349) (lf 17345813477460) (lf 14103629349) (lf 14103629349)) (node (lf 67207870) (lf 14183613110300) (lf 67207870) (lf 67207870)) (node (lf 58987) (lf 17614233421832) (lf 58987) (lf 58987)) (node (lf 66976507) (lf 15968447265852) (lf 66976507) (lf 66976507)))))) (node (node (node (node (node (lf 9735) (lf 17488635880682) (lf 15969252575292) (lf 9735)) (node (lf 14107824679) (lf 17074693664880) (lf 14107824679) (lf 14107824679)) (node (lf 101059) (lf 17482160576540) (lf 101059) (lf 101059)) (node (lf 117443) (lf 8174200038640648) (lf 117443) (lf 117443))) (node (node (lf 13763258682500) (lf 198925) (lf 13763258682500) (lf 13763258682500)) (node (lf 14910510631) (lf 55617564) (lf 14910510631) (lf 14910510631)) (node (lf 61710027) (lf 13217510224942) (lf 61710027) (lf 61710027)) (node (lf 33481411241) (lf 15961736378380) (lf 33481411241) (lf 33481411241))) (node (node (lf 21242383) (lf 218445) (lf 21242383) (lf 21242383)) (node (lf 15718443557) (lf 34139077686) (lf 15718443557) (lf 15718443557)) (node (lf 15187876425) (lf 17343110496320) (lf 15187876425) (lf 15187876425)) (node (lf 34288819919) (lf 34398566420) (lf 34288819919) (lf 34288819919))) (node (node (lf 5155429569463331854) (lf 51191824) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202775069) (lf 17063668104220) (lf 8202775069) (lf 8202775069)) (node (lf 111193) (lf 29975148586) (lf 111193) (lf 111193)) (node (lf 33484564181) (lf 22832771114) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 9703941) (lf 17626208790748) (lf 34423760956) (lf 9703941)) (node (lf 22726396040) (lf 33323806736) (lf 22726396040) (lf 22726396040)) (node (lf 8036632798268098) (lf 6415534129699870) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 26511909) (lf 14311925774344) (lf 26511909) (lf 26511909))) (node (node (lf 72205) (lf 218399) (lf 72205) (lf 72205)) (node (lf 16380782793894) (lf 41467934) (lf 16380782793894) (lf 16380782793894)) (node (lf 31863445189) (lf 17341499864116) (lf 31863445189) (lf 31863445189)) (node (lf 62773995) (lf 17624971929612) (lf 62773995) (lf 62773995))) (node (node (lf 27955371148) (lf 211297) (lf 27955371148) (lf 27955371148)) (node (lf 16791892478100) (lf 32262643776) (lf 16791892478100) (lf 16791892478100)) (node (lf 32401365649) (lf 16520352677966) (lf 32401365649) (lf 32401365649)) (node (lf 123505) (lf 17615046071332) (lf 123505) (lf 123505))) (node (node (lf 25461277) (lf 99898) (lf 25461277) (lf 25461277)) (node (lf 8740697655) (lf 23379074076) (lf 8740697655) (lf 8740697655)) (node (lf 6237280849675981850) (lf 58488888) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 8883537143515316) (lf 17617732009002) (lf 8883537143515316) (lf 8883537143515316)))) (node (node (node (lf 51718789) (lf 34291441343) (lf 17624191786092) (lf 51718789)) (node (lf 31275) (lf 6766276462525456) (lf 31275) (lf 31275)) (node (lf 8106588688450694) (lf 17475986551838) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62771943) (lf 10189288777740) (lf 62771943) (lf 62771943))) (node (node (lf 6316368399) (lf 216367) (lf 6316368399) (lf 6316368399)) (node (lf 29655593) (lf 25815449646) (lf 29655593) (lf 29655593)) (node (lf 8318658068976780) (lf 16518473613370) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32823885) (lf 13488094214158) (lf 32823885) (lf 32823885))) (node (node (lf 9716666119236100) (lf 209257) (lf 9716666119236100) (lf 9716666119236100)) (node (lf 33201942183) (lf 33876408396) (lf 33201942183) (lf 33201942183)) (node (lf 29181184661) (lf 14522663326732) (lf 29181184661) (lf 29181184661)) (node (lf 32409244369) (lf 16789594470436) (lf 32409244369) (lf 32409244369))) (node (node (lf 15692244011652) (lf 26220194844) (lf 15692244011652) (lf 15692244011652)) (node (lf 8470158879) (lf 14592978742300) (lf 8470158879) (lf 8470158879)) (node (lf 25475669) (lf 32002333756) (lf 25475669) (lf 25475669)) (node (lf 66973367) (lf 16241715605554) (lf 66973367) (lf 66973367)))) (node (node (node (lf 52252295) (lf 17695063011568) (lf 52252295) (lf 52252295)) (node (lf 28604965) (lf 13763247902736) (lf 28604965) (lf 28604965)) (node (lf 28104297097) (lf 12529518537768) (lf 28104297097) (lf 28104297097)) (node (lf 16267907625) (lf 6696731814679564) (lf 16267907625) (lf 16267907625))) (node (node (lf 23529856647) (lf 207161) (lf 23529856647) (lf 23529856647)) (node (lf 32528492178) (lf 28501387316) (lf 32528492178) (lf 32528492178)) (node (lf 32132402831) (lf 17488066179130) (lf 32132402831) (lf 32132402831)) (node (lf 17075330639) (lf 11702189970452) (lf 17075330639) (lf 17075330639))) (node (node (lf 48049799) (lf 215971) (lf 48049799) (lf 48049799)) (node (lf 5624718865320142888) (lf 66649184) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 6165082517612825622) (lf 14522669618212) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65924851) (lf 16240104992806) (lf 65924851) (lf 65924851))) (node (node (lf 31052357287) (lf 26894700602) (lf 31052357287) (lf 31052357287)) (node (lf 17480567057566) (lf 25795002396) (lf 17480567057566) (lf 17480567057566)) (node (lf 65119) (lf 7327988395808776) (lf 65119) (lf 65119)) (node (lf 9024343486091480) (lf 31165806648) (lf 9024343486091480) (lf 9024343486091480))))) (node (node (node (node (lf 75397) (lf 13378667733366844) (lf 15970863194172) (lf 75397)) (node (lf 27546149) (lf 22586347536) (lf 27546149) (lf 27546149)) (node (lf 11428729413) (lf 17070110579740) (lf 11428729413) (lf 11428729413)) (node (lf 124651) (lf 6696731277808648) (lf 124651) (lf 124651))) (node (node (lf 3938827) (lf 203023) (lf 3938827) (lf 3938827)) (node (lf 5444222897720151054) (lf 66123804) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 14649955853) (lf 7261198164197422) (lf 14649955853) (lf 14649955853)) (node (lf 32407655081) (lf 34396469260) (lf 32407655081) (lf 32407655081))) (node (node (lf 8717) (lf 206161) (lf 8717) (lf 8717)) (node (lf 15719492117) (lf 54041658) (lf 15719492117) (lf 15719492117)) (node (lf 15192072777) (lf 7262026287585352) (lf 15192072777) (lf 15192072777)) (node (lf 34288293551) (lf 8601224480872468) (lf 34288293551) (lf 34288293551))) (node (node (lf 15281266963606) (lf 14044983498768) (lf 15281266963606) (lf 15281266963606)) (node (lf 16793237021) (lf 13216704909340) (lf 16793237021) (lf 16793237021)) (node (lf 31769177) (lf 14527771484202) (lf 31769177) (lf 31769177)) (node (lf 32947153589) (lf 16378081341482) (lf 32947153589) (lf 32947153589)))) (node (node (node (lf 18094597) (lf 130687) (lf 17623912863812) (lf 18094597)) (node (lf 31182899336) (lf 11564209944592) (lf 31182899336) (lf 31182899336)) (node (lf 8036632797480068) (lf 11978420542494) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196965) (lf 34395420680) (lf 61196965) (lf 61196965))) (node (node (lf 10342373893) (lf 199973) (lf 10342373893) (lf 10342373893)) (node (lf 24105) (lf 34132786206) (lf 24105) (lf 24105)) (node (lf 31864494789) (lf 17341499883572) (lf 31864494789) (lf 31864494789)) (node (lf 65920747) (lf 11426507803662) (lf 65920747) (lf 65920747))) (node (node (lf 13380115) (lf 218465) (lf 13380115) (lf 13380115)) (node (lf 7664854567) (lf 27701320776) (lf 7664854567) (lf 7664854567)) (node (lf 16520780028048) (lf 17349552955488) (lf 16520780028048) (lf 16520780028048)) (node (lf 15195755089) (lf 17616119817252) (lf 15195755089) (lf 15195755089))) (node (node (lf 18979) (lf 52528712) (lf 18979) (lf 18979)) (node (lf 8740695599) (lf 24174422044) (lf 8740695599) (lf 8740695599)) (node (lf 128733) (lf 25526303804) (lf 128733) (lf 128733)) (node (lf 8883537139837108) (lf 17618537318442) (lf 8883537139837108) (lf 8883537139837108)))) (node (node (node (lf 10228231) (lf 9024755801373886) (lf 10228231) (lf 10228231)) (node (lf 11291149) (lf 6415119933788176) (lf 11291149) (lf 11291149)) (node (lf 10890807817) (lf 13215371132958) (lf 10890807817) (lf 10890807817)) (node (lf 64872167) (lf 11288800413708) (lf 64872167) (lf 64872167))) (node (node (lf 4866635141830415366) (lf 197939) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 7933291059) (lf 28499814446) (lf 7933291059) (lf 7933291059)) (node (lf 10892383759) (lf 26868748346) (lf 10892383759) (lf 10892383759)) (node (lf 34019333837) (lf 16374323247118) (lf 34019333837) (lf 34019333837))) (node (node (lf 28493292676) (lf 209263) (lf 28493292676) (lf 28493292676)) (node (lf 16929599868054) (lf 32266313806) (lf 16929599868054) (lf 16929599868054)) (node (lf 8600134121530564) (lf 14526153000972) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557254353) (lf 8317002870458404) (lf 34557254353) (lf 34557254353))) (node (node (lf 13838868007) (lf 28505319452) (lf 13838868007) (lf 13838868007)) (node (lf 25954184879) (lf 17479207775260) (lf 25954184879) (lf 25954184879)) (node (lf 24422989) (lf 67216956) (lf 24422989) (lf 24422989)) (node (lf 16271069753) (lf 16241715607602) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 9293624183622660) (lf 17694793523392) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 89647) (lf 17336668045328) (lf 89647) (lf 89647)) (node (lf 31327621769) (lf 13216713310248) (lf 31327621769) (lf 31327621769)) (node (lf 6489413298765205544) (lf 8315212942824460) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 7259957204161670) (lf 219451) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 7664330261) (lf 33870116916) (lf 7664330261) (lf 7664330261)) (node (lf 8389164252630158) (lf 8458018995867712) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17074802223) (lf 12251945788436) (lf 17074802223) (lf 17074802223))) (node (node (lf 15481371) (lf 211325) (lf 15481371) (lf 15481371)) (node (lf 8202774059) (lf 33887942776) (lf 8202774059) (lf 8202774059)) (node (lf 126681) (lf 29973575716) (lf 126681) (lf 126681)) (node (lf 125557) (lf 15965226039334) (lf 125557) (lf 125557))) (node (node (lf 15828877659782) (lf 26222837824) (lf 15828877659782) (lf 15828877659782)) (node (lf 17071673) (lf 17480549957660) (lf 17071673) (lf 17071673)) (node (lf 114335) (lf 17612085929992) (lf 114335) (lf 114335)) (node (lf 17625670865112) (lf 67139640) (lf 17625670865112) (lf 17625670865112))))) (node (node (node (node (lf 99975) (lf 34560407277) (lf 34414305340) (lf 99975)) (node (lf 14963209) (lf 37778448) (lf 14963209) (lf 14963209)) (node (lf 28642218693) (lf 32241664028) (lf 28642218693) (lf 28642218693)) (node (lf 28627557) (lf 8315212405953544) (lf 28627557) (lf 28627557))) (node (node (lf 44898955) (lf 205077) (lf 44898955) (lf 44898955)) (node (lf 25681548943) (lf 24200636446) (lf 25681548943) (lf 25681548943)) (node (lf 14649952781) (lf 8950048037044270) (lf 14649952781) (lf 14649952781)) (node (lf 8460291869348008) (lf 8317824282959884) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 41489) (lf 218453) (lf 41489) (lf 41489)) (node (lf 5552520258781464596) (lf 65073210) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 28105874121) (lf 8458432386473032) (lf 28105874121) (lf 28105874121)) (node (lf 32138698415) (lf 17614509198372) (lf 32138698415) (lf 32138698415))) (node (node (lf 8141329) (lf 17948) (lf 8141329) (lf 8141329)) (node (lf 17070621) (lf 16515252375580) (lf 17070621) (lf 17070621)) (node (lf 65385161) (lf 16383600024618) (lf 65385161) (lf 65385161)) (node (lf 33484557013) (lf 14316489177130) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 37032581) (lf 13449173378055230) (lf 8390126299830352) (lf 37032581)) (node (lf 28079659) (lf 13213483677712) (lf 28079659) (lf 28079659)) (node (lf 19172871) (lf 12528166399006) (lf 19172871) (lf 19172871)) (node (lf 64342725) (lf 8390116636153864) (lf 64342725) (lf 64342725))) (node (node (lf 27552717445) (lf 197927) (lf 27552717445) (lf 27552717445)) (node (lf 17063465) (lf 26887622696) (lf 17063465) (lf 17063465)) (node (lf 31864494733) (lf 17479207777334) (lf 31864494733) (lf 31864494733)) (node (lf 61707947) (lf 6907838317220878) (lf 61707947) (lf 61707947))) (node (node (lf 40709779) (lf 204131) (lf 40709779) (lf 40709779)) (node (lf 15986880039) (lf 33338486856) (lf 15986880039) (lf 15986880039)) (node (lf 108227) (lf 14522662278152) (lf 108227) (lf 108227)) (node (lf 29678185) (lf 16789594468388) (lf 29678185) (lf 29678185))) (node (node (lf 84517) (lf 49187) (lf 84517) (lf 84517)) (node (lf 17062723119) (lf 17066620905500) (lf 17062723119) (lf 17062723119)) (node (lf 108235) (lf 29985120316) (lf 108235) (lf 108235)) (node (lf 33353271) (lf 8319477576945706) (lf 33353271) (lf 33353271)))) (node (node (node (lf 37556871) (lf 34560932545) (lf 37556871) (lf 37556871)) (node (lf 28595725) (lf 11564224630800) (lf 28595725) (lf 28595725)) (node (lf 14116229641) (lf 13765126950942) (lf 14116229641) (lf 14116229641)) (node (lf 60657319) (lf 8174063136557068) (lf 60657319) (lf 60657319))) (node (node (lf 21378702983) (lf 214325) (lf 21378702983) (lf 21378702983)) (node (lf 5516420680164066322) (lf 33868544046) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6020685853485732934) (lf 27674057786) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34019330765) (lf 17620140597262) (lf 34019330765) (lf 34019330765))) (node (node (lf 77335) (lf 219505) (lf 77335) (lf 77335)) (node (lf 7664855593) (lf 55623764) (lf 7664855593) (lf 7664855593)) (node (lf 8600133718083732) (lf 34415122444) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17624595028176) (lf 8390120394250276) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 5299825683971458054) (lf 33874049052) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34276212399) (lf 25195548) (lf 34276212399) (lf 34276212399)) (node (lf 24418845) (lf 16246171031632) (lf 24418845) (lf 24418845)) (node (lf 13237654827085880) (lf 8316592432643122) (lf 13237654827085880) (lf 13237654827085880)))) (node (node (node (lf 9293627406684676) (lf 207763) (lf 9293627406684676) (lf 9293627406684676)) (node (lf 29122091) (lf 45636636) (lf 29122091) (lf 29122091)) (node (lf 8177644761352328) (lf 8458428091505704) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407670441) (lf 8315762698642444) (lf 32407670441) (lf 32407670441))) (node (node (lf 74257) (lf 200005) (lf 74257) (lf 74257)) (node (lf 15719492147) (lf 26891292726) (lf 15719492147) (lf 15719492147)) (node (lf 13040393805) (lf 8880506341988416) (lf 13040393805) (lf 13040393805)) (node (lf 6597710796860988462) (lf 8597238751192084) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 21247108234) (lf 219517) (lf 21247108234) (lf 21247108234)) (node (lf 5660817894048293914) (lf 11978407427100) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108183) (lf 14522670142502) (lf 108183) (lf 108183)) (node (lf 16808995429) (lf 8317003138893862) (lf 16808995429) (lf 16808995429))) (node (node (lf 10767909) (lf 27431583820) (lf 10767909) (lf 10767909)) (node (lf 33341) (lf 26868748316) (lf 33341) (lf 33341)) (node (lf 58981) (lf 6907425195051016) (lf 58981) (lf 58981)) (node (lf 32831035) (lf 16799258171448) (lf 32831035) (lf 32831035))))) (node (node (node (node (lf 13351210519684) (lf 34560400093) (lf 16386939738172) (lf 13351210519684)) (node (lf 22726658697) (lf 27686640656) (lf 22726658697) (lf 22726658697)) (node (lf 28641168005) (lf 17486992433180) (lf 28641168005) (lf 28641168005)) (node (lf 30726757) (lf 16236078460936) (lf 30726757) (lf 30726757))) (node (node (lf 53288587) (lf 211229) (lf 53288587) (lf 53288587)) (node (lf 32128196263) (lf 26885001246) (lf 32128196263) (lf 32128196263)) (node (lf 5984586549879670796) (lf 17478134054958) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 120427) (lf 8390117173024780) (lf 120427) (lf 120427))) (node (node (lf 28089588361) (lf 210267) (lf 28089588361) (lf 28089588361)) (node (lf 32930876053) (lf 27430787136) (lf 32930876053) (lf 32930876053)) (node (lf 28105872017) (lf 8458432923343948) (lf 28105872017) (lf 28105872017)) (node (lf 8460704723606702) (lf 7330053738222628) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 25443857) (lf 51204136) (lf 25443857) (lf 25443857)) (node (lf 32799285) (lf 13767268129820) (lf 32799285) (lf 32799285)) (node (lf 47643) (lf 23912542258) (lf 47643) (lf 47643)) (node (lf 34021427893) (lf 16790399776810) (lf 34021427893) (lf 34021427893)))) (node (node (node (lf 39131781) (lf 34560931519) (lf 8601235755161704) (lf 39131781)) (node (lf 31452649098) (lf 16512031143952) (lf 31452649098) (lf 31452649098)) (node (lf 52792967) (lf 13215362741278) (lf 52792967) (lf 52792967)) (node (lf 27577895) (lf 9776971914252) (lf 27577895) (lf 27577895))) (node (node (lf 27418237578) (lf 207143) (lf 27418237578) (lf 27418237578)) (node (lf 57897) (lf 34135407656) (lf 57897) (lf 57897)) (node (lf 31867640461) (lf 17066889363510) (lf 31867640461) (lf 31867640461)) (node (lf 16806894157) (lf 8386131711779854) (lf 16806894157) (lf 16806894157))) (node (node (lf 76309) (lf 199017) (lf 76309) (lf 76309)) (node (lf 5588619561984091158) (lf 28507678796) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15725791765) (lf 14519710525452) (lf 15725791765) (lf 15725791765)) (node (lf 32409246441) (lf 14315683870756) (lf 32409246441) (lf 32409246441))) (node (node (lf 30783394469) (lf 65111672) (lf 30783394469) (lf 30783394469)) (node (lf 17062196791) (lf 13218583964700) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 31730751548) (lf 104091) (lf 104091)) (node (lf 65400503) (lf 17623906048042) (lf 65400503) (lf 65400503)))) (node (node (node (lf 39657095) (lf 34560406257) (lf 39657095) (lf 39657095)) (node (lf 31245) (lf 7261194137665552) (lf 31245) (lf 31245)) (node (lf 27030030985) (lf 17338547093534) (lf 27030030985) (lf 27030030985)) (node (lf 16267923017) (lf 6907563170876428) (lf 16267923017) (lf 16267923017))) (node (node (lf 27824824975) (lf 214327) (lf 27824824975) (lf 27824824975)) (node (lf 24474904210) (lf 25817022516) (lf 24474904210) (lf 24474904210)) (node (lf 32132931215) (lf 33317503034) (lf 32132931215) (lf 32132931215)) (node (lf 17349582640332) (lf 11289874155540) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 41758355) (lf 203659) (lf 41758355) (lf 41758355)) (node (lf 16255315497) (lf 34146942036) (lf 16255315497) (lf 16255315497)) (node (lf 45591) (lf 14522665423892) (lf 45591) (lf 45591)) (node (lf 31254067) (lf 8315216432485414) (lf 31254067) (lf 31254067))) (node (node (lf 24606232199) (lf 26213924894) (lf 24606232199) (lf 24606232199)) (node (lf 34275683999) (lf 13769684058140) (lf 34275683999) (lf 34275683999)) (node (lf 66435789) (lf 5850244757067784) (lf 66435789) (lf 66435789)) (node (lf 34559355625) (lf 17624176581682) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 22720877189) (lf 201993) (lf 22720877189) (lf 22720877189)) (node (lf 16539151) (lf 50364444) (lf 16539151) (lf 16539151)) (node (lf 20748875) (lf 12530313882670) (lf 20748875) (lf 20748875)) (node (lf 33483510501) (lf 34396467212) (lf 33483510501) (lf 33483510501))) (node (node (lf 4464137) (lf 214345) (lf 4464137) (lf 4464137)) (node (lf 8202250789) (lf 47759414) (lf 8202250789) (lf 8202250789)) (node (lf 15187877449) (lf 8951012525644864) (lf 15187877449) (lf 15187877449)) (node (lf 32409245359) (lf 16787446984724) (lf 32409245359) (lf 32409245359))) (node (node (lf 8194894349) (lf 213375) (lf 8194894349) (lf 8194894349)) (node (lf 17070651) (lf 14039999593500) (lf 17070651) (lf 17070651)) (node (lf 126663) (lf 16246160021542) (lf 126663) (lf 126663)) (node (lf 16807930421) (lf 12254899627050) (lf 16807930421) (lf 16807930421))) (node (node (lf 14963239) (lf 32263430240) (lf 14963239) (lf 14963239)) (node (lf 67207870) (lf 14595931543580) (lf 67207870) (lf 67207870)) (node (lf 6381115388755739682) (lf 5992768952880136) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 66451187) (lf 16243326221372) (lf 66451187) (lf 66451187)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b52134be92118e7cf2a413639b01b81718e5e27a4a8638f2f6a38d2a9ca6a2a963932998b160a18efa2e98a898b3ca6a8b3622f29aa22d8e3d0aa38490994a9d2aa4a950472ef8daa41162fb2e190468be8daa245638b3de8ce63f34a9f20e8a9d8e1cbda4298f764254aa73c98aa58e0cbbe414637f28ea0fd463d2aa463637b2ef90558ddcfaa1a5c6964b863438d08fa98dce36e1928f1e3d18c298dbc2960a4803d8dacbba41563672408b858d8ce1243746974b992c51a4c6922c186958d7d14649892ed8d6cfee3bda3571c4901d8d4d0ba1ff63233e38bda42ba3218d3ca663bc8a898d2c1b2094634726f81e18a2cb622d4a2898d0cce24b1633f43188058cecf66897467f19fa3371bb91ba8ccd2e6475626f3faa26d46dd2fa46d632f387a3258cae27a4b052334be92322b363273e08f8a30a52174aa92158c8cffa425631f3d08bba41360af3da86b282b631b2c5a3172ec8a663bc901e0bd8a89834c59e83463132c88cc23eb62932f3879a8a4630f2c68a1e2f9630b06fa0dd8c1ca4227763033df8fd58bfccfe30aa2fb365900241162f7317838588fe23e4bd4aa72ee8aa58bcc1c283762ef2e0904d46fd2ce46f62eb3de8f7230a62e7402900630a62e300c81818b7ca724018ed944cca6a44c62db06f89d58b5ca6a2ed8aa58b4ca6a2a962cf20b8a9d8b2ca3624089858b1cc5236d62c323e89918afca6a2a7525f498925d8aecbbe880cd4e39fa2018adc26a16f62b32f687c2384909d894ccfe89461af3238c5286b62af3878e2a30a629b3c48f3230a4f2342c8f762f68f0a3c88ffa8a662ab3fb870640762a742da2a31ec87fd8a7c59e7e6629b424a29737d8e0230a629337490698a3cbde1e8a28b0b2831d8a1c2ea06883198a0e256489627f493a27b4be92f589dcbbe36a905189ccbce3db8766419626f2f38f6e1e590657ecc7767ec626b3db876689762674b992e1898d2ea2a2922b4b39229897cbce3faa242419a25b4b8a2574b992fd839e0e64b862533dd8bda3398c2a4028df6424624f29a8f2e83c8c29892cf0a3c88c29453d26245351434b99141891d25e49892d1890cfea407623f4be913d88ecf7688dcf3688ccb2a3f5622f2ed882e2a8622b04b852a3916227038916f45b92d643d4cab32b8caa2c262233598e39887cf8e42561ab32ba1a9886c0b60f7621701f8181884c12e05c620f01fa09a05c620b3148d29881cc5634a62033148db9145c6623208515061c1422e1417f05f801a06161ff2cb8b09265cca635989960f961fb03083e587dc34a53f61f30c587c587bd41e55d834a53a61eb3238e39879c26a18ea115878cf7e877cb2e3488fd9145c35e0fc85160e961db2e1a09a254818147dd24a47d61d7060a1d3255897e2e161cf21e88f1872c26a01f8299871cc9230a61c321f803d86fc80a29f882586ecc1230783e600a85cd86dc02600c83e630585cd86ccb262c261af39f8d2d86ac0ce0f852bb3b285c143cc53e0f94fe343c92b93f4cfd22b78fe14a1d2be4a161a73538db5830cca6030a0c1444d2da44461a330785c9867cbbe413619b3598479865d0c21fe619314980c211fa18f30483e5438d0e2004618b31a8db571ac12e1205bcf71384be12384c26f39c2671aa18704ba131860ce62334617f35a8b85852e14a165485f203897a217617b2028c4a29f8829467c9722538b85416d2d6467504b4128b5e4166177203885d85cc0ce2c2616f3238d2d4add29a4ad616b31aa167356838a858c01a120615f0208381856c0c20f751774b5916d439d0e645d52772ff90f249d61570208391455d29a455615302289cf31c8391031c81203189ce328888d853cd523558b85852d16e4b59191851c2ce1a8614331c8eca0e4801e17151874b6918516ac25e16a613f203809231d885584ed08a4366137203809231d885984ccd5a12051332ca8aa943bd0ee44c51a34b691a184bcbb62604997009847d262c9962d6898984ac90a263612744591f34af91f1848c09231d8389847c08205c611b35b814612061173b285c9844cc723b285ca49ac01e0e44dc7439926a2ff4dbf36f8c06371610f0d980a214283a9452d2fa4525c1f3238d25079cc5a34941e307880260795c0b0278c7e0ea5bff7029bfe13c9c1d702c4e21399c09842c45a1138c5e349610704ea1033568485480d2aa4804d3b3a88d3734e8c0234d60ff2f5a0d9234c52a83e48bb23488ba2c260fb3598e3d83de0c60ca88f70ba803d23ac8f62b688e983ccd623578b8583bd252338d2e64894cdf3388bea33760eb0ba8149839d2e649460e324489e1837cbd621d890228b89d5836c87627760d72408981391cd661214e433918c1239060d30b7870e1bb60cf0508481832cc7a3528de9831c2be0b98329830c5420f960bf3158d2582ecd9e36b8c2982dc72e1bf97ad82cc6aa1d3a0af167867d82ac59e1be8625829ce5e395a031828c31e0b98299827d65258186aa576609b04a81322e1609709a85c5) (ReplayFast.packedGroup 6 0x3b6656336a8a4e3ad655f0218851956cb7e2636557346a3c5954c086953cc6e216654b219a2c1951cd1a3f74a872e38b12282881e2a1654306d803d94fcd1a3f4643b2168c6626341cf42fa439071c1c6073803d94eccce8f0653706f8251835ca32835653342c8f763f752973dd929594bd0a63fea52b3dd9091949cf6e91665233438c29947cc7685d651b4859259945cd4e36e651302d8451932cb262ee8daa291a22e20ba4c9943c7be0c763438d08a89942c08621565074b3845d940c12605e64ff2c1831d93ec2ca3e387be1a664f72de899193cc3c23e48cb193bc07a04364eb3e387be42864d33d9a4d1939e3e62e164e325b8179937cdd241a64db3fa9061935caca3ea64d33739061933cafe3f764cb260898a242a4c701f8171930c90630a64bf1eda40992ee0ba241898192dcf8616d8ed937ecb46418490f30a890e37e89d192cd2fe899a41592bcfea92acf6641864a700c8299928cc163d2427b0b08279927c026043649b3fca4973d99065272e0f22728915924c876275638b8e2a48f8f9904d922c90a26149b321989b1921c07a21464833188db591fc106347825609488ea021a47b0498181481c2ce4816477021818191ce0ee2a0642f0418b2e348a42d91bc3222c18b82428646b46da0ad919c7c28e14a872a18ce24948be5918c2be00f645f3d9a45b3fa9065894cb2e348a25223b427b16c8279915cede35d9025914c9022744f5f21989b53d4cf5e3028f51913c2be09e644b32983e548fc01248f64473e39095910cc5a21564172ec8fee1c7901d902c3b21a861470efa1458fec12e06063bf35984818c5c09231d83918c1cffa42462ff90590918b0c8fe26b629334888f2894cafe3f6624f8afa2d20a5885583dc90227560ab374879241b60a30ec8691702c9462e152fb34888e94b9cfea8a452db3df8fd94b5c0e2438d0e243e52cf01c807a2a840bb02e8b094b2c8428af52bf0228aa9481c2c200f493324c89ae48492054aacbca8b0529f339a2fd4a6cf0e893529742ca3f94a4cb968c547c78ef87c54a3cbde83d527b2f7a0a149cd0b289452631aaa0a947ac61e90245ab2f5a3050dac36a16a50731049c090e8c3620e845af0da85ad0eac3620ea43a70d883a511cc36611c48232028821209c80a209482b202882926ccbca26c4a8b2998a892a0ca662a04be72f18be5419cbce419430f2f4830d41acbce41a50632f3906126ecbce41c49b72f289b926bcbca26b43772f289b50d7c35e0dd51e347a91e12d3d2622d3513b4989139451d26245150ff4af90fd438d2da43851ef4b691ed44ad2da44a515f4b6915d49bd2da4a44c8b4aa8c892b3d2ce2b352674b392c946bd2ce46b52374b99235482d2e6482523b4be9239474d2fa47451e7479929d492d1e64a351fb47991f9487d24a48751274929125441d24a44142bb4a682b9472d29a472512f4a6912d490d2d649052474b59295446d2d64464c8b49e8c892ffd26e2ff52434998bfd48fd2722ff4b4f4918b4d48ed23e2d352374908b4d2b3d2362b3513b48e8acd0aed13a0ae643f31f83af0d883ad8c3cbc68c362cf2c98bb68b3506f2f3906d2a7cbba2a7638f3fea38d85ec06685e611318da111850c63685048d332988d1838cbd6838484f203884d216c80e2164edb29c8ed909eca7609e4aaf29a8aad2a8ca6a2a84aab29a8aa9245c81624548532038851215c80e21549d72f589d5223c81222349db2f589d9274cbd627449df2f589dd278cbd627850a32f690a1424cbda424509b2f690990c9cbde0c9431b2f783190c7cbde0c750972f69095427cbda42763873fea3858c8c7a68c862df3e0a2dd831cbde831643b3f58fd28e28f728bf64374029006380a2528a68fd10cacbde0ca5fe77fb8a7e7f9643321e8b0990bc87628f88f190acb2e42fa4273458fcd0c8cbde0c864231efa289907ca4a239641b3058d292a7ca6a3ce8a9d905cf3a3c5a295904cd968c9640f2f588762c2640b184862279862872f7a285901c81a23962633bfa261483d26248362632998bb21d0a261900d22e4bb63ff3178d2d898d01e0a1a2618fecfd63f78f1289463f706881ae00f63172c7a3158fcc6be3da8fa98fbcf663fa8bb21d08ef68c5e37640752e34b18fa5489cf663fa8b163bc8faa4b192e648992e28c563eb27e88b58f9d0023ff8c298f8ca3626063df2d88b8241551ff4b391fd8e9d0be8e98fd18f6cda23658c298f5cffa1f0a38d8f4cfae4b092f74be8bce4bd90658f3cf2a3f562573fc8bce1df8f6e41951d789591d58f2cff21dfa0d18f1cf2a3f462c339e89ae35da2c11f1cbda38390924268afe3e387c6070a3058b6cbde21d8a3e8b663c31af8f6a3eb621f2f787be88763bf2f78e0e06f90922bfa305836cbde83663bb05b803d836c1d28364a872998a8522dc86622d4aa72ca8aa58aee2ba41263b7429a3b33dd8fd58ebc08a0a750eb191a3a21924013004924a43a63ab3148c298e9ce7e41263a3022838948bd262)) (q (ReplayFast.packedGroup 6 0xa12d0fe46666934929181815c0ae0765f8353a833655d5f4b329a1592b2c6021829e8d19ec2869a44503140a05613b9f49140c4e61409f8119dc67a2b28675a11cb2e04568431918a9a190683f04e852611f612701788228498165967cd4e3298e8626fa59da0ee13e215807a1176837233a13da0cd1fa4425ddfa0c9dde1859e51a0cc5ea1799db99acc7aa9ac63cf430a3cd68fcde241a5a2f01b82329405a2768b9a2627e9a3d687ca16687682f27c89fe6885a1f2808a1e6875a2f27b8a0a68b682b3538db1a09cb2a2ee8f268af4e07381888227468232ed890228c8da62108981a07c1ca83a64e72efa4e5a06c8d6316807a21668172c689fa2f96813099813600f680f2c6a80b2e58be5a01d63a8b3963d937cff293768030b287a20c967ff2808dce2ad90622ae8ac62f9a51a26b4ab74c1930a485925e26b8ab62f967fb2c68a1e4bd67f701e8c5a23588559fccd5a9fbcc6a36e67eb02081819f9d6c69e7e79e55567e39f89e6678a840a6fc67e39f883f21089c0d9f8dc3a0fd9ec99f7cbba2efa1759f6c89234967d73198c6e4125be3107840610d9be19ecde427cc848a7a05e4312384b279065e3359a5e172bdcae7a084b67435caf12f84b272b44cb19484a309a85cd127c49e1329cca1289c9d132c4ae9ec449f7449e861279f35129e7d612984ca79167d7737849a72c67d300680320a767cf005802a0a767cb2c78a1698d67c739fa20973dc0360088181500df127f084a673d53eb5008cc24fa67c301da7bf31a83899eecc720e167b779f84b674267b31349e359ebcd6671a5f1729f9f15619c3366195e4b79284967ac67ab72d84c67ad67a78338b8598ce6323eb67a39c682559e7c336546679b826a71a05c679742b88019e4c03a8c9678f9aa81be38f678b31a83859e1c07e0a967832eb81620c0677f3248f95996d05e98ba6599ded62e3bd96319ddc34a53c66eb9ba8be59dcd09a4278f8a8b9675f2c082be0b1a75e275676f2e48be59dac7b28fd67672e48a162f967632e48a0a2f9675f072803d9d6c08a2ab675702280922a8675320ba6718bfd0528bf904d9d3cb4626b674b3188f4d9d0e2be9d0a2d19d1e2d28af826a9d0c08e0a6673f2948d1e23c673b0ee8cb19cdcfea3eaa32a41867332c082c6275a72f244803d9cacb7e0ca622f2c9a22d9c9cb2623c67233048d259c7cb620c762a342ea2a19c6c07e0218aa18fde6d28fd62ff3fea4128bf671731484559c4c3b615263f78fd88f79b483260c882c623d670f8c9909d9c2c1a606c803d9c1c0fe03c803d9c0c08299266ff3fb901d9bec12607766f725e82559bce2e68cbd0968cb90999bbc10609466eb8c38a162898a0257095c6509a30a57266e73fc92f59b8cb7a26066df2b88b0223b66db22181b627566d70cf941599cc10699c66d30b982be0c7644f0b9a44d9a3c2e21c48fee9a366cf582859e58c66cb33580e29b1d1064a2647f294a47d9b0e3ca475a2559afc2e62e14a5f26f8a5d9aec9ee9adc8fe0dd64630b1a4619acc1ba0c8668f167877a8cda68d9abcf6a3d9979d9aac7aa06e83259a9c7b242566a33848ea59a7cfee35f90219a3c2b29a3669b3078db99a5c59e1de87127e666933bf9e119a3c77a82b668b2e5a3759a1cb4e4bb66831dd84667d3667f11d848214d91b340290a1189ca8a46c862599ec53611d6677363902199ccd1e29488e98ddcef68dd666b99a848a12d84b2732666b99a9c9a12f9e3599bc48a12e84b27cd666b124848e7276667999a66a1e6878661b666b613878a63f6667998877e1e59851998c78e1dd879262348db2c788d9997c1c2094665b3db9605995e32a3eb627f89f8be5236cb165ab48c323688c22c266533258c922c2664f0cf94254bdd2f62f9664b31a8391991c1be0c666432f78bda1f5663f900a24198ed25e2f966373eaa6338918be598bcf663da960d98acf663da9985989c01a11f51b348b91b1988cefa3bd96b98dde3768d6661f3cf9049986ce1242760d736aa0d5985cfea1e2a416984e25a419660f38490994bdd2f649342ab2ef8daa26042a30aa801e0a8660b3bc8fa9981cb2e34588e190dcf76425a4364276603006810d97fc79e1fe65fb374906d97dc13a00f619304ea19197cc1d227865ef3faa26197acd5a86265e73fc878641965e304b847d977c8162e14f5f4848f5d976cc723d265d738389d1974cefe8d565cf1eb8e3242765cb3df90b696887a63f790964278f32971cc8e8b965c3425909e9688fde40290063238c5630a64df1e1a4dd96fc13a11f65bb3d98fa996dc3b21144d1333e8d1230a65b30ed844d96bcc6296acd4e30a65a70ec8459968d0b68ec63573fba355967c54238f659b3488fdd389cc9a00583e1386ce263868c29965cc6621565932238b09963cace4c0658b3058f4d961cc6e21352f31bb91e347892f1960cec63d3657f049817195ec6b23ea657728fa57321d89d195bcb4624e60fb14da0f9904cda2904656b23f9239959cf72) (ReplayFast.packedGroup 6 0x8d3cb168d36a8f55c86be57e6a8b2b78ae21a66a873b1900daa0cc063078f4d406cfea40664471e9a445a9fcc063078f49a9ec686173617731b808685d6a773e3909d406d01a9176a732b58b85a9bcbda846812e2e1900a1206a6b0ec8549a99cecaa7b6a633188c662ab6a5f1e987f568ccb162c89a31a96c8fe27b8de22ad906d21fc87e23c6a573568479a94c9ee9db654342e880506dc1b6094417b04b817906ac1aa9506a4f31c838da92ea4a1e2879a6446a4b671878264f6a4729089d9a90cc623d26a3f3b7859a1926a3b7d084b27936a373fe9051a8cce16a8bc1c227649cb2f588762726a2b04e8559944e5121176a271199f41a78e9e24b76a2321e8cb1a85ea1a1c68466a856a1f1e192f5a86cfeea826513944810da72e9ca7db6a1747886f1a84c78a9266a0f1e9a351a82c71a99d6a07363815a24e6a0327b99f9a7fc7b206f8321a7ec7b243369f73fa92f5a7cc876a2e657b3daa57991cca0a207a4722f969ef31c8f4da7ac9da278887629869e7a0a91b236c69e389ea45d903cb2690369df28292f5a76c7ae9e569d71c2a9d311986f1a23cc72415596f1d8875665b587ba23987a62369cf1ca8ef6407656f375a6b52cecb3a95b46a717286a57ebccee341a2e51b6dfd27c686de7e346d71b59f467eb86de7ff46d71b69f361b59f011b6c6e21b69f9da72df1a3e79f79a71c4823018391a70c81229b8b0981fe07e27b97e5a6fd3120d493a1a6ed38a0d093a181fc9ea2829815516c33a5165e4b79284ba1229f797dce07e1259f71a6dc4c61249f59a6ccc063048d31a47c87ea4769af2ba8a72172869da6ac7f21fb9fdda69c7f21f887ee7f0587b1d598794e7d2fe8cc86ed03bd39e00f40eb03a800203b69a319486423b285cd4f1d3c600f699f070a49328fa4915e7c75a1d3979da66c2ca1ed83259bbca529bb69972df831961ec74e1d69879a64c1b203c82419cdcf669cd669f2eaa69d99fc13a99f4afb1e78af9a32c332a3268831d9a881689da1e689682f280a82d82acf6e82a698f0af83192b2c6122b2698b23696b5955d0be9555be32e39be11bacc6e1ba62733faa2719f1cc8e9f1681f244a81d9fac12e9fa650f0b2a50d265c52a2654ed33b48c1e3058e3e3b590a1854c63e8544a9f2c98a9d9d3cff21d6a4959cbcdce9d39069221c9de27688869cb61b33e28f828b9a29642649cb29aa1b126bc9fa21989ad04fcb8604f89c924cc8fe24c698719486423b28f49a60c7069a7697f7fd87de7f2697b7f49cf224b9fc5a5dd0c2a5ccf2a412696f7d9848e808696b43288057acdeb2a5a86061869e69a5adfd2810860e7a15eb37fb9eb217fa04198ee63a4bb501b4bfa26640669671e7855981ad0b61eb8801819e066396a069a58cf669b9695f38e89e19f2cf6a1ac8b929f253eb4fa93fda56d376a55c3364cd69533468459a53c02200d817206082ab29382a9133c36e12784ce12942ab20388160aa694b290a93da51c80e2058bbe36a8991a50dcfa1259cc5a4fc816204a5d5981c80e204a605a4ccb2a2a8690f2cba599a2ec1aa24489d59f8d0b294a5be32c48be52d2dbe29f846eb2a688591b9c6ea2d286e5948ccf6948667b3238d5e30a666704ea6792bec3b22be5adf6a29aea8619ad36b79b0e12c9ad16b7c48e6b7666300981716e5cc563ef8d316bae90e12c84c26ba485f0218c662174dff3828dfe30a5b67257a13d6b1dac66e58a7e6d95b4f6d3a8b9618cbda2f7a666618a932998878265b693b2f58bdea4dc01600681e9064c19264d69332f68bde618a6629999879a4bd41a0d294e59b5c3369b5692b11d847a006a905a49c12e840692308f8ea941cc36241c691f0ed80d1a46c0b6042691708f8171a44c482308803d6b7c48a6b7690f6e184ba6b7690b020a7bda41cc060e25b17130848e6c5690304b8475a3fcc5e6eac0820e25b176eaa1866c568fb0d3954da3dcc9a0f65a8ba3d9a9a12c9a89a3dc4b612f9adda3ccd1a43568ef317844aa3ac0760e268af111a8ad491d24649f68e7459910603668e33048db9a37c33e5f35a831528ca638d42fb0be82f66a068db0cd96c9a35cca60f868d33a5a209044c8de04468cf1e787f54f7d3de4ed83364e568bba2e94fea32c33659268c730683d200f68c332683e16d3c7ee1fc9b4da2fc0b602b8551a2ecbde54e687ba1e98a9a2dc78a65868b32fb85ada2bcc9aa2ac0b60f868a7649833661568a332983d92becaf62be86a1a15c0c20f5590b1e69995616cdce61658632f68bde9999862a159909a27cc9a0f7689b07c809a03668972d48ad618c86368b468931d287f5524c34e0d19491516d7060d494590cec33a0cc834251e688f1dc87661d6986da22c33661268871e298e5a20c7961df987da1fc09ea14687b1de9995a1dcca60f7687319883a5a1bc34a627686b02783ada19ce62a18cc7a335685f030853a07a685b028851aa1468571de9919a14cc820ea66672f68bde99941db04981d9a13d84a0cd98dd))) (q (q (ReplayFast.packedGroup 6 0x7a385da7f65e6f17585e679b6cf77f4865e7e74377484a27a0dd47ff1e887fdb3ce0e690565c31e98f8e42d8b2a9706cef02884f60ea6ceb02d843e0456ce779984067886ce312e84b212d9d11727ece21309c9db38dcb212f9e85b37ccaa9646b271f6ab268276cdb35a8479b35cbca2e4a569b34c2660a66ccf3e390a10ddc9b60dd8ac637e6ccb2c08319b31ce16b0b6b5342eacc5868e1a2120698f229882177dc6868305dbb77d9dfe1869db9897caba897668b2c7a689976e5da192691f8b9ab51342cd0a33ca2e5983cb96adf52cb3cb8b2a4b2656f03ea91d65bc9f295b587b65b987986ec7ae9834a832c48a8168ccb1e68c4d6f0b9a98d051cd6e05161b71a1852286da1ba12162fb977a2f99e6ca6a9e6529f42f929d9ccc2be9cc643742ca435a60cbaaa606b93ae48985aafcf7642daabdb31c7ae9838e12986900a3ab8da68c96cc33ac895e3a96cbf3c9a2cdb2dcb2ab2d6cbb18d8eca3d66cb74308f268c064cf2b6a4cdb2ccea23a58989b2bccf221e88e1b2ace129f86ca7372ac2db28cc723d66c9f8c39639b26c9fa58e5c9f1319c9db25cdce6366c930ee8459b23cd5a36d6c8b3188f59210c9ce2108391b21c8162038991b20cfea4086c7f346845db1eca7629c85c5b1dce32b0b6c7341b8ac69cb63b342ca3b1afdcfea41a488322089d567eebf667e99ddafdca1eafd6c6f948845d695cb962e39a55983d0ba9836c6b3609021b19cb2a8b56c6334588e9b17c02e00d881207589d5b16d0ca1fe6c5756f86b257a6c532c086a1a7cca3ea7c59631e09961b13cb968d66c4b24281493cfebb63c68c2a3cfabb5977ca6e9776c472e59021976e5da1906c433308e79b0fe0421259f3db0ecb968906c3736a8a462606c3338390ddb0bc1c2b0aca36b09c902276657b95e95bd2a0cb8e2a06c2329d8a721736b7f3fb8d82adf6c1f2408a3226363672f5a365b06c96e25589d1b05ccd6208ac1347b9281b03c90228ba571975c90228ca5d5b02ca429756c0721daba933accea23a6c0337592a967eca1e67e6bff1c59989afeebe6a056bdbaf692fdafdca026756a5b2e4aa59afcca16a8063c3331a3c1afbcdce5f162773fe90aa89d47c73fe87c5afae7468b764bb8268181344cbbe29281068b3882e3c588ea33ea4ba3446be72b3925586ce1b24256be32118aadaf7c9029b659d32878a166746bdb8cc86f167ec9fa67e6bd702282a5af4c6ba57f6bcf279824d1bac08e1ba6bcb0ef80d1438d0e20366bc716185625696bc31ae94f58c4cf6a8c458ff1d898fdaefd1e646063d33d9a3d1aeec08a0e06bb792dabb382e905565bc77265b6baf100a87d8dacf428da6bab0708e1616a5203480925922cc86627a88b1ae9c0c20f868cba32aba5a82e266a826ba7ad094fdae8cc66318a2bdae7cef695e6b9b01f829dae5c0d622d6b933198db583dca3683d592f1e0992d66cc3365ef59a33048db5666d99a28789fa66c599b6668a026686b8b0b88feeae26b8f356a0cd8a0e45e8a0a34dae2c782119871a36086f24789021ae1d25ea056b8335d84c6a506b7f1c69021adeca4a20b8985addd2ee497a30dadccf1e92d6b6f02b803d982cb169826b6b1c197ad94ecb2294e4513330950111cc51211c643b90e8985957c9629576907020812ea41847dad9ca4e2626b633e387ba8d858ff1da98fd210c8422ab6b5f3c78ed92d3cb4e4776b5b2408a362636b570418255025c83e4b3a71a9d58095952c9ea9526b538abab15ad3c3b23e387ba1a86b4b1faa25d8d3cba28d36b470d09835870c82e2c9a1c203d88e5ad0c3420cc9511acfc12609566372c7a635acece12ac56b371c997b5accca523ad6b2f5a7a54a59a64d72afa4d5acac81a23a6b271ae86c256d68b71e5a8b590ccf9290c6407279a4051f1d0aa1f162ab2eaa2a9ac8cf3e3c68c29ac7d0e644564d7499a4d5870c8128706b1b44490f9ac5cf8e1ee90a1ac4cf8e1eea619ac3c3b21136b0b3478ea9ac1c48a7a459973fa8fee6654fab3da86ba3ea6b033148d25a86cbaaa866aff41c809e88969871948c62a616afb3bc901da64c56263241b306c83b6a64a1861546af73cf8f1a8ab6363425a3624286a173fb8baaa854013004917dabcc88a32c60ff28fa0fdabbc10623c4ac32b0a2c1abac25626f8241962cc029626ae77f6861679b5ddf7779e627e185f277d6ae34bca355ab7cc0e3098f4dab6c3e62208ca62786ad73298459ab4ccaa0f86acf3038c1a3496acb9948d25a57cc1a2048c22205a95d8d0cb168d05987661878e64f6ac71488451ab0c0ae0756abf1eba6191a4c6a21a48f86172651f024a51d213e7d62136abb3018c1234a6ab7022838daacc1061166aaf022a649132c4ca1916aab3018c0a4036aa709a85c9995cf669258cc69956aa30f583da0328ca9051c146121669b302a699aa7e11a2e15eb712c9eb596cc0f296c6a9baa6878a1de9985aa6d9c61e59965aa5cade2b8869daa4c8061fd87a64336443232a441) (ReplayFast.packedGroup 6 0xa966e774c192169526e739c28551b7dcf1ab7d65473dfa545b9bcb7e2606b631ef82ca0c78b82ad84d0b1e98f8e42d8d0a42566879a1a69db9ac31e0c681ba1f262e301fa2e20a764bf0b28f7e92f6e671efaa75b98e7562736cdf85cacddb97c34a5106e5b29da6bd8f2cf7e2c251d73db8ff28f291d626e60d72efa0d5825ceca8254d732d78d71339cf7a3398fdd96bcf7a3dca0b33ada5ae3ac51b746da0b1867cffe867a699073cbba2ca8f26073698f014a98db95cdf635c6e5300b803a0b4a9c1b93c7a61a84d0b3dd8b2e3428fddb92c41e7b268a37949c05971cf76523a5c642567d72f6a8a2aa88b7294a638ba098f262eea7d68e264ff1eca1ba8ac8b8293f63378cd8675453d14e0c36e470c983222c18b829a965df00d803a0bba5ddb90ca3a95c4d333058d31b8fe78a9ee904949ecb268afa2d220f92798a7c74e8a762ff2ee8ffa8bf6e3b3c3a295b8dcc5239f8db5b8cc09a22980e29b18cddb8bc5e2b546e2b066912645f6693258a441876c086876610f316a509142d0f6036440f31f840e028850ab69420731f8cd69a4a10d037c09a0148c42227861e08180dd86fc06686f6d0f097ad0db89c09e31f84120eb6e232eda759b87c07a9656e17b85815605894393d6cc1e3d66e1b3078dc1b85d4160569505b84cede9d16e0f071928db82e1222aa69d31bfa9d1966cb2e3dfa5999d6c0929d66e079438b8293a6e0306ea999b7fe4622c26dfb3fc9069a81c8fea8161ab86a9be11d8c7621de998db7dcffe92d66772ec874699d6df3a058de2493921289e8dfb37e89adb7bc786b576deb06ea3f69c692ce0906de72ca8f369686de30a58095b77cf36b196db7348adb5b76cf768776dd78dba2d1b74cbba2e1635f8d78301b73c786b72d2fe8ccad5db71cf0e3cba2adb70c76ea966d3b2e489eeb4e61c3b6f8b7e2d88a4a88bab7a099acd205aa1c28db6dbf2df8b62292883605b8985b6ec7863788ff226e6db72cb88f1aadcc72aad6db318ca2b5632d49a632834a5c6698f30da98db6bc2120366dab2318d2db69c3aa9a48cd17d4cf6641b5c277d488a67096b132ed882e26069cf8129f421439ee9a3cc7c207490a22de8b822788b020ca63433bea3419e9e232a3c8fd9935d0baac4646b071852e9b458ff03085260f5586f8468d5a9e9584f430880519fcfee3bd872a1b0859e3da867e2cfa9ce8dd92de2afa46919fcf6a1bb867e93591d91d5c75663f986e1d4984d63fc74e1d79851037d1fa44280dd1d5c75663f59a330099a1b68ea7e920590364398561de9901b67c96e36f6d9bb36a19a42461ff34b8d2a3dfa1fd829ed9a829a01e394a021b66e02680d8e6a80f5e3799b9e861259e35900c1bea00634f3bca416900a34db65c2ea0c66d9300785cdb63c7a21736ae78138f9e80e5e53108840a7895dbb25b817d47addba47aaae5186c61a79445ef17b9e6d17dc5f6178860e79545f779885f67e1661f368a61db62c4fa37a6d87484a27a8b08ac64186d833df8699b1acbb21d1ac698f1d0c28f16d7f896a69d1fec7aa1fe6d7b1e1ad5a475a5e5b5dd2fe8ccad59b5cc7aa1fd6d6f2c68a0aa86a76f839a76db5ac7a21fd6d03b4092fdb59cff21df939f167939e8956d631ec87f5b57c2de1c5a9d1b56cfee1c6a9d1b55cfee1c782de1bb6d3b37888fe2ad9a3dab8e21ea98cb8294368df03383dd9a2cf6a9a252f33fb92f2407686f3fb859e1c4aae186ac3764935fa74138fd23f58c928f95e8f0589d1d796cda630a5c9b0b2831d524c9ee9dbacd6493548f3dd909d516ea622aba2d225e8b269424e5742285463904a2b1498c9a85646233168859187c9222278821185ce562688a2917ccc9a17ae1aa0f880ca2c245e7235ad390cec5e60ce85eaa37946d17ac32e0cd94c1179c5e6524a86e52345e751696f5135c5ea13585f218685e677b45eb18585ea7a385fa79545eb17a861e796461776d9dbe17b9dc117cc4d677885f678244d7188861617c9fa5129c0260068109127c49e12984d612a9c99b54ceba16b6d4f0068389b52cc3a0d76d0f197ad0db51c3f20d76d430b2acceb4fcb820ca6d3b3168d319e5c7b29e56d37493a27a9376c7389e921237383760c2ac719bec0ae9be6d330b98319780de0251183465925e030d2834e50c5df377c860a17c9f9577cde021769df1b4bc25e0a26d2b71788a6806609718ea095298cb2e2986d2700a80320776d233988e6e8236d1f09982ed5ffcb8e2e48b9a5ff6d1ba1280e998ccb1e98c41b728f81b5b45c45e114ad1302d83e5a64c576a646d0f45d905aa1a8bf616b683330d88a603aa83220862472c78cc28c3a2463e96d0b4bb925e6f86d07494ad03899a60db3fc13a11d6cfb26189929678e9e42890cd74acf9e74a430f0b882b21de830db38cffa42aa21daadc63eaad41f3026804607c80e1a8acc3641c882247b9171727ece2727687311eaa2a12040972c980957f6c3fea1c5f9335a848179bde6e7969fa617f9f9179bde6e)) (q (ReplayFast.packedGroup 6 0x22791f24868615baad0da4358fbe41561c73e1a1c5ba6c26a0a76e93592ab5378095120d4941589fcb962c7a27e92b5ec3049823626f80c27b059031d59901a4fe93ead46a2b014aa29a0cc052a0c689b011a899a3ccbaaa3c533f2ec933d8e2d0be8e26e57292ae99475c77e4756e4b402ae5593fd0ba93f6e471ecae45b66cf8eb66461f310861d9a2c6b29a241b703d81b578ecb9278e69af29da9adb8dcd4eb8d61bf312a1bdb3ac076b3a6d8714c8e45b17c816b17695fa5782a94b2cbb64b2693fa4f82a9a52e94a0aa6bb7149a15a304a83d3cfcbbe3cf657b2efabb53eacfaa95e48432ed8841a6bcaeea6b6c372efac35b17ec5e0aa65d32e8a5d19cfc1069cf634b03ca349adecbb6ade68b71dca8b585ce6420f980ca85c691701ba57d9c9c06e04ba915965c7ca4e787d57d2c086217897a9c9a595150c5427d26ce7510950e0d296ad9ddd6c2512834a5455ecb5099e2b9dd95d1703c1bab3f5c0378a9c0210c842e7035c0378a9c0210d9ec978ac3fe100840670e5e2378883ee0fface5788de22105ae49788de2210c9e293d6cc063d66adf006803604e88f5858c3860e08c068586a1fb3f84760ba8321a82cf6e9fe6a0757c9506586a6c25a468fb515a6c250a68f327daa051a4c2ca1a467ffa3294e6a3e9539906cc0a906673738ca8f191ccb1289862c31249f0d89acef29cd5fe31fc87e27f84aa38af863e2a8623b18c86362ab612fab7aea9792c80e008803a0a6aade2aa5d67378876e41b53bf4938be54d2d34a4ef53b71cda2692b1c9ee2e48aba2b18be6946a2c14e1c0d632d88b52adcb9223f8ab6b6190624938aba2f9537b3a18e8207e9d314d9cb9223f8fea9ff4dfb3db8df94d8cdce3db90610aac2aa4d34dfb3738df94d7cbb6a4c534b4e2834e4ed533f1cdac81133ca7e78142ab13382aa4df4503280a4710aad3364d99d7e4dd8b1e2e682aa2808be6493a27a140933e4e1a7960cd93394cfd3664dd82aa28093822e68b1e91c52c72f6a239140cff293442ab4de937675f84ce4d9933675985020aa8b9a2c783364ce93629e589ee4e18ff23d992f6a87877e4d0ae024d245032e68b1e4e08fee1c785024d8aa52a829251140c3364ce93822e68b1e20380223088c2600d8c0e293848284b92c6494a8164d7a6724cf838aba48f4a4da8ef28fc9e4a4d2ae021e893422008e821406e9320388162048c1a2c9ab12238a8d2201612f2038816338a266408a31a35da12e4da5d67759930d88ee79688e6e8b3d9aa1f2c78ff2a875e3f7cb84b278f69bf2d2933da55e9564d6834ea6f53270d49325b50d35a0d39375ad3c2caad36d07ba492519a1cfee2f288fe9a153170d083524c569c37d08496811695b1f081ba15569574d693220d193a14f0c3424f065df3bca60a1a5a41591ced062f9623b3fea5dd7c7c7beb5052e3407a2664b85f071efa21e0b2ad3d7b0c5420775e3b2c4a471133d3761339d670d29335133c4ce7599385761d0b6008803a761a23a0a65d6775fa2a67595d873dd90b62f6880e2ca8aa22d790969a987a6b945d7fbad9359133eeb64d684ce4178c22306930e4d09d7e38d9d6643287f975fd3423088036a56933a4e781baba2451fa559339133d05e4d98c2230684de3788e4a4dd9d662f784ce062851e0b2aea6a708b2e4da935e463c9fa86a451f3788786309803a173934a3dbadba4c1918e1198c2200d84de121851e75f9f05133cc2200d84de1218c2600e8c1a00ba802173934a0f984ce13a9f067b09d7f1979f1d759e95a4ce5ca3a5693bd133dd7e761865e759449f133849d37ccdf278e84927286ecb1f587f5186de6ebb2861a17d6ecb79b860617d6ec742d948dbb0c9fa4bd6ebf1c7a69da53d24e6f86947a53a945badeeb64dd6eb31d6aeb1baec3525106eb70d39335baccff23739069babc7be8e162b33dd90b28ac69c32ca8f7ea706eab0a68aadba9cf7e2f782caa706ea32dc8b662c26e9f2d48b5699463eb2c6a3e9ba6c16e040825537cc4b61229ccd37bcd5aa0f4bf337b8bf237c6e972eea2bdb2ecc72b2e6d0b2e5ad0a9746d03b40a255ba4e266adf66570829bd55d2d73e5d0881e5d2623f0c0a23e91764b39178ef292c539f4e787aa56894220d294ed8e2e38a203a82594dc34a50864573468ea5558cfd29158ea54e7d39e1ea95a14e7d562ba487aa1ec874a56295b2560939e1ea94ed8e2cb2a8e2556355887aa56bae921ea87b21d28b9656295b23fba5264bf91428cca26653b82de1c7ad5690586f2408859a3b7864a09f84ae0c0556361387aa8cf956256a87aa1ec95b2ba487aa1d294ee2c78f6a2e6958a5698ff29fe92f656489e6280810694d9599558e33e613ae921ea87b21d295aa5588b1e1af958a56c95a63fca655ba4c7a21ea9585ba3cb124bd6e872f781ba9aca6aaba18b760ba8ae22c185ea3048ca6ba2c4821556e8706ea6b2152855a0baa3bdba0c0760456e7f2efa3654e7c2de3fc870e4e76e7b3468eb5a96c792) (ReplayFast.packedGroup 6 0x39a80e618d9b360a383ae6c68a7e2dc8a6a2d590565ae43af5279b0a29a885e465428f6cd9b061f6949e0039ace6c290166ca8a6a2179b1a29f8622019a90a0fa9b3a4048e6a174828e44d90ee47e91ce85e86d22468f9e36f8e966c940e753283ea52a9abe6c0825e6c187da39a85d20399aee19786ca47091c645d905a44a85aeb4b8bf600083ad039d4ca52a949e0039ace10f844269b921a6c980e654054cb39a800e6b3864a31c9baa52754ab1889abd529d176086549f6c284be6a351f71f99b0539ace6a47d9a8d486ca6a2b98ad223b88f2258a51d47ddb0a0039ace9c091971309b2939aca7229d85ca6c09b0a39a9b0a0039ace4599abe0bf94f1459ca6a29dabd539ac5d66c14cdb224a135214cc7eb3b46230bd9b090fecc3a0fe8c7e335421b13eabad023cc8e023400f0039b05039ca6a039410b229aa29023ca7229b8c5296a40433538e3d003db121fc841629a8ae62b4810a69b822601084ba6ca885e0039b1a6c988ee229956d010da6e105836e117808e003c00e6bb8c9a013804229a885e3149b1a313835e458916647291061b480ea3e688922278d263a69b1d042c00e6bb90e26ac820a2dd8aee0c68a6e02d806e1fc84160108a7229a84ba6ca885e6c6806a313835e459915e47d91961888822246810a3268446314821a0f78c2a23784de3539b1e1658e666cb410b214806e2b98ad2045810a08f88e1214c852311c10605f485354f95020cd9665188ca6a2179b1a01b88920869b262269b1e08f9db9086c0b61118115039c89222988aa6c6a55e6c740df0268202038408f12e9b29010ca72174860a1769abeaa99b01003c39600385d2a6b94a9003c3f229a804245991060038c4e3118c3a6c69b2a6c9885ea069a8e69b805a037400f003865e6c08a7219594c9003c4b66a380420239b1a01a9166441915a45d800e0fc83960db821a18880e669b809ea1a83a23209b2e21484f66ac485369b9b1a2149a6e2dd844e336a34626f8e8e390a50e089949d336da6e6c68ae62b49b1e239889e08a94a5214c1ee08d80e22279b1d039c8520e880a2039485313d80e5188c4de0e983a232080a26cb85466ac421b6c98c7e90fa86a0289a6e039d0e26ac408f45991060399a8e023916a49283f229a821a1889a6ea0688ce9219b26953895e31f9b366ca8f9e39b8cd1188c05a0fc80df027adad023c07a0239a6e6af809e08480dd086c0e66a3805a0fc9b1e188807a0239a6e6af809e08680dd188db1e6a3916a49291664418b6e29a8b561889b2631f8cda224a43a2144cdb39d8cd5188ca6aa06862269b88920279219039d16a492916644183f229a80863369b1e39a9b26a06862269b8892013809e0394cdb0218a6a9a489626c9a1762148c7e6cd88923e78cd939aca6a2179b2a0218c7e39a8cd633488923e7a54e6cd404329a804229a9bbd003ca6a0039bbf3138c466c69b2a2179b1312d9a8d003c00e45c915e2ba8aee0e586a252a8a6a010ca76b518042018829e6af400f2ba8aee0e586a252a9b1219883f229a800e416915a6efa43e0eb9b262faad4601a804e6c6a81a69b5bbf0fc8a6a000809eb51ad4a69b8c4e6c9a81a6c654ab17485dab1e9b01003db1219883f200384f20e9400f6c486620fc8bf66ef9b0216b800e52a5bbf2ba8aee0e586a2b0854cb29d85cd52ac4f20e850e301b8a6e29d8126adb461f2b4aa71037c3f6013860aa39ad45001ce8a3a58ea279b84de39380de14890e200184c27278ea27429c7e3a29d16083a8ee3178d4252a83ea848838a010861e10083fe6f1461f6ef9cbe248861d52ac9a23939cba45bcc82a168debaef8de9001dd2e74f9cc2720820e26880a245ba8ee6f48402aeb917e44191260678006036516f32080a272c83eea16917e4609126479819eb62811a34f8481438c0de3a59e6e13184be727a8ee31785221378ea23a58e8a438838a0fa94aa01182166f0809a532a06e7bc916ea165bc37589db202794d3aeb916f45b80d9532e03e026811e08589a2067911e43fa89952ac4de6f39c6e7049bda083811e02889a247aa859438cea2a3b824a14884de3a58e8a024acb24389bce71b9c626f6820e24989a2534a11a27650e3438842e1009ecd438c0928088216438a05a7bb9daaaeb809e04789a247ad17e449819d438c89e24994aa34794c9037ce8a3a58ea279b85521278c9a317a8ee110824a848838ab2c8016010808a0f8868647a80de1318492a6d9f6670b9d72249820e10b94a9037dbc210b9e0a438849671e9cd60379cd1438dd2e7379d227209cee0838366048880a026825e4385e0b7829c9179bc52e770ddc27829cde1239d11782c4c21259cc96f0dbc21259bd1770c4c612484be7cd51ebae0a9421249f192b2c4b61319ae5271c9c627441d700b803607549c72f58ae62718b85186c13a075460f6838ef268245f747a9dc22b29dbe1839e0917bc5ee17d9e6d17bc5ee1865dc347a8aca17f86067706eb7011921b08680e1187c61e)))) (q (q (q (ReplayFast.packedGroup 6 0x134c71e0b78bb2167877a1bb91da47791d246b91464b7862a0c084d24095b0779c85de797472b285a76e9a743331ca83322e09b056cdc3c21a85b2f1dd958d1cad01e6cd900619585c26cb8f76098883a0cc900a2e08fe62d7872a41e907e592859e1c79f9a1dda69691c935a54e958e591831e2ca8b020afa7423ef8f2e7e18c2a1ab8cb20ee95691cad00619585c2098883a407871e1ca9b370cc95bd6cbc33256f9b2e0cc90062e085c21959b056cbc26220e901e1c783322e09b061679f861ac96516cac2865915b079ffa50e57a5b03006a4a5629c336629546b20482aaa5281d638389e1407d01e0988336589501f51a95368a9901d51ac332584501f56e883a098962658b87422ec8b823f98ef62c7901e0cd92ea54d9266943ab9e579426309894f91c4c33e51a42634019b02170883a53c9b2a54494f6167a68a5468f7642d87125459b064239b2653ba5ce5428262280ad0a5435b0742d9336401900a7ef9f961ab8e6253aa5227ed47136ca94f2544883a6c094f69a2951a42d859e2e5933640187123f99272aaf94ee1dd9b06bb187b253982e21bb91d24b795616c1db0253d9b2a53c951220ea68a54690b66c15b036ca87a66c0a3525455b035449b2a1e994f220e8b7a6c08b96bb1951a2c7ac4e4bb925e2f9a30e2798a02540a5725425b2b0cc94fd6c9c59e7ec5b1f42d8f7688c42632ca8e2a0aa8f764018b822d78bda8ab929a098a2d16c4d0ba9a85ae32e08b5e0c7a6d22b8a74120ecffa20e951d46eeba23a98c5a315a2bd20ec83a6b883323fe8b8258c96566c7955a1ecaec65b296de6c9960a6c491ba0d2831e51482ae9aca0ae1dd95ad6c4cffa58c9b1e55696ca2e08fe68cc9b128345b273fe9b1ea9895596c7cffaa365b1b0cd95596c4c77656ba6b20d294516c2cb822d78b2a88c8fde32392996c1d08e200483b423883a6c0d07a200483b0cc8ffa59542633008b722d7a7428af802a098883a9645aefac4a4828b35ae33fe95dd0ccc3326b5d4f20d395d1491cc2e3508cd24918de56b3c0a231f84f6b6943331f683329ff472b1679fa90ccdace53e90062e0a50e1709ace0cc872a6b5a29e53d5ad72e0a50e41f9faa16794f56b3dace0d396256b3c3321ca90062e09abe94385c20d39ace8a795fd6b3c34e4018b8294385c21ca907e7ea8b82943859e57f5abf1f6a7fd660cbb20b7a35e905556f00e8022203829aa4c46fb8309ee90ccd56e1be8ffa0d3833262f593b31aa7155c4eb9236f46fb55b86fa3fe834e67046fb55b834e55b90062e0a50e1708ffa1be971216799815c4cb829438ffa660900a3fe8fe61aa874e8349f9a476908e1f091be7e8867664e851a1439d7a96f9efd55bcffa1be90065ed9712170979a1aa956d5c4ea623feab465c446fb1beab3569cc7361c1975d69becde1a8556f1679f85532c02686351c314bacfd2d3cfee0b78b4e1bc51974658e5a39c9bb1465dbb63999bad336c526b3f43a713e83a52b2e98640d8651015c05647040130288011015d196124800e0538ae62ba8ad233694ca01584be6ac9b8a6dc9a7a3988cb20ee8dee10f9ab607e850650895aa569824a3a78ce5015d4ca3368aca46584920038ae62ba84be6aca1226b09b8a6dc8c6a69e9b620158e620e28cb201dabb669d9ab6085ae31532c49200394ca85a9ab1532dab20df8f9a29c8a6a5328f4a40d84be6e754cb33684be6dc94ca6d246cb13e86c9336dab231784920039a7a3368cee8594cdb12f8cda6e750ef1979601336c492003a7f2246a5ea69e8c9aa3b8aca4658a6a40d84be6bc9a766b09b8a6e48216011821a027917245f91ee441a17a3364acb2b283fe1319b562b284020fb83fe0fa9ad69f09a712b2caca12f9af12b2c4920039a6e43b8c9a2b28a7229b956d43bda6e6af90ee6b85abf105841e6d45a6f124800e69b9a7a6acc4be1319b7d6a3cb6e29a8b56947a136232898d69eca7229b8d5a31a8c2969bcc9a69b842e10d9b5169bcc9a69b9a7a10c9a7169bcc020faa8e955bcd5a8ea51c71018851336c0e23369b61465c49200391c613184be29c8a6e4658c726dfa19a37f90f26e75197124919600354cb3e79b91465d19619254ab13c9fd944dcaea2bb9135527cca614a91f70f791cf0098e45471c492003919619051c312d84be6b6519729c8a762ba8aee86685ce44dc52a14c86a143ccd4e318903636d50ef10c9ad5416c9be3a48e55405c89286f4e6b31e8c3210c8f9e8604bf732990f11f9c43e88646cb0ff865e0e9cc820e946230ff865e0e943af25ba7ed039c71a610400f0039ace039949e020828f29a8a760a740e76c291f66c2828e039871a584428f6c291960a380e66c29b061f9965640d9b390a3db0a6c187e65278a6a2179b1a0399abe6cd8a7e59140e76af800e6b3949e0208e6a2dc8a6e29a8a762ba8b562b49b0603986366cd828e0eb9b1a29f8622a4296ba8f3904e5ad90c63e796b26c9856a1628442023959eb9c9441188dabe0039ace) (ReplayFast.packedGroup 6 0x900a50eb6f8b767f6437728083759cccf7642863bb05aa3b96ced0b63ddaec64258e2a38790066ce672bb95a3f59c5e30a5a5670f543a6f30d396459bae18254366cb1ec86299a8c1d29caa9e99a7c7a28655b3b8a69b399a5d0b290d86299a3eb864c2615b14ea15999bc7a28fd65c31a2868eb37650784f8aa13e5ecde32a8f95655e756941594f653995596ac5c61355a732ab8b31653da725dc87026535b2b6ca94fd655d946655871e5d863ef06f9e72290a3ee964c25201b824d957de729c18251953e6da240a485929ce0e16ac1be29089da16a8b7eb3263ef06f803e9cca9969b663e38a7a78578fcf6a98c449b78fa3ee126a3e18fbe3ee79f4d333028d31928c406214c4f68528851921c016009818190fc09e31fa6c98b4cada2b78cb17b4df3a1419d6979cc8168b45e2f12f9f3173ade2e7d084be73a5e2f124848e7475c4337f854d6fedbfa710a8ae10583ee7b45bfb79c842e0ff9bfaa2b9e2d909dc4279c842e6fe5c43106841671063ef1239e3d8f8c48a7cb5e47a8e848eac149d3204881627482a978dde3699b848e1309e4573ee3e212f84c273e63e373c84c67f463ab04ba1868e5df92414635faa69876620877e630625304ba2518d4e66638581462754f173c58c298d1c13a093633737fa19978cde32798848a7c35e3312384b278c4f172ee8ffe3c5904d8b4c81285a82a98a9e14a0e95cb78a984b212f9cb58a9dd1e12d9e917f6cb32b374dff38582aa37f5ce77f6aa4a61787866305a9b6a69d1a1249f3d6a6c4be1239ce56a4da9a6c384be6a45a9b124848e6a6629f00c801e060625301b818187ac4f67ae61d746b94f1863ca6ab7461830cd95491a9cc163e486a585ec07609061775578336548616b29089d584bc07699260af04ba91181aca1e98c605b45083017f6ea4a6205fbf05ca57e04a8321071c1c623d5fb790082aa8fd541f50786c651346930ec8691200d0c62005fb30b79f833db9eed7d9c1bea915f0b0b79eff3d99eed7bec2de7bb5ef311dacfe05083197bbcff21198786af6a5e579be11a2645ddb2ee8aad772ddca7739f2217e9ef9772ddca77685de7c25dcb18485e27725e6bb98a2bd799c48a12d9ce977ccd4e39fa1e9771c01e09da1d56c1ddf26c19dc51e6c79a5cd5e5f10b9e69793c0320078171785dcb61249e4d782cc7285541870618475779c7861e296ed76cddfa1259dcd76ae7aa12e84b67515d7b300a4a1758c02a09ba59174bcf6a8914d2b3178d2973bcf8e0b286a2737ee0615083253b0d0063b090a14bcc2de4bc462b3dd862a4255cd72ed8b2a8af5cbf10b841a7995cb3895871eb5f5c7b1aca3ed71bc2862a25bdb7e095256f1e332b5548575ca83425c742472158aa901ecb7e2d8816e28d81be261807a0915bc32c98102294a7a16efc1be0935bb7240a3e1658c1068944e7b8e58e79640c2a2ba686451e3e9da11e47571d5990265887761e3987d658d96261c5bb3826a2156d2cb2e3dd90b29095b3b9488fd16c9c636a9341df04e81dd6c7d51228595156c2cc02a3859b366c9891688da220d397e16bbcf0a3b65ae32ef898d650c046abf58fb09b82d155bc5ba3b654972ca8b09407c3525ce4f4f2ef898537cc2aa38fa6f238d4c6f1108541236da2e717483ba6288da2c496c5098c2620cc87ae1fd462b098a06a0cc44d3401900a8aba70d098c332407826220e90063f98c6e18a84d20cd8df2170a47255295fa56787b29a296b642d9b2537cc4d218a8c6e098883a3f9a4720cd8b8219ee50e55244d318a82a231b8332407826220e8df219e96ae57f82863bf8fe6134467b1e98ffa56896ae1e0828619e8f5242d9e1537ccb8237ca50e5534df318a82a231b8332098901e40185c255395a257f96ae1ec859e1dd8286779462b37c862a553862a31b8332098883a40782de2ec8fe62d794963d395a25b187828d692de474a9d5525c62a31b8332098883a407871e0b78bb257f859e1dea68e5b19b1e3b792f118acdf231b8332098883a407871e0b78bb218a9b4a6c78ede0cd953254a859e1dd92f118acdf231b862a0cc826220e901e1c78bb24028ffa2de8b5e3d3833655495562c7ac4e1ca92ee550925e8c38be654f89e66bb4f4f55ba5c137ced620cc4c6f0cc8b5e2f69b3a1ec8c6e3dd90b6bb19b0a5749b3a6ec826220e901e2ec95ce2c4ad069ba4c6f6ce9bb2407883a0988bb231b95d257695ce2c78ef2b3ca6e931bdeca0cc9b3a31b98fa2d78ffa52587b240790064028b82943a76a0c783226b899422b8a5bea7b87769c68df131bdb3a098834a2d78ffa5259bb20cc87b2098883a407871e4018b822de9426576a76a2c7831e6b8872a2b8a74a3d38c6e571a71a2645bb318a95d56ebd1da5535b0b55b9b096d4d006402a2969c35b4b6d2954e555a68a54c5b4b9f983369a395fd6ced1ae098549700e8022203a12d1abc6ae167902546bd1ae54b51db0cd832e51151af0cd95d1451c34a52550271dd839a8cd462b9508331)) (q (ReplayFast.packedGroup 6 0x653c7362e98efe897a5ed2a2e63e2a25563383a37d51ae0061f79fdd0ccc3321ad47ff1a687fe1175297b53847d427c7c23c8a6d20aa81c53c8c7c29cd81d22c18325252d09e4268b06b4f47271f085551adc34e5b1458f252896a2e1434778da5e272743330d1858e42c86b618a87da0cc87be9ff43331ad858e2e987260cc8ede0d395d257f9626189cf220a186253c8d5d21aa95fd0ccc7da0cca7e238490b294f834ea6447271f683329f88e0e0aa87263c8a3a51adc6b66af4fc720594691adc58e40986b63f18bad409d0b21efae669a58e0e0aa46b716386b61638fc73caa3a694b46b7721994e3dd834e5b295a257f96264a582de3fb8ada2b886b63cc8f123f1a2969f895622e0a2e60c6a85632c46b742c8fd294f927255da2de1ad859a40955639f88b7a3f98f7642c8d1a3f78ada2e98a6658994460b7ac0a3ac95625a68a4e4b78bca95a9681721e94a4c3594f1f6a2b29ff52633059c8546dce320aaa2ad2afe2e694a46737e19ec619c9fc11c9c7da1c9994d189c59e498862646a8abe2ae91b566bd55a0cb9451163c58e667c7da780599b66699ba666999e66689fe66b566b27e96698e1c4667745c873078e3d163c34e6af9c865b0858e5b2a46615c95a1163d5fe589874e1639bfa568618306fac29163d6261c082de3dd8ba629987c29cd969a9a1858e5a060f73dd8f323c4a2ae428855a0eea2e5163c1ba4dda3f605b824203f858e55d5cb306fa0f5721c34e58987be8e196ca5b0ae0256887526fe5bc706f832504fcbc204f4baf1c0873658c4ac323f89f22eb8dd22f382de9378ff22b056bf06b80d141cd17641c56bb074a0dd5adc1b69c396ad5accf861a65697acf825157edbc64bf55cf290aa31567e25a937536b2c78729425dc860839d312b0d2fe4c192364858ac11bdcf76973467b3dbaa5906dd50e58881b65ab984e19ea1821bd909657346f742da6c919ed6ba4da867a59fa18256796be42595fa72c96b21bda8d9425e7169a09095567cf7642d87b29a9959ebb1900a9358b0e8e756632d68b7a413559f1eca435552c26291141b706d9621425e7aa56741b742581b68cf96b9425d50e5ab81b620e867a59f96b65ac96ba9d9924e89e90965af83363fca256926a4de934a4aa55295fa1d2959e5a58dca0b2ae029a850978c8a9daa4c47ff16ca70506dd50e58887fe5ab867a59f8baa20e834a3fb944293f90ba968a1824da96b657e96be98b90961df959e4bdad3a2798a0a5a5966206f81b6a7c8d6e964803d968e7560cdae0255264ff20ea4d51ffd50e5ab883a968867a59f87fe58895fa8608feea8692de474a27aa38a256567a4fe5af65a319e967e588a4d71c7872a5ac639f3dda5a23f78c8e8a661b37f484ba79861974e787f56d4db5286c5fdb074832519ec91a19e96ad6fec2de2eca8ad6ceecda94a5b13b73a4dd3fdd0ce201467b19e950d2d0c7a2b1648732d08ff648f82b621c9231696cb5e2de898501ec2e601e803d55ccf66b5e4d0b08ca66919ee6f219e962259f8d0a696ae5e5ac936a7f68b9ab1d9696280957220e96b68608be69da81ba6c4925605b966247f8242330ab9555cd36a1eb90b6bb1862a3878e2a6cea29a37c95723f48c5e6fe5fdb5ac9fda5af50975af8ff24255fdb0cd954a2e69fda57eae02b395fdb3fc936a1df8f6e9fe9662b399b131eaa729342c67a2e6967e34290ba1eb8e124278afe97582aa3e28f6286e9006aafa4d65ada93e79689e66c48cb67ebaa8e98c4d0b19e8d0a696c3369ea9549342cd0a588867a8cf9a5a425c83a2e6936a57e96be996a6ea1df834a1ea92f651089e68fd81ba9644d0b19e86f743283361fe954919ee70e567a39e588867a59fa98a1bd8f8e4daa1820b2ae4e7f6ae5d1bdc7a642d862a3e387a642d90963f9a3220b78b9a4da96b25aea5ca342871e2b8aa8a598859a8c3924e474a19613986f5a62e6825675a5b3fc8fee69666832e696b25afa4de86087864bf930a0b287a28cc925e865883a2f9834a280832651081be5a56197b60859ab55a1965ae467b8e7962219ea6f17d3cbbea51a68119ee7169d590bab668f8e1e990962e0959e1199f4e1e08679a50c716a89675756796be5ad87863fcadca925671743287ff0cd87fe5526683b7d8f2a9d5639f588967e9a0a70e8e7a716a4cc2de2e6959e57e96b21dda1829e596baa2beb7e478ad599c5c83a2e6959e57e96be5ac8776860a65a3fca7fa4bd834a5988a029c594418e7d5faa4c90b62e6959e5aca8ae8e796ba3fbab7e478a8e1a2bd0b6a2b693356796be5aca8e71dda4de3fcadc98e7cbbe3fea39d9a0e6829c355cf57396bda38c776b576683588ae5ea3895fa42ea182b91959e1ec9c0e9a068e357ea33e5afa8db0b78f6e567ad7a5ae68afa2b95cf57ea6c257368af860a6ca5af67abb80ae5d200c79e20065ff432a5fd9e8c2629f867873419fae8a5accd796cd9a796676f291ab099d5d0be4a78fd192bcde292b5fdb3e382ca2f7a76a) (ReplayFast.packedGroup 6 0x18bc27e9e043730dc86c618b432f511832e5119d8a5538efe800933e5b14eff5538efe5a0944676296ce5b28fea99d92ee483a8f25a6923e1e882ca7f68fad845c7929494eff511832e5119d8a553a1163bf96ca4cfe69e48f4eff05595d2762933e06d82863bf9982589533f7628b2a2ed923e1e8933d845d4465b1a0035b38f66762923e26987a29b4869215e9575762c1ce5925b5f6d796d636396856d7cd82361968d6cdcefe98896dd685de861769f9d67bda163608d8667b5a176858d8e67a42c39d1a7420b0ad81152e8d61525abf0cb94d9667c9fe8095373432a53d4dbd0ca951469b0b287a23dfa28a9b4a4aa1a64a3b3fa8fee673490f28e890e272533f0b2ad829d192f39b4a1154adcfee89846931ea86913ebc1ce59296ce58996ca574954e56887864ad82ca1e88fae06d96c62caad82166ad564bca3323b792fe8c0a4de43296c14ade5ee9748aba6af92dd48fd6ce57fa56a5894faf3bd8f072eca3392ffc6b28d04b4f3e49b351bee04a1be9da52b3c262ace472fb478b851adcf6697ea32a8f046770aa81be79ca95d169c2ea0ca45a30eaabbe379446f89c8126847844d11ac17e2eda7990d3cea211742b70e686750a0e2d684f41cf1f6a7fe0d3999e2d3ae02589872e0b781ce1d68ff21ada74e4bfa3321bc846e11a86ee4c0926689991424db93726678b4e06e8f662f3abd257f8586b5985a2169a2ca15d849212595764cfa6ee5998b2296e8fae30c8cbe2ff92b63c18a662e983020a0923e0ad886e2b35b5b3faac692d3c6b60738f661cb834e269d5a27be9625073c58607389a60d387da5b396c2b38ab6293f49a7161834e1cb999e5b396c257f96261d3a4fe06e87c28f58e121cd96ca80084628468bb26d79b5a76295ce2698b4d93fc56256843773738375930ce9209249a726996991ffc2ca8a187fd8ecc2962edabe18e7c5421a85c430ee9c418d0cba60a1a3412adc9ee2ad632f320ad89221c9d22214ddb05a8dd973bc7be73b62ff1f6ab51759c7aa75956af17796ad1f1e33e1f16297470a67d2ebc8122eb46f742d86f56bbcf726bb627308ca91543cce8243c624318daa655f2c1b65f2619f021a691073cf9a073612b3808df638382aa30a5d67b80ae855abc40ab434f87867904919fc74e19f490f2bf8f8624341cb00f81ca4a353b726892b3146916d490ea8238f521739ba039463c7c20cc5047378ae767594f2f0538d76b074ddb293a12926cc8fe26c46b707386b52ebcc0e3098bad351c7be9e14737384a9591c0e2e642844d342aa2fd0ccc4d28cb41cf8e7834e0cc96ae4dd8702073834e56887da9ff8d465b3876e2ca8a6a2f7ab5240487362ec8fea93092fe8cca2668908ede37695fe3df82ca93f96260b790461bb4ddb0d395a21f6a7fe35196ce1db8feaad4a4c24bfa332a389625351cb2a4dda3b230fd0b23dd8f2e3cd8f0e8a5a7a11c0c34e4dd83325aba39e1c081cf07396c91c0c34e1f6a7fe8e7a2b25b396263fc87020b7ab52b80918e57f81ba4db93720cc96ae2eca2724eda56a9b092fe4c191428cca26648586f21bb933e35185a630f8f024ac9242376824e053830209fadde99d9681376ca4e2948a425a096665a68dda9524247b1982459a0c1ba1f083222d8ade998fc262b2a65f30b383be1a752f32ec92f14bec1064be65cb3dd90b29e8a5ca6d265cf3dd90b29e8a3b2972cf2eb8e65a30aa8a422744f2f2ca8f2e33f8fcd26cc9ea26c659b46dab15961e29a94f656b9b095d14edcbb24ed65632ca8f36b7564ff3df8b2a9e95a6f3df8b2a29aa1e269b63efa2ea3ed935cde2b9d9a3d2b1cde22b1adc1934c9d60aa52bf8c592bd92ae1169d163b72ca8f268ed63a73dfa2358e1ca4ab2b5f4f8b38d2d786e14e36d5abf89ea459653c2aa9c243330cc86b54a7ed328fb43330cc9abd463c7661d69965411c59a8e94baf37f881697c82a9247ccde9b180e9189cde246343338e783320d390be29e96261c08bae18990463ca82a257482864a7a59a24795754a7ca7a0a89682599a5862079e19411d0be1f6a53e55dab52b80856e568462758987022e995fe18990be94f857655d4baf589870229e87da2eb82ca7d382a25748286ad4ae028a195a211da3852ebc7022e995fe2eb86273b78f2a18995d12ebcbbe4dd90be1f690463ff929e958ab51247ee3e0dc9dbd0ccc332247a4aa0d396ca57496261d6994d247e39e0cc87da247a4aaad4834e57f96265b2ae023fb875a568a4c22eb92fd930d06a68f8dca16a96992ebc75a3fb82de8cca9d1247cba629987daad4834e5b296265b38fea4eda2720b7875a2f38f6e4bf9236450a332899ad564cf859a247ad7a568491f3b796260b78bae2e981ba247830209f8649247c14e247824e293968192ac34e5b363a7780869d8e7c5868b2c34e5b062af148844d0f2c7b61a686a216c83cab8360eb090a0ea03fa706918ad31897cbbe8b24833262898e20ca4c1780cb0a32aa8dd726e2ea3f65c871ed9c99))) (q (q (ReplayFast.packedGroup 6 0x5ecd423968052310880a029891a317a8fe85584421749eea0d8821a32084fa45c918249d926e44a91ee4798d92208882a37990123ba88a229e8ba28138a8ab2ead2e7ea40ab71780a69e19cb67a4841a013891a25b897a80ba01a08a8c4e227882279191fa44280de0389da60278dee7ba40a73c5a79a93f817a31a8076231a03a029a02e2368e7602a866e849a01a22f838a041947251f9cea27b8eb28d4947519bc0aa74780a680b88c680e817a3c5a13e24aa01a22697e102ac0a6231817a3c5a79aa428c4627740a7231a03a3c5817a01da79a31aa4fe6e69ba2279a8368068c365c89d1e0178a5a224a72a0e2a04a0fa843e3988c7a3359eea7f7927e4a084fa45d91eea1483a602a8826029866e2c4abe66f84a5b9e68f1605e972274788c680e807631aa72a0e2a04a0fa843e31e9eea13e8a5a07b823a76988069ff811eb3b80a20c1ae29296e79a05e8c6a9caa04a3c580760e2843e7ba84fa231a03a5c89d1e296899a5c9849251891ea7d09da6201852e51a946d5c9cf169a8972308f817d231c17aa3b8f1505edcb605ea02e7a48f1693f806e231a03a10789de05f8182041a9f25c849df80ba03a39d8f1668b9da69e6a4feb87a01a22697e25fca07e3ac8e16a49a5ba5cf48c73c59a2e05ea02e7a4a79a05f9ba623197268809da680ba04a2778e6660657273c58106769a79a39fa37e81289a29a497256e9cf1693fa79a05ea02e3149a2e01b9ba6689a5168a788856e9cf1668b9da601b817a80ba79a93f8e7e81289a28a7888681f97f905ecf1605e9cb53c5dc5e9e6a6f26e99d1e97ea02e9c2a70e23a880e9478b2623c887a3c58d5a73a670f717a6f26e99d1e97ea79a9c3824a9e9dcea9c5c13a84c670f80ba70a085a4fe51c8a1651f8d1e97b945d9c2e13e806892622797e197edba69bca79a9c2a5fa294a31d97edc5e9bc9ba6747821697ea03a10da79a31a9312517a72a73aa04a356a67e806a51e3c5ac9211e670b7179ba6747a79a9bc8c6a84fa01a97ea03a9caa04a99fce6299f65fb9e68e9a8c7e7f273a5ba79bc9c5e9e6a7ea020a702a429f4273da47a769a5fa6e9a02e9c288ea7d2a51e21e8f163538d523aca31e36f4f1731a8f16370670b88084428129eea3998d4a268a32d6e9e5fa9bca7ea7d0a79a020a47a76984ea060812aa4283ea05f8c6a6e79ba6294a72a36f8dba812a14e9f7a75680e8442201a9aa154973997ee6f29fa9f429e6808291e9da613a818204c817e717a4fe9c2a02e97e97e25cf8a1681f95ce5fc670b84f9da6a4283ea31aa72a812a7569c5a0399bcdcb6717a7a69c3a6f29c288ea021a3fa791670b9bca02e7a4841a9e6a4fe3149e468a7a48673d812ea498d5a00f8dba021a672b0197235c889ee5c966f3224a79a72d9e92106804e08d9da603790f64429176492a6f280e8c3a471a8669c29e459c3dcb69c3a02e717a5fa93f97e281fa7a69e69e46997a9259c3e7a69e69cb69888236769a6f29c3a0399e9c17e72d679b9e69d1e131a0458ffce8e8ff679b9e1a7eaa70678781184ba7a4678339d885105ec06e08f817a791516f268916d9d5dc5e806ad2a9b1672b3a1a5159c5cc6aa428e9a110a7f29458806a6aa9ce154958d9b1c05230d80de9b1a8659c3de9230e9c5e106804eb4a80de43d910a791917649291c6a19a70b7baa22a81266f33148e9a36e8d5a791411301b823e04466eb201a9aa59366cb020849605e9f418cbc21aaefa32d9a9ce52a186127747a02e0889ceaa3ba7f280e8eb2849a6660479da547ac11e47180a247a66a30879d1d9a4c4167f763ff323844a8ff667f10d82161249f4235680462298c36a19a43e4a29eea44181f2a0f9da5849c89a2498c368496623319a50997ec8aa227a03a843a01924ac92a249a046b87a019606c9a260665ef10b9fdd96ec4ea7d04c8765d99260e698dd02acc8602a83a9951c9be83e577b6799a0220799d9473d1ce2fd5737afb97dd1d9d7365e797ba1d997795cdd7a25f7877e5df475f951875e5cd874e5cc65475e8973a1dd977d5d5e5461d4d7561d4876e5ee57575cd875a5d55a53b4aa0391d7c7521d7977960fd83e3738dd25d15a3b35aa5bd68ae82e68a8a0e68e46ef6948dd21bb5a536948dd664f656b1e09755236c222083822a2364513144951960fd83e5d58dd660846fb13884ea13b86f9951d73a5e887865f764ff201a9aa5f3649f2eaac81236dda62369d1d85fc14685f63c33019c698cecc0a3078db58cacd6a4036303ab7a1318b2e8ca61f62635918ef259455fb895877e57e61978619e45800cd867445fdb7e49e3579dc12ea715d8b01ba49e05c593715aa1954cfcc06120523fb2998b1269c16274446ef37399350cbc32e76296ce48f86ee5b1ad6a553a8ce589878a3fc95a2b57a3324bfa4dea5a96c11bbd6263fc82de3d989a6b80879e553878aa8492fe8cc86ee1bc859a118849212284967409e769c086d5483e8ce5684faf37396993bfcc0ab8646c7a409e45) (ReplayFast.packedGroup 6 0x310cf7e4a244271099fd119bc01699845a320185a111bc23611b45a38118362168a03a8118e6e00081ce7ba866e0fa8c429e1a9c276fa27207b88527694c4376785a3811836281185a239ca02e396a04a19b8c423438cf6346a786a709dbe9fa8d669788a3649b8e35168c66e3108d1a81197260d88d2200081ce34699de7baa0460fa85a29e19da61129c5ea709dbe9998236812a02e13e8d4227e80a9310e0460d8a04619b83ea4398e4e3968e72812a02e323a19e806a7861129c5e84288923109da6951a9c1310c05231080de43e91ee3618821439deea9e1a6ea81185a2769a9c276fa66608d8ead168c00207383ea02884f612e9e921129c5e7f784960809f42165919a439821a0e8a04a198a5e214ca005146c51a35085a175add9a1259d69795c4fa794e14a08648430209e4e0a6884176fc12e8475d9f116866d712cffa8e0494b2529a195d4e1f6ba4546352c81ce5184c2f5d481ce64a466f7ba866e76fa03a1018002073a04639b9c4902ec11602cc0b202e466f8119dbe3ad866e76fa03a101a04630b8eb63939c5e9e19e5207bab32293a13e806ad2a7675e5376fa786717a0460d88eb6020a03a8119e5295f9da5794e6ca13d891a2589de3042a01976fe04613184ba747a8fe7a45d9f014a43d712c8066385ba710183fe7f35ba32d8ae6d31bc09e31b41f707d9c7e07f9bc9102c40a7f45b9b0e18382301a62568ecb2a2cba135650cb5e93d581b07395155fccb6295649a736389a55cbd8e2073972d5c9da06073982d5c8c7c20ce54d764981ce5d35497032a1fd47dcca647d547f317a16d512d44a0cf9551170e136260450f7b69f2e143a0250fdc4ca17043f30fca8a27b143f30fc83f67949e610fcdbea0fc9c354a0e4ceb6d442b4a0842a7f383f27a0547351ca00e22a9c4951cc89a2279c51176c43a79585de76f443b176860a778442b1019281084c2127a09bea10e9e61084c212108842671442137f3842a70d41f707d82126f543d70f683d630080160e2546b68ea5294a2ca6a52552837b79e261099ec549dc5320cc526f38c82aa14ca5c5487c0260068115444cf0e88c4a5b4448a5947cd00eaa1aaaa3b5864a855516f2f7adfd44ae4620ca4997b668995445d11675a84e2757511713aa1e9444c22a0859d093b3ceceba841670599c4e0839bd5443c8a60374f173b585cd3bac076a464deb481869d168cc821684d9302080922644c6f01180e11eec7baa9d4c4b30784812a2c0566a54a5b6f282226f349df35093b524ac40670148df6e49b6229f9ac1236c8da714842e7f348db10d843270d48c7089a65522fded213b84ea767461712ea0310eac22e808417b229a6c5059c22a0809d9102acc8237aa87d029c59646690fe0364003029891a02a8616059a02e22f88c601d8c6a05ea03a39d838a0fa843e7ba8002806897a7479cea088a66676991c613d9176464859651a8532a95400331f8e7630d889a335927e4a0917647b91c62089da6000a6660ea417b05e88c7228861522fc16680b861602aa04a39988a201d8c6a0e283ea10f9eea13e88c67d09cea35288bd231cc6a01d838a10f9eea13ea8ee80ea18674782229c59da626891e9228e19672d416718580aa029891a257896e8069d1e01788a201d8c6a73aa8ee0e2a03a10f9eea231a04a9999da604781fa05991c5231c0aa228861631a80760e2843e7ba83ea029896e747895e806805e24688c6769811e07ea85a059eb1e05948c718580a625ba7a5228c616029896e72d44471118a29185e046185a03a39b88a23ad8806a6a97d122fd16e89c9da5228e04602a866f0d8a726a7046179e1817ba3b80a9046c8de8ff40ab029891a71780aa05e861680b822a20a9d1e73a8d5a046a03a10d88aa19b9da6999a83e8129eea13e994119bc04604781f2ac68165046dc5e02980aa05e861680b882a747804673a822a246866e7ba809e100811a8128e7e9999da6092811e13d8166445910e43f911abad819e27f89fa535411b10080a620a9d1e011822a2468e6608684fa45c917644491920598596046811e8409da614b946920ac22a246897aa42a01a0fa889e20aa83280e482b01483ea1109fde7ba809e03890f643e917647b88222fa8c4aa1aa04e195865e8509fa9185cc6a029891a257896e8069d1e73a80520858d5a20aa04a3a1a666769809a0478166445910e47c911aa63a03a1858c8e7ba84f6067899a37c853238f482b029896e7478216257a01a014891a99fa03a19b9eea08691724448166046a13119bcc6a110a165185ce7e3238d4e31a8c6e110a1ae8378e3e14f8df10eac3aa1389f4105ee04605e83631319d1d05ee04602aa9c204ba3be717836280b822a39c80a6246a04a350817a84883ea19ba03a30b88aa9a9927e4a29176487821a1859eea209ccda769466f0fa822a1109eea08684fa8cb91762689192769859647094690d8c12e029896205ea3be812417b8068c4271780a6246817a80e8436b4aa98eb04a6a5)) (q (ReplayFast.packedGroup 6 0x66bdb1a547597b53e987b0cd95351ded87a0b8833654594f653b877aa2b587b54a94e6554987a54c596b42ca53d64ec34a50c592b3aa908a3ad58e7a059639638d75250c58db1f083220c98b822c1a361634c1ce60d45032e58501624cd8e0588bb22f99252482a2662cea675451c33645147135bc87125eb587b1dd9bf95cdcede3bca3b206d47831e0ad592eacbaa9a154c706f9cb22c0832546ed52aa3895312ffd0ba384a1ba1eba61a0cc8b5e46e4b9f3da8bfd24cc81e2e78931528d13e0c0549f3fb82de48e46ab53c86aa53d53cb012ad2d24cc86624c46973bc8ba298286969bf45a361e85a14c6d7365f4527741a906e3fa8ff23db9969446da8215550e708394413e1e05a4bf4f0b330978137cd89207396f937be3ba2624d2fb15a09d2fae8ca6124b47584a25657a499766b951d252c226082821e6ee493f1e287866154853301a72120ad84aa2198d1208cff2af647bb584877e57a45a3168a87a65e45a3a2d85a1071e6d207147633fc9b11168e88261c44e32d18b3a901893d11be8ca5c243af37395090d8d2fe899a49d07ccba2abe400371782260eb8806717800207381f20d89eea150a04a11ba03a10d8e62638446f07c83ae0d89eea150a04a03088067178002073a8c2a2787ba97b98e252898e6070ac950d8c1f20eb88067178002073836210098e2528846e80e8e76398a02e812823690498c6138a1067d0446f201800207383ae717840207c8362314846e1d8a02d11bc362314800207394a263785a2812833613e984a06e98c507cc3ae2019c5e00081ce0d881f211ba03a10d98e2398a04a5279e46a429ce911bdc5e97b846e80b81f20eb880600081ce0d898e263794a23998a02812894a636446f0eb836231481f23268d2e717a5ee0eb880600081ce0d894a23e18a4aa42a31d07cdc5e769809a0eb880600081ce0d89eea10098e211ba03a4718e76398917e80ba04a44181f225ba90a9459e92319804eb4a80e111bdc5e7ba8402201800207383ae76984f663193ca0d88c523c28d4e323a7c686b931a14c88222fa8df10ebdc5e08983ae11ba02e80e8e769ba43af0eb836220a844237b9e4520ac362314846e80b83ae0fa9c5e00081ce7ba8763923882a812446f0eb880600081ce0d8846e967a04a1d8a03a3989a065318236747833612498a27d081ba84147630eb836211b8dee11b8442791446f0d883ae9c5846e73a45a33538c8e26f9a4e38f43af2019c5e00081ce0d89da608085a280e83ae80b8e7622a9a0653199de09288ea25e9f4a67a8876a8043af168a03a7179da6080809a0fa880600081ce0d883ae8128e62141a7566818596319895e464911a9249f42048833606643af1d889960d88d4e0eb4763168a03a7179da608083ea00081ce0d89eea64e84f6214a782398a02e8129de294545a376983ea201800207385a281285063c284427918f8680b8e661d899293e1c3627918d5a3149cb625b8db93c2dda681285060d88c52717820202680020739eeaa169e5245fa02e44191268ff8f0a3568dba25ba89a7474f0b0d89f4273a812225ba249168c5a27ba8442791899714a899643945a332383623538c5276985a2813931a30aae368808f863c2a0be11ea0de49d8e354c6cc8e0d88d4e73a9e4685bae35168cc8e0d88d4e3149c5e080880600081ce2088d26b8da2022ef896e25785a20aaa25e4c664930d88d5a36e43af0d89cea0eb9e45892c19e2668a5507cdc5e7479cb607ca122b4a4beb8138d4e8378876275a24aa0a482322484020d888ca8ffa01a43d90fa014917647bacee2fa8822246a201923c22a13e9e5120ac362999a516791882a73a641314d9ce9778c91a2579de1794ce6679463ff22488ca0378052806637f007807e96a5a2b51c9a29675cc0267551bb2b791b98d4c3260ce624b8929661252cd4e314ae36329a7c6252a1ad675cc12370494b28fa4922cba04e2d689494f8d3e228289ee675632f00d848585bcc6a9c0a16e30a6223073a84d87fc1ce5285a4f1518df1690c1ce5935a3708ca6f949dce320aa9275689da2668d9a4227a9a4d87dc07609561eb7ca9dd229f9f3d5d4e2fe5d4616fac88f8568ae01e71388a68025a1f6879a29767c4e213c9f25523dd9e523614b1249d09849cb2a3c38fcd813c812205a4d1523e04e71f546b51a852e523604f0839d097e9c0269805ed33148d1a8595d9f08881fa764479f1e78479746dada12d9a95686c126938598f7239d0629f9d19525deba13e9f394f8d9da27a99f53c2cf0a3e1533f82e817d252e24a7e94827904a305168e24a9234363168a046a70882614aa5e20d84827201a786168894a110a03a811a9c23a98e6e209800207393e2110a03a812843e0fa85069d58c2e31d83b2148a772580a006686877e663526f304a5bd252e786a70a0461319d1e04b933e6ea476300081ce0ec85261489602801998e1d8877e25298a1343cc5e343a8f5473c52247350e7329852a8884d0f326a89e0339495) (ReplayFast.packedGroup 6 0x5848ff21c582de1388b9a2f198e2904ae0206e96422d187ba90194924bf92f658e963e8cc9236279a6ee2ef8daa1bc88fa2678982122a12275649bb0ab81ce596862e26e965550bc4e218b8bae07382ae2e696125968ff226e965642f8f2a8e2a61e41295965918d9636a9c862c4a2ea58f95ea1eea42a3db92f6282963926ec1ce0ab96121c58ff20b78b9a638ae022d187ba4bfa33289986f2125ac8118bc4e207382ae56396125969a1e3fc87868cc92fe41a9a3e372964216a98e1138d42e26e82ae18b962207396120b7993a06e81ce5948b1e4d6964e1f0a6d22e68f224278326938964200580fe2b88b0227982429a08be6053a3ba5ad924e494963e2958a664828d86138acd5588cf769cd82aa0aba4661f081ce5939612595964264e850206e8b1a83dadda58e55972d8a2ed18bc2ae18b90da50b89ba0738b9a5939612594965a1c5993a3fc8f660008106b80963a1eea7f918bc1ce0ab964e0ab89ba50ba4be18b959557ccf2a3ff9002132a5220df9c99565da420739612595965ab4095e9559cffa429a52e413a2ba3f4534f07387464d34aa73d09dda848865118bc2ae07396121c582de57a8b9a9198f2a59687ba3fc8b463db92fe4c2a7fa450925e6c48b125918aa618ba80550bc2ae073a3b2593534f1c5999126ec1ce0ab964e15f95690abed726cda33e0ab9b368a896e6b5a89b94c0c5b65ac522773f8f9e75351bfab99fdd2ade12288e468356195f657c8de22ad434f1eaa6aa6cea6b10abed720ab42b7581877656a42af6cda2a26cd82aeb5a82b658d958a5798fea3db879291692fe338a266a5a962e8c6a30a5888fea4d38b9a1d1a676408961a35da7522ed9616b7c868258742b70d2ad6a1fd939e0ad871e0b7942a7e094550addd62b5a87f64e7874a19d8fee1c782de2e682b62c7834eb56aa1647791d25a4925e4b78be6905902207c8ede35d81b68b38bb659d89fa5aa86838ff81be35b434f1c7834e6cd42b71c79b360d396e10abdb368a8834ab5a9d620ab945650b942292794290abc7f64e7874a19dad6a2f7a4922c7a62e565963655995e63faa4961af839a4c092268f4926646f962232d8cce8fc82b61a08a6a5858ede16682ae2c9864a8a1aaa28db80f67005597b5a871e1fd939e565855e55f64935b8962e9279605758e96a6cd47030ee852a1c05b37b58a491527cbb25274d0f1108d0d209d0aa20951eb07e91e929eca7a6cd5a272da9d61491cc7a4915a1f3fcaded1aac1ce1aa493327a893134beb2634b5a1b6879a255d4c1ee5d445ff08d9a1910ec5fe10e546b42c94691d4c1ce1d4417b10d81790b3c2ceaf263872cba385849e54e19b5cdf1ef9cdd5e7c1cea6e4f3b073979d212cf3a2124f733dca1253bac43e3ba51133dc91112becafa6d3643f25ea6216bbcffe6bb4bcba259add21ccbca21c4833b218831771c0327714fb73eda5ad104c41290f5d6329d9d61491ce524915fb71e89fb5660c71e6605acf1019acd93de66a84c9c9d938e04e964a3f5933c18a074837650f6493b5c880664da4ce92442b71af82b5933d6da43096d23d9a4cd934c9ee5a764cf56996da58a9eef0b787167bb46b71e486b592dcb1e1ad5283348928192bd42e5158762508649f0b787167e06493b5aa09f924a49e58a96328279635927c7160b7a49e5699f825b6649f92787621dd9bfa5b9649f56bad0256c6493579960258387625615cdf0b29cdd01ec90228da6da8d982ea01e648f2c4950d212c84a776641338585a9778cff277864079a38b456c4e7666c4606b330a0698ffc90228dab5a9b6a3b98ecc56a56349bb58c960a54795ae8bc8ff23dba8e28cc92feb6e89ba5a98dca0d285aa5145abf6af98b95e4d97607397916efca426ef53733b793718e9c9768766363896a4ad8c7d4fa8c2c34a50b5efb432a3a576ac7863c15d67759aa5676a5e674729101785ce4a3aa5d677999e155cdcca63ac493f548834a51545a7b3f85a611d47fba94a8165a4ae5659d475b1d6893d0d3e65a7be939e565834e0d2a65a7be939e50a930e513877e89581c63c192fe5cda266a8694390d3c7fa06e9d662eb88f696480fe0de834d565e65a7be939e8bc934256aa5363c1a45a8fd92fe5cda266a8695958bcc77e1e195857c2d52a7c29555892d89e0739705880e27aa84a7e586bd7ae0739989778c9e64bd523b606964d418d50653b95028bc95092aecb9698392ee497a30e4b7a27a9378fea2f183360b7834a54a953e5069de22ac8aba48e906223e8dca373a5765515de31ca9de285be2f255060ab07394f9827cf6e3fa8b966d6834a4b792ee89e925e4d8a0aa418a30e5878dca585942e28fa09d836c3365545b1358f9b1258e609f587958a8369615816ca025c05e93073951d6c7db1e5415e5397d928d778d55214095456eeca6a2ca9e016cecb622b8ade96c6d0b28669b396c4c34a2f99432280a30a59047830b887816a0cf362ca92d9693cf1292d59eb9b5a92d677d5520cd9515))))) (q (q (q (ReplayFast.packedGroup 6 0x1a082ae0b587b2138a6d29e585be0a18a6a0ada9fe06f8b622df82ea0c98ae22c08b06792916e278a71a4b3aae90adc2ae0b587b29e584e21a086a69b485be0a189ba2e682aa1fe82b62708a7a272883e58a962e9dea7c920fc6820ab82d61ec84e29e58b9a0b7870e20f96d29a296d520fcb261ec84e29b4a7962b096de9da86b23da883e040a63298d8cb63b7a6de9c7a7412b0cbaa2ac872929ed602582960657987424da49bb0b587b253182aa1a986820ab84e29b4a79616f82860ada22e20b8b26292829a01c88e68708b020c742b70aa86a61a082ae0b587b2138a7962e689ba0ad96d25b5a68a58a42b70ab82d61eca79613886829b485be0a18b9a0ad962e9de9d2e58542b71a082ae0b587b2138a7962e68a7a8c3924e49591d249982b65b786b28c442b71a0859e0ab82d61ec84e29a2ad560d382b529ed66e9a29671272d61e5a9a68a5a849bb580960a58195e657bab768d6465b1968a0259a465b5a78a1e59742872e681b60a894323d4828629e922a77f9e1277b92ea175865a9b3a6fe57946a71a082ae0b587b2138a7960988bde2e6ae020b2a21e3e3a50e908ae06a00a4022dd86a61fe89ba27089ca2c9927a90c9241272c18a3728b9a0318b0a2c38be64939252484a2669adab2e587aebe5a949c3586968a5a38b1e98ea35926ec1b650ca0ee6f847fb1fe8a1693447fb5a18a0259e46a790082aa0b2a66ea0081ae2df8b769b48bde8eeadbe0318b0a2cc8846264acfa35386a69e346830ab82d61a0a2a257546830ab868256d82d69e595de1ec84e25768b1e4d1a76a005a6d20988b9a50b95ba1ca95c68ee87fa06d8a6a2118bb601e95ca2808be6493925ab95834e48492a657095823308866b0047fb2c7872a5718f6a3bca2462d146830ab82d69e595de1ec84e25768b1e4d1a76a2e6a50eb81a8029008dca50b95ba06295ca1ca8a025718be6b6f924e3d795c1138d0b618a42d71a082d60ab87ba07384e259647bb07395bd0b5c68207396125968ff20b58b42b809642270958d1a0c2ae0b58b420aa89ca1a087aa06eae020d3a4e206d8a5229382861ee8a86a81468327282ae0b58b4219d87fa8cf8b9a26e86825b9963658392363fb82de1dda68a1aba86e5b8937255f46838cf86822b095e658c962e2c79c792d0ca422d08b020afa3ed2d0c1be8a1929d2b0d0ca26ea33e2e68b421a095e658c8f6e19e8fea91cadf258681b61ee8a4e345a2ce20b8f728e1a0b11a0c9ba2d08de22e6a2f23fc91d649d868258292fe4c2a472899925e06da356a058ede2b04b4357da6c258747fb19d89ca0b5a33e2e6a4022d08c425b996365b896aa99b8b1e8d6a0e61fe4c432d0a4028cf8c424ef958658ca77a58b87428d8ac39561cb421e8a28a8cf8b9a3fc878668f92fe4c28ce2899925ea0594325619bc299b558759ba35a59c54332e681b620e8a7a71b53bf8cfa4022d08c421e8a28a2e695ae56a958a99b8fea91ca35a06d92ee6f0925ea059591310d59a5a9961e56596a1272c2ae2e695e2272ae0250c95b52d1ee5657049cb0ab95e20b5958227295b68cf942e7ec95b92b0e2ce1ee49cb8cf95de3faa40256e95ca270c786267da3e4bfa33268743772ef9cb22b9a3650b5c2d60ab81ce56f965a138ae0207382d659682ae56f8376138d5ea9b096110ddc1ce0b5837658482ca073958e593965a2e684e29378f7e4c2925e0bca30e2c4963a591acbe272963e2b096410ddc2ca07382d659682ae56f8bde5958fea91c9646584837631084e10ddc2d607382ae56f96561d090d6593965a5638dd22e69612937a04a4c28e42270925e8b6ac9d0b5ed720b582ae2d182ae0b5856a26e42d78a382d6b80899e9a782ae0dd95d65b695a658a96d21c39efd0dde802062ae0219da69e8a3a4020ab83762e695b257896aa5b88dd62808b1e2f9924e4949212338996e26da3925a4886606da1c259d43772e6ae02900a69ea00818a15a959a56a8a020dd8b1e4ef4b472d1960126ec9ba56155973bd874276a54333db87aa06ea4e2279934656e834e1df8ff2ba381b550bd5ba1c795dd48dd6e61d095e12d1d5d65b6a6c258a49bb56095b29b09589267ed6ab5ca09d1eed5c259d95ee9b0961518bc18a06fa6ba59044e32e681ce594965a593958e2c7ad360bce30e6c442af18b84e207382ae58487160bca3d642aa2761ee963ea409e8d0bcc1ce0ab9612267862e13896560d294320bc95ea26e958e06e98d926ec1ce0b7834a50c8fee2e6a8e21dd91de474aa1649792de9058ede898a4a6a01a81659042f30ab81ce267965258496560d294321c5935a18b84e2ad8958e11982f2591aae2584958e11987be4d6ae06908aa1e8fda4a63a4ade2590ac9a7cb42f31ef87168d382f2ab8ae06a87a3f63a09cca0209e35267c2ae138862e8ac90b26c687bb0739612a50958d18bd42e18b84e207382ae2e69612594965a2c78ff23d989ba638899e904ae0229996421eea40659192f63d089eea01499f0ab81ce) (ReplayFast.packedGroup 6 0x62492de54f89ee4749546b0191b918acb1e1c780c6550872aa339552a839f0a55745b737f8f1e16da0a243a42d71a6868205486920cd8fee167ade609890b618a874a91180c6761862e54c952e834a5ca477925e0b5462f3fb80c618b91ae54c954283491e2baf46831a486821a6c0c666b46830cd834a054a96a1a042d755082d654f46831c780c62f1868218ba176550872abaf93662ac8b1a4b79546527953e89e88faa678871054c34a05444e31e984e1054c0c605498790dcd0ba552415303199ae0cd837205480c6506877a03195323da859e1a6953e2c78bb624d89ba3fb871e0b78b9a895877e4bf92f6450a26627e83024088f2e0bc493703195329a2952e09f893626ee54285d49371c7877e57eaa3e3c1477b031871e3e6aa0e557a8ce7c2469b88ba7528b3827eaad8ede660814eadea11a99a4373031987a03199ae0dc81523e680c62e6aa921fd87ae1de415324d86a6031987a0cd869a0b7859eb7984e21d290b6098a4463dd80c62e691ae54c8152a1b49b7069824d24dc372a5a86a50b0cb2a0b0490f11e9e3521cd53654a955e9379551167c34a167483f2efabb1206c0c646b48033bc8819167c1b616788020cd80c620fa542623483f031a33e622a96a6218ef21fd874a206e2820bd8f05200c59e8cf859e950880206d80c685da7e666b87f61d2a4b1200e96a167c59e1a4469b0319559167c6ae0cd880216780c6506869a1afd0ae201469b06d80c6aa4955a2c480c62e6871e3fb872a55595321a695423bc8f6a4bba5de89192e248b86be54f8cb62a095260418a4aaca480316787c742d88051abc0c6836459f16786911a9c0c69e7459f0cd80c685d859e031941a06d8b121ab8ff20318b9a67786a699695321dfa6e69fe8a02285953e85b82f11abe8ce1a9c0c6677876254a469b031871e07c95551a4c0c661e4683031941918bc0c6554459f6138373031987a03199ae031a1760318336554871e0318ab90bcc0c60cd95450b5ca0aa0342b743780010abe13a53142871ea81c5031c1ce0318096638415f791a3aa72d41533b7a231025c0c68c7815e0ab80961ec84e29e58152031834a514944e9a29429057c0c68c782ae025826291190ba3e382ca03181529e587b2138815e29a8b9a0d2a776514944e8d68b1e4bb925e2f9a30e2809436903943d057c1b650c922a4ba834a8c2a5d25144097031a31e05480c60b5834a03182865138b1e5158ff24c382ca05782b60b78a6a2f7a28e2e082f250d8b2690c8a9e02590c6243a4ca11a943eb85943a6aa9491025c0c69dd815e0ad8bba0b282ae1e880c6515828651382f250d927a3b783269b4930e054870e92b81c61a4a4ce025a1ee46a827e0dc42f30b287a20c98f660318b9a0bca7767bb880250842f33fca30e9fe924e1e1a4ce50842b705480c60ad82d70d2a8f90adc2860d287a2054870e03182ae51494565138ef63fb8f664a48f0650787869b4869250842870578b2a05480c60ab834a24fa6c21a69429057c1b6031a31e2c4815203182ae4ad834a24f94529b0942a1e8a69e9b4944e3d9a3928d09222507a27a1a4a5e6508415303182ae7b240c70a181ce0ad80c657a862e5948b9e5918f6a2c7935a0ab8d2e0b58b9a584a68a5958bba05481be1f1964e0bca06a495963a4998b262a7a0fe3ea8e1a3b7abe9054c28607382b603195ea18b96522e79646584a68a5958bba1678a6a0ab8d2e0b582622f79642054923a42a9f9616f92ba00c82e68be41530a181ce0ad80c657a862e5948b9e591a68a5958bba16782de3da8b1e4d593520ab8d2e2e682f281a8a02493925258ea63298d920a2c98c3232e8ede3b9ae969d1a742a01881a6cf825a23f949224d8152057887118bc2d63dd80c60ad82860ab81ce4d695ea1a0a736563862e8ed86a6595964e58487422e681ce0b78fee1dd86ae834956a477a42e497ac9d1a0c2d607382860ab935a18b86a61a0964d1a9cb2a97346830a181ce0ab80c60b5862e8ed965658482b657a859e0b787422ca96423dd8b9a2b0963e2ed86821a9859e1d2908aa1bae127ea46a707396122ca95ea4d6a6d216fa7427e6adc66cb468316782de1d0826207390a21d287c2a1b958e3b78dd69d19fa118bc2b60a182d60ab81ce5918b120a881ce5919b2a584870e4ad96564299e0d031c0c60b587be0b2828607396121a0862e6f1964118bc28607396520ad8b1e2e682d6b38964e0bc9252338a392591924e48482ae098a4ea1ef82ca3e38a020c9935a37282ca062862e8e789b658f8d1221996391a0c28607396524d682d61ef82ae098a4ea88782b62e690de5958e0e3fba35a590a4724bb96468fda4226f0925e63940c70b5aeae1ef82ca0ad82860ab81ce595934e5848fee91c96462ca80c606f832a831ad822d8a4a9031cbde0b282d63e3828607382b6bab96563fba472591928a0b782ae098a21e42c964e4d6a4ea5908ac258f87be0b2a50e0c9a1c203142b70a181ce0ab95bd0a1c2d68a886a6)) (q (ReplayFast.packedGroup 6 0x20589e62868f4e4e6451f0aa8022308803a2048036303802e72ca33e147522f6f8924e89ea2564e447674dd922207582aa008803a00d802e03193b24ea80ee4e58f662c78b8e0d4931206f8676b80a04e1d99de24e4522b15c93a5488d336b50a7963f1c59e72847c71fb87f27f4451f36e9cf61f141d70759cf61478c223038dba008803a00d802e1f1e91277041d775f81d60aa8a36274851e3088c1a008803a8138c421f18e3929bdcb25e7451f4dd88120aa81d6aeaa94a19d851d298cb1a9d841d775f984e30381d63088db6308803629b847e0088a6129bc02200d803a00ba91218b81d63088c0e29b8db6008803a203a8260a782aa43081d21ea8c26a0083261738ae22c1a3ce30380220e49b067b24a6f0088036298c17277041d707586f72eb862d075c02200d81720aa8816308881211f86f6b1781d629b89e11bdec5a308803611f86f600881723068c0e00b87a20f98a6229ba606043a9520e29dc277ca9bd29bce867704a63008803605c82aa2058c0e00bae42043a9520e2803693d46f70aa8c2630386f6298a12a3f187b2bb14a630aa86f63dd8bd629b803a00d92229e58ffa8c882eeb17ae7e298ae51488c0360aa86f611d802205c8c223038db677051e3b21898628c8db5477c2aa28c8e1627451db1fc87ee7e151d74e5931216493a51dcc90685389811dac76a614991a1dc990d1dad1d61da9909475d88e1db987d46ecc4209051af2c7a96146acf2a55948031e58801208c78a208a499451cb96a7d5143b0c90d11e6c79a1fe506b13084967cc9f3e3e79f0d419e9c212384c27df4fab5c98d863dcd9e607398011cec1ce5fe470f654870e662470b1ce870a1c897a13d7c16a2429ae1344d8c607397191fee0663998e7281e479b3988e7681b47830f0aa951b9c48e7228a7e73441cb072ad6a1b9472fb47a1d1072c1caa3394ed072ed6a072a33e15a99dd1b9c1ca167acb68c8987a85d8336a3387167c246c72ee8a6a99a9e366b4816a40d902e255872e51641cbb5a81ca66b45b70a885f5072ed6aa9781ca06d859e16d951a3bc94fa85d87f63fb871a3d9874a984ac3916de96a072859e344459b31085550dcce8220141cbb5a83721b181ca2e587fa67aaa0e5468b1e3d78f720df837a16d95229178fea3d994fa4bf92f6a33871a8cca266b0eac82a868ede35d859a1e094ed166c9e64e296ee5bf84662eda75237686e65be847616689fa770864a5c0a1268db45b7a83874a1e683b282885b615685b23104f733d786c667aaa0e07287fa5468b1e2e594fa85d9bda1fda8ce3fb871a3d9874aa4a90664bd92fe279a266a86902235d9dc26eaa8fe3008c062368eaa1f982323929116a0897413d7c6c6a8381ca1fe951a2e5a892548a45e53e92fea33871a899ac8235d8f2f7278ef7a409e351e6c79a5c5a56a5ee49bb1079fcd0dced6a0dc4843210817d0dcc6c640481520dc81ca546a1761fd874a26e94f13b9c3829e2a162386c082770473f1cf871a5d74a7b04e8a7937fe316293ab663ad8d068554de3727a21278d428318d8281374de36727812ea4084827e48e1eac54d2f8488aa11b1c1ca404aa911a8cc5e70744e38c59e69072cf7e07290ca88c9efa2ca936e9eea5fe1b19d650b0cb1a54041cb13887a20b2ad8207292f21e8a28a0b044e340481ca13881521a847fb4048151196c7fa88b86591a8e8ce1a8970a15a96ed1a8d9dea3381ca36094f21cfa1762e5ac824b7a27a4b994ed0d2d2ca7d341cb2ca8f7e29a8f366a08d2e2f787a20b2aea6b6086a22c285b20338dd20d28d0e69b86520a581c9374cb2aba982ca3cd8f7e92f83ca0a582d534bd012054ade6344cb9654594e6a33a17653e879a53b82e2a2b479b779879a5bc49bb26e94f933dd7965e097862c7a6aea774ce30f1844d32ec01e00e826a37a4c43070994d2ead54e5b296ce5898baa57f4bc754594f6a8295012eacf6e57eaa3e9854b9f3faa52641a960237499052d1d9ca67399aa64599a666d8a3a9354603287ac41175ccf6116443b777843a18085d676d4193520859e536418f06381912d0d3b216794092b0cb722d9a6528f94abb51980c652d4ab353d80c657f4aab5b380c65484a9f522859e5384a8351296c123ec922406474360d874223e4a7b85f8485272c5ee8ad85f5270cef2406487f03e887d26ee9e2b134937194826a19148fb054832d1e6c78a1e6479323e87921e5985d23ed986630487364494ba06398811add5761ad96c51a4c69258947a7054832e1d0c742670870e65747431d0871e65246b75b096ce1ad95fd1dfc102090825628fa9351decb1689a472b71d9c6629f9bdd1a9d4f653b951a545879292d433f0cf91466af433f60c94820cf970d1a6ca02289947518bc62e9b591da544468367796c118be92e6eb970518ac5c617b434b3df9bba1a842d719482d6192428318c82822aa42d718cae09054c0c666b86920cd82d6054834a1a9862a2c7871e3fb80c6550941a1ca9552a86ad6e) (ReplayFast.packedGroup 4 0x822931ea67aacd28cc1ce38e48fb4dd82aa204abaa2eb93151dec76630693761de8fc629b8a3279c477b3f180ee4dd82aa1deab424ee83524c781be79c477b3f193761de82aa20588fa968ae423d38ef2bae4f4f4dd8f4e2c789d22798be6494a2668aa93ce78e93d123ecfc60aa8e0e30687660759142372877a07393763d38c263038f4a2038e3a4eca06289f876e23e4fc707392292c4c7664e04a6f0d4932928cc2aa008803a00d802e06fa8ca4f1477b03b937607587664fd94124fc8b121de940e9d99252899a9824f6477b4dd81d64c981d60aa9e7206f93c103bcc1a3f182aa29b8a322748dca4779342204a5d64dd8f4e3068766008803a00d802e4d681ce38e93ae03b93b23d9876ead2877929bcc1a4d68c1a0aa88120738a6e4754fc707593aa07393e53d3c7662e38b964fe4e3b1d981d6008803a00d802e4eb93aa3bc80ed306d33616793751d9d33607387664f793361d98fc52d0c2aa3088c1ab0396ba38e476748881d60aa880e008881600d8c1a303876606d8b42147817248b80c64c8815648da0d63d393d628b87164fa8d26743523705580c63088c0e4fb93d61c59d1e43193fe36ea00148bc02200d81724e881ca4e3931248b880e))) (q (q (ReplayFast.packedGroup 3 0x4d2417705d86f6308a32d05dc02200d803aa518176a55803a4319ce900edd7e164803a3088c0e3709cf650193a24fb8746269459300e82aa008881200d876605c9cb2728403b008803a00d802e16493ae03183364f1459316493351d9c0ee0aa880e2058c223038765164c0ee0aa880e0088c2200d8c0e1649cf605c8bb628d9bb6274837236d459303b82aa20388163088c0e16487672ed91e1164c0c61d18c223038dc20cd89a64ee41d7075937d03bcc1a4d6877a4d088fa07393a60758c1a1d990de30380ee3088db22c4877a4d08c263d282aa2058a32824859239b8d7e) (ReplayFast.packedGroup 1 0x5028f6605d82aa008803600b851e4f581724c89eee1c592364d08b42074810e07d417700ea33ea3288120aa881605dac0aaea867600ea33e)) (ReplayFast.packedGroup 0 0x234cd80220cd80220319339008dca207580ee00e8bba75f92c6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,34422722620),(1,9058976343613068),(3,55399466),(4,2722085075703178204164),(8,195),(16,8460705126259886),(21,28367464461),(30,2309813579856415899281),(35,32140284627),(37,25945752093),(41,1034172210864386739204),(42,1035021001272032513545),(44,8670640303837831),(46,2272956331817728807556),(49,41730589),(55,9293627406422532),(57,8883520318764572),(58,18151616028681),(66,3699591022661129),(68,8212343652946566),(70,16455282543241),(79,1192346509959135426065551),(81,53304491),(84,33873510941),(87,34426173604),(89,14312745760785),(94,7641972874761),(95,53551245),(97,4511425704497863851),(99,7259950732288527),(100,8740318748930064),(106,7296516234747524),(108,8390190605607559),(109,55673428),(113,13357125811844),(114,50687585),(115,33309),(118,7258857692535430),(119,7259960828305030),(120,14179607584911),(121,8742248285573317),(124,13378667734673980),(129,1034912703362023575055),(132,15964965992489),(134,39489129993),(145,2301023187322036889732),(152,66975412),(158,12599998097555),(160,7614488510817957),(161,13357528465028),(163,55388804),(168,55666837),(171,1215939914241598505959057),(173,8883536459272252),(174,14042279347758086),(176,26869019164),(179,6979104057921671),(181,8599858832560276),(188,27674319901),(190,15344344267293),(195,19661703626254),(198,21381065870),(199,25543128214),(200,25543128206),(201,25543126158),(202,13078081645710),(203,17478931478557),(204,9024753373904047),(206,50412688),(207,33327489144),(209,32139992228),(210,2301023610705018198696),(211,7507628783386257),(215,10280715587439108),(216,13484358689135164),(218,10770410850248213),(220,32409246401),(221,4566453168409228433),(232,10347922430381574),(233,20218438504487),(234,16245742139409),(235,14173287538204),(242,2272450765578961759364),(245,12530342776485),(252,11429480527913),(253,16800080815780),(254,12674084645129765),(258,8310941580283401),(259,1108825958294313782799),(260,1034912703361480397316),(265,8310947625062949),(266,15965241767977),(270,12254117394997),(273,16034633162377),(282,8811377792983181),(283,16518485696540),(284,5372203513187933706),(294,27961935952),(295,31720032396),(296,32528492181),(297,22586398345),(306,16800080816804),(307,4256613390003505724),(308,17557486938818),(309,16791486146613),(312,15147331840165),(320,4405824854203963),(322,13654287299382276),(323,4294756899263379503),(324,17069303452188),(325,10351841726713381),(326,1164166402237867499014),(336,32122162831),(338,2207815068129582718086),(355,4511425017169654925),(358,4294123924717380228),(359,28504801821),(360,17480564685887),(361,13080099372694),(362,16593392058001),(363,10774259140945426),(365,16796053751861),(368,2180686441777914810533),(373,17142198389896),(374,6274108105978421),(377,8741766837915785),(378,2273100658525699920039),(379,32795871285),(380,2273154701721228365991),(381,32792193077),(383,16314605050500),(384,6633563740605301321),(387,4548367358535707200),(389,16248962316325),(390,6133853018201734),(391,17209454072986),(392,10351222444547111),(393,2291247346574712334),(394,4404040385506124853),(395,81040),(406,8458914237563473),(411,37821063),(412,6697285059637303),(414,4475091667938863),(415,4406370307436085),(416,62995568),(420,29725),(421,2256065243030517304),(422,7257891447022108),(424,8742249091666085),(425,2291726136312240296476),(426,24474845753),(427,32241664541),(429,2347212524970284462127),(431,66976449),(433,2374971764676184063121),(434,20218439296551),(437,8316592448919611),(438,8315766725178936),(441,1810848583893669673484),(442,32935873173),(443,8951010106334816),(446,17616629423659),(448,1206476516774534385062567),(450,50362933),(451,6767781848578589),(452,21244179484),(457,8988393650863758),(458,4620284494134422024),(459,1182781566489441867209354),(461,8988599809293969),(462,14183613110337),(463,24191990300),(464,8954173769971808),(468,34136949311),(469,13218612853823),(470,6767377869733435),(471,13218612805148),(472,8742555639325),(474,8950048045432378),(476,2171499380150898100378),(479,7084037223291013),(480,15903372436649),(483,17557485093547),(484,4582072755549142583),(486,8390129546748524),(487,16106311741099),(489,17488620644381),(494,25817016349),(497,61921345),(505,15828877396617),(510,8390129546748520),(511,595888885037785379316514449),(512,2292234983694941725),(518,24184645661),(520,2292090050825436698),(521,8989433319250626),(522,4582424186944781864),(524,2236315538518929937036),(526,65120345),(527,4566455716014561986),(528,14661451063437),(530,17416819386501),(531,9024613790093509),(532,17074704208584),(533,13216698613276),(534,15696547383940),(535,31865277069),(540,6132957773329423),(543,8177645701649031),(544,15902170780814),(545,8388202029718660),(547,15833181032070),(552,67230372),(556,5911824375046506504),(557,5912387943879447048),(558,4439755275991616150),(559,16378089732143),(560,4439755275993715350),(561,19094599697),(564,16524806543015),(566,31174195241),(567,8599512944781884),(570,15970888681608),(573,13357121608836),(579,31736814756),(581,16108059989642),(583,2165675696031014921),(586,5849965724193288),(588,3877714062514761),(589,32796657811),(591,34129116257),(594,19095687185),(610,16245767637132),(613,33864360060),(615,2292126541274701341),(619,11759152459977801),(620,22962928652814),(621,14317177346187),(622,15950986367525),(624,2292234986791676478),(625,2310138190942297470095),(626,16792027220021),(627,32930613892),(629,14321487285390),(630,16383207117966),(631,2021525599668948495),(632,16383071587470),(650,16034633436815),(654,17488065918584),(662,14312477325329),(663,8460701361315983),(664,47270107721),(670,4006951485453448335),(672,32253747312),(673,6677217972756),(674,14524141869116),(679,8951424981466128),(680,7755433906367141),(681,17414663524500),(682,66666110),(683,16797136160916),(684,47791670),(685,7755223448506533),(686,12528323161104),(687,4620675176463976642),(688,4566490142589682838),(689,4475091667943983),(690,4638442456232577172),(691,17555861104815),(702,29978615465),(718,11689678545656332),(721,615326643832337383469120570),(722,15965241806889),(723,15899748553366),(743,3527657989250787622974),(746,2347282541800693219357),(753,1135215913393426606881820),(754,29986482867),(761,24202299093072),(762,13216729563176),(764,12886153900104750),(765,16449638321798),(767,8988604915876527),(779,16518489890862),(783,8989158978988738),(784,12045542301316),(785,14045795392137),(786,63788682),(795,4758337235311401481),(801,3465180049303437351),(802,7660278695564446758),(810,8142874722520726),(814,8667953517373066),(822,44912271),(823,12674635349135400),(824,15896924983431),(825,17625669553880),(826,8495335842613384),(829,161299129546616553479378434550812),(834,11704360836745),(835,4331668884927631013),(836,13217537481768),(842,8742248285556901),(843,7755433902428325),(844,17075106320552),(845,17074703667368),(846,9059457384681640),(849,2356327849308660257439),(859,41756302),(860,8390129952855210),(868,8318657665518213),(879,33885903564),(881,7155734524663464994),(884,34287480484),(886,8495681051632267),(888,31718449284),(890,4438380401116386436),(891,2180470021879071580806),(892,13769706606622),(894,3529349403374287360567),(895,2365533029099117038225),(897,16592452820682),(902,31720032901),(905,16036109831813),(912,17487022103726),(913,32123737738),(917,9058908433383055),(922,24754744250937),(926,13483394603208784),(944,17556413734078),(947,17281260293270),(948,4602237942708659886),(950,17212950832818),(953,47272101),(954,22457688201),(957,31721080973),(959,33886689996),(961,2292234987857541149),(962,3609291587867405340),(965,33736451730),(968,34279874207),(971,61955236),(974,17479191789115),(975,2338024973927742795445),(980,17350658468020),(982,17350253193396),(983,8917891906085515),(988,27430797388),(993,6902755718431516684),(997,315037542049191405510224072342),(1002,16520105220704),(1003,14173287538272),(1005,4620463933734887618),(1012,34425137384),(1016,208757),(1021,17488635093185),(1029,22292118931989),(1030,2292234987869616190),(1031,6767369661200401),(1033,17556950052511),(1041,2291985805803291183),(1042,34426185964),(1046,17693038444175),(1048,5107104291511324),(1049,67229866),(1050,16798735463021),(1051,26267916753982),(1052,26745981390345),(1060,17626477227246),(1061,9021512001528332),(1062,17626477223102),(1063,34271477380),(1064,17557085609150),(1080,28357499529),(1081,14587878482447),(1082,16798201504936),(1083,8456771293439527),(1084,34558303981),(1087,203529),(1089,207625),(1091,4759500312589111812),(1092,34425136853),(1093,11704628443183),(1094,2347068200328217056398),(1097,207631),(1098,3501489288640009348),(1099,204565),(1100,17143954770068),(1101,16452322942635),(1102,7732335187937758230),(1105,2292234779155800126),(1106,211743),(1107,29488588799502),(1109,204577),(1111,201509),(1113,28367211157),(1115,2272848033494997996676),(1117,199463),(1121,201515),(1123,9024753373896351),(1125,16386966265969),(1127,4511953607518947994),(1128,201523),(1130,34291970741),(1131,2292092597885238331),(1132,17556546639550),(1133,17556010027183),(1134,6167317657489540),(1135,17624996049468),(1136,50157199),(1137,39487557135),(1138,204601),(1139,16449638323879),(1140,211771),(1142,46694962),(1145,208751),(1146,3699725372759565),(1147,201541),(1148,4584540963213748365),(1149,16447353737383),(1150,208709),(1151,215881),(1152,181065),(1153,13356179985540),(1154,213837),(1155,25952043054),(1156,211791),(1157,17623354235452),(1158,8177301155289736),(1159,26887657097),(1161,9023985629319692),(1164,7444104811786046486),(1166,63012976),(1167,1893949356404425923614),(1169,2274043979364588584),(1170,208745),(1175,220001),(1176,16731107859630),(1178,30648912531),(1179,31049995919),(1180,8989158576345794),(1184,9024338374513288),(1185,203625),(1186,8777843493670038),(1187,3501489288103136388),(1189,8248834508279973),(1190,1178133293932505732580506),(1193,217969),(1194,233661715312371593230745868475974),(1196,2021525393107865103),(1199,8599858832296581),(1202,33480354509),(1205,174397363760381440808979460),(1206,17143959761079),(1213,1173570163732780195902),(1214,8775229330510481),(1216,16724382280342),(1222,4584115652720885788),(1231,4566173758381432973),(1235,33873230365),(1239,17139791923348),(1240,13449173915704887),(1246,4349895411041837583),(1249,5916930096207273545),(1255,25954172462),(1261,2021525393510518287),(1266,9714466961762825),(1272,7261750336723520),(1280,13079554325560),(1302,8601302889474189),(1304,13217531190288),(1306,8989158441309839),(1308,8176261616931388),(1311,8460704581505189),(1315,14312746809361),(1317,8385585164082730),(1320,7425173275206494220),(1321,52239814153),(1322,20217232912935),(1330,16173550358155),(1332,1024624368479409277956),(1333,25815466030),(1368,17555867406990),(1371,8813030826404499),(1372,4477021445709338),(1383,26199195940399),(1395,16589230005905),(1404,2338043515128281393833),(1432,34426185931),(1445,27955369608),(1451,13690644608068105),(1453,108628),(1455,3572702457211719815),(1476,2328621563735804318860),(1480,17549286530704),(1483,16518488317992),(1485,9023791847809191),(1490,3826243863183645724),(1492,98321),(1493,17480562540060),(1502,3826243865606654528),(1508,25817563190),(1522,28476211228),(1532,16245767616140),(1535,28507685469),(1542,62971969),(1551,4584115650305515036),(1555,66450113),(1558,1903154712806092987422),(1560,29978352703),(1561,3284964586412337181),(1563,8812409392309419),(1577,4474337103601500189),(1586,11979775302696),(1588,33855422529),(1592,50405440),(1598,12528191876742),(1599,12529940123279),(1600,16796049549956),(1610,8988608012853439),(1611,2346201392622937601567),(1613,50675313),(1616,17280317884556),(1621,8177921656443525),(1624,8777703231672977),(1626,17556950868649),(1630,41468474),(1635,4402419562538366988),(1637,17480549725760),(1638,16520375738938),(1639,4294752974736757308),(1640,33885903591),(1643,33864349793),(1644,7050089789165632),(1652,3681987379683697216),(1653,33885114060),(1659,8882981871606336),(1662,4330717392616596032),(1669,4257672150975017525),(1670,16520376848465),(1672,14045636759617),(1673,4439649310021334675),(1674,8177094318133820),(1675,27417975433),(1676,28506649177),(1677,14179603651209),(1678,33477200549),(1683,17213353193141),(1684,9023168515707452),(1685,8883532682281565),(1686,17276559788172),(1692,4476170964603865236),(1694,16317441463973),(1696,17142344150709),(1698,58542220),(1699,8319551822711436),(1700,58545292),(1702,32793761908),(1708,61974029),(1713,8600337578502716),(1715,4229835351150095),(1716,58545316),(1717,47219252),(1719,114340),(1722,61980324),(1723,34022483634),(1728,47262347),(1730,32274501324),(1733,15349981674557),(1735,32265773596),(1737,16860340898436),(1738,14594315676181),(1746,17556950868681),(1747,114368),(1748,9024755127649470),(1750,26130479637021),(1751,33885886573),(1753,16314620021413),(1765,9059251231756456),(1766,12392904609957),(1768,16245767637147),(1769,31154262567),(1770,30645766797),(1772,4511425704498375309),(1773,8318657934755985),(1775,16589218718348),(1779,27952979976),(1782,44121128),(1784,47270111824),(1790,4405820148964893),(1791,6696735323741704),(1792,31182098473),(1794,2310120247737570400922),(1795,22992986767),(1801,1921998196476869644842),(1808,2236405646243181450409),(1810,17626478008525),(1818,61429389),(1831,61950092),(1835,31181576296),(1837,67192972),(1839,15964957594121),(1845,17143954774724),(1847,17548072537759),(1849,17478142443583),(1850,67196044),(1851,34273579167),(1854,61937720),(1862,28363003964),(1866,2143574241583153836556),(1882,16240650778638),(1886,17350658477780),(1890,26881366665),(1895,13079533346343),(1900,16240652349460),(1902,31864463501),(1903,22994559117),(1904,61953164),(1905,4511953607512106637),(1906,8597241712372266),(1910,17418832677012),(1911,12254117392437),(1917,16449637535375),(1920,2272956331814239162006),(1922,32930613901),(1925,1201708178956937035095214),(1926,2328621563323759043738),(1928,31182112809),(1930,47212561),(1931,15965762901005),(1932,44648504),(1933,61953188),(1934,7984500742729),(1935,2183408072502833207),(1936,15965778661437),(1937,67196068),(1939,38609037),(1940,1792762938340823075972),(1941,2021522501789294601),(1942,8531211309390530),(1943,8314796313430025),(1945,160521),(1947,8318657663948428),(1949,12392500370052),(1956,66123841),(1964,16799270754357),(1965,17623904475197),(1968,16452050296461),(1972,8777501914781349),(1979,8743226727965),(1980,23398792854),(1985,17626459618958),(1989,3536811502715556885),(1991,17555458440846),(2002,4277589541349825160),(2004,26267917540414),(2009,8495816744976017),(2012,8601235769321576),(2016,4472546357173786),(2020,65885834),(2025,26881365641),(2027,8989295878964393),(2029,13287462609540),(2031,13078079019652),(2038,33750599818),(2040,31725246529),(2041,4403830231661834261),(2069,7258857692533897),(2070,3716533002084563996),(2079,7261737586039324),(2085,32931145365),(2086,8811378329066123),(2088,13081309175465),(2089,8390129546748476),(2090,33338),(2091,11770663341188),(2093,25199165),(2094,8918308121844418),(2095,8742592823282888),(2096,32125832847),(2097,25543124622),(2098,6597218146119605291),(2099,61429403),(2103,27836912270),(2104,16383070510219),(2106,1866621937733729590412),(2108,8425243860378778),(2109,1206504493135420416938638),(2110,8460704180426383),(2111,16383071298190),(2112,31855302282),(2113,31855302287),(2114,4476030912020434056),(2115,16039071025805),(2116,64317093),(2117,26267918560815),(2118,104107),(2119,22183746186),(2120,51728549),(2121,27971623559),(2122,17556010557156),(2123,31856872073),(2124,62215818),(2125,28506688165),(2126,9059458332065983),(2127,27432946341),(2128,32931145381),(2129,16930540704391),(2130,14312462645291),(2131,8354875116201114),(2132,64309909),(2133,30648912525),(2134,15831159361167),(2135,24203315853),(2136,24204103845),(2137,16317162541221),(2138,8493685769052814),(2140,2273100447004600392871),(2141,34132786273),(2142,11358212528261),(2144,16383072353937),(2145,62215821),(2146,17349582640293),(2147,8918855859934362),(2148,24472538767),(2149,34421950605),(2150,62741675),(2151,31327619725),(2152,12393575687306),(2153,17349583166180),(2154,2291705568852745742),(2155,50380858),(2156,31718406200),(2157,25682597543),(2158,17557084275375),(2159,22280832846357),(2160,7508385776350865),(2161,8706651596096695),(2162,24206191245),(2163,8178677569393288),(2164,4511953607518925965),(2165,47266868),(2166,4511425704496542861),(2167,17144231334569),(2168,17143951617705),(2169,64317077),(2170,4402421075440597034),(2171,44113960),(2172,6768549334431375),(2173,14315835168901),(2174,15829952974479),(2175,6766963651000848),(2176,14548209342641695),(2177,8742592823282856),(2178,8742248823245992),(2179,4511425704483954829),(2181,27419548298),(2182,15828877659785),(2183,17626477194911),(2184,13216729550877),(2185,5316783586016496644),(2186,32122949261),(2187,28642218644),(2188,17625670871253),(2189,17625670855349),(2190,7755225462302373),(2191,307658571680001196464547852),(2192,17350658451109),(2194,25811271710),(2195,2254617815286635663541),(2196,27425315465),(2197,51304494647),(2198,196477),(2199,8915898636247692),(2201,213885),(2203,26267918560799),(2204,37558921),(2205,34291966669),(2206,211839),(2209,21380014731),(2211,25952075418),(2212,4494185087027729032),(2213,34290095759),(2214,8777776389260469),(2215,53552781),(2216,34288796319),(2217,1035019521879137340944),(2219,6732263973013640),(2220,17556950048415),(2223,16797136956100),(2224,22832771085),(2225,17349582640361),(2226,25811255354),(2227,32805067465),(2228,16386434642598),(2229,16796599294612),(2230,14252096437905),(2231,34289608370),(2232,28507712141),(2233,17557215627458),(2234,17144362944706),(2237,31320002725),(2239,73793),(2240,31859496607),(2241,17626478013678),(2243,24204447889481),(2245,51734693),(2247,37798458),(2248,34291942071),(2249,17556679805122),(2250,17488635880619),(2252,213819),(2253,16662522611883),(2254,33886691565),(2255,66446017),(2257,14316640475275),(2258,14317183640199),(2260,13219680297102),(2263,17479216185407),(2265,8811239547181722),(2266,17419644021429),(2267,7507627165947014),(2268,2162419875908371944582),(2269,1155105404916419293237),(2270,17419646130381),(2271,2254868677379134655029),(2272,17626208786637),(2275,17557486927023),(2277,9024617015498378),(2278,19364385929),(2280,30645766805),(2281,4511425016630686861),(2283,28497488530),(2285,34291970773),(2286,7226147490568838),(2287,62740106),(2288,60118669),(2289,17419508744885),(2290,4493411031109430934),(2293,17557486919327),(2294,8918308660563138),(2295,34021169307),(2296,14595956746893),(2297,17419776673986),(2298,11547633910583816),(2301,13357121610372),(2302,27425315460),(2306,8668436842238614),(2310,17075108172456),(2311,3898336713567707784),(2313,34402799657),(2315,17138985554577),(2317,8989158429785269),(2318,2032968233056112547972),(2319,31862131341),(2320,16039743163012),(2322,16448428265094),(2323,23932512403),(2324,16383207119558),(2325,9024342813431977),(2328,13352958760068),(2329,17557489016479),(2330,6837817086647940),(2331,8988395661241998),(2333,27432131210),(2334,27417975428),(2335,16588827087505),(2336,17350254516970),(2337,53549703),(2338,7754883076790411),(2339,28479631900),(2342,26267917515835),(2344,3947873819172879),(2345,17555867385489),(2350,4511425704498371204),(2351,17135757513375),(2352,4638196294064085128),(2353,20036262538),(2358,26267918593134),(2359,26267915417135),(2360,14319194284686),(2361,1196884210842746260915354),(2362,17557083483807),(2363,13770374058630),(2364,8389854532038313),(2365,43063434),(2366,34273584287),(2368,14038138165892),(2369,3970782161138707109),(2370,15695473642125),(2372,8176540945817732),(2373,16524814698700),(2374,181071),(2375,28507736741),(2376,8777570231616681),(2377,26267918564407),(2379,34291970798),(2380,17556950077656),(2382,25854782762537),(2383,17625670345385),(2384,66970305),(2386,22967089928777),(2388,16864778488461),(2389,17419511098025),(2391,4348800023405075594),(2392,4493340454054859910),(2393,17213353486002),(2395,7084107420474503),(2396,16383207118025),(2398,2338025325771463683765),(2399,19364911748),(2400,8883743705385140),(2401,2365677322208635611817),(2402,17350658477748),(2403,6903672856501586966),(2404,27955371141),(2405,17480430476334),(2406,8989227292389039),(2409,15967526408840),(2412,12048634290823),(2413,15967526408868),(2415,31452649103),(2416,2051487105161052909223),(2422,4548370807282558100),(2424,32123737741),(2426,17349582608037),(2428,16929599869575),(2429,6837538849098884),(2439,17626206423733),(2442,17479206497888),(2443,34139075191),(2447,17556950050991),(2448,29980716206),(2449,14246312750225),(2450,31856872068),(2451,12388858619935),(2452,8213862748890262),(2455,14321480180360),(2457,62740111),(2458,44648588),(2460,16588423123601),(2462,8847939646900418),(2466,4406374602403381),(2469,17556950058174),(2470,32677944012),(2475,17479206497820),(2479,4511425704497856147),(2484,49888915),(2486,14321487258247),(2488,8847524773337796),(2493,8353017402565256),(2495,13378666921752635),(2496,31856872077),(2497,6837401410671753),(2500,6697079466695815),(2501,62215823),(2505,28096404105),(2506,16455824417484),(2507,3529349403372005657662),(2508,17557086395582),(2509,17556538482335),(2510,4439931887864602281),(2511,8494304110138001),(2514,8883537143519924),(2515,26267917517371),(2518,16797136145029),(2519,3754291962408939140),(2522,8985372406915716),(2523,8495820638098089),(2525,62988400),(2527,8953906156130998),(2528,1894366181060255759),(2529,34421688380),(2530,31856873637),(2532,17556679805075),(2533,34291942047),(2536,17556950080692),(2539,62740109),(2540,31183161448),(2541,14315699609660),(2542,32930615461),(2543,31853726340),(2544,31853726345),(2547,55650951),(2548,55650955),(2549,2365785688831270932647),(2550,8742248285587529),(2551,17416687291012),(2552,17557086397166),(2553,65092728),(2554,27425327757),(2555,16524545464485),(2556,16524537583269),(2557,31326309001),(2559,98462),(2562,24206058500176),(2564,6836439740124292),(2565,24202299088457),(2566,31328406153),(2567,14247790450827),(2569,34022468292),(2573,14389802781321),(2574,8178469798251177),(2576,14663736976548),(2577,8775843361131652),(2578,156425),(2582,20218434833935),(2583,7261128526208650),(2585,12674015933009960),(2588,16386692306598),(2589,16447352950406),(2594,3464686359044706333),(2595,8918857743186085),(2599,16035036089990),(2601,6767377853209629),(2602,15829951401609),(2604,10773365787747858),(2606,14321486209675),(2607,16378768200327),(2609,8139638313653380),(2610,98335),(2611,50687663),(2612,9059457927859368),(2613,16448426692230),(2617,4476188489440797),(2618,30645766793),(2619,61164169),(2623,31316855437),(2624,45700749),(2625,11980184308365),(2626,31853726349),(2627,17625670849193),(2631,4602202074095644335),(2632,4349860170315405961),(2633,31855302285),(2634,23398797477),(2638,29976239749),(2643,55323175504),(2649,8387168023956622),(2650,65397441),(2651,16245758416976),(2652,17626208524469),(2653,17419509793461),(2654,8316999641102392),(2655,14319173534268),(2657,4548370463685167252),(2662,24607800974),(2664,12531281242258),(2665,97345),(2666,131137),(2668,17074032578728),(2672,34421691452),(2674,4403832713893959722),(2680,26199199117886),(2681,2356508169702435035326),(2684,27835835019),(2686,4638583953396432543),(2694,51035544123),(2695,25547069087),(2696,8671741968487078),(2699,8388202044415633),(2701,17626478008540),(2704,8883537143519956),(2709,62217387),(2714,6697629893874318),(2715,8987161398162573),(2718,16655795965586),(2719,17350658479828),(2720,17350658479796),(2721,17488635882218),(2724,17350657147575),(2727,8811378329081498),(2728,4006810749039628455),(2730,34157491941),(2731,31856872085),(2732,15969940753553),(2734,17074704208552),(2736,6132957785691273),(2737,8175923277681316),(2738,1173364702432691474763926),(2740,2051487103507484191878),(2741,16455154094728),(2742,3736100264967216262),(2743,25546276491),(2744,34426678943),(2746,16451776092296),(2747,4186954599251923601),(2748,8671741968469127),(2749,4602590134457166511),(2752,8742248823246024),(2755,12599196731528),(2757,17557083483823),(2760,8918513877615797),(2766,17557084270255),(2771,17548074373791),(2773,14320673301132),(2775,8813030684322482),(2778,8602836564508),(2780,17212540022453),(2783,26130208045115),(2786,4405824175496735),(2787,62215835),(2790,28493292685),(2793,15829951401615),(2797,22995357327),(2798,24203315861),(2800,12523202179612),(2801,63003713),(2803,19498866769),(2807,14321488044679),(2812,4330716830105901632),(2813,26267918588990),(2814,285765431635288838400936982),(2815,13207041243677),(2819,31998188233),(2821,529875341137587553456132),(2822,8390194910039181),(2824,55405747),(2825,16383207119502),(2827,16383072362129),(2829,8918235100058308),(2830,13378805574976060),(2831,16799272331324),(2832,6633563740605292617),(2833,13378667731272252),(2834,7224499296082059),(2836,16931750506150),(2840,8777498014091400),(2841,17143954774676),(2843,4494115953346693256),(2844,14539888233848351),(2845,17551303466641),(2847,17143540566152),(2850,8883330581113012),(2851,17349582637227),(2856,8883330574543013),(2860,9058976347293836),(2862,17350247147173),(2864,9023792653376197),(2865,16589230792337),(2867,17557083487415),(2868,24199899780),(2870,65887403),(2871,2272956331818542517910),(2872,17557486923423),(2874,26887408265),(2875,20217226874383),(2877,8315758391094823),(2879,45700751),(2884,15829952974473),(2885,8178604277584548),(2886,20969114574857),(2887,21247109770),(2888,17624191787625),(2889,14179604701327),(2894,2292127780511710255),(2898,10281059184822788),(2900,10774465299375634),(2903,11056284949044765),(2906,50687647),(2907,8602973934139),(2908,50683551),(2909,13484212781604378),(2910,4477021043056154),(2913,32128194186),(2915,8527906587098770),(2916,32528492165),(2917,21380013195),(2919,17349582627469),(2920,8883537142995668),(2922,4331669437105918089),(2924,24474634901),(2927,14114511200901),(2934,17556950848169),(2935,17139791915668),(2942,26267914632251),(2944,24607800977),(2945,34288004767),(2952,16796194523781),(2953,20217633197577),(2954,5315868105148994566),(2955,10774465702553106),(2957,33885641449),(2960,16593392080073),(2962,8988608013636778),(2966,8811378326978195),(2970,4582425149175311505),(2974,9024342812893353),(2975,8918854247750298),(2976,13766487249542),(2978,2292092597885236783),(2981,17418833472196),(2982,28501158532),(2983,16042700419222),(2984,17281662946454),(2986,2374991083310519007424),(2988,13449172698825275),(2992,600867923831183460045374),(2994,17480698911902)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32922,get4 s32922 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32922 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133e1ea12584ce8044d3b7938a4a8a74d2b2a884e12a9c4c274d48239f98cc61a0477f3268d291b9e1328e546bf66f871660c46b77f48f9e80c46a712384c27db45e320884be1309d227508a7e72444af6a684ae66384927748a7e7ca44af12f86e50f5c8060f587f64e7a79617890c615784ae03194e912bd8ce63598f25caa8e663d43d71df83d6a3a8c7241290ae1788ff6bb243d76f685e23fd83d612b808a0e28c5e70044af3fd84ae875877ea5d85e21af8aa648f883a8cf9bda1ad859e1a9477f1788ff60f58c6a9e2a90a0e2a8ea02287f6483a33e0078806430903e40b90361928242095a93a1dfad8e0c5ac22702a6991dfc2566f6877e34e9c011a9d84e1a9a17548fd5a216794ed483c62e1fd939e157a1ed3fdc7f620190c61ea9bda3c1c57e1a0484b1c59479178c1ca8c8a33ea33839f56895120e796cd12bc5d20e18382aee8c0a007884a06d85ca174a7baaeea15e9e2a12285885e277284aa12b998d2eac16e36c4b9f8c796252cfd4ae031945d2b0c276a6885bd208d98e1319e068048a7e81040ef6e680ed1e5e02212e9e7d0b8c2e2208479335987410c0d6ce0c0839e60d982e1e197ad0e7d6261d896c10c0d5120d395a258996ca1e2839e4b7a8ce0c0439f5b29b5a5b0434f0e787921e5983a60d982e2e781b65eb87860d3974d1e1cac21e1a4de2cfad752e7d83660b983a2e8ad725d397ae2b0d59eadf47970e797051e4c39ea5a98310e7c39e6999a6a630ad72a5a993e6988baa1fd439f0e7a96a5b1439f0e7ad7262f98b66d692de89e8792a3398751e4cfea3dba4da4d8923d0e7c39eb5a98b615a985d0e7c39e62f98b661d9b5a1e483024b7439f1fd874a4e787960e79a5d1e5cfea2e792fe8cca266b579b5a66e439f1d899c107cc6f207c839d151deee589439f2708f66544839e5899eee483439f151954e5b29512270839e3e68796200c0063fd47971d195fe55d879620083023c181b64b08ede94ea2ce599454754489c25b2ad6a3e687f6151939d008c0222b0483f008883d0a1c0220a1528f008a91d49ec022794407b00880791c0c0221c0527700895f10d3c0220d34bff0088bfd071c0220715273008933d209c0222094deb0088de945bc02245b512b00891292afc0222af5267008a5851ffc0221ff518f008918d351c0223514c3f0088c3d496c02283a43cb00883c9490c0229585237008a0f548bc0228ee522b0089e59488c0229a55207008a2e9478c0226d443330088331477c0228714fb70088fb5475c0228f651d3008a705134c02213441ab00881a9454c022870514b008ab21451c0229185143008a46944fc0229da50eb008ac6d3cfc0223cf4fc7008aaf53d3c02295e4eef0089fad3b8c0224814e3b008a679386c0229484def008a4e5377c022a044dc7008a75d36cc0228fd48f700888f535fc02290d4d7b008a3e532fc0228a64c8b008a36d30ac0228dc4c270089299308c02249c4c1b008a3252f1c0228b94baf008928d21ac02282e47430088c2900fc02200f439f1d08bae54441f32f186f2270ad7207280c60c18f661f681ee53d932e54793323fa8b960d5915253ba1164bf930689994fa1c681f29bf902206d8ede3bb8ee235ea2ce3719502377886a0e78cbe3224bc705486f22708b1e0728f6653d951e5398fea2e587964518c1a3b78ef206da2ce5408bc627e950ab31aec9306c1ca53d94e689b92fe899ac3a303c71a53e49c327096cd2eac74a6fe99c5270caaa85d46f35a095060318336550430f2e889c1001d5128cf96ca1fd80060c387a24e796ce151c74658982de7e0ad7a3d9997d0c3d6ce58982de9f99572568430389ea52657f40072ec874620187f61d287aaa3396260b786f2001814e0c3827e5b38302303913e88098b90c3c7f6a3387aa8cf8ba9001cfee1ea8bb21d1874a093800606285463aa8d7640892de452a27a57f830e94998c11bcc8068cfa8ce1fd87aa5898fee0b787461d28e9e3a88a4e306823e77084621bca33247492fe4b795fea86a5266914c1b58982de1d1874a1168522770814e9f98c0e09f8ba9303cbb288f96cd2ebc7460cb4b43123a9c92c4c53297846172c486167a04b1312c84c27aa4a6f29b83fe6e984061309fe929bca6e7bd84327b34a6f13084967ae4a3b0088ded28cd79660c8a3a61197f66078f6ebb049d37008e4aa48473f1d1873d272cd5a3a7a34612049a72c08ae290748fb17489c9215d89607396fd1d6c75a64b98a9206d9fa67699f627f9a05205e2fe638480f888880d204c1cea22480f21596e91dedd4e7498a7e72547672ed935e9d28aad1bdd9da07397ed19dd5d2993952d17ec7161c6951d178c5e219d9f8e17e9fed19dc5e218485de7ee45e37879dea1789df9176de661b445935d680c6619451f574881a53c443b2a58bc10aade2e73641f710e85d9075d95a5da80c661a83365da41d32d7a6e105dc02297d40ef9e28e1a0e0403b15a939d00dc4ca43aad920e2402f5e597b28959845) (ReplayFast.packedGroup 6 0xe38c6a367903640ba64a0e282ce06c895624289461e6803e47481ae092479b001a64a31a838a36792060b381b255b8e1a1e6920d261c1ce54447fb5f280c668041b32ef8bde06c8b860ba82e600f42cf2b48a724a441b33678bbe2f781ae9f380f219282ce06cac222e141b300a8b761738c1636c807a1f28e3606c42cf3d3888a0b3479b31a838a9928ae28a18ade36c8b7e0c681ae06e803e55b886a189ae9a1e087c9189c27a1f2438fa0990d9008c0062f7a13629a8bb643590da008890a0ba8b8640b879a3d74023001a1364369a3a4358c762f791460e3a31684880220a092766bba36a21a8d9e22286251e6c95e68e8bde8c5a1228da802249d438f84d800643590da3c9ac6668e8bb629a8c762f7924200f838e0b9826a6bb883a4a4470f1e68e6e1fe432f1c3832d20ecc122418ded189d2064a2460f2efa1220e281d2a23414b05a82eab1240072938006052816a093414b2938006052914609380960c6a90a8489ba1025ca4e093816a025414b0208076092409735ba55d001c1ba0688096840800625c897e3668c6a2ed8bbe2e28b5e06f8a4e246862699c825601da8ee10f91d20e492ee6a6860e0528e8294f88064ba414b3ac814a481920e55b8ada32c8741052cdb21d28149183e2a265a860d189c006025897e31a8a4ea3a8255025ca4e1898096848898a2eaa8fe64a40970018bb606b8bbe18980962d68b5606f81a22f7837e0de914600f8db24bb91c265a9dc2b92a27225da79299c8b3245bacde223ae9e11646270018bb6293862625da122ad5a135189c09629381ae0018bbe2ed8b8a2d881be06e891a2628a3a05ba2722ea92ee1899baaa3f8c023019e15189c74a09685d206f81ba062a67220e8dca99989863ad845a8309df6195a28e4348f9a35786260739996267462718987c647692e6362ac3e3aead524698fe23c08d6215894d5358d522542950251ca1a9357d51e30ac1ce0319a0d261ce8a419483b3aa8eae346814b434883a7ed81f2200859e4bf40970018b62293a316262a1568578c063178ece3aa40070018096007a7be0b98a7606f81ba2938bde848838a1dc8c023178eaa3ad8d6236c409729381ae48b81a287d803d001c1a206b8a4e052800600f809228e40070528a4e30a8eaa317926a0528a4e30a8eaa33b8c5e06881ae2f7837a00f8a760b9800637b8d7a241914a415400706b81a2261814a30aa76e2938eae3aa8c5e33b81be223837a00f82e606e8bde29d8a7a7708d5e24690d207c80060259519357d14600f82e60c78a762f790862f1a27645ba1da4c48b323228aad30ac98605281be06e81a206b8a4e30a8d5e0df837a999803e770a2724c38e4a1d08c1a2f1a27616e93123b6530f33baad5357ca4e30a814a3578b7e3b3c1be06e81ae293a31637f898a28ea1560af8c020c78d634228e49261c14a06f81ba2938d1ab9e8eaa42c898630a8e4a300a3168558989357ca4e8c5898130ac1a206b8d623578e7d261c1be06e81a206b8bde0dea66600f9dc229d82e689ca0f2ab58e49052c1be06e81a206b818a2f78daa0528ad22b68ade2b88c2a2ca8d1a2cb9a3a4c3837aa5a803e0b992ee65a8fd23a0831e1d289868748fe6267862615894ed189d7ca5f397be5ce97c618997dd267c1ce031992666299f62679a11261ca4e26182562de843e3b3531f4b997a21c697d94c3ca4e4c34c2b2938c2a4c3e70287da64930ac14a36681a206b837a00f930e33b8d1e48a85ba30a8b314c3cdaa06881ae0de803e4c4814a4c3897a99c9a720a48b314c3ca4ead5814a36a81a206b837a00f931231a8a4e4c3843e095531774084927c9531318fa242913530f06881ae00f82e62b78ada2b48d9a36a8bde2cc8c8a9138aae16e919e1d0900e3808cb13b3ccb255b9229052c1ba068a1023668daa31a81ae293891a0528e7e2df8956253a67234a8ece01da8ee4748392451831e1d292ee6a6920e4c3a2a2183d31207380c618396b54c4d51e5468ef2543530f20e81be4ba9fb607c80060259a564bfca3261052ef18facba91352eb4349ce93b3c1ae05281a22938ece39f89560954ecf293897e0954e7f2f7ae5a0cac03e48b92ed052ca4e05281069bda671052ca4e4bc8b7a0528e7ea3b8cee7d98ece451816a0688249052ca4e4bc814a451816a068824d052cc6a2e08daa052a6463b3414b29392f22e08b7a2dc8b5e2f78c1632a92ea05a81a2261814a0caa3368ca907eb3052f32de8b5e02092ef02489854bacb822de8b5e0e4803e11692ea90ea2720c652eb32282829134ecf48a888e3b352e71cc86fe5ed52e330d889a31eac154b3cc3622984114b1ceee3a952c32158f720d0c3360d097c11abc6ae54542d72ca8f360b5864a1948d220a046af1ab96c11edc7b607140234b28f362ca8a6a0b29a82008a6523d352bb31085514add13a4c2906d4a7c63618c84ad153e87215349172e1a14e245529bb65803d4a4ce1a483d2063f6448b003848e1229ad93fdc61625b9cad)) (q (ReplayFast.packedGroup 6 0x3bfaa414d3dcc61239cf1061c146b3681854d2d9a2ac053476b597611cfc73e791534304ba3994cfe102006a6494ceea563cb459378a85914cdc0c665445936b585921eec7ba5d8473f419a70273a4593509a33e20190ca42e87a65db97725d797665dd81f2363873e07283621645333122a7024ab493335d89314cbe28635b91d14cac0fe36c52e339792e120ecc0620e5327073a8a5091cb2a0914cbb00c8cb94c8c4069e052ff02092fd4b3c0524b34d2f34b84e1177c5de4f251eb13d91e94c7ced68ca45ff02085fd4c3ceca1d052ff174a37d4beca7677152f360f86ad0f2c2ca0f24fb73ec8fb54bbc0c209452e74c38e494abc00e4aac48e1259b7d20ccc123078d5a20c52a3848a7be26252930208076296528b770a11e78d52773058c02710526b18caaad498cc9a5cd525fb498f25485dc3e12a9c15476ddce7c59f21469d1a66b984c26b651a712c84ba6df518f073abc145bd16e12e84c26fa516f6fd84b2715512b12c9e993f8c4b26fb4fc712c9e953d7d486520948a0c394413d3c2761924f3f031971d11ccd4a04884713c9c126030803d3c0c09e88982193b9da0a38a98a53b3c1f29f9479332387911b0cf2a19443771c283761c586fe5d846b31b086b23ae4d8b3629bb13aed976031977d38fd4c2031946d38de6660934e2b68280c65f54e1b9c5824937edf922e14d8b2eea3e1358cd623998e728234d6381c8e5a81d4d5f3b5900d286e8464b649f759f944228689f66924cf381f8a1a27ba73e51d476b3a0a4ea434475b1d687692eac2628874ab7310833928ec9667024a271558686154473b10d9cbd1c7ce4e2858a021ce871d26bc9ae67d8a0653049af2898a0252f49a720681ce0e1471fafc8a0267846df627989a28098a116fe14e3198dc1152ca52ad5438f280ac72a5343630d8a2550ddd75e07399450cccc5e8559dc10b1c0220e3908a001854a86689ae008838e4228006152871e8668332031837649882c633ca64a00785ca16f42c715280220e3908a1c7a19a0cc80c683182c60c945bf93e875e16f9fc27c49f8a1c286de5d742c70b182ca48b85be1d794011c7c54a86680220e3908a1c7837a36c499f26784c21239f45267dffe1259f251c7c0220e3908a269a1220018c6a1e69036a42838a2efa75a0228d5d0e3c54a00880061c78c6a353879a2ef8ffa0dd8e3e8668ca2329904e052a152844a44e0e3883f474a8e90e3c38e45196be00f471f0089c4a1c7854a0cc80c60088cf21fe9f061d7a0051c7c54a008908e866a3821fea9c1052c1a205246ab03182c116fc6aa53f454b16f80223878e2a1f081ba0018bde1c78c6a1e6a78a46d8bc60e28bbe3cf8a72005986e152471f0088e1e1f081ba1c7816a05b899d1c7c0221f09dc2ab7848116fc1ba00887c2387a0c600185be1e6883e71aa17a00881ba1f088f50ccc0220018baa06e87c2b1d8e1e83196c21c785be1e68332437a4be20f88d228e9c6a73e4a3b5e489865f39a0e1d18d827ff86627b8483f770a71248b45bf0088ffa2ef8e2a16f905631c8fc60e49e0a364a11a77045bf0088ffa2ef87c206ea0c62f78c6a21a918e29c90368b7883e16f986ea9a483f0088ffa2ef87c206ea0c62f7837a61b814a9c4803d1c7c0222ea8e2a2f78d621c78bbe3fea12228e883e415a2de29ca78aa42adb22ad986e357c4ae5ad4a3b3f1a7b9267d12a2d88b7e357471f00180222ea96c21e683322678ee50ccc7c20cc8c5e1c79216811499f001879a84880222ea87c206ea0c63878e2a42090de32f8d8a3578b620c78ae20b18a3a292899d362c7c22df890a44a80821209dc1357c0221f081ba3574d63b808ba9357cd9223d4cf399989a52eac0065b0856a5354b3782dabfe5f3471f1c79836ada97cd26bc79a269cbaa770499f51f8fd91fed34e4c7471f073998a1c79a0d0ddc90228da6da0088bbe3fe83760ba8e7d1e6cc6a869438f0209ce9008c0061ab85860e38022592438f031838d15fc57e1ab438f00894fd0d3d86e6e784be6ab40232018006008832f64d86ad06cc91a07c834d008c02200186ae06c81ce031832e15f98dd0cbc1ce0de832d06cc00643580221ab90da06c80920e3808289783861e6899e1fe97ce5f797c65ef9be22198cca493971e484a27a37ea72e5dfa4be5d5499f001894716186ad1e6c0064358022024838e06c86ae1e685865f3479b024808289780061ab89461e683862ef85861fe97be4c69be2219a51a4aa494716197c51e6c3864a8a27a1e697ce60e9816bac97ad1e6d2ae49792a24849be260a98125fa8dce8c38b3626b43870e1981627f97ed0e1ca1e28097e506cc006435802202480760078016292adbe26992f228e88ea4368c6a33c8d2221a8386693ae69008c006435802229290da2cb81b23ca879a84881068a4479b29281b23ca8946658a7bd06ce3164be8381008c00600890da06c89462738bbe1e649472ef8f2a1e6d0568f781d2650823605a82cf451831906cc00600890da) (ReplayFast.packedGroup 6 0x20081ca05486920b0802e65e871a66b402f2e4824e09580ae01d9bbe068a07e00f8be64c4924e6a6a27a00b84be74a934d17ec5fa2e749c73bc9a990dcc372243c32e6c2a69a36f811699a9cea31a83d640f902e40d87429458d5618b89c62ce89e22434b3b99aa75a024808a2c9c4ae06d49e318ba66a0e489e22c9827609986492c9e66a29981b60a784ad299c1aa34a49e3a0da442090845a030888d06acada2c98a5606a89e1271c1166a4a69a6c2a66a31a87423558dbe853a18e29d81b6947a3ae12b490f9a69b0a99a8c6a1d08d56945824e09580ae01d81060e4888e1aa89c6686488f04d8dde3d382ed1aaca666db9b6a85343af045a6690bcc6ae37592f20bc86ed045c17e0eb806e06081162238bde8a18aee1aa488f05f83ae08f811636f9b0a9a6806e060812a894890e2238106a428f91243c49a31aa702a3b87428f1880640f9036299890d223c3ae01b818248781168a79a1a3d48bd62b986ab4e28805045c3ae01b818204c817e08fa272894a4860538d768cf99d620190ba3a090ca27687f6045a702a42843e200810615481ca22386aa1f5490f80aa01e7f28f9e9f946ab072874a8a1939e03186aa2b888be1a48cf22e48be6493925289e920a00b8b3a24ea6ae4bd88fe608411705f83ae01ba25220187f64328e968cf8efe675818208fa29e92181961e882868a1ad8eb45890e2b88b02045aa429d2a84223843af0eb88051a4d7a61c698090ebcd5e0eb817e02081823a796950ebc17e357a90a020818291e8c6a9fa8dbe945984e20190ae1ab87f6094874a27993064e48a564ad8552110921a4e293963eb83ae0cd869255543af0eb95211a4cb9a0cd869246b955d3ebcfae5b353976cc848e6e3539304a8bd6838935b2b9937d4c1c12a2f7a2862bb937d4adcdbe20190aebb28e2f072839d357e1863578dbe38b9ad2122880640f902e40d9bb251693762b2851d38bcd5e6138dbd357e96a8cf99d63bf8e2e357ad6a3e4c1962014e2f356a3fa1d0807e318872d357e33e05fa29e6b4848a20181963a796961fd825288583161cba9a24e34bcf135a1d52bdcaea2bd937d299c862853848e6c84863123800d180cf92b148cb10cace3e0ce42971f390c21a883d60208dca1f589e61ab8c6a9c08d4e945938240b903625582960e18bd638b89d684987422bf8ae655b935a82683290a5c9561f381b629987da1d289e6167829666699be65999c662089d668ca62a0ac8bce21892b50a5c956116871676281ee03c816a00f8a760a58b864bead1e19242976bd9aba4c89b75043c1960df90ce3d08bba0a4829629a8d5e180845a2b68af2222ae96893803e043816a770902e467895e377824d180cd5e1168292065a152304862e9f991d2180823e3d4816a9fb906aa5b4603357845a065a15218c829218b91d21fd90ce1ab837a77093061f58602310abcd4c1cc123008dba1e0a4f2a33ae96390895ea2e46037708d7618b87f61d2a7e6065837a1f58c421548dca180a62a5b392a741b93064a9ac42599460385d997a3d9906e46b93062e692a618095013d4c9e676291d2a2e816a6864d5f0ee83c2bb246c712f848e733419778d819640d86c642e90ca3d48d5e675891a4d4cece18b4f5378d86c643290ba0658c6240d848a99a9ad23d48f4a4d48ec625f9372883a985357de361b190ca0659036122a66a6b48d5e4e38f1e48a9e366b4848a06590361b18d5e43290ba3188ede35d8dc28538b8a4e493965b396ca406a7e54e5dce6a33a35d4e4de3606590361b190ca6b4a66a1228d5e4e38c62370a29e8538a96072a9a14e3cc629d2a5828748efd357c62e357a66a04aa29e0bb4d5f1b190ca42e9e3606590364dc46c778d81963189036122a66a6b48dbe668937e1b18d5e3efa0be454ada1357e66a78d819640d8dbe25b849a9ec8a8339d86811b1e66a78d819640d8dbe25b849a9208d5266893821229ad28838a82b68a22e82f86c52a0de36065a66a40d8dbe25b849a3ef86c79ec8e762a0419778da66a35793821b1848a6b487f6065a20e2e0907e40baaaa4dfd3828539e1a36e902e8744d5f78d86c699a817e366897e43190ba1229ad24df86521918d5e883537f4dd85911cbc65217d85911b1d37e194937e122a66a6b49e361fd86461b190ba4318e961cb8efe1328686072845278895751cbc16a366872d1b1e66a01f990278d9ad2122938a25e9cd64df86c68ceaa92132472f357872d4e2d38236f902e92e537f4dfa1d54e0d03e25f8dbd4dfe66a4ddc5d217ba1ca17d53732468ecd1e1c6ae0c0997a054951e85d878653b45b716da1d5208e7d22b285f687546772089bd9065c5f619d418f063985e06598b14dbcc8aa685367547859e5b252174859c35281c276173469b4d9869a28198154dac0c658953671a6947919dc65219d40371208c0630780354d8cada2b880d1394dd123949d154d6c17e05c897e04aa09a40b9e194d5cc6a8e852274899d39243c8fa16484ca3078efe2435353))) (q (q (ReplayFast.packedGroup 6 0x92f82ca36c92229b4932a0c981be3b485ca0de82fe43a50ef36a802d07ce33e07c50e30478199321d4fe031964918fc1ce546439b18f8c860318399424ce9697a506f009802a8684edb06e8d6d1a7d1de3b8869e3b68c9a1d04feb30690a13f3c2662e14ee78928a16215477f110877d375c1ce3b94813375971e18f88110e6d77e0e697393e4ca56686a97d075c59207549af26b84c612fa04526bdd461309d1d1a6c69a07389ad3d5cf5612e84c27a24f5780f84b27ab44e32ed84e13d3de0a7704f3f1c386ad39ed14235b4dd763781ce5ca4d73354900d033c0ce032a3caaa84d5f16285860ca4c4710fa8a92dbc6ae59089f258f47971e584c212c9ea52bad05641391d64364ae739e906d2b4dda27638a7e7554a8b020a501190c1f6190859128bd02a40348f387f945d18ac11618a8591103dee27cd9d9a103a031239cb068d4487f2f1ae4a3069091218cb2e3f3aa2232f48332d68d711e4c07e8838bb6ba6478f04ba4c61cb460f020860d1c4c646164463f3cf98dd042e032042a01117fc6a61339f7107dc1f6777457b1c484be74642ff3598d4e78d428f505828e5068336511428f51180c650540fb02b803d023c56251840130a380fa0048c7629ca31684888e618d8d1e21887923d384c202340fb0bf85fe2b98ad223c80120248a6a9478c762db8a7229d8aea2d5a12215e80fa10f886205d9dbe20ca0de263874236a878d17fcae62b482fe23c828e0048a6a9478c762db8a722ba8b563d28fde848857a10f886276f8832263874243c8cb10bfc28e0bf863e0048a6a947896225785fd0bfe316004428f0a3887e0bf801229aa51e8c5a12218c857a4ab80128c59dbe17fdab217f8a890bfc87e0bf8a6a004a51e2b98aea2b4895e23ca122218843e69eaa5644d8cb121fc87e239c012848886233e9a7921fca760bf80120248aea2bb9a8e4aba902848a0ae95b91c2902486329a800e4ab885e375457b2b98ad2292aaed0bfca7629c85ce0a3c0128c5864a024828d023c012848809229aa51e31d8a7229d8aea2b49b566d192ae6ac9aa2258812e00fa5f221f8d1e11087926bf919643b40676ac85fe6a54013004808a0a34057110a8fd004cc460bf86360238056003857a4aa90e20d9a90a123a8ee10f9ac26d89b726d09ab66bc8066202825e0488012471457b37780570238c4601582fe31c8a2e2b98aea2b48f562a284c26a89a7aa3ba8ea238843e9ca8cb1023cc460158a2e2b98ad223b88e60238f562a2857a17fc4c26a8457b3a6a7f1023cc460bf8ad22b988e623b805631c8a2e2189a964ab9baa00b808e3a685fe11088be154abc656342ff15e82fe3d5800e1239b9115ec2fe3d5800e15e848e6d8457b0bf88922dd8a6a2bb8f926b088de86f806647e910a15e8d5e08d831a3ebc1b69ff457b29a8ae62b4944215e88e66da90e20839ab515eca6a5108f560208a2e22492ae9408582159857a31a802e9ca9ab664880de1548eea69d4f930bf88623d5ca2e9fa42ff31182fe3e48f560159aa53e4ca8a29a97ca1bf97a90bfcc460bf8f5629a96b53d5c05669f8a7e6a74c4729a8c464598f5601d89ce9928e7d0bfdaca6a982fe6e44f572b48ae623b8c5e4598c4628b8a7229aa2f63758d1e348800e3d5a7f239fc5e25ad4c4728b8ae62b4a15e8558c5e31188ed2ffcc5e8554a2f3578a4628b8b6e2b98aea2d58ad239f899231a8f9223ba8ea375843e0039a7a356a5ea1e3ccb22ff878e39085321fd4f9331a8dd60039a7a33ea1653d3db7e6e28e5a1ab4e7f357896e2929dbe4ab4ddf0038dd7124848e6a54d5f2b98ad22398cf7a3b88e12ffcb762dc8b6e2bb8b56205a7fe292a2860c681ae39f47131c49d191e9ca6aa95986e2ffa329184cd7a61b405f0178e9e3a58e8212484be0b09f321e99f390aac4920aa46074d386061849c8d33cc49212f9f29278d29e99a4997736848e743493f24f848e7438e62745493f7388e6273646c71b19315249d8460319a651c4c4b26a14393398a025045c72e24d826a17b859100bc39236f811600b87123a7aa5684c801a04e8286243c24e18b47a724992e11c4c02e35683923708c6a0459cb51a4d9ae5b24393201802e356a33e36e8c529fc9b0a04590c272b839219d850f8c083af1eaaa550e4cc5235683731fd879eab1ad150d8c4b2729402f243a33e00b42c38529f2d058c9961c687461c4402f24388063a78e960eb8c6a67583720458d761fd874a20190ca950802e0b0850e05881ca14387f61249f0e7cc9f3a10c8392b5c939e22f84fa87e9eb9058c1620d8450f1fd934e7439d16732843213b939e0e4dbda152862d0b0c7f61d28806432a54284f82c20d887a60e4816305886f10e4d34e7429d0e741822e10c889a55d8802533436360d97ae60c983a600a9e2a8642c3054950605481ca1d282c24e783921598b9e24f951e0d894650e4c256b3a9bbe81f850d0b0cb9265ea17666b8fea0d88cf500bc806432a54217e825601da8ea0e4854a) (ReplayFast.packedGroup 6 0xb8d9a3a090ba25b897e246848a1268642191aa86883a1d207c85aa06c82662f881523b4ab9a547915228c42974cca702164864223e807eb34938d09dc64e2f341db42e81f1064c1b62a781923d7830e05494dd058c01e00ba11a272a5ea40f902e40d81da2578276058a64909dc64a84ca7d2050861e2a841db9c5824d017ce963a0aaf248a401f017827601e801e020812a00f802e19b82ee063d13e008405f007807a00b83f649a897e516897a255a702a428c6a0a585b2861805e06d800e4df8b8685390ba43191f1017e18600b897e516896e25e8bda2be805e00983be072866e474845a3a5839d017cafa2f58bde48b81da0e181b6072805e21c818e21243876b19aba4399b6d0a5c01e01e802e0fd926a25f945a25e8c6a06da18600383864df90ba0a543872f68295003c00e12388dd0a5c07a00b83f6007a18649a897e516896e2558082a428c6a0f382963e690c2432879a2bd86ae862a1de35486aa18783863f6859e11084a2154830295f44a315a95a10f3c02e007896e255807a31a8bd60f3ac262758e824d643cf020a27295f8022997aec90a5c07a00b83f6007a18649a897e51681b625b897a020a90a0a5812689ca57e00887f6a17845a3a586ae4338e5640b87d631092fa6b193961238e666c84297007a186007807a00b83f649a897e51681b625b897aa4283ce008816a12890c640b8d9e12b825210f810647492fa1f59ac6154848e0a59b2112bc02e007897a01e926a0fd8c6a446ac224df9ac66189b15128c07a00b80224dc43cf0f390ce3a082f90f3c01e01e8c6a431862e2f7ac224df42fb18b87f6171939d017c05e1238ad1017dd6e75d8a7e754401f1fd805e01e802e0fd801e40f926a058a64a42b874a367902e43083ae470879eb08986e2f281b624389e62579ac69f982fa53e951285d8b8e46b4163006a1322ce405f007903e01e802e0fd8b3a992805e05889e206d405f00b801e43186ae3779a9240b895e467827600e84ad007c07a00b83f60078632017897284884a243283ce862a33a97a8d526a48dde28185bd128c07a017802e25c84a2862a33a97a8d526a48dde16f8276aa485cd128c7f601e805e8488e821288a723b585ba84d854a18183ae18b460700b89726a4862e16f86064e745bb1288ed600785ba29c807a00b83f618c805e1fd8e8242e895e25389728b58bca187986e12b939e00886070c585c717e88bd12bc2ee04d890d128c07a00b83f60078632017a1221fd8e963a0895e253922a38184ae8b5a2d210f825612844af01ea12284d854a128c62e1eaad8eb498d6d0f3edde878a1350cfca5a0a3405f01e802e007816218c83f631a81b612b8d5a97a805e1d08e820cf8d5a1e7aa560f3854d0cfc5ce00ca131058cbb688e405f8ce8e9e43290ba00b8d7684c813a4658b8a2ed81b61fd874a0eb824e1a4833e0588ef2406948e2a7401f01e802e0fda316aaba78a99283ea006801e8ce859284c9a9a181805e33c401f00b807a0fda64ab88801eaaba3161718b2699280769e29092969933d0fde1523b2863640daca28c5876501ec07a128a66a7278d5a40d802e318a4824c390ca3a79d7a0fd8bb6465a131128c07a3b284a240d87f66b7a18606587b2b638d724be44a31fd9e3604b91a66ba807a3b29c6a86d91c2b618d6aa40a1e6a598ac2173a29e35989063018b8620e858e2ed8f4a3ef90ca3cf43f7ae38d5a00b8bb629a897a253895e6a28b8640b8ed61e9971101ed13600b83f62ed8a6a46c807a0658d5a128a2be2b591aa3b5986d128eb8e25e894e2579a8a2e1862e8d19f9101ec02e2ed807aae383ae0c8831ea8791422b888468af407b2f7802e8b38bb629a891a99a895625e896e516a2be126a1ca01fad6a0a184a21fd8c163078ed61ec939e187a09a1e48316322807a0948e4ab4480f222f8d327909e2239d957a07c86ad0fdd13647787f64dda18606583f647585ba47eeb9a19451df46c913699a87f684c83ae20851d7574859e53c51b344d90c2432a33a1fd83f60658d5a46a43f71e883f546ac7f61e783f5465c12e922516710ba1b144dde36727933a71a8c1ea3383f543cce363aa50eb0208db295f50731218e4646c4ff354894ee542867a2ac4f933fcad3916fd19e16f441f70e841e6f94ed32c79519242c90a8634e1f03197c90b1c2c6b3380212f0ecd26c082cd172c09e22980524b380e215a907243d413f027a226b8940432f080420de913e04f85c92f0c1ba387404346a82fe3b483468ce99a28b190ea010845203c80fe06f8bc13b4d0b23809265387c5ca1f0a4668aca4be38792361328c0a36d8e3378d8d0b9eb9c9d172cf760df837a44f91aa17287c28ac8e320b187fa48da9e6b768a566868f9267ba0212f0e44a1ef82ca2eb45cb86691aa0de913e0b187fa36c91aa0de8f762f7908a423a2366e78bc292e9ce904fc5ca3dd8bde06b81a2999a0c2342837a0b1803e36c91aa29d82e6422908e88d813d342cd0a11345cb1efa4fa)) (q (ReplayFast.packedGroup 6 0xa3f810e3008c0605887aa1ec87a20c683da2b88b022c18fda0b7957a85a89d100ac1b600b801e7709e36020818e00aa3160cc9cd6058a7e500ac02e2ed801e78d81b67708082063816a00a810ea3b80f205892429f9402b06d82da00b8bb60079e367708082063816a043802a9f990b643090ca490a34a1e1402b0079e3606d9dc2020818e1fd810e0df874a0b68252062802e8b38bb605a891a4ab8f9a07681621a08d2632586a291481f225480be8b5864a2b58b0e00a803e22381ea16c861e1eb8fe60bc95125a696665b396261c58dce66742f398b997a196a1764bda49a2e6930a539914e53d402b0079e367708082063816a4ab802a8d282f20bba3a50bcd07e38b87d502fc37e3498c9211086323228a8e37aa34a02fa642ab241f30079e363e6891a06d81da00ba2ce05886a2770808206386821fd810e2ed816a2ab81d232290568d2869207c8d82a5b42db00b8bb60079e3606d9dc2020818e05a896208d8aa27358aae9f98c8a4d8810e1108163058906a2d086b506dc02e0079dc205fa2ce0079dc2762862e0079e367708842847813204a817e2ed808295f92ae2f79fbe1ea87b24e7831a2b88aa234b896237181b615aa77506dd0c60bea0f24b9402f00787f600b939e06d85660a341b706d9dc278d808206382f100bc02e1fd81b60079e36770862e05882da1a490c2431a7e61a08efa15aa1d648f837e0bc8bbe4158b7a35e83ba0c0845aaac823e17043030ee8c8e33e855284d823626042f30589e36770a2e294784ce130848e7d68a7e77542db058874a06d9e367708ef29f990b6432868209da2e29478152133427706d8ba240483020bc997a85d8dcaadfa25ab7e41930548691058ec3e130848e7de402f0079e3606d802e1fd9dc26ea8c02a3f810e1ea87a20f6816270080828b8818e87b416389c8d6eae6410f7709e36a3f9bda04381627f4843280c41631a9848e10c9f19054c746303410f13084967cc84327c3402f0079e36770a8fe848808217f87f600b928a060818e6f6843276c91da1259fe500bddc278d80820e0864a6ea8c0aa3f8032a9ead8e29b9bd9007c19204387f600ba1329f483ae3568152007862e05886429208275064c7f600b83ae84c810e05490c240d862e058882100bc7f6054802e99a81920b690c242b90c69f986ae4e789260088b9e1d895190b6c192054a66a1fd810e00b891a35d82da0c390ba43280063b3430f35d82da99a802e1e682de42d80221a482f31ab83021e1997a167a48e140ac2e54242dfa7ea7e50b6c1b618b93661ec87a24e78ba217e8b9e3fb90224b7856689e8a9e8458ab9064c15299a87f61d2810e00b8d763e682da1ec939e008856a159a77643181910b6c2de05487f604382da18b8f9a06d802e24681da1a4ada227142db99a8c6a0b6801e00b903e42b902e36790362ce9a9a9928f9e19281b29f4869e1f542df3e681521fd82da3779a9299a810e00b891a00787ae1ea935218b903e40b90362ce9a9a9928f9e19281b29f4a8eeb478a3a09542db4d384be8b0429785c80b2116410f0b6802e2ed81520438d5a84682960b78db666897128b192ca3fd850e0dc86750b7c1520a59a8a00b810e2ed8a6a40b986d0a5c02e04382da2ed8a6a054816297a862e40b8bde61b410f0b6815200ba66a31a810e99284e2b888b2a40daa8236d410f00b815299a9a920b6801e0b7868218b810e095824ea3b807602b81b20a5879a0aa429740b9036192888e2428c89043c02e054a66a0b7862e0b6868231a8bb60078d76279895e2928a362a88ade2caa7e60cb90ae40b8d9e40d83d6776ab5e2ce87f60a487421d2810e1e08cb6a3b91ba0a5830e0bca1750cbc68299a879a4d282aa06c42df0cb82db054802e24690ba43290c63a58e9e3a082da99a93520088b9e17e82deb5a83360a187f6965833e1198eea525433701d837a236a1ed0b7e66a99292920a342db00b891a14393510aac93e1248e6212f9f3906cc2aa265415306c832e054403b00e86ad054c1b2861802e255897e25e814e007819618b86829c0816a1fd874a05490c242b902e40d864a09fad1e1878aa206dab9a29da3660b782da85d83360e395090b6d5120b68ba658996ce1c5a20252842df06da7e60e1951262098c20b78ba61c58f86926438706d997a85d859e2e3a05a46b42f33d98ae60bc98590c3e62a63098ae1bb98b227f92a50a5c68212886820cd856a53b415300b862e05aa186065a90a9c081b21a0896e25f86921e6830e42d8f9a1e183028d2ac2e65e8152490a48e0a5430f06ca186065879a862a33a1fd802e18b816a9c0868225b897e25e801e43387ae07c86aab47a5da2a88ada2c3ac1a1a484a265e81520a5c50254241f31a4874a18b891a07c84a265e8a022f88152287ab8a41841f31a481f262095a26fe970507cca020548a1e5c0ac0e5be41b300b891a42e90ca43193521fd8e82431a18600b81b2020818e95f82f906cc01e86190ca4318bde1e882961d28306) (ReplayFast.packedGroup 6 0xe818e4d0801e727803a01ea8ea301818e00a84a6120418f01e801e00a818e727803a01d81b66f6a8ea301848204e921e0938a523c141b70a1a929063c07a00e802a007823e1fd9c6a3018d66a3aa25206387aa4ce418f246818e42e90ca4319351063cc121a0870eaae8fbe0d281b501ec03a00a801e1f687f601ea8ee10f81da1ea852e14c818e07a81ca08f8eaa1a041cb00ea8ee00787da07241eb1c3823e072418f1fd818e076c03a01e843ea3b81d9072c1ea13184c27439cba71f8e6e07241db00a801e1f6a902866acfe07681eb07a821e12f810e7b8a0329289d9907adc827309d3e74d820a398a4a1076c7da13184c27439cba71f8e52072c20a928407b00a933a00a87f60079c9e71a8c1200e806e04b87aa148845201e8fbe05c8182041891a9f981da82f407b1fd87aa01e864617ba1d506dc07a19185b500ec02a00e81b6072802a00e9339072e2ae1fd41b706d802a00ead724ce41b76f6801e00e916e4598193130841a797403b00a87f6064803a470824100ec19200e87f61d2802a71a80823018c120e2845a06d87ae14b87aa0948ea286781ca292896a1a08d263e690c23f2869234a8275072e7ea00a41b7a408029064c02a76f819206ac94a0a3419300a91c21fd418f1ea862d039c4c212f9bd100ec7f600a91c200e824200a87f618b85221e88476532847900ec02a1fd8522a40402f78d9dc26eaa8fe31c816100ac01e78d802a7709e0a1fda15218d808200b939e913803a03981521309115054c12695f81ae00f40e70079e36770802a7828636854802e91387f64e787a21ec87aa0208f262aa8ab23db819254485660a3818e9218182541813219eaada542403b0079e36770802a7828636854802e91387f64e787a21ec8c726ea83ea020803a039843e3c98aaa2ac8f6e05481930318545054d4fa11986da7759c2e7c09d7217781fe012809a44b910203640e7770845a89c911605482f653e84667af84f675c403b1108ab200e80bf4da94f900ec4661b69f021979ebd00bc01e7709e3600a8c726ea83ea78285d285486363b792ae00b8cb6110a8ee3efa7e618b81ee00e80be05480e61239f01054c48e77540e718b81ee0bd825e53995122f481ca2c794f60ac8f6a3e992d203992161979c11039c04a0a2912e44080da03a886e0279afa44e40bf7f49e067e79ee271596ae012809e142403b18b8fbe9f9808200e8682360869240a903a13084963968e726c39f2e7cea4ba29286a100ed0c60768d8e1a4402f0079dc278d802a31c9baa7828ede18b803a02f80e61a090ba43290c64dc802d039c4c2030ce7239ba01d02fc03a18b80e60079e3600a9dc278287f631c9baa4ab823e11680be05480c22938a361a08d821a490c242b902a3c68b32064858e9708f9603298f9064ce6e6dd40c30079dc24ab9e3600a80e618b803a02f8c726ea9e0a3b78082030802e4329b5d030d0c640a903a2958bd692e40bf08f80822928a5294780c26d7403b18b80e60079e3600a9dc278287f631c9baa3b780824ab803aaac810602f8a4a294a4869478682030869200b90b607a81ca969839d030c18204c812a40a903a187a4ba2bc88ed02fc01e78d802a7708c726ea81061fd80825a58252060a85e030853a246a42eb03a7e6422a44a0768e2d00ec62e039801e78d802a7709e0a1fda152020a55202f8192049a47aa178f2614e891a6ed8b622ef827a00e90b61f541930079e3600aa1527709e0a31c9baa039862e02f843e95481ee0fa8636054a0327cd9e067e79d9a8049c560d9804a097812220288a602692d5054c6a6054869243090c69f986821448cc2167966502fddc278d8c726ea87da116a27208fa96e02f86a606490c62a040e70079e3600a9dc278287f631c9baa3b78f363d0802e246803a18b40bf80c9d9a7b8822e4c8403b1a48ece42e908a1a08152360810d00bc6921fd874a05fa7e600b90ba07688022e48d8e406a17500bc6921fd801e1a090ce6d78152422810d00ac01e7709e36020802e00a818200ea3166c0833244c8162039a7e500ec0be1fd801e7709e36020802a06081328a781b600b837e07ca8ee5a58ea286782d200e81a90b4e36a2ee8ffe38e8a6506ac1f20079dc278d808200a818206da8ee5a58ea202f837e1fd81328a7a48600b92ae1a482daaa490ce0b48bda421908a23081aaab242db770a19e3a89e36a3b84420df808291e90b62ca85d63488aa229582822d7a5660548742445883238895a207287d507cc0be1fd801e770802a8a7a48606d802e05880e69f990c24328b2a4b68fda1a486826d78afe07a845aaac823e3d4a96d07acbf6054810f80c8e6280f40e7007816202f87f61d29dc278d808200a818204c812a91ea48606d802e1ea87b21e8939e0c68ae22c08b063f68926039845aab6a44a22f86be03194fa6078f9260140e7020a47a060843e041823e445a13ea2e86beba58b4603180e502fc7f60079dc278d808200a818204c812a91e81b66ea83d6)))) (q (q (q (ReplayFast.packedGroup 6 0x80c8eb6007882a038c4327f4406b01283c639381ee7b8806a71580e2804a7f680c813e3aa83d208c9d9a928a1221f89e362c49ffd0f4c0e2804804a086e122727413f08fa83672740e37b880e280c806a715813e766823208e90f2770413f1018c3631f806a7158e4e07b80a213d91c6928917e46087da449924a335889a808823e744a8ca43840e37b8806a71583c60389e368949c9d038dee201aa8ee71540930ff9fd101ac40a01283c6024806a22480e2804a13e78d9c9e8f0a509038ce4e07b92ce227a0320f3a021024c052013a0128489e8501ac09e0128e4e07b80e2442924a01aa0324b383fa104813e8049e8630c80928109b26b3d406b07ba0463a28f0280f404b01287c601a41db8949e35012c04a076a031012c21a715804a7709d120fa83c607b8d1e110a13e7b8a0120f3a022092889e9998c6e80f94a643d43cf3a8a045076c21a715804a77083c632d845a3369d9a0928a52811a13e07683d9086c04a7708e4e07b843e1129ee280c87c69289d9a999823a3aa404b39381ee086a0320129c5608c843e7669ee21f1a4a1012c21a80c8e4e07b804a80492ce0f59ee1012c7c608683c639381ee84f88922948eaa0f3a0320faa4a27b8a22a7cd83d213a804a1659e06466a1524a1816233743d7086a0320fd82368119d9a3a483d50fdc052086a03222987c60fa8e4e07b8eaa88a9f360f483cf0f39d990f4c4ea0f4421b0fa83c607b8d1ea3b84428439c567b8a01202780528118e8a3a8a03e808821a227a22501ac06a80c9e36727812e0f1a25206083ce71584560219d9a88a83db80483d705ea03d01ade367279e860fa83c639381ee3418d1e942a01201aa25271583ce766a0463a28ea280fa022141889e0f4c596a1280dd0f3c3c60f39dc278d808291e43cf0fa83c639381ee999a03e3369ee27959c56894823a727844a43c43cb3369ee10f1c1ee6df9b86293a04680883c67a183ca71583d20f3838e78d83d63a283da34787c6a32a24a37c889e27ea0126268976b0b81850f6c3c67a183ca715841a0e3880e0f4c3c60f283d10f5c04e8088e4e80c8eaa22a8c3a104a22a7b843d32939e3670382510f2c3c67a18a4e8088e4e0f283ce05aa27278d9d9a938a3be71aa902148a03e34f9ee20fb93b50f3c3c672743cb0f283c67a1838e203841686c43cb0f180f2727922e89c8d6e0ef43c700183bf0e3a7fd0ebc3fe198a2a50e7c076311843e30083890e3c01e81143871488185033c0ce9ed432f0078805065e152017a66a35681969209cb63a78c62370a4f69f48a9a2a591950a9e1060934197854805e99a857a6a29032410986d033c4b212f9ca9017e152318807e01780ce40c90420659b0a36e80ca3569ad292e429304b812a6b4848a87441970338d9e40da15271a9e45033c05e01fa1528618dbe920ad9e6b4848a126897a25f8d521dca09a099803e791848a6b4801e0cb8fb23f08fbe78c80b29ec84321178e765cb40cb29c848a3568741017c05e854a195017c05e40da1528619ad2122838e0a983863188dc225e8e963a7a58a75e8a920338c6240d838e370801e03240cf0a4848a6b4807e48b80ce32b8caa238a512aa882ca0658339033c452788a1ed017d036861a1526b4848a0e382a60e1805e42caa85017cc1640d8c620e38dc225f807e874a09a099801e00f80ca3ec8fc201783c603340cb2228c1640d8c6275e90d22a48c1a2c280ca017438f40d8d52366843a6ec42a70079036861a1523188dc2255848a25f9ad21d08ec62e1a20e82682a6434838e0998e823a58e9e01f87fab4781521da88be95783da7888d110e3c736b4742a701f874232f8ec63c38fce0a943873048386675897e3058c123a0a152861848a6b4aa4296282920e3807e931a8c64ae438f049a09a155907e40343873058c62370897e2558e9e854a1861229ad201f8fb642c838628ba09a2e1826600f43870f4805d0e0db4e863437307397e21bfa01a80b85625d289fa57397f90d9cdaa020818204a90ee6d3817ea428da20048d1e99c8106294a7de7d2a1da21e8d790d2c6fe073a02e1588a0a81f95ce5cf433f99982510cdd0d279143334359e450cbd0de79140a71fc80a50c3d0ca20542fb0be9c9d0c0c5ee1c442fb1e39e350bccc4a17342d734682d6a3f872e04582f23ee9aea78d91a6ae6812e7e48d1aa3f872e01f811600f82fa164906e17b42fb04b807e8859cd62eda3a60bb80360f281850bcc2d6346a8fe0bca2324448f7e0bdc4ca18a42f30b58d1aa3f872e045ab990b5dc9e33f8d1a091c38a02282468bd82d68488e7d091cd22091a13639f42473178b2a09182d64af42df36c9fbd0b6da0267c89ee59f42d31ce841d0ace51a29840fb01b812603e42879b4a055085c72a085877909eed228218e5a820427713f830a1f8985507fe11a8c58d9279d899107ccc62b2341eb4f881ce81f41db999a4c1072cf0a58041b742a9049063cda6478407b1418c2d00ec30a628402b8468df9007c02a) (ReplayFast.packedGroup 6 0x3e888660b882ba48c913a462930a136a74e07e8595012c04a087820a744a272766404b011800a23c404700e813e7159fd210ca8ee80c403b7a18046012804e00e9c5602b9c9e0fa8112109a031013c0467279e36002804e149852e7b89ffe1f8a2727158226795a0460078d5d013c046b3f9e35012de867f48416011804a7159fd201a80ae7a1800a0139e060189e36015805a0d78c4e80488d693b405b0129c5601184467b8813a7a19e06018806a808800a456916245d912e45585167ff852eab0805a03e9c9d016c306781825a0a281ce031822e0d640577a1804e7818062011804a7159fd201a80ae8088dca002a0328298c3a31ead4a45a924a3358892226a4ee804404f7f4804e80c80564569e360129c5601c804601a80ae11181767b8825a09a9f9e19783a645c805a468a8b1015c04e80c804a71580467f4806a808917678d84467b8805639981d5015c0727f48046015863a1b29f9d015c0ae24d8055013c0460129c567f4806a8089e8632d8c3a31e8e5e016916a4928cd233586b6013a041016de860d7805a89c9d1101ac0ae7a19a161829e0601c826a015c17603e849d013c89222686ea804404b0119e360f280467279e86106a02208a804e0028f02227a012021a57d011dd9a0119c56080800a0a34047727806e0028de100ec4227f4400b0119d9a00e800a80f8506811801e1f1958d00ec00a80f8046766803a7a19e3672783c6399810e808a04608f801e715841a01280567b885227ff87e20c2984ab808e2623d405700e9e86727800a80f83c6399a02208f9c5601381ee09b404b00e9e8600283c60439c9e80f8e66808a19e8048c4e08f9c561068046766809a07b844e7a1804e0ec9fd203690fa457835e7ac9a16182a096781403b00e9ee2024804676680a2002a03ea16917e441804a399810e01aa8fea3b805501ae02207b844a7158056867a01201480d9015c046090404b0119d9a002a03ea169176464850607b87c6165403b00e83c6002804a043a0461df84423178fbe091403b015a032038800a015810e80c8046766a03e141804a07b806a03a9c5605ea01284fa12225883b28089fd258088aa00e40eb012823e10fa02263aa122226a01101ac00a015810e80ca03e0119d9a012a0fe01aa12263ba012268817a808823e715406b224800a043a0320119d9a80f850601281ee04183b27159fd2580803b24786bab468595002c04a6df9b860029ee201a803a343844214aa8fe770403b80c806a0029ee23298046766804a0e89dc203a823e31187e6808a046b80853e39d801e7ff87e200e40eb01a804a0029ee20e89dc202080467669f3604884ea07b9b7a6e09c56094809a10d819e09d853e7ff88f61f8830a066911e44890fe455a046007989a61283b27f49872199866a03a83560d688ae2258b9aafe427701a804a0029ee20e89f367158046094819e77080827668e42811801e4229ffe23d8275067c4360119d9a026812213a81ee2668a3e28d819e84f911e80490fe014910d0e8cca614a88d297887e6aba406b0029ee278d9c9e04b82fe14a8485002c06a00284020fb9c56a3b9e85002c06a0029c56a3b8e31002c06a0119d9a02881ee0358252090a19e8048052036806a01180d60948242867a0123238e320119d9a02884f643d91760e8865644091ca43e91ee03583960128bfea3f85d27f487c6197800a1b49f9e7818f9a850a10a405a041037cc564c3400b1748c5e100804676684f6028804a85486328109f9e19783a245c917a45f91a24729106b8b86ce0028f9a9f680dd01ae03201a9dc278d83be08f9c5680c84060e581ee172a012116a1210efc046766804a07b83cd01ac046766a03201281ee01a9c560ef823e0f3e0224c88e7660643bf0119d9a471917e44984f6028804a07b9d1204791ea066899a0c29ffe14c8e42422a04501ac0d60118242094812e10181ee172a012258a475011c06a08d9dc2999806a08e9c5608d9d120119dc2727804a07b9b7e6e1a03e0f1810e0ef826e7b843bf1498d0d09bc40202784fa534406b811801e808804a48e83ce0f4a022012a046007923a39da0323168e6680f8c8e6df9b862359696095808601a83d625490da437a13a0b7908237b88ba09b82ed01ae022811801e012806a0ef43d30f4a0220f18e7680c8e6680f8c8e811801e0129b7e0f590da437a13a41e9ffe1f8a8ca0f681be83e9dc243a9e350f6c6de3b99ba2b9f43d734885427f487c67b883fe20443d380883c6811801e01283cf26981be0ef43c7811804a02dc01e48e406b06f9b1e0738b6d012c0b6715806a80c84367f4804a811801e1fc956901ac0b6715806a0128c9a81183c6a279fd210b83ce85681ba0079fe22fa43cf02d83ce094402f00f812e00b43c70f380b64bb806904fc42e7f440b701a80b6012813e294823eba09c9d04fc13e3aa83c6a3b9c9d0f1c13e3aa83c6076e8ee076413f01a80b6012a876a35853e14a8e127ff9dc278d808208f87b61f8a8ee)) (q (ReplayFast.packedGroup 6 0x83411f0cb90d677099a2377811e25987fa08382c21efa44e0a5803e052a81e1a69239047ddc26688dde786820e1efa44e0ba829600f407b0cb9b4e067807a08aa5ea047422b0cb807a0679b4e0919036047c066061407b0cb819e091903a437a5ea3ef832e866acfe1fe800a04784c639b9c7e01e9d15067c32e09181fe31c83ea137822a40e90de435a5ea3e68fbe3c4905e46d87fa002811e491819d08ac32e09181fe08a837a6d38c7209790de435a5ea3ec8fbe019a2968469236264898e0e1885a2338459097c32e09181fe08a837a6d38c7240d902a019a11a2e18992263814221688ca233845a0ed803e0b9a7fd091c32e6d38c7273a89aeb238bbe40c834d08ac32e3cd8f424379cea97a89ad07fc32e854a316273801a08a82462ed935e09681fe437425b84c89ad091e1528c5822a0918bbe273801a1b9a1528c5822a0918bbe07fd03607f4247273801a3d6848108ac73e77090368ce8766b22421f0cb8b35083c32e9ff420b0658301081c8a2078e7861309eb5077c11a49841d73f48fde3de8cbd067c4c6745406312f8061066c4967c3417b0028e6e04741773608009044c48e044411f1319d0d044c4c27c6410f2ef8d7a0438f1a413410f35e886a8e0401f0cb801e0438f2a24da66a0079e36043897aa098f2a47e410f78d8dae044801e2059e4640d902e047a66a25b897a05b816a043817623a80f600f4177007811278d8dae791903640ba66a043881625b8176126922e84989a620681ce11b410f6b78a76043937d05dc96e12681660aba181059c9a648e413f67680c65ef412307380c667d411f78d9e4640b903620581120079ade99a848a0a4a1d2043922e0478d36ac091d2338411f40d902e043a2ceae68ac9043dade09992fa193410b2408881007c01e04486ad007de4699a9e36007816e393810e36b903640b9ad2122810a4df411b99a896e78d411336a9e35007c01e205410f6b587ba007c01e791410b042829a17d410b4be826613540fb9b48f2623d40eb1d48759038d4d651880c640740a31a18641026d3466b59335024c092227848e70c408f0238092226848e7dd40931239f5d023c48e7da407335e8bc6434406b49b83e5016c75e07380c63ae94d61dda1ad015ce1237d805696f8e1201690ba3a4908a015a5e25238e12978806271f9cf201a9d01018c4c60024057016908a3a490ba384800a015849675a899e0189f2d01ac4fe1f794b1015ce0e3849dc20168e8a00e8082497805601a8459016ce1226ba5e24194057384803a01590ba26ba90641940573838e12015805a150806a01c843624a407301c84027ba8e8a7b740737178e8a714405b0158e02384803a0168e8a3a4908a01c808e518856e0ca408f101816608287e67574073765a01e7fe806308384fe1f894b1016c0563808e1200e9da601c805a80e8e8e80b820e518405b10d840671787e67ba405738480560189da6016807338484f613a9eea47d9f41018ce0e3848542078806a7ba9c5e01887be9999f4208986fa5264063384a00613c98c9015ce0e3808e1200e8e92422806215081e201a8072a4198ca6ff8b3e767805501cc06a0788a5a2cf406b02b9a360779dc1018c8f25238166a4187e64458582631405b0829499015c22a7b6403b7278ef67279e3604b803a4699f9286e80565c88e1204b9f92ac58bda15690a22b78b0619baad1015ce1278d9c9e04b9f92ac5a7e20be803a2f698fe14ba38e4288ade11aaa7e153403b2f69c9e3cb8e1200e9e3604b8056149852e8e382fa7e48ec24288ade0168d0611a8f49016e27211540573cb9e36384905e00280561488f5601684ba756405b0fa8e4e01684ba789405b0288519015cf2e38480564b19099015d0ba3cb8e1201590a22e083220ce405742e88e500ed0b2915400b811801e1f1803a0028329013c08e38f404b04780a213dae2a471403b012803a80f804e9999e35013c03a80fa6660ea800a00ea03e8118e922979dc22589ec27b881264169ffe7cd84e626f891a013810a715828603e404f0ea803a80f811a0899c55012c20a766404713e87de0eb403b00e832e715822600287c60ca403b0e3803a0129dc2011800a01da57d011c04a00e800a0118eea7b840477669f3613b8d4a011803a3729b7a6e08396320acee028855245c917a460a8ee468918649291e680c810e11ca0ca7f48de626a8e6a417a0428548f4e8449e061749f9e1b5865e09786e21f485ae0c18bee3af82ba081840e2c8a58e926404b118803a01d8dcaa3ba0320438c7a012843e7f49ee20139d9a015a04239a927e45d94aa4709ffd015c03a01d8462a3ba0327f4843e7b8804e766813a02b817613e8c7a002a1522739e0617486367e7a44e188865e186a05645c918214b899a46891e67ffa0a22fc836a1f7878a61c404f13e8c7a011803a0db9b7a6e091c6028917245e918245d91a249291e64648e6a810a1522739e0617486367e7865e097836a16b8bee2fe8ebe6b3a8664ac8de6) (ReplayFast.packedGroup 6 0x3ad8eaa01ca0f23288e0a327aea23b8907a11f80bd0abdf920ab42bb3468eaa83c920e3cd8cbe9548ca29cf42b7346920d0abc32e33b8072419429f0588039098c97a09891a609cca6a004a135098c32e25489766d38b8507cc32e07c82ae04f41af0cb9655048c73200240e323a813d02fc32e16887ce267406b0cb8eb63aa90d24228e121d5899d013d562006403b00e9519010e57204f403b0cb8dd5006c2ea00685760a6401b0cb801a052812202f813e00e809a03782ba2c886b201082723ae8f6a9a2a3762ec97cd010c32e00e809a006814a03782ba04880be7a4867e2ac403b0cb81221fe804200e87c201a832e159804d01ac32e038404300e87c2006814a01081ca01a90b2422829d01ac6fa14184f67d0a04a4739ee9010c03a1f0801a05281ca09881ae01082ba0159fde4229fd613b84fa7c3806a7b1404342c80421be946a7d04263006814a7698262760429f0ae80561419fd50a1da523a79a29072c2b60a1403b0cb801a052803a2c08b060af829e07280590a7c01a052a0067f0826342c80560ae41cb38490a24018eee173a73a2f1837e0bd845e1908f4631882760a7403b0cb801a052812202f803a35f82ba0159fc20168e129b4831e2e090a22b78f623e085ce07281ce0be97920b09799072c32e0159fc27e186e27c3805a0c78b6209c8eba1a586725ad85260ed99562eb40570cb918e321403b3418d1a3bb91e23a28e964288f8201582f678d803a7278f4a04b85a696ca6d24db40570de909e0cb805a169899d006c14a04882ca1ef90260ae83020159cee0728019015c32e0ca812205290260c087be0988ace2eaa4ea015876a3a48e8a00283468079ffa0b1a13e80389221f881f10cac32e04f812205290260ae83021ef8cb6333829a00682622b38baa93a80561da8e924ca834668a82c684f401b0cb82ca1ef8b4e3e3ab4e851a4fa16c801a409832a890837e46f81622f187690cac2ca1ef93022d38f8ead3a14693e85b2006a66a37487fe0c8d22a05f43030cb87f90aec32e18f8e29072d302351414b04880be0ba814a1c19e91052c32e04882ea0ae8f9a437aae20cb81220ba82ba3e690de05283020738322580414b0cb81220ba82ba3e682a203590de04f8b2207380be1f08f22801814a1d397925e681ca5e2a80a480a3e9048c32e0488c850c8c5725cc42fb1d382f9048c58604842fb1ae9fc1048c12260642af5de881e38741230cba3d640481220ab8e2a0a180de955855e0a64123b3890aa89d84d2213813e0be8122031a01a0c897ca0c0978d0c8c0c6b38a27642a881e07c97860c0c6ba7f741230be80c602f813e0c081221bf97c90c0e27602f86fe07c41231bf832e0dd90aa0c08dca3808df6383914a0488932412430342aa61e8f588268c1aa362c18f8a2d69ef221f42fb0cb813e02fa27642a84d221382fa5f3977a1c5a0190bec32e134a2763dc90aa073982620786fe80641230cb81225f142eb0cb8c850b0e0aa38487c21cc82ba07382c27c7918e53d874e7f042c306e83520a342bb18fa2fe25180de0ae80420a6a2b215b82b50aec63e25182ba0ab898604f82e21cc82c10b8c1ce54242c32e5a7e24018fe642ca816494a2664088d763088ea50aee2fe929863e3dda736af142b707394ed0abc986073863e547a46607394fa53b82ae15c86ad006d27a00690710abd0b2037a2768ed8f2a94ba972213811e5988e860d2837104fc2ae0cb82b604f99b10adc32e1bd42af07395010a8c32e0ad40570cba21e93a90de1da80550a6c29a07394e90a6c32e204429706e82510a4ce963a680ed0a2c8a674342870cb9926031973909dc06e01d9c9d09cc32e30a97d904fc32e04f426b0cba66a7278d5a15e9a8a2d7826a06184820069cb640b909e434426b72788a299a9c9e42f90b24c7820b0828641097ce9eb674197065a29e99a41973bf85ce0658efe173830236f419736f819619041df028a66a1229ad20bd819619085ce09ca29e48a81de3f08ca9028c0a21a18209077c1de48a425b7279c6a78d41f707d8205091c32e5d4422b14f9ee907dc1f6992801a84c873d07dc73e26ba7ea76f8dfe85740ef8069c5e227a02d037c22a42c8f76164a7a298f8e0237da5323f58d1a0378c3e0a880ee07d422b08a90b2a6a422b0cb8b2a42c85920a89b2a1c29e0d07fdb4a3808df632f419f727819e77041f30cb97c20318f71067c256a3b90f105ec6527359901059c32e6748a162879a21052c32e059411f0cb881501ec32ea3240170cb811e31c807a0e2a8ea0529cea77090364378fbe067801677099a20f79c021e68179067c32e73a90d6770a18a402879a8ce99a20e28016a3aa59a0f89c0205ec32e06c82aa5cb414b0478c7201e838a006825a047807a848814a2ef903679b414b0cb811e31c807aa3a90de97a8fbe0cb87fa236817a5cb411f72da66a727903607c407b0cba15231c81fe6d386360de824601e9dc240da4821e690de435900a3ec8fbe3f0a73204787c2))) (q (q (ReplayFast.packedGroup 6 0x3f2a73268981aa04d83160bb43cf09581550f2ce9673a43c76f2849270643c374184927ca43bf40f8001098cc523a68a4a36e41d79c581a9056cbbe7e49055055c28e0898a5a6f2836a160858a055815a0028262075895e3a68e9e0ef42030a39c5e08182022a29da50efca46694813d0edc49639b9f310ebce5a39ba0350e1e7ea00284967069f322299f290dac4c66f2431b116802d0bddc067169c4e2779bd5090c7ee72e41ab09081a90b2ce72396a0250a8c2a210b84166fa42a370d841a79842330da94ed084d16e18588a679e402700981260e6402f00b811d04eccba04e40bb451839900bc29a00b80b903dc39a083402f00b83b609d808208483f278d8ea228aa59102ec3b603d8232921829a00b818291e812e78d92aea3f838a0b58c02083839a2b88b022c182ca17a80ba08f8a523a4813e15483ae15d838502ed69623880b908ce12202180fb8fe9e3503dc02e0ed811e05a816e293820e00c9ba2001829a78d91460c6a272aed83f102cc01a0bd402f04786ae00b83b6002829a236823e030402f08383b602c803a34d80fa01b823203d8d6e00b40fba3f80b20a683b603e8ae205c82a20fc8c9a737a206ae9a3de0c640fb0a683be0f08b0603e83f10f0c29a0ef80b290683b678d83f228a80fa0c9868e421a77d0efdada1069a7503ecbde17c82cab809e0102ccfba3f28bde0ed80fa08c8d6ea3b81da46980b248b40fb3ef83b6a3f829a78d83f24dd851e194864601fa1b603e43b70ed857e0a6417b3ef81790eee3fa060938236f9ad2122902e826422f08b822671343b70a68e960ed8e96a429e8210c9e610edc29a10589b90a4dfc67f2889a7f342870a482850ebdc067b588a67b743ab23a9a2a04f43a779980d90e8ca5204f439b35b92990e5c87604f41233608121010c9e628380410cbdf2a7cb889e2269c1a7cca8ee3a59e3507fcd1642c9b4a3dd8b2e9f581fe3cc88623048abd088d096088937a76b42c760881ce0b1405b0cb80590b6c32e0b643330cb83310cdc32e0cd409b0cb80990e0c32e0e041eb0cb81e90e3c32e3b943870cb83990dfc32e4b043430cb83410dec32e2ba43770cb93450dcc32e0dd436f0cb86250dac32e4c9435f0cb88550d6c32e26943570cb871d0d4c32e4ba434f0cb8f710d2c32e3ea43470cb94d50cec32e4c6432b0cb85a10c7c32e8b2430f0cb97550bdc32ebaa42d70cb9b4d0b1c32e67f42c30cb991d0afc32e65c42bb0cb99f50adc32e43742970cb9a0d0a0c32e59242730cb961109ac32e5f342630cb97c1082c32e53f41d70cb97d1067c32e43541730cb90d904ec32e1f240eb0cb9739034c32e5bd40bf0cb9539025c32e1f3407329d818501ad30e19040372d284560a6403300c8b622dd8b6a2e0806a25e803661ba66900dc06a3668c66257a31684880363469a3a07592060ad8e823cd8cbe84d887a873843e32c40370cb806a36a897a00d80322e08b6a2dd8b6261b92e901ac03201a97f2293811d01ac0322da8b762d8896201a9e3604780720258eaa3ab820e061825a304829623585e66e582d5025de3604aa3bd01cc32e00c811e021a7fe025831636c406b00c808601c812a05c403789d80322e08b6a2dd8b6201aa12202f9c9e78d896204aa0ce37da7e23aaa9b220baa7e0618b82307ab3a00d862902fc06a848803225e8d9a833a66901ac32e01a8d9a37da76e006a7fd01cc32e001a7fd01ac06a36980e901ac032833806a73a897a419406b00ca0ce89d90b201c8086258897a04a9e368c580be3a2a12a384908a26780d20cb805a01a40d33b8930102fc32e00ca0ce01c897a78da31604a89620218c1a2e08eaa9db90a2112844233ba1361d08f1ead7ab7255b828200f8ada2b880d20c58ab687c407399a820e001811d00cc32e02f8262067895e3198d9a36a813a3a08e9600c827209a8072434907e08292760cb86c60af843e18082b90afc32e1b1845a0f082bb016875509ae31668e82b63cd8cbe84d830e041a1cd082d07e41daa561c0a87100cc262067813a02f826a99a8e96a95a13296d80323c5820904ec19e04e82ba09cc32e09c9b4e46742bb04e80be09a413b06788a20cb819e25c8daa319895e09880be04782bab308d1a1128eee4ba824a04e9f910aec32e2d982be0aea1360b08e364ba42c368ea53e3398c250aec32e041824a99992824ba42af48984be46f419f0cb82ae0678a4602f8262293895a09c9b4e2508b860ae89ad0afd08e47842bb31d8ea2770830e0cb8072b369f920ee9fa6116419f02f819e04742af02f9c9d098c0be84882622579c9d098e12202f826209ada8a727857a467426309880be848832e09a8339098c26284880be99a8b662dc8b5e29e824d098c0be26da12293d80bf25d897a098811e37680be8489fd902fc97a02f8c0603acc7609640bf047897625e8dda0989fda0cb897a04789763768262258a31600180be68e82ae3ad8eaa01c907a3829f921f480ea26740bf0cb8b662dc80860ae82ae) (ReplayFast.packedGroup 6 0x3079e36354812605e805e049819678d405f2f6a66a78d886a0328d8a01784c905ee66a01f9e363078c1205e8d9621a83ba791417b05e8335064de36366833105ec2fe99a807e05c8c42154859a3079e36077833105cde3699a81723078c1249c8d520bf9e4606782b69cc87c218b41733078c120c8412f78d8d523558c1230180ca6b48b85049c1260bfa8be99aa27215485560eca66a01b812ea11868e1a29e363078c1230180ca6b481de2c286aeb6aa66a01ba84678d8fde286a7b240d825e39d849904bc29a3049e3600e80a21aba20a331a7b1049cc1e3048c064a39e3604bab0e04981728818d960cd41270bfa66a05e864624d8652289807e0498c42931417bac3829a0dc82a105cc12e0a68fbe909412f117829a0b4843272f84166fc410f4748d6e08340371ab807a0e3402b78d9c9e04b802a45b8276894a72689c803600c810b6e882ce0834037727802a45b9e369c986ae00d8d0a1c34037727802a45b9e3604ba39a9c9879689ca25209d810a00d817a07840377279e3600a916e9c9a2526e89c9e78d802a45ba252469810e00d8bbea9b410b1aba81a23589760d6abde0429242079402b035800600a8301043c2b6078402b78d9c9e04b819200aa2168a7a9a100ac0d67279e3605c802a0968c12301a11a00191a60b58032043883a6e8819ab0d8ea204f88a6185419378d9c9ea4080d6ac3829a064800505cc12e7e48f2a8dea216194402b00a803705c81e100ac25a3078c123019c9e78da90204b9f924a3802a8dea2168a782f2193402b078825a3018c1e3049c9e78da9024a3803a04b9f928da91a60b5903a00a803632daaba21481ea047800608782522798d3a29282ee5ff805678f8ab107ac52611340370968c063078c127279e36a40928e04ba3be00da19214890a22c18326083419b1308199075e9260a9419b12c9e9d055c89207a89ea03b413722a889a71884aa70840b300c9a5902acb1e2c59825027cff254140872c08ae28488cf5005d74607382c1000c19e00040070058006027808625e8c66217817e060812a04c80b202a969502ccdbe6c28d7a0e040ab0058006027a43e25e8a5202c409f02780a903ec3560d389f203bc2ba0739815036c0825a58181027c0da00180160a1813e2948ceab18809e99c83aaa348205036c28e08b800676e801502cce9e0804007001828e231801602c8082001a57d02cc0060a3822645b400700180ab1ab807a16180530ba80bd011c00a1e584969fa9f2d001c052005800600c804603b8206027813d011c0520018032005802e99c8045001c052005800602a8eae3aa8d1e00b40ab02a9e36014833d02ac0060148016027a47e848409f0eaa672a3f40530148a4e2948007005809e00180a7081a7ea419409f021a13e03e4053014800a1ab83ae00580020c6a22a0ed405300286ae36186f2005a19e05a8a4a25a80020149e360839f9202c405300186ae005800a3968052066a7ae7f540530028e5a16184960058bfe174802e110800602983ea07b80aa7ca9f3a7ae80521a8809e0368f9a17640ab0028e5a16180162ff85d200b844200180a60fa81ee04b9c6a8ef88527b9a0163e6809e01483a61b440a7005800a1259c1a04b86ae396a3be7164047001800a0119c4e39c86ad011c01604f800a125804604b80a68ef82c9029c0061ab40477ca889e7cb4007393813e005802e0fa81ee00280a629383aa3a284ba125832e02a9bea71684420019c360bd9c0613e8046711852e08c40ab00284ba04f81ee02a889e014a0261e5844209b9ed902ac13e0fa81ee802a01679e8d421109ed613e9e5602a81ce27e9511029ce4e04f801600b83ea07b800a04d8ea23a284ba125832e05580a6802a01679e8d421109fc67b584fa02a80464ed89ea27e9ff2763852e64c40a70fa889e014a0261e584427f29eda02784fa029415712ea7ea6fa413704f801600284ba0e18211005c136002836a07582aa04f83ce26b80161318ea20a29d05005c13626b81d600286ae360815665080168de819e09898d20a5426304d800a36082aa00699ad055c13600281561ab8d860f382aa295834a06a81be0984147999a57207081450aac156095815629486ae04d800a361815629286f1098c3420d741d704d800a770815607583ce29488ca1ab83ae99981a9075c136727a13e055820e006802104dc1d699a83ce0989b66098813e075813606c83c222983c5098c1d60f38156294a66a31a8a4a9ca813606c82aa1ab41370f381d63779a920558e9a04d82622928d4e36f80020efa14e0c4817206a820e016c1ba0c5ae0601686c50c4c3ce04d81d63a681562928dbe0ef9a920988dde85380023ee88c206a831208341370f38e9a075a66a055813606a83d200090a60f58a5606f820d0f5c02208343d30f381aa04d8e9a075a66a31a8dde6a48852ac086a236e8c92000817240b90a228e831608341370f38e9a0758dde6a4815636fae368b199a24d2896628d8d5285380020678fba)) (q (ReplayFast.packedGroup 6 0x5e2408f0739521022c00e0d440871cc8005016c05a032401b006809642c8f76a434083073811901ec0c20024073092828d003c00e04740473a58205010dc2622688aa70840277d89f562279c29008c8ea04f8006009802244a889e12c9bf1009c8ea04f8006009804222a8fc5010cfe2001402722688a66f3401300484be0d8401374184b679e400f004800e01c802608f808e001402701e8012003807278d808201081825a5804602186ae026803a0769e3602092ae009820e2f7816240aa4b9021c126a7c80f901ec04200380a600440730038012010a2529fa800600a8371010c0722938a4a0038086010802901cc08a004816e0948072054820d01cc012022825200182d605b8026024807239e852ea69807a0c7871603440930228006003808f04487ea082871609c408b003808600a801205a823e89c810e1834087004816a00380260229f92021905200791d20dc802d022c012003802678d8f4e8c59056074837208f8005021c01205b802629d800e05a815a2739aea0618e7a083401f0dc8005003c012003816a84c800e004816a019a272007810ea42400f004806608f806e060a3fa0228c6aa428106a3ba83a9c082d604a8132921a29e89c8026021902e40da09a0e08aeeae6839a0038fad021c13e023a9aa021820e07ca019022c0266b4848a826902e79140879418ae203d40670018053083830601481ce1bf94f9008c4b27a840130049dc20198086009820e2f780224158c72aa781420b99c0e20f81a9008c20e00489ae77080860098ffa7e4902a0089c0e8a1824e06a8ae2a0d8d2a9f48e7d016c09a00e401302180920048daa2928043010820d004c092022808631a80269ca80aa294801236ea7f24008d566a48b86083805a041a8e9016c00606a821e0c5805a031830e1b140ab024808a083808631a80aa3a78dba9fc8a5635581be496a8ea06a40aba959ce9024c08a0218c6a009825609381d601da8ea0419a9273a8dde083902e06f81a236c801a0c58022245408b083808631a80262f781bab80824e06a839ea3b8076a3a909e4cb80222bb8b022c1a72a32c8612154408715e9a8a727a66a009986e40b815d018e08271c88a68174043052802100dc0622a99d0d009cbbe02a809200d811e2d6802677089e643c824e01086ad009c0922ef80aa02d8bba9478036022827604789e606080da04f8106021802608340db2ef8092029903a02da7ea02a803622481261ab809a0a7408b279800623a813e036a7ea04d86a500dc11e0248bba2ef80b694780aaa3b803604f808a036c006036889e03940db0188115022e8ee27980d900dc0b60478bba2efa51e02a8b5a022a6721ab80fa8b68035022c0b6a3b8c5e04780922ee8bbe94780aa279829aa3f838a26b9dc2092808a40e814617885760b640932ee8bbe02d80aa2d6903e41080920a3817e04b813e0a3a51e2799cea9fc81663acae42a3b8d1e4d5821627d416773aa666088412f2888a120d3409302d904240f8bbe02a809273aa7f2026803a04ba8ee0ab412f73a89e6386409302d8c6a410903e2ee8bbe94780aa2d680829faa47a04b809a0d9803a04f89e6024a8ee02391bd024c092001412f27986ae94589da03e40b702a89e62ef8b5e2d68b562d4812e72781e200a9e3605f903a362a25209480421cb80b504bd03e228412704f8166283834d010c0fa99981be010837d02ac0aa01880aa0538bbe40f90420499cb631aa8ee73aa8ea9fca53e0ab8039049c0aa12f800502ac0aa046c2ea083404701187969fa84c2a5b411774884c274140ab8bf80aaa6a81ce2ef903e045a2529fa800600a87220dd4117045a96e1308045045c23e037c7ee00140ab25180aa42a811641089ad02acb8a2ee81ce251809a00e80aa2618be6493a27a03787ee74240df026803a0738bba2ef8a5204f811a037982a9d397a9046c1ce603a74e5e940df2a19e3a09f8ede037411742a81b674c8e8620940df2ee8bbe037903e727a51e17840df72da51e1de40cb54781ce06b406b33b8d0601a8115026d0be0268f2a07d409b42f904a081809a73a9ed23f4409b9c0a556a424097037a2b207f801901fc7ee80b405f017817206e820d017c05e0bf8726083405f05c9e3635582fe3078c12025805e1abaa2e78d8332126886a03e405f01f805e0498c1e1738641025c17204982fe304a66a78d896e08f82361548096365a4860cdac7e0f8409778d805e0498d523078c120259e4699a9e3625b90360ee93824bf837a08386c2026409799aad9e78d407f78da66a3048c1e046812e05c86ae04982fe032897e3b680960ca855608d81c201f40cb29d812678d8d5235580ca0258bde9af40cb78da66a04b8c12307811a05c81260bf855608d81c206e832a032412f3078c1248aa29d046c86a8a740cb1ab819201fc19e03ea051017c05e099812e78da66a017897e8a7405f99a807e05c82fe3048c0678d8c4205e8bda1c9805e25e811a25f816a03282ee1dc405f3018c12) (ReplayFast.packedGroup 6 0x1c002019800668b806e23d4007019800a001807602b88f5001dc9e99a8d5a001aade05a8485005e9aa046400b06980021bc820e00c800a005813235b814200a816e058806e221400b046800a010814204b802a35b806e0118a62493a27a02381ae221876e3728035011c12e05081662df89120b3404300c8015002c032002812e005c2e2046400b0008032058814205c82c600280923db8081002c16205080162798b92025ae8a002803900cc11a010820e011818a01281aa035816205c8b1a298925647f88b227b88b6493a27a046a99a0258f3a00ca74e023403330d818a05881722989252899811a00e80320328fee1c1ac4635d892e7709d021489ace090404b0468046062804a04d80dd012c9ee012815e01f80aa01e404727b811a0118172083804204c87ee764404b2c681620538a6249591fe494920a49392122828b9223f8046952893a0628dca35d815e4e18179011c2b226c402b050817d002c00200c80ca019871a363ad6e00280c602a80b603da7c20a6842a083a21a00a81c5009c12e009404306b8ac6270403f01086ad00dc05a1ab403302686ad00ac0a21ab402701386ad008ce4e03e401f42c86ad006d0aa1ab40133a786ad001ce821ab4003091800e00480d205286ae000829a332801a0198ff604d8021000c05200180020078025001c01204d8005007c01e04081a9007c0fe033400300980ca006801205286ae0678032007800280e9d1e04f80fe3989da6083a04a0c181c60128229007c0ca004814a0678032051801e06f802900cc01a004814a1ab80d2258896e04d8d82018402b006801205286ae09e896e12f9d49009c01205280b9008c1b20618035007e9aa06d401b004814a1ab809e07380120179c9e00a81360074013008801a01a80121ab80a60098d6206880e1009c01200680a601a81bd008c06a262801a004808601c80a673a4013006806a021802208380322628da63668046009801202c807684ba7c203c843e058812a841803e02281164818139011c06a00c898a008acb20119ceaa3b80c102cc06a00c898a08380860088026004807602b8161006c06a02f80b200c898a3698d9a006818e3a08fe9006c0be01a8032262820e006803a02180221ef8052a9583ca015829102bc0ae04aa6d200f40733568186041819a004402701ca10600940c38418071029c00e067408701a802202f8032262808699aa106058408702f806a00c898a3668da6008808673aacb2036815a02a92a1021e10606e929501ac08601a80be03080a66ea804606440bf00880b901ac086008806a02e8066a3b80461e5406b0218126054806a00c80be057a8ee011810902fe272019406b00380ca1ab8a1e01aa272060800501ac6ae27f8a1e00380ca360808602f873200280e601a40bf1ab8a1e0a04087008808602ec6ae027c58615a80e9021c126008803202e802689c8032008812602e8026054809e0214027001848e00940bba498e463aa408700380ca0a680ba021855e03a40bb044807b014802d01aec2603b4023008807a00c898a01a811e058406b019a4f684ca7c273a843e3a08102154402301e806a05481260088eb601480ba00b40230498152008a90a02ec06689c809f03c809d008c126054807a00c806a22880223a0a27284ca8be027c0ba083407b01486ae01a807a027810e02f817639d9cad05dc06a1ab800e054817606780cf427820d02fc06a027849a033858614d853205482de02f9d920c29ff505de03a39da02d044ceb69f08205040c132083406b01a81ce017cc520118102044805d01ac00e07081d20548126073802a007817614780f289c86ae4dd803e346aa820658069074dc9e073e8ee01941c3070a8fe064c02a0dc8191070c21a26241bf26b810e72d401303380122269cad038c11273a40db03180da03841bb02a8071068cc663168179065cbc2083408302086f20a080ee0d19046068409f0658e76399a035010c20e02580ca1c19fca15b80ca025870607281323c887c23849d820be9fd62688091009c0e20108025020c08202741b7020833906bc08253b41a70209511068c08260e40eb02080e9066cc6604041970e4a01d05dc0ca0dc8175064c02e081418731a8111060c7461cc826905fc12e057414305086ad05ec70e3aa86ad02dc0b61ab405b7d4abf6016416b04c816a1f0a46d056c15a038417305686ad05bce161ab416b1f081320c941670e589d5058c24e0a3415f094828d034c0d20a340c7031828d056c3a20a340ab02a828d054c16e0a3414b293828d051ca360a34143290828d04fc23a0a3413708f828d03fc0fe0a3413306e828d03cc0f20a3412f06f828d04ac1a20a3412705a828d047c1a60a341170b9836d006d026006404b07e8049044c00eb23410f0038799041c00e8b141030038db503ec00e36f40f700399d5039c00eb8d40db20d813d034ca4a04f40c7040813d030cd1e04f40b7345813d02ac10604f40a7340813d025e0aa09c40930af81ce))))) (q (ReplayFast.packedGroup 2 0x32800200180220484007091820e0058002019801204f8096002801a04680ca1c180061ef801e00e8026015803e7f2829a1bc815602a40130008066025800a006811a032870600187be1f0908a00a801e00e81620049c9ea0d8056a5e86f100ac00268b806e00b8d6e03c81ca82b88bd) (ReplayFast.packedGroup 1 0x46800e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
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
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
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
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2450:=zu 47 0 [45,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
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
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h12 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32922 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk109.2.2.2.1.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R u24 Z995 24),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z180,(zb 3 3 (by decide)),Z180,Z180⟩,⟨(R u24 Z1157 24),(R (R (R (zp true [11,13,35] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨bk109.1.1.2.1.1,(zp true [22,26,31] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2666,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u24 Z359 24),(zb 35 3 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1319,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u12 12) u76 76),Z1319,Z1319⟩,⟨Z2057,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z2057,Z2057⟩,⟨Z2818,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z696,(zb 62 2 (by decide)),Z696,Z696⟩,⟨Z1522,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1522,Z1522⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2970,(zp false [20,24,53] [] 0 0 (by decide)),Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z35,(zu 61 1 [57,53,45] (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1019,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u12 12) u76 76),Z1019,Z1019⟩,⟨Z1774,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 13 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1193,(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u76 76),Z1193,Z1193⟩,⟨Z1970,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1970,Z1970⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 44 1 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2085,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z2085,Z2085⟩,⟨Z2837,(zp false [17,20,51] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [11,22] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1538,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z2991,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zu 62 1 [63,58,54] (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.2⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 18 5 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u12 12) u76 76),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z1990,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1990,Z1990⟩,⟨(R u22 Z2749 22),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z477,(zb 51 1 (by decide)),Z477,Z477⟩,⟨Z1385,(R (R (R (zp true [11,37,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1385,Z1385⟩,⟨Z2176,(zp false [5,9] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2868,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (R (zp true [11,61] [32] 0 1 (by decide)) u12 12) u76 76),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1586,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1586,Z1586⟩,⟨bk109.2.1.2.1.1,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [20,54,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zu 63 1 [61,59,31] (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1869,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1869,Z1869⟩,⟨Z2645,(zp false [5,18,53] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z336,(zb 27 0 (by decide)),Z336,Z336⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (zp true [11,25,35] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2034,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z2034,Z2034⟩,⟨(R Z2785 u86 86),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 59 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1426,(R (R (R (zp true [11,47,55] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1426,Z1426⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,20,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z971,(zp true [14,59] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1618,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1618,Z1618⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [3,5,20] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3090,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z3090,Z3090⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.sepC 61 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z999,(zp true [59,61] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z190,(zb 5 1 (by decide)),Z190,Z190⟩,⟨Z1164,(R (R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u12 12) u76 76) u78 78) u112 112),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2670,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u16 Z364 16),(zb 38 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1323,(R (R (R (zp true [11,28,31] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1323,Z1323⟩,⟨Z2062,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z2062,Z2062⟩,⟨Z2822,(zp false [9,30,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z761,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z761,Z761⟩,⟨Z1526,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1526,Z1526⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2976,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z2976,Z2976⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1779,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1779,Z1779⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z256,(zb 15 2 (by decide)),Z256,Z256⟩,⟨(R Z1197 u88 88),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),Z1976,Z1976⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,9,20] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 47 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2094,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2094,Z2094⟩,⟨Z2841,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [11,31] [16] 0 0 (by decide)) u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1574,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1574,Z1574⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z2995,(zp false [20,33,39] [] 0 0 (by decide)),Z2995,Z2995⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zl 62 1 [63,60,58,54,46] (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.1⟩,⟨(R u24 (R u22 Z1098 22) 24),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z1837,(zp true [14,31,35] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z309,(zb 23 0 (by decide)),Z309,Z309⟩,⟨(R u24 Z1221 24),(R (R (zp true [11,22,35] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z1994,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1994,Z1994⟩,⟨Z2755,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2755,Z2755⟩⟩,⟨⟨Z495,(zb 53 1 (by decide)),Z495,Z495⟩,⟨(R Z1407 u92 92),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,(zp false [5,20] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨Z2874,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1590,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1590,Z1590⟩,⟨bk45.2.2.1.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z139,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),Z139,Z139⟩,⟨(R u22 Z1114 22),(zp true [7,37,38] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1877,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1877,Z1877⟩,⟨Z2650,(zp false [5,20,33] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z346,(zb 28 0 (by decide)),Z346,Z346⟩,⟨Z1307,(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1307,Z1307⟩,⟨Z2043,(zp true [31,35,37] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2796,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩⟩,⟨⟨(R Z559 u76 76),(zb 59 4 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1439 u12 12),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z981,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z981,Z981⟩,⟨(R Z1622 u93 93),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3100 u92 92),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z1003,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u12 12) u76 76),Z1003,Z1003⟩,⟨Z1754,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 6 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1185,(R (R (R (zp true [11,13,62] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z1185,Z1185⟩,⟨Z1955,(zp true [22,31,41] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2674,(zp false [5,33,53] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R u24 Z369 24),(zb 41 0 (by decide)),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1327,(R (R (R (zp true [11,28,41] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1327,Z1327⟩,⟨Z2067,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z2067,Z2067⟩,⟨Z2829,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u22 Z1530 22),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2983,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2983,Z2983⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.2⟩,⟨Z1042,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1784,(zp true [14,22,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u22 Z267 22),(zb 17 3 (by decide)),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u12 12) u76 76),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1982,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1982,Z1982⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 10 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1365,(R (R (zp true [11,35,41] [] 0 0 (by decide)) u12 12) u76 76),Z1365,Z1365⟩,⟨(R Z2101 u112 112),(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u24 Z2847 24),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,37] [32] 0 1 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1578,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1578,Z1578⟩,⟨bk109.1.2.2.1.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z2999,(zp false [20,39,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zl 62 1 [60,58,54,46,30] (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1102 22),(zp true [7,19,31] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1852,(zp true [14,31,55] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z328,(zb 24 1 (by decide)),Z328,Z328⟩,⟨Z1266,(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1266,Z1266⟩,⟨Z2006,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z2006,Z2006⟩,⟨Z2771,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(zb 55 0 (by decide)),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1411 u92 92),(R (R (zp true [11,38,59] [] 0 0 (by decide)) u12 12) u76 76),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2203,(zp false [5,53] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2883,(zp false [17,39,51] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨Z957,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z957,Z957⟩,⟨Z1604,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1604,Z1604⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3072,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z164,(zb 0 1 (by decide)),Z164,Z164⟩,⟨(R u24 Z1149 24),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1884,(zp true [19,31,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2654,(zp false [5,20,54] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z350,(zb 28 5 (by decide)),Z350,Z350⟩,⟨Z1311,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u12 12) u76 76),Z1311,Z1311⟩,⟨Z2048,(zp true [31,37,38] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2807,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 61 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1477,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u12 12) u76 76),Z1477,Z1477⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,51] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2947,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R Z986 u81 81),(zp true [31,55] [32] 0 1 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u16 Z2450 16),(zp false [3,17,18] [] 0 0 (by decide)),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3104 u92 92),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zu 61 1 [60,57,53] (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R u24 Z1007 24),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1769,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1769,Z1769⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 9 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1189,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u76 76),Z1189,Z1189⟩,⟨Z1964,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨Z2678,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z2678,Z2678⟩⟩,⟨⟨Z380,(zb 42 0 (by decide)),Z380,Z380⟩,⟨Z1341,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1341,Z1341⟩,⟨Z2078,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z2078,Z2078⟩,⟨Z2833,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R (zp true [11,13] [32] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u22 Z1534 22),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R Z2294 u76 76) u112 112),(zp false [20,54] [46] 0 1 (by decide)),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z2987,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2987,Z2987⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zl 62 0 [60,58,54,46,30] (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.1⟩,⟨Z1068,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨bk43.1.1.2.2.2.1,(zp true [14,26,31] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 18 1 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u24 Z1210 24),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1986,(zp true [26,31,38] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2731,(zp false [6,20,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 48 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1371,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u12 12) u76 76),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u24 Z2856 24),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R (zp true [11,47] [32] 0 0 (by decide)) u12 12) u76 76) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1582,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨bk109.1.2.2.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,51,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zu 63 1 [62,59,55] (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 (R u22 Z1106 22) 24),(zp true [7,22,31] [] 0 0 (by decide)),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1859,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1859,Z1859⟩,⟨Z2626,(zp false [5,17,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z332,(zb 25 4 (by decide)),Z332,Z332⟩,⟨Z1283,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u12 12) u76 76),Z1283,Z1283⟩,⟨Z2018,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z2018,Z2018⟩,⟨Z2781,(zp false [6,53,54] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 57 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1417,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u12 12) u76 76),Z1417,Z1417⟩,⟨bk43.1.2.2.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2891 u88 88),(zp false [17,53,57] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z967,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z967,Z967⟩,⟨Z1608,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1608,Z1608⟩,⟨bk45.2.2.1.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3079,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3079,Z3079⟩⟩⟩,⟨⟨⟨Z173,(m.conC 5 (by decide)),Z173,Z173⟩,⟨(R u24 Z1153 24),(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1888,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1888,Z1888⟩,⟨Z2662,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z354,(zb 33 2 (by decide)),Z354,Z354⟩,⟨Z1315,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u12 12) u76 76),Z1315,Z1315⟩,⟨Z2052,(zp true [31,38,41] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2812,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2812,Z2812⟩⟩,⟨⟨(R u16 Z682 16),(zb 61 5 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1490,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),Z1490,Z1490⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2958,(zp false [18,39,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z991,(zp true [37,59] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u24 (R u16 Z1642 16) 24),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk109.2.2.2.2.2.2,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.1.1.2.1⟩,⟨(R u24 Z996 24),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z186,(zb 3 4 (by decide)),Z186,Z186⟩,⟨(R u24 Z1158 24),(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨bk109.1.1.2.2.1,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2667,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2667,Z2667⟩⟩,⟨⟨Z360,(zb 37 0 (by decide)),Z360,Z360⟩,⟨Z1320,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u12 12) u76 76),Z1320,Z1320⟩,⟨Z2059,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z2059,Z2059⟩,⟨Z2819,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z724,(zb 62 3 (by decide)),Z724,Z724⟩,⟨Z1523,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1523,Z1523⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2971,(zp false [20,24,54] [] 0 0 (by decide)),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zl 61 1 [60,63,57,53,45] (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z1025,(R (R (R (zp true [7,11,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1025,Z1025⟩,⟨Z1775,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 13 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1194,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u76 76),Z1194,Z1194⟩,⟨Z1972,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1972,Z1972⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z401 u80 80),(zb 44 4 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2087,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z2087,Z2087⟩,⟨Z2838,(zp false [17,20,53] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z791 16),(R (R (zp true [11,25] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u22 Z1539 22),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk45.1.2.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z2992,(zp false [20,30,53] [] 0 0 (by decide)),Z2992,Z2992⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zu 62 1 [63,58,30] (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 20 1 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R (zp true [11,22,26] [] 0 0 (by decide)) u12 12) u76 76),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z1991,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1991,Z1991⟩,⟨(R u22 Z2750 22),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z478,(zb 51 2 (by decide)),Z478,Z478⟩,⟨Z1397,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u12 12) u76 76),Z1397,Z1397⟩,⟨Z2177,(zp false [5,17] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2869,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R (zp true [11,62] [32] 0 1 (by decide)) u12 12) u76 76),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1587,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨(R u109 Z2328 109),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zu 63 1 [61,55,31] (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u24 (R u22 Z1111 22) 24),(zp true [7,31,55] [] 0 0 (by decide)),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1873,(zp true [19,22,31] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2646,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2646,Z2646⟩⟩,⟨⟨Z340,(zb 27 1 (by decide)),Z340,Z340⟩,⟨(R Z1304 u81 81),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2035,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z2035,Z2035⟩,⟨(R Z2786 u86 86),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 59 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1428,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1428,Z1428⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z972,(zp true [14,61] [32] 0 1 (by decide)),Z972,Z972⟩,⟨(R Z1619 u93 93),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3092,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 61 0 [57,53,29] (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R u24 Z1000 24),(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z191 u76 76),(zb 5 2 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1166,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z1166,Z1166⟩,⟨Z1939,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1939,Z1939⟩,⟨Z2671,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u24 Z365 24),(zb 38 3 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1324,(R (R (R (zp true [11,28,35] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1324,Z1324⟩,⟨Z2063,(zp true [31,55,61] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2823,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2823,Z2823⟩⟩,⟨⟨Z764,(zp true [7,14] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R u22 Z1527 22),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2978,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z2978,Z2978⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94),(zp false [30,54,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R Z1038 u88 88),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1780,(zp true [14,22,31] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u22 Z261 22),(zb 15 3 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1198 u88 88),(R (R (zp true [11,14,59] [] 0 0 (by decide)) u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1979,(zp true [25,31,61] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 47 2 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1360,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u12 12) u76 76),Z1360,Z1360⟩,⟨(R Z2096 u112 112),(zp true [41,59,61] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2843,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R (R (zp true [11,31] [32] 0 0 (by decide)) u12 12) u76 76),(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨Z1575,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1575,Z1575⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z2996,(zp false [20,33,51] [] 0 0 (by decide)),Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z87,(zl 62 1 [63,60,58,46,30] (by decide)),Z87,Z87⟩,⟨(R u24 (R u22 Z1099 22) 24),(zp true [7,14,59] [] 0 0 (by decide)),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z1847,(zp true [14,31,37] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z310,(zb 23 1 (by decide)),Z310,Z310⟩,⟨(R u24 Z1226 24),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z1995,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1995,Z1995⟩,⟨Z2762,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2762,Z2762⟩⟩,⟨⟨Z505,(zb 54 0 (by decide)),Z505,Z505⟩,⟨(R Z1408 u92 92),(R (R (zp true [11,38,41] [] 0 0 (by decide)) u12 12) u76 76),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2200,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2200,Z2200⟩,⟨Z2877,(zp false [17,33,39] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z936,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z936,Z936⟩,⟨Z1591,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1591,Z1591⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3047,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z141,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112),Z141,Z141⟩,⟨(R u22 Z1115 22),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1879,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1879,Z1879⟩,⟨Z2651,(zp false [5,20,39] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z347,(zb 28 1 (by decide)),Z347,Z347⟩,⟨Z1308,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u12 12) u76 76),Z1308,Z1308⟩,⟨Z2044,(zp true [31,35,38] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2797,(zp false [9,20,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z618,(m.conC 0 (by decide)),Z618,Z618⟩,⟨Z1467,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u12 12) u76 76),Z1467,Z1467⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z983 u81 81),(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1624 u93 93),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3101 u92 92),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zl 61 0 [60,57,53,45,29] (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1004,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u12 12) u76 76),Z1004,Z1004⟩,⟨Z1755,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 6 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1186,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u76 76),Z1186,Z1186⟩,⟨Z1956,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨Z2675,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(zb 41 1 (by decide)),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1330,(R (R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u12 12) u76 76) u93 93) u112 112),Z1330,Z1330⟩,⟨Z2069,(zp true [35,37,55] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2830,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,59] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1531,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1531,Z1531⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2984,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64),(zp false [39,51,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u22 Z1044 22),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,25,26] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z269,(zb 17 4 (by decide)),Z269,Z269⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (R (R (zp true [11,19,28] [] 0 0 (by decide)) u12 12) u76 76) u93 93),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1983,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1983,Z1983⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 48 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1366,(R (R (R (zp true [11,35,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1366,Z1366⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u24 Z2850 24),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,38] [32] 0 1 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1579,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1579,Z1579⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,39,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zu 63 1 [62,61,59] (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u22 Z1103 22),(zp true [7,19,35] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1853,(zp true [14,31,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z329,(zb 24 5 (by decide)),Z329,Z329⟩,⟨Z1267,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u12 12) u76 76),Z1267,Z1267⟩,⟨Z2012,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z2012,Z2012⟩,⟨Z2772,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R Z510 u78 78),(zb 55 3 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u12 12) u76 76),Z1412,Z1412⟩,⟨Z2204,(zp false [5,57] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R Z2888 u88 88),(zp false [17,39,53] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z958,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z958,Z958⟩,⟨Z1605,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1605,Z1605⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R Z3073 u64 64),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(m.conC 2 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1150 24),(R (R (R (zp true [11,13,14] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1885,(zp true [19,31,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2659,(zp false [5,20,57] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z351,(m.conC 5 (by decide)),Z351,Z351⟩,⟨Z1312,(R (R (R (zp true [11,26,28] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1312,Z1312⟩,⟨Z2049,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z2049,Z2049⟩,⟨Z2809,(zp false [9,24,30] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk109.1.1.1.2.1,(m.conC 7 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1487,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u12 12) u76 76),Z1487,Z1487⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2950,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2950,Z2950⟩⟩,⟨⟨(R Z988 u81 81),(zp true [31,59] [32] 0 1 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u24 Z1636 24),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2456 u64 64),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3105,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zu 61 1 [63,57,53] (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R u24 Z1008 24),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1770,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1770,Z1770⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 9 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1190,(R (R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1190,Z1190⟩,⟨Z1965,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨Z2679,(zp false [5,51,53] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z383,(zb 42 2 (by decide)),Z383,Z383⟩,⟨Z1342,(R (R (R (zp true [11,28,62] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1342,Z1342⟩,⟨Z2079,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,⟨Z2834,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R (zp true [11,13] [32] 0 1 (by decide)) u12 12) u76 76) u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1535,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u93 93),Z1535,Z1535⟩,⟨bk45.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z2988,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2988,Z2988⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zu 62 1 [63,60,58] (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.2⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 18 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1987,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1987,Z1987⟩,⟨Z2734,(zp false [6,20,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 48 5 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1381,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u12 12) u76 76),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u24 Z2859 24),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z907,(R (R (R (zp true [11,47] [32] 0 1 (by decide)) u12 12) u76 76) u112 112),Z907,Z907⟩,⟨Z1583,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zu 63 1 [62,59,31] (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 (R u22 Z1107 22) 24),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1862,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨Z2628,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩⟩,⟨⟨Z333,(zb 26 0 (by decide)),Z333,Z333⟩,⟨Z1284,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u12 12) u76 76),Z1284,Z1284⟩,⟨Z2020,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z2020,Z2020⟩,⟨(R Z2782 u86 86),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 57 3 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1418,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u12 12) u76 76),Z1418,Z1418⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2892 u88 88),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z968,(zp true [14,31] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1615,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),Z1615,Z1615⟩,⟨bk109.2.1.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3080,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z174,(zb 3 0 (by decide)),Z174,Z174⟩,⟨(R u24 Z1154 24),(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1889,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1889,Z1889⟩,⟨Z2663,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z355 16),(zb 33 4 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u12 12) u76 76),Z1316,Z1316⟩,⟨Z2053,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,⟨Z2815,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z683 16),(zb 62 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1491,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1491,Z1491⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2959,(zp false [18,51,53] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z992,(zp true [41,59] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,bk109.2.2.2.2.2.1,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z997,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z997,Z997⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z188 u76 76),(zb 3 5 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1160,(R (R (R (zp true [11,13,38] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z1160,Z1160⟩,⟨bk109.1.1.2.1.2,(zp true [22,26,62] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2668,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zb 37 1 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1321,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u12 12) u76 76),Z1321,Z1321⟩,⟨Z2060,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z2060,Z2060⟩,⟨Z2820,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z732 16),(zb 62 4 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u22 Z1524 22),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2241 107),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(zp false [20,24,57] [] 0 0 (by decide)),Z2973,Z2973⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z1031,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u12 12) u76 76),Z1031,Z1031⟩,⟨Z1777,(zp true [14,19,31] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z244,(zb 14 0 (by decide)),Z244,Z244⟩,⟨(R Z1195 u88 88),(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1973,Z1973⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z402 u88 88),(m.conC 4 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2088,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z2088,Z2088⟩,⟨Z2839,(zp false [17,20,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z792 16),(R (R (zp true [11,26] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1572,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z2993,(zp false [20,30,57] [] 0 0 (by decide)),Z2993,Z2993⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zu 62 1 [63,54,30] (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.2⟩,⟨(R u24 (R u22 Z1096 22) 24),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨bk107.1.2.1.1.1,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2600,(zp false [5,9,20] [] 0 0 (by decide)),Z2600,Z2600⟩⟩,⟨⟨Z300,(zb 21 0 (by decide)),Z300,Z300⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (R (R (zp true [11,22,28] [] 0 0 (by decide)) u12 12) u76 76) u93 93),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨Z1992,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1992,Z1992⟩,⟨(R u22 Z2752 22),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R Z480 u12 12),(zb 51 4 (by decide)),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1403,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u12 12) u76 76),Z1403,Z1403⟩,⟨Z2178,(zp false [5,17] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2871,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1588,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1588,Z1588⟩,⟨Z2329,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2329,Z2329⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zu 63 1 [59,55,31] (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1112 22),(zp true [7,35,37] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1875,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1875,Z1875⟩,⟨Z2647,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z341,(zb 27 3 (by decide)),Z341,Z341⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2038,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),Z2038,Z2038⟩,⟨Z2787,(zp false [9,20,24] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 59 2 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1434 u12 12),(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u12 12) u76 76) u112 112),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,57] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z979,(zp true [19,31] [32] 0 1 (by decide)),Z979,Z979⟩,⟨(R Z1620 u93 93),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3095,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.1.2.1⟩,⟨(R u24 Z1001 24),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1731,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 6 0 (by decide)),Z194,Z194⟩,⟨Z1167,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z1167,Z1167⟩,⟨Z1943,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1943,Z1943⟩,⟨Z2672,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2672,Z2672⟩⟩,⟨⟨Z366,(zb 39 2 (by decide)),Z366,Z366⟩,⟨Z1325,(R (R (R (zp true [11,28,37] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1325,Z1325⟩,⟨Z2064,(zp true [31,55,62] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2827,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,31] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u22 Z1528 22),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2979,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2979,Z2979⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94),(zp false [33,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1781,(zp true [14,22,38] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u22 Z263 22),(zb 17 0 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1199 u88 88),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1980,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1980,Z1980⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z406,(zb 47 3 (by decide)),Z406,Z406⟩,⟨Z1361,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u76 76),Z1361,Z1361⟩,⟨(R Z2097 u112 112),(zp true [41,61,62] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u24 Z2844 24),(zp false [17,24,57] [] 0 0 (by decide)),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1576,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1576,Z1576⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z2997,(zp false [20,33,53] [] 0 0 (by decide)),Z2997,Z2997⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zl 62 1 [63,60,54,46,30] (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1100 22),(zp true [7,19,22] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1849,(zp true [14,31,38] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z321,(zb 23 2 (by decide)),Z321,Z321⟩,⟨Z1254,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u12 12) u76 76),Z1254,Z1254⟩,⟨Z1996,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z1996,Z1996⟩,⟨Z2763,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(m.conC 3 (by decide)),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1409 u92 92),(R (R (R (zp true [11,38,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2201,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2201,Z2201⟩,⟨Z2878,(zp false [17,33,51] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z941,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z941,Z941⟩,⟨Z1592,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1592,Z1592⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3052,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u22 Z1120 22),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1880,(zp true [19,31,38] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2652,(zp false [5,20,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z348,(zb 28 2 (by decide)),Z348,Z348⟩,⟨Z1309,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u12 12) u76 76),Z1309,Z1309⟩,⟨Z2046,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2804,(zp false [9,20,57] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk45.1.1.1.1.1,(m.conC 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1468,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u12 12) u76 76),Z1468,Z1468⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2942,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z984 u81 81),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1625,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,6,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3102 u92 92),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 61 1 [60,63,57] (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z1005,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u12 12) u76 76),Z1005,Z1005⟩,⟨Z1756,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1756,Z1756⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [3,20,51] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 9 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1187,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u12 12) u76 76),Z1187,Z1187⟩,⟨Z1959,(zp true [22,31,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2676,(zp false [5,39,51] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨(R u24 Z372 24),(zb 41 2 (by decide)),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1332,(R (R (R (zp true [11,28,55] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1332,Z1332⟩,⟨Z2072,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z2072,Z2072⟩,⟨Z2831,(zp false [17,18,51] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z776,(zp true [7,61] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1532,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1532,Z1532⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2985,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2985,Z2985⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u22 Z1050 22),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨bk43.1.1.2.2.1.2,(zp true [14,25,55] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z277,(zb 17 5 (by decide)),Z277,Z277⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u76 76),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1984,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1984,Z1984⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 48 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1367,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u12 12) u76 76),Z1367,Z1367⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2852,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,41] [32] 0 1 (by decide)) u12 12) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1580,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1580,Z1580⟩,⟨bk109.2.1.1.1.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zu 63 1 [62,61,55] (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u22 Z1104 22),(zp true [7,19,37] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1856,(zp true [14,31,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z330,(zb 25 0 (by decide)),Z330,Z330⟩,⟨Z1275,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u12 12) u76 76),Z1275,Z1275⟩,⟨Z2015,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z2015,Z2015⟩,⟨Z2774,(zp false [6,33,53] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(m.conC 9 (by decide)),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1414,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u12 12) u76 76),Z1414,Z1414⟩,⟨Z2205,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),Z2205,Z2205⟩,⟨(R Z2889 u88 88),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z959,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z959,Z959⟩,⟨Z1606,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1606,Z1606⟩,⟨bk45.2.1.2.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3075 u64 64),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(zb 0 4 (by decide)),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1151 24),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1886,(zp true [19,35,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2660,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2660,Z2660⟩⟩,⟨⟨Z352,(m.conC 11 (by decide)),Z352,Z352⟩,⟨Z1313,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u76 76),Z1313,Z1313⟩,⟨Z2050,(zp true [31,37,55] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2810,(zp false [9,24,53] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk109.1.1.1.1.2,(zb 61 2 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1488,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2952,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z989,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z989,Z989⟩,⟨(R u16 Z1637 16),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zu 61 1 [63,57,45] (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.2.1.1.1⟩,⟨Z1009,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u12 12) u76 76),Z1009,Z1009⟩,⟨Z1771,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1771,Z1771⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 10 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1191,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u76 76),Z1191,Z1191⟩,⟨Z1967,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1967,Z1967⟩,⟨Z2680,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩⟩,⟨⟨Z386,(zb 42 4 (by decide)),Z386,Z386⟩,⟨Z1343,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u12 12) u76 76),Z1343,Z1343⟩,⟨Z2081,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z2081,Z2081⟩,⟨Z2835,(zp false [17,20,30] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u22 Z1536 22),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk45.2.1.1.1.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2989,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zu 62 1 [63,60,54] (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨bk107.1.1.2.2.1.2,(zp true [14,26,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z296 u86 86),(zb 18 3 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u12 12) u76 76),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z1988,(zp true [26,31,62] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u22 Z2743 22),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z455,(zb 50 3 (by decide)),Z455,Z455⟩,⟨Z1382,(R (R (zp true [11,37,38] [] 0 0 (by decide)) u12 12) u76 76),Z1382,Z1382⟩,⟨Z2155,(zp false [3,51] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z923,(R (R (zp true [11,55] [32] 0 1 (by decide)) u12 12) u76 76),Z923,Z923⟩,⟨Z1584,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zu 63 1 [62,55,31] (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1866,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1866,Z1866⟩,⟨Z2633,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2633,Z2633⟩⟩,⟨⟨Z334,(zb 26 1 (by decide)),Z334,Z334⟩,⟨Z1290,(R (R (R (zp true [11,25,28] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1290,Z1290⟩,⟨Z2021,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z2021,Z2021⟩,⟨(R Z2783 u86 86),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z533 u12 12),(zb 57 5 (by decide)),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1420,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u12 12) u76 76),Z1420,Z1420⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z969,(zp true [14,37] [32] 0 1 (by decide)),Z969,Z969⟩,⟨Z1616,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),Z1616,Z1616⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3083,(zp false [24,53,57] [] 0 0 (by decide)),Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z177,(zb 3 1 (by decide)),Z177,Z177⟩,⟨(R u24 Z1155 24),(R (R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u12 12) u76 76) u78 78) u93 93),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1890,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1890,Z1890⟩,⟨Z2664,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u24 Z356 24),(zb 33 5 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1317,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u12 12) u76 76),Z1317,Z1317⟩,⟨Z2054,(zp true [31,38,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2816,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z685 16),(m.conC 6 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1520,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1520,Z1520⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,53] [40] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2962,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z993,(zp true [41,61] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z998,(zp true [55,59] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z189 u76 76),(zb 5 0 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1161,(R (R (R (zp true [11,13,41] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z1161,Z1161⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2669,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u24 Z363 24),(zb 37 4 (by decide)),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1322,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u12 12) u76 76),Z1322,Z1322⟩,⟨Z2061,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Z2061,Z2061⟩,⟨Z2821,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z750,(R (R (zp true [7,11] [32] 0 1 (by decide)) u12 12) u76 76),Z750,Z750⟩,⟨Z1525,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1525,Z1525⟩,⟨Z2242,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2242,Z2242⟩,⟨Z2975,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2975,Z2975⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.2.1.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1778,(zp true [14,22,26] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z247,(zb 14 4 (by decide)),Z247,Z247⟩,⟨(R Z1196 u88 88),(R (R (R (zp true [11,14,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),Z1975,Z1975⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 47 0 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1358 u94 94),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u12 12) u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2091,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z2091,Z2091⟩,⟨Z2840,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R (zp true [11,28] [32] 0 1 (by decide)) u12 12) u76 76) u93 93),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1573,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2994,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z2994,Z2994⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 62 1 [60,54,30] (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.2.1.1⟩,⟨(R u24 (R u22 Z1097 22) 24),(zp true [7,14,31] [] 0 0 (by decide)),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1833,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z308,(zb 22 3 (by decide)),Z308,Z308⟩,⟨(R u24 Z1219 24),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1993,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z1993,Z1993⟩,⟨(R u22 Z2754 22),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z485 u12 12),(zb 51 5 (by decide)),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1404,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u12 12) u76 76),Z1404,Z1404⟩,⟨Z2196,(zp false [5,20] [40] 1 0 (by decide)),Z2196,Z2196⟩,⟨Z2872,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R Z933 u81 81),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1589,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1589,Z1589⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1113 22),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1876,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1876,Z1876⟩,⟨Z2648,(zp false [5,20,30] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z343,(zb 27 4 (by decide)),Z343,Z343⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2041,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z2041,Z2041⟩,⟨Z2795,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(m.conC 8 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1435,(R (R (R (zp true [11,47,62] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1435,Z1435⟩,⟨(R u43 Z2225 43),(zp false [17,20] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z980,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z980,Z980⟩,⟨(R Z1621 u93 93),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3099,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R u24 Z1002 24),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1742,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1742,Z1742⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 6 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1174,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z1174,Z1174⟩,⟨Z1953,(zp true [22,31,38] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨Z2673,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(zb 39 4 (by decide)),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1326,(R (R (R (zp true [11,28,38] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1326,Z1326⟩,⟨Z2066,(zp true [35,37,38] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2828,(zp false [9,53,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,37] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1529,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1529,Z1529⟩,⟨bk43.2.1.2.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2982,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.sepC 62 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1782,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z265,(zb 17 1 (by decide)),Z265,Z265⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u76 76),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1981,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1981,Z1981⟩,⟨bk113.2.2.2.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 47 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1362,(R (R (zp true [11,35,38] [] 0 0 (by decide)) u12 12) u76 76),Z1362,Z1362⟩,⟨(R Z2099 u112 112),(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2846,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,35] [32] 0 1 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1577,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1577,Z1577⟩,⟨bk109.2.1.1.1.1,(R (zp false [29,30] [46] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z2998,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z2998,Z2998⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zl 62 1 [63,58,54,46,30] (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1101 22),(zp true [7,19,26] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1850,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z323,(zb 24 0 (by decide)),Z323,Z323⟩,⟨Z1255,(R (R (zp true [11,22,41] [] 0 0 (by decide)) u12 12) u76 76),Z1255,Z1255⟩,⟨Z2000,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z2000,Z2000⟩,⟨Z2768,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(zb 54 5 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1410 u92 92),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u12 12) u76 76),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2202,(zp false [5,33] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2880,(zp false [17,33,53] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z954,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z954,Z954⟩,⟨Z1603,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1603,Z1603⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3067,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1148,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1148,Z1148⟩,⟨Z1882,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z1882,Z1882⟩,⟨Z2653,(zp false [5,20,53] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z349,(zb 28 4 (by decide)),Z349,Z349⟩,⟨Z1310,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u12 12) u76 76),Z1310,Z1310⟩,⟨Z2047,(zp true [31,35,55] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2805,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2805,Z2805⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zb 61 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1471,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u12 12) u76 76),Z1471,Z1471⟩,⟨bk107.2.1.1.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2946,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z985 u81 81),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u24 Z1630 24),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R Z3103 u92 92),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zu 61 1 [60,63,53] (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.2.1.1⟩,⟨(R u24 Z1006 24),(R (R (R (zp true [7,11,28] [] 0 0 (by decide)) u12 12) u76 76) u93 93),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1768,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 9 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1188,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u12 12) u76 76),Z1188,Z1188⟩,⟨Z1962,(zp true [22,31,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2677,(zp false [5,39,53] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(zb 41 4 (by decide)),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1333,(R (R (R (zp true [11,28,59] [] 0 0 (by decide)) u12 12) u76 76) u93 93),Z1333,Z1333⟩,⟨Z2076,(zp true [35,38,55] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2832,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R (zp true [11,13] [16] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u22 Z1533 22),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2986,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u22 Z1051 22),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(zp false [3,53,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z286,(zb 18 0 (by decide)),Z286,Z286⟩,⟨(R u24 Z1206 24),(R (R (zp true [11,19,35] [] 0 0 (by decide)) u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1985,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1985,Z1985⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,20,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 48 3 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1369,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u24 Z2853 24),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z883,(R (R (R (zp true [11,47] [16] 0 0 (by decide)) u12 12) u76 76) u112 112),Z883,Z883⟩,⟨Z1581,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zu 63 1 [62,61,31] (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1857,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1857,Z1857⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z331,(zb 25 2 (by decide)),Z331,Z331⟩,⟨Z1278,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u12 12) u76 76),Z1278,Z1278⟩,⟨Z2017,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z2017,Z2017⟩,⟨Z2777,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2777,Z2777⟩⟩,⟨⟨Z512,(zb 55 4 (by decide)),Z512,Z512⟩,⟨Z1415,(R (R (R (zp true [11,41,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1415,Z1415⟩,⟨Z2206,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z2206,Z2206⟩,⟨(R Z2890 u88 88),(zp false [17,53,54] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z960,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z960,Z960⟩,⟨Z1607,(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93) u112 112),Z1607,Z1607⟩,⟨bk45.2.1.2.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨(R Z3077 u64 64),(zp false [24,30,53] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(m.conC 4 (by decide)),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1152 24),(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1887,(zp true [19,38,55] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2661,(zp false [5,24,53] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z353,(zb 33 1 (by decide)),Z353,Z353⟩,⟨Z1314,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u12 12) u76 76),Z1314,Z1314⟩,⟨Z2051,(zp true [31,37,61] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2811,(zp false [9,24,57] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zb 61 4 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1489,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk107.1.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2957,(zp false [18,33,53] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨(R u24 Z990 24),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zu 61 1 [63,53,45] (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z1018,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u12 12) u76 76),Z1018,Z1018⟩,⟨Z1772,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1772,Z1772⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 13 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1192,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u76 76),Z1192,Z1192⟩,⟨Z1968,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1968,Z1968⟩,⟨Z2681,(zp false [5,53,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z392,(zb 44 0 (by decide)),Z392,Z392⟩,⟨Z1353,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u76 76),Z1353,Z1353⟩,⟨Z2082,(zp true [37,38,55] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2836,(zp false [17,20,39] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [11,19] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u22 Z1537 22),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [24,27] [40] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z2990,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2990,Z2990⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zu 62 1 [63,60,30] (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R (R Z1091 u81 81) u86 86),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 18 4 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u12 12) u76 76),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z1989,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1989,Z1989⟩,⟨Z2748,(zp false [6,24,54] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z459,(zb 51 0 (by decide)),Z459,Z459⟩,⟨Z1383,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u12 12) u76 76),Z1383,Z1383⟩,⟨Z2175,(zp false [5,9] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2867,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z924,(R (R (zp true [11,59] [32] 0 1 (by decide)) u12 12) u76 76),Z924,Z924⟩,⟨Z1585,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zu 63 1 [61,59,55] (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u24 (R u22 Z1109 22) 24),(zp true [7,31,38] [] 0 0 (by decide)),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1867,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1867,Z1867⟩,⟨Z2636,(zp false [5,18,33] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨Z335,(zb 26 2 (by decide)),Z335,Z335⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2032,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z2032,Z2032⟩,⟨(R Z2784 u86 86),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨bk107.1.1.2.1.1,(m.conC 2 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1422,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u12 12) u76 76),Z1422,Z1422⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk49.2.2.2.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨Z970,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z970,Z970⟩,⟨Z1617,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨bk109.2.1.2.1.2,(zp false [3,5,18] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3089,(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z179,(zb 3 2 (by decide)),Z179,Z179⟩,⟨(R u24 Z1156 24),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2665,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u16 Z358 16),(zb 35 2 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1318,(R (R (R (zp true [11,26,47] [] 0 0 (by decide)) u12 12) u76 76) u112 112),Z1318,Z1318⟩,⟨Z2055,(zp true [31,38,62] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2817,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2817,Z2817⟩⟩,⟨⟨Z688,(zb 62 1 (by decide)),Z688,Z688⟩,⟨(R u22 Z1521 22),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2965,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z994 24),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(zp false [3,18,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
