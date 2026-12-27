import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s40610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 68727329366077) (lf 8560145015501272629268) (lf 90117)) (node (lf 88253503491431971867082756) (lf 810742501865848876) (lf 1071986461069115472) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 7379472335485979164702) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9371954907919625748556) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3424537) (lf 1098981673909780540) (lf 110510650499205)) (node (lf 128654337392778) (lf 1117004870861127756) (lf 128654337392778) (lf 128654337392778)) (node (lf 13893197963) (lf 7379517376979811090472) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 720654014831771656) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927828394321764490) (lf 3440975) (lf 134151425392676) (lf 927828394321764490)) (node (lf 7449600015) (lf 112159850332176) (lf 7449600015) (lf 7449600015)) (node (lf 1745107) (lf 9150485875051465343020) (lf 1745107) (lf 1745107)) (node (lf 1957999) (lf 747685508469276684) (lf 1957999) (lf 1957999))) (node (node (lf 188435) (lf 3359103) (lf 6936777509209513541680) (lf 188435)) (node (lf 1499191) (lf 918833285130780700) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 9298059833138968330294) (lf 778315) (lf 778315)) (node (lf 112434676557187076642734132) (lf 738678309348737038) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1335443) (lf 1139548160517701820) (lf 855774099891798052) (lf 1335443)) (node (lf 3691323431) (lf 13087703092) (lf 3691323431) (lf 3691323431)) (node (lf 8412670172896167502018) (lf 100066161770526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 9372026976508780085344) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3178789) (lf 15973220462) (lf 10403045515)) (node (lf 59927477755949) (lf 1144046259834699888) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871693) (lf 9150485872852442087464) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063144) (lf 6493992579054663139336) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10035389090457605750796) (lf 3391835) (lf 8560090982201348735014) (lf 10035389090457605750796)) (node (lf 11879686289) (lf 9150503874056812068880) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 100067638165556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317913796814) (lf 738667310071709708) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 153937533648904) (lf 918841536031588368) (lf 8560172052492199690288) (lf 153937533648904)) (node (lf 1499317) (lf 13825064988) (lf 1499317) (lf 1499317)) (node (lf 1728715) (lf 131954818023496) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 7010555459613533536270) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 11141382182) (lf 11074084997)) (node (lf 57727112224777) (lf 1135007172595253302) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 8265042151815214858270) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 122607493185586) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098442) (lf 3227955) (lf 8707628904894762926116) (lf 81000834017453136398098442)) (node (lf 103915728511141) (lf 6641539514444890226704) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 9372026945722454507560) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 6936768480020026228744) (lf 16846250155) (lf 16846250155))) (node (node (lf 792721505079378060) (lf 3228009) (lf 792726998274670634) (lf 792721505079378060)) (node (lf 1089971177462849698) (lf 819741997224149020) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1777815) (lf 7527172400960118521908) (lf 1777815) (lf 1777815)) (node (lf 13577312605488242360368) (lf 6567833600744187363340) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10478164998020038606860) (lf 112163272884252) (lf 8707718984583891894322) (lf 10478164998020038606860)) (node (lf 11658900734476825231388) (lf 1117004865827602460) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6241755165) (lf 123159530176596) (lf 6241755165) (lf 6241755165)) (node (lf 16577880247) (lf 1071944682177413140) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 1044931881311469616) (lf 11208302727)) (node (lf 128104984289445) (lf 16107462768) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502109321) (lf 9150666011339979096094) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 14161362986) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080514063) (lf 3195205) (lf 7010609514903689986084) (lf 2080514063)) (node (lf 7449485355) (lf 94567664025616) (lf 7449485355) (lf 7449485355)) (node (lf 62127843434513) (lf 9150404810258172526636) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 127552476479496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801122323) (lf 3252619) (lf 8707709972986590625834) (lf 46732801122323)) (node (lf 12148170917) (lf 927833887449874460) (lf 12148170917) (lf 12148170917)) (node (lf 8120967257) (lf 9298167918430513791028) (lf 8120967257) (lf 8120967257)) (node (lf 16443662515) (lf 103363488743436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805829777) (lf 11274616867) (lf 8781695117560772362300) (lf 10805829777)) (node (lf 139650796011678) (lf 1144046255204073500) (lf 139650796011678) (lf 139650796011678)) (node (lf 1843297) (lf 8855355999663247949896) (lf 1843297) (lf 1843297)) (node (lf 16712016089) (lf 6936768486617095995412) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1106053) (lf 14020088513050138345532) (lf 9002893894868871446548) (lf 1106053)) (node (lf 99517413531813) (lf 13087637548) (lf 8781713156148537688168) (lf 99517413531813)) (node (lf 46734143692805) (lf 9297933719155262193694) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 9372062994310682837068) (lf 1925351) (lf 1925351))) (node (node (lf 7379454313395251101828) (lf 3375389) (lf 1098982773421408318) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 1008922877850550356) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 9371765736944066543656) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 78074452492296) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9346855575561) (lf 3293521) (lf 7231889380094826070054) (lf 9346855575561)) (node (lf 7583703085) (lf 131951059927056) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 8265060173910305767468) (lf 1744981) (lf 1744981)) (node (lf 7584211023) (lf 855771899526365196) (lf 7584211023) (lf 7584211023))) (node (node (lf 2080563219) (lf 3473791) (lf 7010609521500759752752) (lf 2080563219)) (node (lf 11437512780695877238806) (lf 1144013269854748700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 679963) (lf 8855392018564662329398) (lf 679963) (lf 679963)) (node (lf 139104664576181) (lf 801728704132038670) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 14093884496544902529118) (lf 1062939682751217700) (lf 872488965)) (node (lf 1035920284480454790) (lf 1116999922052169780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 9150404802561591132190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3309861) (lf 6567788577942053109796) (lf 13624500363)) (node (lf 59926403915789) (lf 774698303697944592) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 9150503887250951602216) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052578913616040) (lf 90169080578056) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 88520417992845) (lf 3440993) (lf 8781496947082539794470) (lf 88520417992845)) (node (lf 16174686377) (lf 9150539902853831098384) (lf 16174686377) (lf 16174686377)) (node (lf 974937) (lf 9150404814656219037748) (lf 974937) (lf 974937)) (node (lf 1974385) (lf 6567788564747913576460) (lf 1974385) (lf 1974385))) (node (node (lf 1946378259) (lf 1144021517400522768) (lf 8707908134668730171440) (lf 1946378259)) (node (lf 16711606441) (lf 16643981340) (lf 16711606441) (lf 16711606441)) (node (lf 1663131) (lf 116561923440716) (lf 1663131) (lf 1663131)) (node (lf 9298276040562678857908) (lf 103363622961166) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 855777398426681386) (lf 13221601413)) (node (lf 97318121824421) (lf 13423370312) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 9371846796239801221150) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 1310803) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 3359031) (lf 6936768495413189017636) (lf 112709673787531)) (node (lf 103915460010125) (lf 9297870661063897497616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998050958) (lf 6715425585324827770924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727060930637) (lf 8707655911099364409352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422724115) (lf 3195245) (lf 9002803834970951778346) (lf 3422724115)) (node (lf 1482805) (lf 927828389891653660) (lf 1482805) (lf 1482805)) (node (lf 1827015) (lf 9298059832039456702516) (lf 1827015) (lf 1827015)) (node (lf 132507192074417) (lf 8560081960708442816524) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960965571011592206) (lf 138551552344092) (lf 134152364916786) (lf 10551960965571011592206)) (node (lf 139100905971885) (lf 1117005965339246620) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980386013) (lf 139652204838996) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 6567779561946705330196) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 11812470832) (lf 13356032135)) (node (lf 11879653513) (lf 16644595832) (lf 11879653513) (lf 11879653513)) (node (lf 972888033719779464) (lf 9372062969021915398174) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870068535266164902) (lf 14966718512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497671) (lf 3342661) (lf 9002857874867945439268) (lf 2080497671)) (node (lf 4228259855) (lf 9297933711458680799248) (lf 4228259855) (lf 4228259855)) (node (lf 62128917192781) (lf 112161729380396) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 6051171644292049518604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704687637) (lf 3449251) (lf 8560145027595900534826) (lf 5704687637)) (node (lf 134702322573477) (lf 1134999473395925020) (lf 134702322573477) (lf 134702322573477)) (node (lf 991321) (lf 9372062981116543303732) (lf 991321) (lf 991321)) (node (lf 9224480056519836713138) (lf 882782498147827724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123156108132496) (lf 900827139132686376) (lf 129754989428796) (lf 123156108132496)) (node (lf 1564849) (lf 6641584558137745408030) (lf 1564849) (lf 1564849)) (node (lf 1585320401457315920) (lf 9298086864632337252424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615731) (lf 8560081965106489327636) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1597573) (lf 139105067245757) (lf 129752305074196) (lf 1597573)) (node (lf 125906229469349) (lf 1135014320024813612) (lf 134156257230956) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 7379508364282998194206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 9298239990318203011150) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3490077) (lf 127554087092304) (lf 1138699)) (node (lf 59926403964965) (lf 1080987068958376032) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 116559507521576) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 747685508200841224) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898505) (lf 3473749) (lf 6567833615037838524454) (lf 44531361898505)) (node (lf 26941055115281) (lf 7527172381168909221904) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 8265096202707324796972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090831) (lf 1071944681640542220) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546503) (lf 756683904920084496) (lf 8781496952580097933360) (lf 10671546503)) (node (lf 12282388631) (lf 927841584031383580) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825608356753915930) (lf 9150593966940080570422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028021) (lf 6272631653468280750094) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1409392645) (lf 115457101795695841518534718) (lf 765703206855852070) (lf 1409392645)) (node (lf 26940786663461) (lf 12215148598) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 112160789856286) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 116009215295500) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932939) (lf 3424553) (lf 8707610890496253411364) (lf 42333143932939)) (node (lf 97318390292621) (lf 900799095143366672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464460) (lf 8265096200508301541416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960523) (lf 7010510420318724866056) (lf 7449960523) (lf 7449960523))) (node (node (lf 97317584773263) (lf 3539297) (lf 8560172046994641551398) (lf 97317584773263)) (node (lf 1466419) (lf 9371954874934276915216) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 112162266251316) (lf 974919) (lf 974919)) (node (lf 62129856913489) (lf 6494019602851450667020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579283) (lf 98966985670684) (lf 129754184122416) (lf 10671579283)) (node (lf 2039977) (lf 1080973869248479260) (lf 2039977) (lf 2039977)) (node (lf 6510321749) (lf 138552156323916) (lf 6510321749) (lf 6510321749)) (node (lf 8121147447) (lf 747685509006147604) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 1062942981286101034) (lf 7231862348606289805445)) (node (lf 11879653543) (lf 13826023502) (lf 11879653543) (lf 11879653543)) (node (lf 99135164195684672269221896) (lf 9150512888952648220702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 1004399484933111844) (lf 7047274535) (lf 7047274535))) (node (node (lf 774698310208405636) (lf 3178813) (lf 8707655926492527198244) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 7379454313390888255504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 7600869300864496861228) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630956) (lf 8560136001704948105224) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013707411) (lf 3285391) (lf 801734197529428010) (lf 12013707411)) (node (lf 29140480991253) (lf 1116979577059786780) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 8855364995867386429492) (lf 2023575) (lf 2023575)) (node (lf 132507124990128) (lf 6936777489418304241676) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 105014166282383) (lf 878301993499017246) (lf 104466221613116) (lf 105014166282383)) (node (lf 8523341879) (lf 1117009263874179100) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 139653010145376) (lf 794719) (lf 794719)) (node (lf 13872496543863466164312) (lf 9002749779680795328532) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1140924421) (lf 3457297) (lf 1044932980823097394) (lf 1140924421)) (node (lf 8560081976655523119240) (lf 16913031292) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044953874296242312) (lf 98967321215016) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500754985) (lf 12617244732) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 87420906365063) (lf 3408201) (lf 8781505953182282924068) (lf 87420906365063)) (node (lf 2886000655) (lf 8264952072126085890064) (lf 2886000655) (lf 2886000655)) (node (lf 53331750363153) (lf 131952938975276) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307497500845) (lf 6051198665889813790732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 3187075) (lf 107763548586026) (lf 117110136283283)) (node (lf 12148056213) (lf 900814488306286620) (lf 12148056213) (lf 12148056213)) (node (lf 15101272265) (lf 113261912113206) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867109) (lf 9395896332) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 417827) (lf 1080956280485314600) (lf 127556100358206) (lf 417827)) (node (lf 1548449) (lf 8264898036627138740254) (lf 1548449) (lf 1548449)) (node (lf 123709958095008) (lf 9372062992111659581512) (lf 123709958095008) (lf 123709958095008)) (node (lf 17114833147) (lf 8560090972305744085012) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597575) (lf 139104127525053) (lf 765702107344224292) (lf 1597575)) (node (lf 8412526040113757855906) (lf 878301994975412276) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 8264952079822667284510) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 9150593983432754987092) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3440927) (lf 1071984265401319528) (lf 9597722763)) (node (lf 33538393350181) (lf 1117024662070427760) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 138549740404776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 1044923083607834632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398541) (lf 3424599) (lf 96768163708966) (lf 44533509398541)) (node (lf 11216124826914660876304) (lf 9298059812248247402512) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134704470204565) (lf 9371954890327439704108) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485263) (lf 6493992581253686394892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 153933104447496) (lf 9663963152) (lf 8707718983484380266544) (lf 153933104447496)) (node (lf 16577388711) (lf 1135007169977434140) (lf 16577388711) (lf 16577388711)) (node (lf 1810587) (lf 9372080996614564446262) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 8707601871202370748430) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 1148555359906676926) (lf 91270203179046) (lf 4630683653)) (node (lf 57727649128487) (lf 954870335600754742) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 131951999451166) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 122606553661476) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3211569) (lf 6936741473815424745508) (lf 42334217805837)) (node (lf 130303739125925) (lf 1116971880478375952) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 9298167911833444024360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 6936741458422261956616) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773257) (lf 3309923) (lf 6567833617236861780010) (lf 97317584773257)) (node (lf 92487031301390908245950482) (lf 9372062961325334003728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777875) (lf 131953475846196) (lf 1777875) (lf 1777875)) (node (lf 62129722695729) (lf 7231889365801174908940) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537050976269) (lf 286748) (lf 9002857882564526833714) (lf 33537050976269)) (node (lf 68723570810925) (lf 927853678659469340) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241820749) (lf 131955220676686) (lf 6241820749) (lf 6241820749)) (node (lf 17114800375) (lf 846764700808478740) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 801737501433020464) (lf 4764803079)) (node (lf 15637749927) (lf 14228676692) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147973) (lf 9298113863140357341214) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 14966620196) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3244351) (lf 7010564478907416199204) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 9150341744470226436112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 9371756731943835041836) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873101) (lf 104462731952136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 3482023) (lf 7010609518202224869418) (lf 1220629)) (node (lf 64325524299813) (lf 819747494782369820) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385289) (lf 9150539922645040398388) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 7231970430594467725324) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140627843104918) (lf 1144021518340046878) (lf 1062952873400860732) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 1135030259721961500) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 138555109113976) (lf 1843423) (lf 1843423)) (node (lf 16712130805) (lf 6494019607249497178132) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4899282953) (lf 3178773) (lf 855787294031331388) (lf 4899282953)) (node (lf 94569476931722) (lf 17047249022) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893214411) (lf 8855247895680004816936) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 6493884492663606050824) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955783) (lf 3391821) (lf 8781695104366632828964) (lf 113810124955783)) (node (lf 7449436175) (lf 100065222246416) (lf 7449436175) (lf 7449436175)) (node (lf 101553901350691461164236816) (lf 7527172396562072010796) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8855504637150434525356) (lf 8707529812508821061644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116560313360530) (lf 3416479) (lf 9003074050948594499626) (lf 116560313360530)) (node (lf 134702859460773) (lf 1144008871808172060) (lf 134702859460773) (lf 134702859460773)) (node (lf 778333) (lf 136351656640566) (lf 778333) (lf 778333)) (node (lf 66528305913909) (lf 129751768203276) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1466531) (lf 1134999473395925027) (lf 129755526299716) (lf 1466531)) (node (lf 565315) (lf 9371702681051725103134) (lf 565315) (lf 565315)) (node (lf 876647) (lf 8265096220299510841420) (lf 876647) (lf 876647)) (node (lf 17114816747) (lf 8560136008302017871892) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675347548) (lf 104463537258516) (lf 155653)) (node (lf 88255274414894044227608610) (lf 11543085091) (lf 15838576720) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 7527046288075924013086) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9298239989218691383372) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3473689) (lf 12617777212) (lf 110512261177481)) (node (lf 1417261) (lf 1135019267223158860) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8264961092519480180776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 6272532570977943535624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927828394321764486) (lf 3457359) (lf 6494019617145101828134) (lf 927828394321764486)) (node (lf 1450033) (lf 113259361976336) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 9298059827641410191404) (lf 1728707) (lf 1728707)) (node (lf 69826572574827) (lf 765699906978791436) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253975) (lf 3383707) (lf 7010564485504485965872) (lf 253975)) (node (lf 34638307680295) (lf 1008905279020367900) (lf 34638307680295) (lf 34638307680295)) (node (lf 778267) (lf 8265060179407863906358) (lf 778267) (lf 778267)) (node (lf 139104933028083) (lf 747685508603494414) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1597587) (lf 9335178535360133824700) (lf 882795697656070180) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 954870335466537012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 7527091324072197799966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 9298276029010826690656) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3195173) (lf 16375873652) (lf 11476787339)) (node (lf 59926672416781) (lf 1135043458626453624) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 9298059825442386935848) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 6936714436824497684488) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035389090457605750792) (lf 3318163) (lf 8707664934791293583398) (lf 10035389090457605750792)) (node (lf 16174686381) (lf 9298077826646756917264) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 7379517383576880857140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374734) (lf 8707601870102859120652) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 153937533632520) (lf 1080971122617221136) (lf 8707746005082144538672) (lf 153937533632520)) (node (lf 16711606453) (lf 14227767324) (lf 16711606453) (lf 16711606453)) (node (lf 2056403) (lf 136352864600136) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 96766553096206) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 792727003643379754) (lf 13221568645)) (node (lf 57727649128457) (lf 1135014320695902262) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453641) (lf 8855337962174994251806) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 122608298491966) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017453136196747268) (lf 3277107) (lf 9002776810074652622884) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 6715326490739862650896) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 9298275998224501112872) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 7010555456314998652936) (lf 15772246187) (lf 15772246187))) (node (node (lf 792721505079378056) (lf 3309929) (lf 8560081977201117233194) (lf 792721505079378056)) (node (lf 8929043885775664726162) (lf 10603446300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728711) (lf 7822320306140008218676) (lf 1728711) (lf 1728711)) (node (lf 13577312604388730732592) (lf 6936768482219049484300) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 85837127663780156267462668) (lf 123158389325852) (lf 104465550524466) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 1135019264605519900) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 131955623329876) (lf 8389369885) (lf 8389369885)) (node (lf 17114783975) (lf 10738630676) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 1062946279820984368) (lf 13355786375)) (node (lf 11342749833) (lf 16107044931) (lf 11342749833) (lf 11342749833)) (node (lf 128106595131529) (lf 9298239963929923944478) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1004406082808283184) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 3227973) (lf 846766895268331556) (lf 43432789811215)) (node (lf 4228259879) (lf 7600833256674315042832) (lf 4228259879) (lf 4228259879)) (node (lf 53331750395977) (lf 9297978762848117375020) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 129751499767816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1946329093) (lf 3375481) (lf 8781496949281563050026) (lf 1946329093)) (node (lf 12148170901) (lf 1008898681950502940) (lf 12148170901) (lf 12148170901)) (node (lf 794713) (lf 9371954894725486215220) (lf 794713) (lf 794713)) (node (lf 16846348531) (lf 8560145011103226118156) (lf 16846348531) (lf 16846348531))) (node (node (lf 123705863954577) (lf 11275624488) (lf 127555966140476) (lf 123705863954577)) (node (lf 1564861) (lf 1135043453861691420) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 9298077857433082495048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121531563521933528) (lf 7010555462912068419604) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1138821) (lf 114852565098911132447113276) (lf 107762072190996) (lf 1138821)) (node (lf 95119098552453) (lf 918841537910636588) (lf 129757942218856) (lf 95119098552453)) (node (lf 55531042086981) (lf 9371720695450234617886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 9372081008709192351820) (lf 1990887) (lf 1990887))) (node (node (lf 900812293645844612) (lf 3391773) (lf 12751994942) (lf 900812293645844612)) (node (lf 59926672416811) (lf 1080980471888609364) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 109962437656616) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915945) (lf 6936642379230459625480) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26939175854093) (lf 3375445) (lf 8560054953404329705510) (lf 26939175854093)) (node (lf 3288670225) (lf 136349106503696) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 8855355984270085161004) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523735143) (lf 882793497290637324) (lf 8523735143) (lf 8523735143))) (node (node (lf 3691241495) (lf 3506559) (lf 7231970450385677025328) (lf 3691241495)) (node (lf 11437512784544503480342) (lf 12214255644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007691) (lf 9150539923744552026166) (lf 1007691) (lf 1007691)) (node (lf 134706483601589) (lf 1071944681774759950) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409359877) (lf 14093884496544902398014) (lf 1071946882005975076) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1135006070465789987) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 9297978755151535980574) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9372063014101892137072) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 6936723459416915230756) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 810727101253779472) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472097464516) (lf 9298077839840896450600) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1925227) (lf 6272640657369000624136) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 3473761) (lf 103365233573926) (lf 97316511015053)) (node (lf 132503030800529) (lf 8855446040869469945872) (lf 132503030800529) (lf 132503030800529)) (node (lf 729111) (lf 9297978767246163886132) (lf 729111) (lf 729111)) (node (lf 62129856946281) (lf 6936723446222775697420) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946378251) (lf 107212987154460) (lf 9003056039848619868208) (lf 1946378251)) (node (lf 1482921) (lf 16912449564) (lf 1482921) (lf 1482921)) (node (lf 2056347) (lf 123158993305676) (lf 2056347) (lf 2056347)) (node (lf 2023543) (lf 1071934784022380558) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 882798996190953514) (lf 11074183301)) (node (lf 11342766245) (lf 13691543628) (lf 11342766245) (lf 11342766245)) (node (lf 57729259970569) (lf 9150503881753393463326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1728672) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3424567) (lf 7010555471708161441828) (lf 95117487743109)) (node (lf 130304812884133) (lf 9371657637358869921808) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770998018190) (lf 98967589650476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727060930605) (lf 96766150443016) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 96768432144426) (lf 82814444134824463330082835)) (node (lf 33538661834789) (lf 954849988058529820) (lf 33538661834789) (lf 33538661834789)) (node (lf 1826967) (lf 9371846808334429126708) (lf 1826967) (lf 1826967)) (node (lf 132507057856689) (lf 8707655913298387664908) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777399830) (lf 139651063988252) (lf 8560145037491505184828) (lf 10551960982613777399830)) (node (lf 138551150149804) (lf 1135020364117164060) (lf 138551150149804) (lf 138551150149804)) (node (lf 14832804045) (lf 131956428636256) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164312) (lf 6936714443421567451156) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1122313) (lf 3375377) (lf 846774597218435122) (lf 1122313)) (node (lf 15637815465) (lf 16912449571) (lf 15637815465) (lf 15637815465)) (node (lf 1044945627757707400) (lf 9372080983420424912926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 14966734898) (lf 1908841) (lf 1908841))) (node (node (lf 5301854223) (lf 3162439) (lf 103365099356196) (lf 5301854223)) (node (lf 7449600049) (lf 9371720687753653223440) (lf 7449600049) (lf 7449600049)) (node (lf 53331750395921) (lf 113261241024556) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 6936615359831718608908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190509573) (lf 3473785) (lf 8707718980185845383210) (lf 46731190509573)) (node (lf 12685058213) (lf 1144006672784883740) (lf 12685058213) (lf 12685058213)) (node (lf 15101272277) (lf 9372080995515052818484) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 954870334661230632) (lf 130854501072956) (lf 303139)) (node (lf 1564833) (lf 6715371534432717832222) (lf 1564833) (lf 1564833)) (node (lf 123709958095064) (lf 9298239987019668127816) (lf 123709958095064) (lf 123709958095064)) (node (lf 8389615723) (lf 8707655917696434176020) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1138823) (lf 139105067180221) (lf 130851816718356) (lf 1138823)) (node (lf 99517413499013) (lf 1144008874291871788) (lf 134156391448686) (lf 99517413499013)) (node (lf 117111747322053) (lf 7527082316872943042590) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 9372026966613175435342) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3522845) (lf 130852622024784) (lf 1006739467)) (node (lf 33538124898317) (lf 1117015865977405536) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 123156577386536) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388457) (lf 765699906710355976) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44533509398543) (lf 3490133) (lf 6936768496512700645414) (lf 44533509398543)) (node (lf 62125695672361) (lf 7600959357463881646096) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974708232082422267924) (lf 9150539918246993887276) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203907735783) (lf 1098966279404814348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282224791) (lf 756683906732064784) (lf 9002857881465015205936) (lf 12282224791)) (node (lf 16577388723) (lf 954863182198259740) (lf 16577388723) (lf 16577388723)) (node (lf 1827037) (lf 9371954895824997842998) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 6493992582353198022670) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483134469) (lf 140204578824383) (lf 792724804620124198) (lf 2483134469)) (node (lf 22542605918217) (lf 12214362166) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 113260301500446) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 122606285062156) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 3457321) (lf 91270471270436) (lf 24740957921293)) (node (lf 130304007577771) (lf 918813493921284112) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 8855392010868080934952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 3162467) (lf 11140726822) (lf 88520417976457)) (node (lf 63225610002451) (lf 9298239956233342550032) (lf 63225610002451) (lf 63225610002451)) (node (lf 581655) (lf 113261777895476) (lf 581655) (lf 581655)) (node (lf 62129856913457) (lf 6567806579146423091212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579275) (lf 107214463729692) (lf 130853695766576) (lf 10671579275)) (node (lf 136351657132200) (lf 1117002666804314140) (lf 136351657132200) (lf 136351657132200)) (node (lf 6510321741) (lf 139651667968076) (lf 6510321741) (lf 6510321741)) (node (lf 7986896951) (lf 765699907515662356) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1071950180540858410) (lf 1105927)) (node (lf 97318121824393) (lf 14227767331) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527523827993837576) (lf 9298086841542593069086) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 1004406082002976804) (lf 7449927719) (lf 7449927719))) (node (node (lf 918813498284261508) (lf 3244349) (lf 9002803831672416895012) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 7600815242275805528080) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 7822230229749414133804) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 8707709954294892953608) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 3375473) (lf 8560090984400371990570) (lf 12013723795)) (node (lf 64324987412517) (lf 1134993975837704220) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 9298086853637220974644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507124957360) (lf 8707664920497642422284) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 105014032031895) (lf 10940039198) (lf 8707746011679214305340) (lf 105014032031895)) (node (lf 69823216672799) (lf 1135023662652096540) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 136355548954736) (lf 778319) (lf 778319)) (node (lf 1693419988264484952) (lf 90169885884436) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 2751602697) (lf 3522833) (lf 1062947379332612146) (lf 2751602697)) (node (lf 1400875) (lf 17046683683) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 7527082322370501181480) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 14966816828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113809185431687) (lf 3424585) (lf 104464611000356) (lf 113809185431687)) (node (lf 7449436199) (lf 9150395787665754980368) (lf 7449436199) (lf 7449436199)) (node (lf 62127843385361) (lf 136350985551916) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127393965) (lf 6272559594774731063308) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 3219847) (lf 11409162282) (lf 117110136283269)) (node (lf 16443154597) (lf 918828887084204060) (lf 16443154597) (lf 16443154597)) (node (lf 16711950553) (lf 116560447045686) (lf 16711950553) (lf 16711950553)) (node (lf 68727597867093) (lf 127552744914956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351843) (lf 1080971124227833896) (lf 134153170223166) (lf 1351843)) (node (lf 12685025441) (lf 8855193846986918133790) (lf 12685025441) (lf 12685025441)) (node (lf 123709958062240) (lf 9372081006510169096264) (lf 123709958062240) (lf 123709958062240)) (node (lf 16980599027) (lf 9002812830075578630164) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1204363) (lf 1139548161054703836) (lf 792723705108496420) (lf 1204363)) (node (lf 8412490009117514285188) (lf 12080021539) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 9150395795362336374814) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 9371954912317672259668) (lf 1597603) (lf 1597603))) (node (node (lf 10403029131) (lf 3473695) (lf 15570567272) (lf 10403029131)) (node (lf 26941055082509) (lf 1135039055815114787) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 139649252048936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 1098966279136378888) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44533509398537) (lf 3473751) (lf 6936777503711955402790) (lf 44533509398537)) (node (lf 11879686313) (lf 7600977371862391160848) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 9150666019036560490540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452495) (lf 6567779557548658819084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056275651919880) (lf 10939924496) (lf 8781505959779352690736) (lf 1261056275651919880)) (node (lf 105015642841255) (lf 1144014369366392860) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827019) (lf 113263120072776) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 6936741461720796839950) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630814725) (lf 1148553160883421374) (lf 1044926383753330726) (lf 4630814725)) (node (lf 57727112241161) (lf 1008913531129298998) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 136350046027806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 122606956314666) (lf 15638241445) (lf 15638241445))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 7010528450110397169700) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 1134986279256293392) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 9371954888128416448552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 7010528434717234380808) (lf 16846282987) (lf 16846282987))) (node (node (lf 6493974569610265067656) (lf 3342691) (lf 6936768498711723900970) (lf 6493974569610265067656)) (node (lf 11289920812058490978322) (lf 9372080975723843518480) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827033) (lf 136351522422836) (lf 1827033) (lf 1827033)) (node (lf 62129722499121) (lf 8707628891700623392780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478020865789331144716) (lf 1335324) (lf 103366038880306) (lf 10478020865789331144716)) (node (lf 68723570810909) (lf 954875276826345500) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 136353267253326) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 87970862989332) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 846773497706807344) (lf 2617368583)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 9371900839435329765406) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1004399485335765034) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401540) (lf 3350935) (lf 8707664933691781955620) (lf 918828891648401540)) (node (lf 3288686631) (lf 9297915697060171284496) (lf 3288686631) (lf 3288686631)) (node (lf 44535523123217) (lf 100067101294636) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639757) (lf 107761266884616) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946329107) (lf 3391859) (lf 7231970447087142141994) (lf 1946329107)) (node (lf 64325524299797) (lf 11274616860) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901717) (lf 9371900851529957670964) (lf 8120901717) (lf 8120901717)) (node (lf 111830139851395719213236274) (lf 846753701128798220) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8191210140627843104910) (lf 819747494782369827) (lf 1071960072789819452) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 1144037459110920220) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 139654620758136) (lf 1827023) (lf 1827023)) (node (lf 16712130793) (lf 6936741465019331723284) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 79791760605864921497911300) (lf 3293461) (lf 882808891795603516) (lf 79791760605864921497911300)) (node (lf 128654404575394) (lf 1144024269602144328) (lf 128654404575394) (lf 128654404575394)) (node (lf 15772262603) (lf 9150395800859894513704) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 630578719991365640) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 711647915559436422) (lf 3457357) (lf 127554355527716) (lf 711647915559436422)) (node (lf 4228177935) (lf 7822239221555506102288) (lf 4228177935) (lf 4228177935)) (node (lf 696403) (lf 7600959372857044434988) (lf 696403) (lf 696403)) (node (lf 9298240007368015970476) (lf 9002677717688710758412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087049461892) (lf 3441021) (lf 129753781469226) (lf 954862087049461892)) (node (lf 134702859460757) (lf 819754091852234780) (lf 134702859460757) (lf 134702859460757)) (node (lf 761931) (lf 138550679928886) (lf 761931) (lf 761931)) (node (lf 68727329169461) (lf 130851279847436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 1134999476013858856) (lf 130855037943876) (lf 1351717)) (node (lf 581699) (lf 6641602572536254922782) (lf 581699) (lf 581699)) (node (lf 942187) (lf 8855392030659290234956) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 8707709960891962720276) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 90119) (lf 14020088513050675347516) (lf 882786896194338836) (lf 90119)) (node (lf 88255274378863047984037892) (lf 11544059948) (lf 15972810832) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 8264916051025648255006) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9372026965513663807564) (lf 1876163) (lf 1876163))) (node (node (lf 756683911430455428) (lf 3490073) (lf 1062953976402378814) (lf 756683911430455428)) (node (lf 26941055131685) (lf 1135019269370642508) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 9150404808059149271080) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 7010402333927667777544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394254614662) (lf 3211601) (lf 6567806593440074252326) (lf 927828394254614662)) (node (lf 3288703017) (lf 116557896908816) (lf 3288703017) (lf 3288703017)) (node (lf 1990867) (lf 9371846803936382615596) (lf 1990867) (lf 1990867)) (node (lf 69826572574799) (lf 792721504743063564) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 188423) (lf 3408255) (lf 8707664940288851722288) (lf 188423)) (node (lf 30239992635415) (lf 1116991671687872540) (lf 30239992635415) (lf 30239992635415)) (node (lf 680011) (lf 9298077847537477845046) (lf 680011) (lf 680011)) (node (lf 136905641320661) (lf 765699907113009166) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 7158066364012550996100) (lf 1139544861982818492) (lf 90170691551268) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 1008913530995081268) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 7822239229252087496734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 9372063005305799114848) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3227941) (lf 6272640672762163413028) (lf 13624270987)) (node (lf 33538124849165) (lf 711647907975233552) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 8265060171711282511912) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150634525732254580904) (lf 8560027915313891016712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035389090457605734408) (lf 3375457) (lf 8560136018197622521894) (lf 10035389090457605734408)) (node (lf 132503030833297) (lf 8855364976076177129488) (lf 132503030833297) (lf 132503030833297)) (node (lf 778329) (lf 7600878312461798129716) (lf 778329) (lf 778329)) (node (lf 1144046262788341966) (lf 90169349013516) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1269787) (lf 1134996725959720976) (lf 107763951239216) (lf 1269787)) (node (lf 1499305) (lf 15033171996) (lf 1499305) (lf 1499305)) (node (lf 1728667) (lf 138551887888456) (lf 1728667) (lf 1728667)) (node (lf 9150688575524852891828) (lf 846754800640425998) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 10000375941) (lf 3260675) (lf 801734202898137130) (lf 10000375941)) (node (lf 10920688686960707141640) (lf 1144021519950659638) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729259986953) (lf 9150485867354883948574) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 134154579869812) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098436) (lf 3309875) (lf 93469494558756) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 86871082516496) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998051014) (lf 9372062974519473537064) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941613) (lf 7231916385199915925512) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079361672) (lf 3342697) (lf 8707655929791062081578) (lf 792721505079361672)) (node (lf 1089970077883973778) (lf 900806791724777500) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023635) (lf 8265042163909842763828) (lf 2023635) (lf 2023635)) (node (lf 132507192107241) (lf 7010555458514021908492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164998020038557708) (lf 131954482479132) (lf 127555295051826) (lf 10478164998020038557708)) (node (lf 16980091061) (lf 1144026463994478620) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 136353669906516) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 6272631656766815633428) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 1071953479075741744) (lf 11208351879)) (node (lf 15637749925) (lf 16107724912) (lf 15637749925) (lf 15637749925)) (node (lf 128107668906121) (lf 9372026940224896368670) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 950363986791481392) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301739535) (lf 3260741) (lf 8560136017098110894116) (lf 5301739535)) (node (lf 3288653839) (lf 8855211853688846254096) (lf 3288653839) (lf 3288653839)) (node (lf 62127843418185) (lf 9371765739143089799212) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 134149546344456) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3557007381) (lf 3408249) (lf 9002857878166480322602) (lf 3557007381)) (node (lf 16443154611) (lf 1080956277062172700) (lf 16443154611) (lf 16443154611)) (node (lf 8120901705) (lf 9372026952319524274228) (lf 8120901705) (lf 8120901705)) (node (lf 16577880243) (lf 8707718963693170966540) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100813471) (lf 13087604776) (lf 8781713131959281877052) (lf 15100813471)) (node (lf 12819341489) (lf 1144050653250650140) (lf 12819341489) (lf 12819341489)) (node (lf 12986944728738600517712) (lf 9371864833728054919240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 7231916391796985692180) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 14020088509751603462204) (lf 9932767252) (lf 1204357)) (node (lf 125905692598437) (lf 1008913530458210348) (lf 134155988795496) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 6715425577628246376478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 9371954909019137376334) (lf 1892547) (lf 1892547))) (node (node (lf 900812294115631238) (lf 3440925) (lf 1098986071956291652) (lf 900812294115631238)) (node (lf 33538124898341) (lf 1117009268907638868) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162629) (lf 112161460944936) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 81372987424776) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 3391829) (lf 8707628905994274553894) (lf 44531361898509)) (node (lf 7583703081) (lf 138548129792016) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632900) (lf 8265069181109560524844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735119) (lf 1044923083876270092) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546515) (lf 3539327) (lf 8560136023695180660784) (lf 10671546515)) (node (lf 12819292339) (lf 900819985864507420) (lf 12819292339) (lf 12819292339)) (node (lf 614427) (lf 9298113876334496874550) (lf 614427) (lf 614427)) (node (lf 139104933028069) (lf 1098966279539032078) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483101701) (lf 14093884496544365527102) (lf 1098968479770247204) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1135014320561684532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 9371765731446508404766) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 9372081028500401651824) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3162407) (lf 7010510435711887654948) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 819734300642738192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990904631520952460) (lf 9371864816135868874792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449976939) (lf 6494001586253917896712) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 3490145) (lf 9002866883166711824422) (lf 88520417992841)) (node (lf 16174686353) (lf 9150593946049359642640) (lf 16174686353) (lf 16174686353)) (node (lf 680007) (lf 9371765743541136310324) (lf 680007) (lf 680007)) (node (lf 62129856946257) (lf 8560036924712169029644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080595987) (lf 92361661374492) (lf 127555160834096) (lf 2080595987)) (node (lf 2039989) (lf 17046683676) (lf 2039989) (lf 2039989)) (node (lf 9224371956932425629850) (lf 131955086458956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147507) (lf 9530114062) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 93469226434602) (lf 13221666949)) (node (lf 92919941079177) (lf 13691805772) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 9298077834343338311710) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1826976) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787525) (lf 3506487) (lf 7231916400593078714404) (lf 112709673787525)) (node (lf 130303739076749) (lf 6715371526736136437776) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 7379508371979579588652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722466349) (lf 6936777487219280986120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 3309933) (lf 6936777505910978658346) (lf 10134659219)) (node (lf 33538661834773) (lf 1008893184392282140) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023623) (lf 8265060178308352278580) (lf 2023623) (lf 2023623)) (node (lf 1085498367919587504) (lf 9002803818478277361676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960982613777399822) (lf 810734797835231262) (lf 8707718990081450033212) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1144027563506122780) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 136354475212896) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264583272) (lf 7010501419716539875348) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1140924423) (lf 3408145) (lf 882803394237464626) (lf 1140924423)) (node (lf 128104984289417) (lf 16912769148) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 94569274638376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642343) (lf 12617146428) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 87420906365067) (lf 3293511) (lf 8560145024297365651492) (lf 87420906365067)) (node (lf 7449485327) (lf 6715425569931664982032) (lf 7449485327) (lf 7449485327)) (node (lf 62127843418129) (lf 116559775957036) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590605) (lf 8707502790911056789516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 3506553) (lf 104465013653546) (lf 46732801187861)) (node (lf 12685058197) (lf 810742494416699420) (lf 12685058197) (lf 12685058197)) (node (lf 14564368585) (lf 109963377180726) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867123) (lf 107761535320076) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 319523) (lf 1008898686447255592) (lf 134153036005436) (lf 319523)) (node (lf 12819243169) (lf 92369580261406) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714764448) (lf 9372026963314640552008) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8523833459) (lf 96766955749396) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1204359) (lf 139104664527069) (lf 134150351650836) (lf 1204359)) (node (lf 125906229502117) (lf 1144021519279570988) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 7600869293167915466782) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 9298276019115222040654) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3359007) (lf 134151156957264) (lf 2885787659)) (node (lf 59927477723179) (lf 1135030264486920288) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947140) (lf 131952670539816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 792721504474628104) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175837705) (lf 3539285) (lf 7010555472807673069606) (lf 26939175837705)) (node (lf 62125695672337) (lf 8855337954478412857360) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771093) (lf 8855446056262632734764) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058063) (lf 10738565132) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159239) (lf 878294295977984016) (lf 103365904662576) (lf 12282159239)) (node (lf 12819292327) (lf 1008906378532012060) (lf 12819292327) (lf 12819292327)) (node (lf 1810635) (lf 9298276005921082507318) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 6936714440123032567822) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630618117) (lf 1148555360443678942) (lf 801732003874881574) (lf 4630618117)) (node (lf 57727112241189) (lf 13087719478) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 116558836432926) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1071979316391034894) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3162411) (lf 6494019616045590200356) (lf 42333143965709)) (node (lf 103915460059301) (lf 927820693310242832) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097415308) (lf 8855446054063609479208) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846266603) (lf 91268592222216) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 3195235) (lf 127554489745446) (lf 97316510998665)) (node (lf 11289650596080848748562) (lf 9372026932528314974224) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 974871) (lf 116560312827956) (lf 974871) (lf 974871)) (node (lf 62129856716849) (lf 6936741460621285212172) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86871821664394) (lf 100066497314844) (lf 134152230699056) (lf 86871821664394)) (node (lf 1548349) (lf 1135017065582231580) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 116562057658446) (lf 8389402717) (lf 8389402717)) (node (lf 8523800631) (lf 792721505279934484) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1098971778305130538) (lf 1006706695)) (node (lf 128104984289447) (lf 14228414548) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 8265096195010743402526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 950363985986175012) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046280383705464964) (lf 3277117) (lf 96768029491236) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 8264898028930557345808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523155985) (lf 8264952087519248678956) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824868412175078228012) (lf 103363220307976) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013756563) (lf 3441009) (lf 8707664936990316838954) (lf 12013756563)) (node (lf 64324987412501) (lf 1144001175226662940) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 9371873829932193398836) (lf 1777753) (lf 1777753)) (node (lf 132506990739632) (lf 97865930522636) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 105014031999119) (lf 13087522846) (lf 107764756545596) (lf 105014031999119)) (node (lf 8523341855) (lf 1144030862041055260) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 138554572243056) (lf 1040479) (lf 1040479)) (node (lf 1693419988130267224) (lf 6494001592850987663380) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 4899086345) (lf 3358995) (lf 1071954578587369522) (lf 4899086345)) (node (lf 3020251147) (lf 17046986878) (lf 3020251147) (lf 3020251147)) (node (lf 7181279307) (lf 7822230227550390878248) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642313) (lf 14966833214) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124972175) (lf 3457353) (lf 107763145932836) (lf 113810124972175)) (node (lf 4228210703) (lf 9297969740255699828752) (lf 4228210703) (lf 4228210703)) (node (lf 62128917192721) (lf 138550008840236) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167116) (lf 6493920523659648335884) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 98966046916740) (lf 3375485) (lf 8781695107665167712298) (lf 98966046916740)) (node (lf 16443154581) (lf 927836086473162780) (lf 16443154581) (lf 16443154581)) (node (lf 16711885001) (lf 123157516910646) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867061) (lf 8781713105571002810380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368227) (lf 1116985077504344104) (lf 1098986069003206724) (lf 1368227)) (node (lf 1450145) (lf 9150341752166807830558) (lf 1450145) (lf 1450145)) (node (lf 843877) (lf 8855365009061525962828) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 97866467393556) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1335435) (lf 1139548161054703804) (lf 801730904363253796) (lf 1335435)) (node (lf 8412526037914533249156) (lf 12080930868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 9297969747952281223198) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 9298276022413756923988) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3490079) (lf 1071986464424575084) (lf 11476770955)) (node (lf 59926672416805) (lf 1135039055815114819) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 7527172394363048755240) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 10738532360) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035244958226898321416) (lf 3490135) (lf 7010564480006927826982) (lf 10035244958226898321416)) (node (lf 97318390276241) (lf 8265060158517142978576) (lf 97318390276241) (lf 97318390276241)) (node (lf 8117540287063797563540) (lf 9372062976718496792620) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017742) (lf 6936714439023520940044) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 153937533648916) (lf 9664225296) (lf 104465416306736) (lf 153937533648916)) (node (lf 105015642742935) (lf 13422362652) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 116561655005256) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 765690007347609614) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 9408965512754617893054) (lf 1062940782262845478) (lf 9463472261)) (node (lf 26940786647049) (lf 1080971125167358006) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 138549069316126) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 122607358967856) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000833945388945089052676) (lf 3309873) (lf 765702101975515172) (lf 81000833945388945089052676)) (node (lf 130304812884139) (lf 1143993478645252112) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 9150666016837537234984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 8560054936911655288840) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3178857) (lf 7010555475006696325162) (lf 720655664502898824)) (node (lf 133602945163411) (lf 756691601501437980) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777863) (lf 138550545711156) (lf 1777863) (lf 1777863)) (node (lf 62129454063665) (lf 9002776796880513089548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164980977407000588) (lf 548892) (lf 855781791104483378) (lf 10478164980977407000588)) (node (lf 68723570745373) (lf 1008918473160097820) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241820701) (lf 138552290541646) (lf 6241820701) (lf 6241820701)) (node (lf 16712130743) (lf 1044923084413141012) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 855780696961564720) (lf 9597689991)) (node (lf 11879653541) (lf 15033983072) (lf 11879653541) (lf 11879653541)) (node (lf 128106595147913) (lf 9150593953745941037086) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1004406082405629994) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3547567) (lf 9002812838871671652388) (lf 1171471)) (node (lf 4228259883) (lf 6641602564839673528336) (lf 4228259883) (lf 4228259883)) (node (lf 62128917192783) (lf 7379517379178834346028) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 9127460872) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704425491) (lf 3195253) (lf 846770193803214890) (lf 5704425491)) (node (lf 64324987297813) (lf 900812289282998300) (lf 64324987297813) (lf 64324987297813)) (node (lf 729173) (lf 8855446060660679245876) (lf 729173) (lf 729173)) (node (lf 16577896691) (lf 8707709956493916209164) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140627843072142) (lf 819747495654899752) (lf 12617121852) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 1117024657037197340) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 139654889193596) (lf 2089183) (lf 2089183)) (node (lf 16712114409) (lf 8707628896098669903892) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 92918464454791) (lf 3375385) (lf 1062952876890751036) (lf 92918464454791)) (node (lf 1053936882281627786) (lf 1008918479804039244) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 9371756729744811786280) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 8559919828922833928200) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7600770206283894702214) (lf 3490125) (lf 9003074047650059616292) (lf 7600770206283894702214)) (node (lf 7449600039) (lf 9371765723749927010320) (lf 7449600039) (lf 7449600039)) (node (lf 942163) (lf 8265042159511796252716) (lf 942163) (lf 942163)) (node (lf 9298226494919463764140) (lf 81373255860236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313360516) (lf 3506557) (lf 130853293113386) (lf 116560313360516)) (node (lf 134702322458773) (lf 12080021532) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 139650191573046) (lf 1007709) (lf 1007709)) (node (lf 112434528969722038816768052) (lf 134149814779916) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29140078370853) (lf 1135014319756378152) (lf 1062977062656868432) (lf 29140078370853)) (node (lf 614467) (lf 6715389548831227346974) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 9371900864724097204300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732084797) (lf 9002857866071852417044) (lf 68727732084797) (lf 68727732084797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675216444) (lf 8560172037099036901396) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 11543273516) (lf 16375513168) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 9150359766565317345310) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 9298276018015710412876) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3522841) (lf 1071961175657136190) (lf 900799099506311300)) (node (lf 33538393350187) (lf 1135020366734786638) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162635) (lf 9297978760649094119464) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404841) (lf 8781289765007005958152) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3244369) (lf 6936741474914936373286) (lf 1187857)) (node (lf 3288702993) (lf 123154966773776) (lf 3288702993) (lf 3288702993)) (node (lf 1728659) (lf 7600977387255553949740) (lf 1728659) (lf 1728659)) (node (lf 8523751535) (lf 846764700271607820) (lf 8523751535) (lf 8523751535))) (node (node (lf 450583) (lf 3441023) (lf 97868346441776) (lf 450583)) (node (lf 11437512784544503578646) (lf 1135006070465789980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007699) (lf 8265096208204882935862) (lf 1007699) (lf 1007699)) (node (lf 139104664576213) (lf 792721504877281294) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 2089087) (lf 1044925284241702948) (lf 1089541)) (node (lf 1035927981128999074) (lf 1116991674574110772) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 9372081019704308629600) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3260709) (lf 6494001601647080685604) (lf 11476885643)) (node (lf 59927477723173) (lf 756683904920027152) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886822541) (lf 8855355982071061905448) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 8707601867903835865096) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79724190736521) (lf 3408225) (lf 8707709970787567370278) (lf 79724190736521)) (node (lf 11879653521) (lf 9298086833846011674640) (lf 11879653521) (lf 11879653521)) (node (lf 729159) (lf 8264961099116549947444) (lf 729159) (lf 729159)) (node (lf 1144045712696983758) (lf 6272640659568023879692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080612379) (lf 1135014318145765392) (lf 11811815472) (lf 2080612379)) (node (lf 2039991) (lf 16107044892) (lf 2039991) (lf 2039991)) (node (lf 2056395) (lf 139651399532616) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 8707709957593427836942) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 846770199171924010) (lf 11074117765)) (node (lf 10920940892388331929608) (lf 13423108168) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729796874309) (lf 9298059819944828796958) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 134155385176180) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3522869) (lf 6567833613938326896676) (lf 95117487743115)) (node (lf 130304007577741) (lf 9150296708473952649232) (lf 130304007577741) (lf 130304007577741)) (node (lf 999912930287337614) (lf 9372080988917983051816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68726792478797) (lf 8560081958509419560968) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1204243) (lf 3178861) (lf 8781442906086034505770) (lf 1204243)) (node (lf 1089971177395601554) (lf 918821190502694940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728663) (lf 9150485879449511854132) (lf 1728663) (lf 1728663)) (node (lf 132507192107185) (lf 7231916387398939181068) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 136352529055772) (lf 129754318340146) (lf 1302559)) (node (lf 16980091053) (lf 1080977167783411740) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 138552693194836) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 6493992585651732906004) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 1098975076840013872) (lf 11208417415)) (node (lf 128104447385737) (lf 16644333688) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296258756) (lf 9298275992726942973982) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 11811840048) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 3293509) (lf 8707709969688055742500) (lf 2080497675)) (node (lf 7449485351) (lf 9150359758868735950864) (lf 7449485351) (lf 7449485351)) (node (lf 44535388905489) (lf 109962706092076) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091597) (lf 720654015100207116) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704491029) (lf 3424633) (lf 103365502009386) (lf 5704491029)) (node (lf 103915996995749) (lf 1116985074618007580) (lf 103915996995749) (lf 103915996995749)) (node (lf 729161) (lf 9298276004821570879540) (lf 729161) (lf 729161)) (node (lf 16846315699) (lf 104463000387596) (lf 16846315699) (lf 16846315699))) (node (node (lf 15100813457) (lf 900812295390167080) (lf 9003074060844199149628) (lf 15100813457)) (node (lf 12819341473) (lf 1144052852273938460) (lf 12819341473) (lf 12819341473)) (node (lf 1585320401457348696) (lf 8855365006862502707272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523849851) (lf 792714903646765076) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335429) (lf 139105067245805) (lf 127553281785876) (lf 1335429)) (node (lf 99517145063557) (lf 1080971124496269356) (lf 130857722298476) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 98966650126366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 9150666037728258162766) (lf 1892515) (lf 1892515))) (node (node (lf 900812294115631236) (lf 3473693) (lf 13154648132) (lf 900812294115631236)) (node (lf 24741897609229) (lf 1135023667417153620) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 113260972589096) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 738678308946083848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175854089) (lf 3424597) (lf 93469628776486) (lf 26939175854089)) (node (lf 7583703057) (lf 139647641436176) (lf 7583703057) (lf 7583703057)) (node (lf 102762089264516544363790356) (lf 8855364991469339918380) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735787) (lf 1062937482385784844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282159251) (lf 107212047613968) (lf 8707709976285125509168) (lf 12282159251)) (node (lf 12282388647) (lf 918834384642424860) (lf 12282388647) (lf 12282388647)) (node (lf 1007643) (lf 9371900852629469298742) (lf 1007643) (lf 1007643)) (node (lf 139104933028053) (lf 10738581518) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630585349) (lf 14093884494345342271550) (lf 11007164452) (lf 4630585349)) (node (lf 1384489) (lf 12214255651) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 109961766567966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 9372081032898448162936) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3227943) (lf 8560036937906308562980) (lf 15944059559947)) (node (lf 97318390292645) (lf 9663905808) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 9298086847040151207976) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315742763) (lf 6567788562548890320904) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 3514795) (lf 104464745218086) (lf 97316511015049)) (node (lf 1080961228892078224) (lf 9298167898639304491024) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 778263) (lf 109963242962996) (lf 778263) (lf 778263)) (node (lf 62129856946225) (lf 8707610877302113878028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080595979) (lf 107213658325020) (lf 9003074054247129382960) (lf 2080595979)) (node (lf 16711590057) (lf 918844280247222300) (lf 16711590057) (lf 16711590057)) (node (lf 1810525) (lf 136353133035596) (lf 1810525) (lf 1810525)) (node (lf 8523817079) (lf 738678309751390228) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 1044928582776586282) (lf 13221798021)) (node (lf 128104447402149) (lf 13825761358) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 9371864810638310735902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 1004396186398179364) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 3522871) (lf 8560081973902582349860) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 92368640737296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 7527082324569524437036) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 8560090965708674318344) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403094675) (lf 3342701) (lf 7010564482205951082538) (lf 10403094675)) (node (lf 64325524299827) (lf 1080950779503951900) (lf 64325524299827) (lf 64325524299827)) (node (lf 1630359) (lf 9371864822732938641460) (lf 1630359) (lf 1630359)) (node (lf 1085498367919587504) (lf 96766418878476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960982613777367054) (lf 810734798842003486) (lf 8781505966376422457404) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 1008922871206674460) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 138553498501216) (lf 16980353229) (lf 16980353229)) (node (lf 1693419988264583256) (lf 8707601874500905631764) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 4899020807) (lf 3440913) (lf 97867272945714) (lf 4899020807)) (node (lf 15637749897) (lf 16912449603) (lf 15637749897) (lf 15637749897)) (node (lf 1044953874296258696) (lf 9150359772062875484200) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500755017) (lf 14161510460) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113809185431691) (lf 3375433) (lf 8707718976887310499876) (lf 113809185431691)) (node (lf 4228210727) (lf 98965710602256) (lf 4228210727) (lf 4228210727)) (node (lf 62128917192777) (lf 123156845821996) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 720657313635139596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371454885892) (lf 3539321) (lf 8707746001783609655338) (lf 83418980840616371454885892)) (node (lf 16443220149) (lf 11543085084) (lf 16443220149) (lf 16443220149)) (node (lf 16711885013) (lf 112162400469046) (lf 16711885013) (lf 16711885013)) (node (lf 66528306159701) (lf 1062926485121794060) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 352291) (lf 1008913530189774888) (lf 8560172060188781084734) (lf 352291)) (node (lf 1548465) (lf 7379454321087469649950) (lf 1548465) (lf 1548465)) (node (lf 1013431976714764448) (lf 9298276015816687157320) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8523833451) (lf 6936777493816350752788) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1335431) (lf 139104664527037) (lf 747687708834709540) (lf 1335431)) (node (lf 6641602578041397330052) (lf 819754099167117364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 7822230222052832739358) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 9372081009808703979598) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3408159) (lf 1310800) (lf 2885804043)) (node (lf 59926403964941) (lf 1144037463741677664) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 136350717116456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 801728703729385480) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44531361882121) (lf 3359063) (lf 8560081975002093977638) (lf 44531361882121)) (node (lf 62125695639569) (lf 9150485859658302554128) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206549) (lf 9150593961442522431532) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203907735759) (lf 6272631652368769122316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 819742003734659206) (lf 878296495001272336) (lf 8560145030894435418160) (lf 819742003734659206)) (node (lf 12282290327) (lf 1116992771199516700) (lf 12282290327) (lf 12282290327)) (node (lf 2056413) (lf 9372062982216054931510) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 7010501416418004992014) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 1148555360443547838) (lf 846768000148668454) (lf 2483200005)) (node (lf 26940786663433) (lf 918841538581725238) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 123155906297886) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 116009483894820) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3457325) (lf 6567806592340562624548) (lf 42334217707533)) (node (lf 95119232770189) (lf 1080943082922541072) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 9150593959243499175976) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 6494019600652427411464) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773261) (lf 3260771) (lf 129753513033766) (lf 97317584773261)) (node (lf 11289920813158069854242) (lf 9298275985030361579536) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 103367511432038938879508502) (lf 123157382692916) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722695761) (lf 7010528436916257636364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537051025429) (lf 107214597963804) (lf 7010609522600271380530) (lf 33537051025429)) (node (lf 33538661785629) (lf 1144024264971190300) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321693) (lf 123159127523406) (lf 6510321693) (lf 6510321693)) (node (lf 16712130803) (lf 801728704534691860) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 11409817642) (lf 2617319431)) (node (lf 11342766217) (lf 14227767363) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527527676485861384) (lf 9150539910550412492830) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 14161313828) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401546) (lf 3326269) (lf 6936777502612443775012) (lf 918828891648401546)) (node (lf 8707709974640019669132) (lf 8855193839290336739344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 9150395803058917769260) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 8781505937789120135176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 97867943788586) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 810740295393411100) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288981) (lf 8265096207105371308084) (lf 6510288981) (lf 6510288981)) (node (lf 1990771) (lf 7010609501709550452748) (lf 1990771) (lf 1990771))) (node (node (lf 8191075032088930599054) (lf 1008913529518686238) (lf 1044938474622943292) (lf 8191075032088930599054)) (node (lf 1432213954964668446) (lf 1117015860944044060) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 778271) (lf 139654083887216) (lf 778271) (lf 778271)) (node (lf 136905775554793) (lf 6936723450620822208532) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 40134926016521) (lf 3391763) (lf 11946688562) (lf 40134926016521)) (node (lf 10994736873683535806474) (lf 17046683715) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214667) (lf 8264952085320225423400) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642281) (lf 720652915320127496) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955787) (lf 3375437) (lf 8707908128071660404772) (lf 113810124955787)) (node (lf 7449600043) (lf 9371756716550672252944) (lf 7449600043) (lf 7449600043)) (node (lf 101553901283135817486237712) (lf 139649520484396) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368016167084) (lf 6936642381429482881036) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 116558232961156) (lf 3391869) (lf 127554758180906) (lf 116558232961156)) (node (lf 103915996881045) (lf 1080958476085461020) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454554312) (lf 131953610063926) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528306045013) (lf 9003074034455920082956) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1400995) (lf 1116999921246863400) (lf 13153992772) (lf 1400995)) (node (lf 104466222547104) (lf 9297915704756752678942) (lf 104466222547104) (lf 104466222547104)) (node (lf 876645) (lf 9298086866831360507980) (lf 876645) (lf 876645)) (node (lf 17114816755) (lf 7010609506107596963860) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1597579) (lf 1139548161054572732) (lf 846766900637040676) (lf 1597579)) (node (lf 8412526040113556504708) (lf 12080144436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 9371756724247253647390) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 9372062998708729348180) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3522847) (lf 15839002732) (lf 13624254603)) (node (lf 33538393350157) (lf 1135039060579942512) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871749) (lf 8265042157312772997160) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 6125057697579801018376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035389073414974177288) (lf 3359067) (lf 801731998506172454) (lf 10035389073414974177288)) (node (lf 132503030833321) (lf 8855355968876922372112) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406036) (lf 9372080991117006307372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 7010501415318493364236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1261056275651919880) (lf 13087408144) (lf 882802289357127728) (lf 1261056275651919880)) (node (lf 9076653868811560468630) (lf 13690830876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 123158724870216) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 6936768483318561112078) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 1071947981517602854) (lf 10000343173)) (node (lf 57727649128485) (lf 1116999922186387510) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 139648580960286) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 116010423418930) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 3162419) (lf 8560054952304818077732) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 6346391609265000529936) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 9298239969427482083368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 8781415865796572561416) (lf 16040943787) (lf 16040943787))) (node (node (lf 792713258540826760) (lf 3211625) (lf 7231916403891613597738) (lf 792713258540826760)) (node (lf 819754100241744018) (lf 810734797835190300) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2023641) (lf 139650057355316) (lf 2023641) (lf 2023641)) (node (lf 13577312605488510795824) (lf 93467883945996) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10478164998020038606868) (lf 1597468) (lf 8560145031993947045938) (lf 10478164998020038606868)) (node (lf 1423205656064065580) (lf 1080976068271767580) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8389369933) (lf 139651802185806) (lf 8389369933) (lf 8389369933)) (node (lf 17114783987) (lf 1062937482922655764) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 882802294725836848) (lf 10134560903)) (node (lf 97318121808009) (lf 16107044899) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906181) (lf 9298167906335885885470) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1071979318270083114) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973579) (lf 3178821) (lf 97867541135396) (lf 1140973579)) (node (lf 3288686607) (lf 6715389541134645952528) (lf 3288686607) (lf 3288686607)) (node (lf 53331750412305) (lf 8264961094718503436332) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 8707908112678497615880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 3277173) (lf 8560136020396645777450) (lf 46731190509587)) (node (lf 11363716799950764670996) (lf 918826688060915740) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510288969) (lf 9150593965840568942644) (lf 6510288969) (lf 6510288969)) (node (lf 16846332147) (lf 9002857861673805905932) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140077751713934) (lf 878301994170105896) (lf 8707908141265799938108) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 1135039055815114780) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 7600977402648716738632) (lf 1826975) (lf 1826975)) (node (lf 16712114393) (lf 93468420816916) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 92918464454789) (lf 3408153) (lf 1071960076145508412) (lf 92918464454789)) (node (lf 1053936882281627786) (lf 1080976073842098252) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 100066832859176) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 76974940848136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927820697673220230) (lf 3359055) (lf 129753378816036) (lf 927820697673220230)) (node (lf 7449403407) (lf 109960827043856) (lf 7449403407) (lf 7449403407)) (node (lf 679955) (lf 8855337969871575646252) (lf 679955) (lf 679955)) (node (lf 9298240007367613317292) (lf 738678309214519308) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1237015) (lf 3539325) (lf 134151828045866) (lf 1237015)) (node (lf 9002857884217955877012) (lf 900818886352863260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761883) (lf 7527172402059630149686) (lf 761883) (lf 761883)) (node (lf 112434676543674628493180980) (lf 6936642382528994508814) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 55528894341157) (lf 1144006675268616232) (lf 15570108496) (lf 55528894341157)) (node (lf 1614019) (lf 94568603549726) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9298167931624653324364) (lf 1892581) (lf 1892581)) (node (lf 68727732019261) (lf 103364025614356) (lf 68727732019261) (lf 68727732019261)))))))
set_option maxRecDepth 524288 in
private def p40610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e91a819c811b0234004808ea67f172440f52f78d1e4bda94ac6570c6a4a5299ec5d701c2073a99dc0d7266f02d47b0478d8f7217743c1878d0fe24cda99cc16725ff13ec97f5337906a4cd638787130c394c162ea9304a667260c49253318bbe0f64997c19303b14c162f38925130622544c093048bdf17642f7532d836603b40eb53098aba13ec98448cf91ba233a985d30b12194cae492932993062602993c69b0ea94c9608481bca647173c3738820a64317543da83d310554c7e2b185e68bdf15bc2e285eea6031764980531d886211ba98dd24f100d4c664bc8976a62f25ec4878510a62b249c9145313922624bc4be8806a623115c987c90d11e325e4478490f92d2243a986c4fb0aae144492d9228a61725e44c253098a220674983c90d12f221fa982c1cb0a6a20aa981c90d12f2225a980c57325dd4bfe28892fd921e25a444681bea5f7195c41a52f9900e179c927d24f12ed4bde3dc85dd0d0618743fc870f10694bd6280879325e7497430e52f18f061e3430e489d925e2272445c97911154bbe2e485eea5db1f3c975c92d125e25b2974c5dd0f7220da973c7e7100d4b960df92e3912a260c44446ff8bb21bfa970c1b303b1081601d8204a5bf172c209851ca5bb02746ef46678cce19942a952db8d7e1c7a96cc7c5106d4abe957876100461872949c1f50cce4a4a0aac6110c2a05541a252d78c2a18240308228a5ab011406c52d392da4b464978884a59f027406852cd8c8614643d452cb8c6a1a82964c63924ce1a9215dc6350df109fe0fb809d057609fa963c12b01a122e635c809d057e09fa451c8b911454b1640b863d0df94a2605385ac81b70cb406bc0d70016036a452d28911494b0e2ba8552a5831ae413d52bf8e9618d432e82550d414af632187a0a5771acc16b49518cba095493b48538a7a14fc42948d592a2235295cc7f1103d4ade32b871ea56b171428f52b3814609f2958c3f909261042957c1f906ca1d841a148e79246239a956c0d92557128425485aca553094411552a78562027413c52a58cb21872951c2b104fd4a8604a80c2a53f0fe4285840ea53b07e43048611045a00541a3529b83f2004c00d822d0c160d1a94cc093021602ea94bc56d0aa54a563a286a2a52701a4115525f809a497a4a0c96112814a4635986f690c725cc431528f8b9e207a946c3db0e3d20fe41f8006a517190437b528992c2234a214c3ff094e10a2943c3f90c5e142c208528583e6012c1bb821e894715b428f449f8946127c2d648bf92e222fa443c1a110ab215444352838b4e12c2412c5fd128e25c4499481d903a165c412528187fe10a293fc6570d4549f632b86a0a4f70fe4208877f24f323944afc95112bd0b260f980470592085a93bc065045122e64b988b8964b089411380130c120a024a7c1f31649213e427894e915b25c44564d47812a124c6a38276915f07cc02786470439210e42188ae927717f4427893aa4eb1ad435b85ac896b09240f99275043617fc30084b4a4eb002400582290c1209f2461c6b904f9211e42388c2a4e70ffc0278647084921ee1ff804f0c8e109a425c84b10f522d64b888b4896b08a4009827c895f12d42ca84aea4e3030c906c94d10cf248c4334ed790ca238e4b088e29d8707cc027864704353afe4a58ebb92c22292758c62d006e081a6f3c6c3015209fa6efc6bf04f9351e36988b512e2251a592c33f06820034301821e8dff17142b585ec8df71bec30086fe963721ac589c9831129040e31f881a82030404009810289c313846a38b1b09ca133c59244e189c22c6c58a84d3162513862708de109aa379a270c4ed09c2377a6facaf316521dec59b4d4789e6139c26d8df49a033ac49064cbd95e601d46a34b1b96362c7c26c8b1098df31bc33c8d00996732fc65e877319653ac6908872b24253aae7588eab1d6e0b8c75d4eb19d7e3ac416e8eac9d7f0bbc16d8ec29d0f187438a86f89d0b028c35c82809d073a147418e8705ea3afa741c30105ee3a0a742cebb1d0a0be476b48538bb220d42d384c48d531aa45f78c450cee310a428c96b12da214442988f5110a1154299819ea4df256447a526d8bb215c42f646a98d522fd433a8bf28d5319e433d8c608d4f1aa42ff86a69d4b08e41188ea4a4d717642b985eea48b176492252438bb6490a934c09d05620342933c45f08b2154a932c6bf0e41498e360827ca4c3497438e447183660092235c4710a7a11aa92fc3ff0a32190c214525d8d7a1aec2d6525b924e49664bc890ca4af16f42879255837a494e487896911194946445924f92f2249a926c473092d417e811825d20bd492e77f825d1e0949262b885d9248216542f5452f8a6a14bc41552478bb610c4922c479098d490e21884caa48310c42ec84c6a47f17142e48c58a47b17642e385eaa47711e425552398ece0d12392c6bf05011c8e39286090e4548de0d09235912a260c43e5233905648c644e892f13152416053827e89f3112420684f911c225cc482522f8e3203fa36dc6db245b1bb430e46dd8dba1bbc30e522b8ad21f3a2bcc7310e5a477a292c4fb0a4a15e428852298ba2155c2d885e6a44f062c0e552258b6613ac24b52238ba213d42b185e8a44316cc2e884eb243f158c2f1521d8136027c2d6521b8c2a1804025821ea43305441a1521783d6081290ac04501a5) (ReplayFast.packedGroup 6 0x20e62ee8838868b07e41a2434783f20d1a1a1c1f906850cfe0fc833e868307e41a0521983f248620eec5df03b9075e2ef81d683b3177c0ec41db8bbe076a41bc5dd106d20ee2ee883aa6f715c49bd54878fe24ba29e1c3db27854d663df9358917307dc45c495183ea25426f3c1f71bcd12d615784b4a90b15c491e41df8bbe077aa41c4330aa552060e4858d097551fe0c3921f8ac617440d0936d243d51f623c84b0910f221c498547b8aea51e634d87e2a8ef4ed43e754758b6a2202a39c5b50fce1ebc9e55471830e0e2a97dc7c325f551be3cb8787266950860b4942088a719ec22954658dae4ec29f8c3d127294dfe1109036a65b177c99648f58ef623d29bdc5d926f54c7e2ec85750be54c5e2e893f0a61f1deca324955834e4d9a479c95511e523f64be892f11f923d627d85c3077623d24b5c91312f923c6216924d08a223c447c492d8c761a8a47ac80702da4c5a442d30f089d22062e8931f125a24a4497896912da2204a1e451b8ba24dfa229c50100f215a44b585350a620684441888512b224bc47a896d08a61f54202876b0a3551b62b48773277e4ee69dc87d0a8d703b40788024a77f15a42e193bea87b15a403c867b287951a605081b4a8cf11ac23486370cb61a8244ac983112a4e6aa32c5c307764bfa2f3c5d10bcd518e0d3939aa79715849e554618f621f3aa2fc977100d4d0e9a1819892d714042b4867b28b61f4c299896b12da256449788f5110a114c0cc840502b21472a2ec3d52465516e2b480790cf651660d092d30fa5515e23c94558b8e12aaa29c7af0fce170c1dd877527974f2c403545192ca1f2aa27c5d70306072aa26c4ef0e814e160f99384a89705640cc544982b24d4aa23c7f50fe61872a22c96911e5510e9b68198a8771b84a1d489391ba224aa20c92f110a066208ec1b9023950fe1da881ea87b506c0d0543b8dae1872a1cc5c9275934262678d08a86f1f4c4b18981930617544c0882aa5df176497748c192c22302a1ad2eb0fa550ce05a8e7ea8631b9c40e5305a60a14aca17c529246517c62ec81e30be14d5e2ef843126ad50b63d887d2a8570c2ca14c22120654b662ef83df25b123be23984d10ac2174433d8407085a113c25d88ff11dd509e06680248a1f13ec2875425816a0702a11c1650b7a50863bc93088bd717642f5541f8b7a50760b39308a83714d43e948cb913225a446593e8a8331acc9d84cff8cee19ec67f5417876a06faa0ac8ff10d5504e2e093d492ab25a44aa451f8ade147a97fc16d25fd50460b681be9093001c4918848a81f16dc0d3889f8bae227a6efc1f71bbd50360c1819ca81701cc0d052278bae0f4c913539b8bae4e6a436c88b10d950269378882a80f06e47864913925e244a439c8dd10e523fe4c188fe918700f406841a383ee230a0ccc1a30a560662a02c3d127d1500e03c8eaaa8031f8c9ac92f6a7ff163c2be81be8a3f140428f53fd8a5614a41c553fb89f6156c0b687790b7a14429a8c50126a14b7e28092de92af25644ab53f98b9e1b9c40d53f78b5a206c9c386e709054fd63dd86830fc54fce88e912d06a642b29f8c18726e14fbe2e7881aa7db19dc3e944a38a0217343cd84a28a3f1e3c28f53eb919224929cfc55d273d4fa6110838aa7cf059c0df53cb8f9e25de9e58976a7cb170c0b2938b26820672919c5d524654f362b493cca7c715a42e184fb02ce1dcc28893e1a7721f3a9efc76b103d4f763f393d8a77f13ec0b393bea7b705cc0b88024a7b30eec3ba92f8a7af173441153d5816a06f29e9c7870c394ea623c93a8a7a31f3c1ad819ca5db1584914877925d94e562e885b50fce4e529e7c5bb12194f360ce92d30f9d4f2e4bc8964a7932244497897c921b1f9c3d784fb0ab61dcc48653c78b7a059c9e2c18326114e369c687caa46748cc0e553c38f8a4e962ee93a4a78313ec9dfc7730a214ef62e185690ee64ce2997c5990b264cba9ddc5d90be12436288890d122625e44978965130a25f43e588290e56200a9dcd25912c94be62e885610b6a4be2464c98311914ede4b287cea76b4ca44b153b3885a245e4c189170a6d4ec63df87c30c394ebe2c79320a75b17642b885eaa7572624481c95912054ea637384b0a74f059c3b99308a74b1fc441b53a380ea06829d0c79b0b9a207a9cfc16703394e7605a8f14a6cf175c1e99366a7370f3c91353998eea1f3a9cbc5610b6e179a9cac82b2656179a9c9c565272319d43e945e38abe13bc2f1538f8cba1a8a9c6c53108a94e2e0b283bb037d4e2603a819aa6f317543da9378a70f1b5c3fa881aa70b18ec10c53838bbe0f6499892e1036200929b3c7e726ce489a9c0c55f09e2179228fc5cd0a3d4dfe2db931ea6fb1c1c3a052b58a024ad244fd31f030624c40e588dd113d4dee2e385eca6f30f4441553778b56207a9bac35921bd4dce4b488caa6e316dc2b1931f26df06749b6c92926d725a444053698ef64c223dbc7bb0f6e18729b3d23126414d961a7898311920e1a9b1c353205d4d862ee83dd03b216ac41b5333a66622529afc7f90fee18729aec04502ea4d6e00d80d8a6b314143fb8768a6af03d426353558a02172c28f53538a02147a9a8c4130a354d3e23c84aca69b140428d534b925e24b29a4c6b30e8a0aea9a3c151067d4d160ce9343837e4d06445887ea46b069c0c192e50395)) (q (ReplayFast.packedGroup 6 0x124212553b89724eac41455398306038c0cd9257a6d6495aa9bc55103b154d6a538510aa6705a4a53953088a3511422855318b7605a43bd8510908b2354422549f8ace1dac2918405293e1142a97c5a7096554b60218086aa5703840e4551d8fce533e3d7951c92e3159c2038167299e16344b85529810e549e00a8174aa4b240c44d5523a88e16b2a90c7e71051547e0ce85350f9d54763828828aa37010c01e84aeaa3315a40c394eb261221fc3b592591036143c2d384050955545e2d384b12a2b12ac0248426a87f50fc0df55138b82222c47c81bd0b1a125aa88c04501a14c1e9838198aa1f4fec3bc93e0aa1b1b6c23d84aaaa17162c4145509a43a0352a83cb1326524ebe9d79226aa0b1de40b493ccaa0711fc38884c4a8a715a4a2949218d5a188433f86d3124224faa80c7e729ff1ebc414443f887e1f2aa7ec0e107aa073c918882aa9f74c849da922aa5a753ac969942ca9f30f4441554f7803605d2a7ac03d095953ce0518ddea4af22644809256a93f14cc0d044558cea115c22a84050a6614c40cd87cb02b2527aa78c7af105551263b59448898749742618482a9df10c42634fab8e1203947d554eda7ea511c40f54eb830e068248cc7af272919f633e8919127d53a60218422a71b19d49c654e7861e048aa72c63d0ded538e19580830d3a05140a1846b0092538604c80d8831f06540c754d5a9aa242aa6fc5730bd549562e1816724aa4efaa6ec3d5281d536e0c181a7039153662d887732452496c28654d78b6e179c0d3892529ab2c4c0e454d3a4b2249c2f354d1a75612e2a67c4070a1e1254a66c8fb1221532e4938390910b16e420388850a1d53260c68024a98f1ebca62c7e71055530e9ff8806a98325ec40354bf8c861092a5ec47909891ea62e493ba8f471ea430187a2a97715743b985bb276f144498492590a6a4edaa5cc5730be5228e90b88a3063152de1c8925b0a21055e0c68156a96b198c11653818b82059c9cf8407270152ce424891aa963513c44e898b295f1c1c41754ad8f8a20daa55c445122d506e9b5891f0ad2506c9cf54a98ad2059c9df94a7a60e066aa52c09d01b1113e22787caa94717142b585eaa9431ebc3f3945ca92f1dac9155493923e524ca4b8405293f1dac2914879907e21e2a4ec77324555256a4a81a0a937013c323821ea92b4daca4a5499a5d617a2227c531089d525e33a87d4a92b24a42f45493a88a247c33a844f0a621f4aa48c7f11069523ea378834a90311cc25c5405911625829e5c5b70bc94e5e0268424a71711e426353838e0e0f444175381a60e143a9b8c63908414ce6454886701894c367438752a5ff10c423352f592521792960c03f00861472958c0630aa54abe20d934ca5531dac0ac8520831f063c01252a3892a12e447f88f6a4f71e1497a52578ba65202743c6b31d0d351e3158d4689f30fe427c52358b6a4f2a758c5bd25fd3a960c99382964b17449b849838bae48d24bcc5bd267125ce317927a90a3159c428497189f6495a4b4c7b52809259e2d8930c92c3170c9c5495d83f24aba4adc5d127010816319820492b317449cb494983ea4b024a2c1f7164924e60fb92c0926f07dc95149358c564ac2499c1f5255124be11b8ea491bb07ac75841cd8bae07322f4c5d10bd10ce60f88338866f07c419b433b83e20cea19ac1f1066909de0f78276881b0fe4206440f87f2103a208c3f90821144e27d8512840707ac101420783d6081a25dc5d30975144627d85108a1b13ec286482b8baa20aa0e4c5d70391073e2eb81ce905b175441648298baa20a2418c5d5106113062e984c0897f174c25f44b98ba612e225ec5d3097908060f58200918f23744634877925e21da448c92f112121064b0884090b7258442d491992e62462491c97312b923864b988e0924325cc4a448fb92b223ea45bc959116d21c64ac88709167256445948eb92d223aa458c9691161247e4b489668eb725e43ad48ed92f223b2426c979109923e64bc88f88b23260c2c8414b9306052a46dc8db128923a646d88e890eb248c43a49099246242242ec92310b924764b8891c885f25c4217483f92e220fa3adc95b0eb517f649b85fc923b24cc2fe491b927217f248cc9350bf9164648f859091db24842c84537923614da475c9190a6d21de48e8536885f23ac217487591da10ba0a5c8750295213643b814a800f21340034845908a001a420c841000d088e0f682228bc717442f1548d8316072e2eb81ca8bcb158c1c8c5d10bc9054e1b2876102a60e441a153518ada172c9a8482f8baa20ba915c7b124554bee2ee92faa5c3177c970548b83ce4eea9a3c1f9268d4a1e01c9286a56707dc959527783ea49da96ec1f725b93a160fb8e84a913198c932526383ee498a91cc1f924711c960fb8724843f07cc10f421d83e60872210c3ff0841109e1ff84268ed314143b4490583ee24120abc50702ad08660f98218843707cc10d421783e6085a115c1f5045508b60fa822c84f307dc13c45ed8bb217b2114c1f50451089e0fa8226844b07d411245238a02148a28ec5010a39148628085208907100c241442387fe108a212c3ff0849131e2ed84c68be717642f9443b880210ea140c1f7050109ee0fb827a84fb07dc13e44c98bb61322262c5db0989132e2ed84ca899b176c266483d8bba20f241ac5dd1069) (q (ReplayFast.packedGroup 6 0x2b7c983851095cf1c043a64adf8ed61de49d7881c92e316f436286e7180602d42738970942b50e40b385bd03062b7c9848183034e15740b385bd0ed61de45708ce7199601d41e2819b103a21fc373888b27aa33a2509d4390b9215740b381e503ce16f45098d1119ba2ff46038abf1802061c03a938118061b9ca8c4a13a87217242ae816703ca079c2de8a13142a302c5fe8c010fe2061c98493810ed64fe46014a15834e060c92a8d1f0ed633cc3bc92b919ca33243f89302942717240f287c90ae64f7c5738d1f0ed64fd41f583f1290e207440f8a13142a1b84a2348458306069cad9889926d64e7a381c70315be2ffc570884519e91c0e3818cf3075a059c2de8ae918122ff46818bfa95d32ba4570470382ce1c0a4c0c9811249496e92d93faa9632dbca5895e6a97701cc0cc54b1a96233ba98ac88b262905f62e786e7095505e60be800d02f152c6a5881e102ce0e946368ae100e6510c91454b1abc22ffaa1fc3c519954f7eae08c0aa6d31dcc3e753258aea1a6c2334d03830e4da2486c4150dc612aa036c06d19d906061ea94b080db01b45b7890d1a06079c0f2818115be17245ff87af030654145708d1f0ed6332c1e2881f0fca53f2681c181278607940f38aeb1816347c6888d1d0ef20e8466c490d96de01b40c081e503ce340c2ea81670b7a4c944868cf4a64b2b7c0c04d1f8306069c2ae81670b7a54d4288890b122a2c4c44993250391340e5ff8183034e15740b385bd15be2b844228d1f0f8a0f6c41b883b0b2e1c049d68d0309e601d433a819b10fa21fc4418b131116255c0e481bd02161d0256fc3a719e5060656f8180a75f0f145fd52b98306069c0b385bd2a864c2443f876b111606fc67b83b5257149560b385bd2be62bac984887f0fe250fa56fc1e515be2ffc66ec5c919b6060c0d3855d02ce16f43da959107a6225c919898324b21f941da93df0a212b7e0f28bff02ce17242de81e70306495456f8cdd0fe23394af893af10f933760c181a70aba059c2e485bd29764eb466e80752a6a1dac3bc881f078a3322a5dc55d02ce16f4aa187b127c221fca1fc76b111650fa56fc55d15be2bac3d893e10fe254143b58add26070f1440f525599e634462e494de99c7072c981851095cf079c57395c115d52ba62ae95328303059c0f281e703021c0e3818ae929763022574c183108a338caec9542908b060c0d39255277e52a408494d48e0752ec574418199e607940f3855d17fe54cc570406d80da33b2057c165164901b66778b6f1a2257d403693c32bee07843fd95ed0b7a059c914892724b21444287862f0ede48a4493925927f624a49b5888b124a059c5928199283614d40c08185005e19b41fc93290b7a33dc5708a030e0606fc0de83bf015e2112381c58f035620a44248702abdb57b467955f9808e0342afbcb6f2bda344467781670b7a48a449392590a1e33cc202922912524dac0b38b250332506c0c1806b0cd619d42358c00abeb579c5b7537d861e4df2af9d54315bd57c6aa18ce4abdf18d440e55ed96de0e9caf3ccef2bc6336a49dc183164901b65b795e72bda33b2003c93b00da001aaf6ccef2452249c67a95dda4b25772af5c1672975579e67683a72bcd57a63f388f4abcf34445b78cef02ce579c98b8ce2abcf146c49392592a620eb466547038e06246aaf2c91d11bd578e0b39316912b225449255e18306577e0b38b24abbb4efc679528b8d724a2aaedc1a727362c4c492851aabb321f458995b8abaf027413e55d5aa0e2492ae9c8c910f957460219280ab9f100c2d655cd81d60722ae5d49d25d648a2ae4c93110e6048a99ec3d52679571e38b84c4aa67060c1d683b118da01cc67a9533199557169999228ab8748c441755c187d6521aadfc1830fce1ebca7e53f18f6a4fc2adec65726bd4de63f39378ab7701d433a92d2a75f4ca458993af19ed56e61e7933ca44f060c0b4819d261221f42bf8b13244d56de4669373113a56d64c393aeab670f54a2755b1808e087aad7c7af0f9d56b6300827c8d331a3434c861cab5718f43d255a98d661872ad3d2eb2455569648d88e70819568e76b840cab4319dc3ea554f81c6553c25e559f81c60722acec6c916e5566e10d8009045134462ae85631a215666039947eab2f23a4455471ba34a142c7f647198e361c6430e55958c7e1092ac9c7b10fa156460d39226ab1f0f340ee558d834e072aac5c16d1ffd53362dc924d299a1432ac4c0b5080e3c2aac3c7a32b0b1dec0b6958387763ff243bc87712d956064448b1311fe5546aa881c8aaff03840e6557d8c161e82abdc643084155e634e846eaaef559cabad2510bcd55ce4b6934b0bcd1d7e3af87a0aae339342a9556f81320342ab6c431098955ae49394c391164c64a6155698b16126aab3c1a7037d55969a585e4a8cb1b84a3255638dce1d52ab0c0490845557e2d484b0aabb10b4a4054d3a9a61442aadc4270c7e12c2aacc0650459555e09484c6904b4ccc1c846d5904a1b52aaac7f12aa71ee441a54c58f6a5312848c6970c3940e63239280a04b424481c82352049554629984baaa9f16340e4554d8d661be2aa5c5710be5552644581bcaa8f171c9355545a6da4f2a266c54d0999544e05a9512aa87061c9cf554187be0762988c4070b724c4428753e1a7c2144222ac07508a954fe9b78390aa7b) (ReplayFast.packedGroup 6 0xfd41d883ab274a1efcad54afb95f6078498b8c2495f74c5c57d55ab8fe220e4374870f103a1e943228e1aab0700f4069550f82ca3ffaa6ac4d126cb11cc25e5309911607128f9c16500da0edc7ff4e1b85a2363e16c8b8d813a0a02576c8492c5e0ec41d585690ef216f40b693e1202a1eac9d287a290930e9421f88492c5e2bb49fd925912ca245442a816d0ef22bde2b4951e95db15a46c38d8f184a56e40b294531f8636347ff851b07ea07841db89291fda2bec036891f0f9e1dac187881d0dd23622424c43f2c5e15a40c38a1510fe49649fd818702ca2c9480183d11c3510feb1783b107560e94b2083f507e20fac0f2884915da10fc5c691f315ee4c242b48187142a21fc92c93fb18694c266128c2d244f15a40b287790b7a56ca8f9c7a302ca47cc6128c2b0ef2560a8f9c569030e28540b2887f24b24fecb2d8c58971b21245c68569030605940ce887f24b24fec6b94fe78ed64f32614c55b2a1d2e4e3748820971b21240d38569011f05941e7808e887f2bb41d283ab076258bcb2083f507e20fac42481e518522e345a58b4116aa15a4b2f877902d21ec42ea9309087e16e45a29485168d2e362eb8fe717262e6c2ad877902d2597c3d79309087e16e45c69485171d3f9e7f3877917453f9e2b4818b0f62175c5d18169244e4c2421f85b9176e52145e24c2995da0e941d583b12c5e59041fa83f107d621240f28af70f4630a45a98bd31732175c2b4965f0ef205a43d89309087e16e45da9485178530a63ba91f318523f9c5a551f397263f9eb2f8e1d82d258b2614c775079e47ca576c3ab15da2df2594c5a710712bb61d59641074a07945798aed1a692bde2e48d0295e7061c0c18c0c95db059c2de83a507560ec4b17964107ea0fc41f588490ad207940ce930910fa21fc3b98b131116303c1d283ab076258bcb2083f507e20fac0f381a7039206f470e8aed15ea56442e48d0315ed21260f381e5165235645c2884918362bcc61485bd02ce21f443f81a71626222c0e481bd1c3b04340858fe69653079c0f29647165217246818e1d17a22e5c5f28b512cbe15743da83d3033a489c7fb936510f938766e28d792c42376a6c5c5bd261130a60c38c289a074e943f887bf103e56ac4104b29ac8e598c6c581871a06387462b8b290b860eec0d38fe126860454b304d039a065352b31d64717a2340c5f1564782ca05a45e854c983225322b20c3b12c822ea41d583b12c5e5904b23964d1ab159860d381bd11122234589936b0392043c0cc5621ac4230ecb29c1670aba069c047563d8fe258f2b20d653174658bcb2081691f85597e0c38183168159763d887af1735596e3ba9582acb354dc2f696578a7e59562a0936090ef21dc3e95653ac9e5902a9bc5990b2e0f74a9b965187ba20dab27d62f2c9b05947e1564b8a7e20da9d9c5d3276559262e393baac835904b1783b107561ea43d196452c9151b63d8946cac932e1c3b990a2ac8f58bcb2253b98ab64ee4288564582ce3f0ab21c675213550762de8187283959061d58d34ac7f069ca27563d903e0f8c9d2563b8ad201d4a7556398f5e4f8aa7ec16929f958de30886f8ac6b120c2d65633913a2332b18cfb906963ebab17c3ab02f158b62dd9308ac571e8c851408f8316023ca465539885a54e2989d3130a2158a675d8864ac4f1b3c40456258d3a11aab11c6e905b158861e98c3aac37586cb11962122760a947985623850a0a6c14c8f34ac430a341478f42ac37586c8648f19052642d2b0dd61b1e2e0a7c85c561f850a0a7414c9160ac3b0a34148918eac370a241438f1cac3305340cb5617a3263d341499148ac2b012cb09c645043d58461ea8c20ac1f35e4b06c3cf07a230fa9e2c5b12789349e6c387791a4d10fe27d843f1216245492c891710aa25940cf84450fa1149637482d08a27060c047944e888301d490f443f89f614942898441033e21f442a891712de10fa220c4410896245c4b187d0aa7301d4a9c560b8afa179a995c82f26560e42b04c5b90a21581e32d86590aa558162d88510abdf15742b485631c314f5631b95ee914b0a3414c914a8783080c45283c0a6eb4f54b029375237558161a7835321d54f5688093d523d9580e37386e901a926064c08390ac031904166821eabff060c0c38d2d07ba3032afec7af0f622bf2afdc5b127c157de0c3819c9b17362c6818d94abe706749b685e6a75f1ebc9d755f18ef216e49f055ed880e143aaf3c96b25cd57663bc8af4a9f71f9c3ba94faaba31dd4a3bc7e728ee20aaadcc7af0f62363aad9c7af27c156b63e79533a5d60e42a8cc7af0f62364aa8bc569123e4dac3e98535033930262b48c08aa0b002c13e4d038b761dec68193091853060c61454fd8b76340aa6ace1d1b2a319c59b855d030e023cadc54b1813a56b2735ce591ce60d2c73553df8afe15f491953d5869647224c6c31b05b1233e467898ca75f156c3b985bb27c14c1e0c393cca60715040ec52b98f624f8a424d5431a5102c60b780b1109149567738e81022a3e1a66ec4f50bc9302e2b09574981316d43ba8c01ab4e179a036c06d19d92ba6ae8846695bf1e6440e4abf87a6503a50ac1650339284ea1c85c90dce545c99149718dce48ea381c18b2b7101b6a5881e503ce2dbc2de806d02ce157467887032872284c1d38a15180e2afc600807512e2)))) (q (q (ReplayFast.packedGroup 6 0x59ac04783b107560e941ee95f3085e15042a88191274a107c4d88477136601fc9db8271045a28ac2ff875f26a601349a653b78096013c28e49b1aa6e06b230cc60d0c261c8220fc1ad2a6e06b41ee93a52be65a34b35808f07620eac23b89b30c3218dc20f934c8c33023c1ee93a507620eac30c804d269a1d7cb28461987ba598a23bc607001e18640ba87a126a510be0d683dd07120c9cb46966b0ac6023c1d883ab03b21664b47866b04de10bc4d98a2713624edc3e9442f88ee58f40ac842eac7b0f740ec85992c795a3e1d281ad07ba07642d581dd01e228ac2cc83272d1a59ac04783b1075628744d9807f124609c4025963d8a3a14fc9b049b3abe651ac0ba83ff136628a429194f98ed658ba515c22d0f86198c41e4923864e01fc23bc04902890e260d683272d1a59ac2b1816f011e0ec41d583a51a52286450b8c0d16f60f7428d8b2528d624a40ac800900fe247c3e787d30ed619ac23b81d90b3216ac9a985230a7e013c1c44477801215042a8852126a6013c2cb838984e252d441e41ad87560e9469083b1075634ecb46966b0ac6023c1d5822f035a11dc1c494eb26d624a428d8b7c88ef061c217cb2516f90e26083850916fa00ac3d881870ac617442db962f0a36056c492892712522324994891f07121f4c3118a2b11d60fec3278059088a01ec42b885910be10bc41f892311b606ac23b867f11da54743f6877e9457161ca7c41ad8f62061cb46966b0ac605bc2e8808f0756307c5c481e10a3624a448f936b0fa606840d681af9c9223aa0d6c06b0cd610ac22296711a9505be04785092d1a59ac2e8968f0ac25a5c3d8818b02de16d40d685e682df0eac0d7968d2cd65a3cb4b85610ba2023c0b7851b170d05be515818b0f621424492892916264dac0b741afac7a06bc1d5968d2cd65a3cb4b95d50a362e22aeac18b0f6215841e993dfa7be21e6aea85e6835f5a34b35808f2d2e062cb4787b10ac2174428481ad924a24a458988c926d60e240b7d68903420f3c015944f039e16240d381af035a0154475816f07f621e2b1ed69703165a3cb46966b0ac2023cb1e88991252179c2bf939aac7b173448f9499245614fc3b5963ca91f2084a47881ead2f0e941d58d20ad2b0f34a075683879e4172a4cc91f26d65a0a9c8c56109de52649c853078ada4d4496f876b02b24c1a1c4c1ed03e20e22b49c9570e7d30062b085b510023002337c3bd038101be337806ead2315b498e568f87560ec4b479691289e2c4c4928b852d1a146cb35569187560ec41d283cf1a5116162c284b8ad1f0eac1d881a717095a36a51808ea81315a433a80750342502422b5549aa92225ab45c897016a1704aa456898ad20672addc5692b755a0e2b4968324555a1e2c584b8ad0b247c9c95683a8920672983c7b1260d5a0631e87a0acfb4d34b3e93528ecf0fc42f6476586821d9c3b28836acff4d4c9a681512cfb01340ba55c387a6570cac8567b8fce4ed63e793b5105159e6a23875eacef02d4273811eaceb153c0c884c709020092b39c56d25bd59c62b6846eacdf0fac834566d84fa1afc35c8750acd70eac69b566985ca40fab33c04500921472a68c70d085a11cca688830a8d757cca35548f8fe25194a47566585e23e7aa35d46b08e1598ea9b9651274a14749a987f7083e1e82238d5f303ba076c0c88470acc34ec441d565b80fe01f40125601808e5802aa2c09901fd246eaa2939e888313c422044758b0a11cc23a89171236016443a564f8936127423a95e5081d212e2b185e68163200424d406f89c616d42b185d1243e0674015844500de112c48b858509fe125c24a86c71236212c05856478cfe590646d88aaac6303b439254cb880e16c492688f92995577e2d384aa9a47028c392443f9626518a047c3ab1a4610fc0478d369a47023c1d883ab074a348c69481871ab2577c5c255c5ab8a5232b17d22b276f4bac28d4d238756023c69a8563011e0eac1d285b1276e2dec0b3851b124e24a492c936b2836143c0cc866b08961014035846b1a454ede04783ab276d03ce21c80f3098d4ede0c395df16f9362e14e90ba9093304c2688c14811f362c4248569011e1de42d88169276d58b630887a4ac4b020cb1255fb8f5e57ea835d06b2c620d441a6901ea0d73edc83583572039023e0478ba2a7a3179c494891f26d64f426c5c08f0762362c5e856218f6a4e526c5c849011e0ec4b238d8aabe706c40c681d89b170ec41d28b970b62155c6c555b38ef6259aa69c5b129a5362e0c395f29b0f0d3c1c34d27ab2e10320abc1b102ad24ee3e7897710192126047843f1749023ead9893b109210fc1d583a50ad2349c0d3808e9a4f361c693818302ca362aadcc01b04f956ce424953f830602ba49dc8490762591c49d953eab57155c2db88971626222c92c8925037a143c2478390aa7f0ec4424843f074a364470c950f879e594a916c6b3245921261d888492c8e10fca878187164a3732a87c3a5076221246bc51f38b9e1bcc410484990920facb274dfb8cfe01ec6c6c85d12852126424962f1b130fc4b264c25924e146a57dc187015d2bb60d885ac909310fc5768dc1074a0eac1d8962f10922bb4b27950f077605948f985690b6e2bec6c68d03184a173c6c484f5201936266c48dfb030e13aca9f4d8da62e363257dc3a515da593c0b28afa984b) (q (ReplayFast.packedGroup 6 0x4d146484933ad5e24ca7e6c0b5024924ce4d887f11072521c68188210d6624cc0fb8a27274924ce4d893a50fe220e441086b3290e340c4998a269eff16dc9a2493393621fc44108933140a1bcc4d894871a064e9429f87f11072208435981032caa48940ba851d1266281437481f3003a005c7bf87c30a9a034c21282cf06364b2c042846e9eff26c49d287f110722084359853f290e340c0819655244a24cc2a293c30bba434c19086f307ee07845138175076607d400e81f300de06d4b478f7f069a0d2c7e38fc505ba3f327bfcf7f06a2438485582e321913dfe7bf8ff705d23f82869c7f1107226c441086b3290e340c9d28a05144d24ce4d893a50f8615342a2853f0fe220e4a4385dd05065abc681882102061acc86992252caa5b0449992ad0e8e1be439084790b5a131caff9468a55b0a0c1fb961b03c248740da92acad831fc441c89b110421acc0fb827d003e5062499c2832d5e1fc441c93a51362208486993c32d825b0ca0c81f5146224cc1a5949692670a0cb5793c32d86506451887f110724e944d8882121a65a840fb961b002e1f0c49996c59ec20a3c8b356c385065abc3f889b110724e942a288210a7e521c681810321a61acc91295092d42100c1ff84ac92674384499838321555b0650e8a212831542635982830bba1be43a396a92a12586ab5fc64504315ad6b5a96bd817202cc58056bba7aa1a82b5cc3f503b15abe9e194872d5d5ade781828d1dfd5ad655780b7173d5ace577831118e15ac615490b8ad5f1734b5556ad808e085ab55c08f076550664d893a50a7e1fc441c94871a0620840819418ad4326c49d285450a7e1fc4a4385dd01ae173cb4c8d02ad3f01bc1d95697975202cc585427f8d7e09fa87ec8250391434e3598641244a087a513c53f0fe217340818a2693630fc44d841038b9a1e5c081934c944f5a5c00f8a26918f28c451a933486bf2454463835ea187430c87e828b21a559ae1a99014a6c7435479282a321fd26c61e289b12d414c2678a909f052e415a4d8d363078a4f0c69083ef26c65a7c4d8966b274a14fc97783c7078a4f0c0478d750ad24c22482c9050b595a8e8628353053a45fc40b917aa6130ed45188a3517160594b4b8fc30c024a149845363a6c601bcb5156a1a90e5a82a99d5330fa55aa635f827aad4f599c0a25497a1e60e0c8595363878a521c9e183b326c626c49d287f1107214fc9778a5d174a296c1e287f1011e1734b4b8569030e28543598855103625bca4b5363ad3e0f149d287f11072521c9e19363137e26ec1d983ef011e5a5c3878ba72d4b0c2483456978b9a1fc49d887972d2e206a9b1d3632d47521c1e296a1a7860eca984c5b720d2179c817892706a20a6c98453638b6e26c42b0966b274a1eac84585e7070624a4820891f04964d8c3e7569fa74a14fc97783c719de0f1c9e18cdb078a332c57d8b6ead3b08ec85353458ac219dca1a85e693630f1ca438cf307de521c9e187f110724e942a8966b268a35e45348a6703ba3034b4e8309060a374c64b89b1139e023ab4ed05d070640ca9a2d3c3290e0f149d2853f25de373461d83b5076635e4037818b175216dc0d381650ac64d128c1c3cf1af1447612f8216a1b7447486d8291051e3d4a86dd0db052e3c6a88ed155216e0aa479950c7a23a431c8c2828521b5431e1458291218d44768aa9139053a42da888d11d05ba0bbc888511da3060b6c88e569b8b6e05949a14a278a7e4894b2a93b10032289ab4cd21d2cce0342b4bc53f2cfa4d3431f9654ad1f130c2d6566ba7860f143b29076acc71acc95580d1036a57fc0ee56558042008c9d8563d8cee4ee2affc0f50e4155663208218a5bf01140bd5225801e00449d84d298b8202e40e14c0d8cc65562600d629242d071667780b3160d06ee0dd857f03892bce233826f08d1289e0ba802507fe147250bc5610bcd273e2e686e10f2e206a4e6c4bd0af60e424d8c9b1136720e441d87c326bd26c6387871327624d7cb2849238b660e42424c3dd28d51d7e2d984e907211116024842f8132034a037c3ab074a01bc690441f8ed64d421c4c09d01a506b62b184f100ea17a49b694ea82df250c33f406f830e01bcb46966b011e0ec41d58d3b16fa2bbc0b785b72c5e2c9449389290ed6056444588f926d658ec697856d25be52642908d310b9a101427580b51a7a489424e858d180250920b7c5630a36179c2f48aab0b6613c45c0930716fd01be0b783ab00de0784607406f835a209c193968d2cd6158c04783b107560e94037817f0a6a061c57995ff03b207746948a19142e2dec2cc85ab01e251ac28d8a2b00fe24a448f87cf0fa61dac3358271124606be025852280df06b40b7968d2cd6023c1d883ab074a01bc3d581af07ba107c5148a2707122e1220fc06f0f5606b41d283ab076205bc0d783dd2d1a59ac04787b11432285c5bd8389a8d62c940ac96552cc506be60d87b1181901be0d683272d1a59ac2b1816f0ba2023c1d883ab0712107c60d8b3f0b6e58bc28d8b250ed62494493892902b223e448f936b0fa653ac335806b035e15b498e93512932148460a8849182601bc202924d07c606e484141af982211140d7406f8c4619ac3b589cd139e306c28485970b961734b258c13183a14843b6840500de304498e8c15109249340568144883f0e240d683272d1a) (ReplayFast.packedGroup 6 0xc4d887f11042173c9e19487274a20e449993a1078220742d785c90f32231cb5a800313621fc441085cf2786521c9d2883912664e841e0881d0b5e17243cc88c701ae277c65883ab0bf532c67978f27052a3caa463c9df0ed61f0c3df87ab0a9a14fc1d585fb1962231c666870f065a48941b9961b13e6036400e9334999b1a8466686cd191a36bc7b1c6772269231e88688c7224d33366d68dc3174e29945308dd31b96156c05c87191b721344a6594cd1b4210142334cb191a233cc6748cef13ee0cb467849f78ac213a4ad648c7852a0a341b990b08bf71f0c11343c18fe226c44998003274a1efc41c948727860f041c185fb103a1e6446389df0f860e0c1d586a118fe35e46bb867705de45da46aca31146a4ec22fdc933274a1f0c3f88839290e17ec1d58ad48bf724cc1d593a500061fc441c86b3114e0f041c189b1290e4f0cb5485fb19b6478c8bb828d21f517ee1c18c7f146228d46bc94650cee35da1e0c00312660d244d893a50f861fc441c94870782235435985fb13ee01bc4538ad52396465c14c90ec95ab1d1496549f7878223542fd87f110721acc001893313624e943e194870e8e5aa44fb922515a927de9ea864113ed17ee3f88839136224cc9d0800306921fec46896a919624f54320863f0bf645a2658d3a50fe220e435980030f861efc3a386f914732814504922c91ab0f0400189b10fe24f0c41085cd1472234446a832718da088466d4a39a74a1fc441c800313622084499881d0f32277c2e787c30f7e521c46080d713e628e406c801d266a2b561d596bb043627da51cc9b111824e943e187bf0fe220e4a43800f008e4cd41c283272d7627de8b490ed051a472a4f9c01f002203624efc1f70d7e52dc13e48d5800626c43f888210b9e2352468c06d07ed0f0600189b10fe220e446888210b9e5aa41e080d71182235606b8f6711a72b845b780b519d1230646088d322d60a4c7b248d3852a0aac79b48c1a39a456414b8f5687831fc441c8003078226c446896a91266207419388d311820dcc87790e1052a42ea469cc6d046a0dcc87948d18782000c9d287f110721acc46988d1064e229c636823507ea4082469c7f11072000c1e086b32d52234c9d288d1064e229c87948d18fe220e41e0874700062344499446d8cd6006400883ff13e627dc042846d0cea27a2469c7f110720f043a3800312662304468c3ab065d23064d888c122b20a3c7ab813720f12306152828d1e6e04dc82444e1a27a432c146918887834e940018933069226c403787f107ee0f0441c86b309c2229e3209225043513864d888a718da4674879829923a10f06410881d0b9a0dcc0368385870a0f0487782a121c10f0614c829d23990e168659199054e4622101c6410435000e499834913624e943e187bf0f561fc441c948727861fec14184e11042207c35986ef0de61ba43b5879b244a4a041b983ab2596000c0fb82b3057e1b741ba82030bee0e0c1c283c1114e27aca0f89ae914f08d411c90ca8783465c80090ed239647bc7b182310c6606e41e045f793be28f451c8a3f146e19dc2dc93b902ce26da101d3c3274a1efc3e189b10fe213844108933075617dca4386e92596207c1b986ef0de61e6c41c86b3244a4a0414183490ff6080c8989125215e00ec3198ad5077d080e3f889b109c2207c499882100060acc1ba93a50f861efc15f93c3075617dc1b9828306921fec8598203114e23541df912a8407189c1038203006e00cc11f8ef480074f0c9d287bf0f8626c43f884e1104224cc1d585f7290e1ba4965881f06e61bbc379879b10721acc912928105060d243fd80031182442c88390a519624422460c821118245b2001c9b127864e943df87c30fe213844108933075617dca4386e92596207c1b986ef0de61e6c41c86b3244a4a0414183490ff6234446080030bf7234c876400385061fec6668003292e17ea666c8c123a12346468912b2166000e313800291a344c489288d1215d234e8e591ef11a318cc001c3bf0006234c4688ebb116a081c000827691830e0c2fdca31146a1b722fbc1f50456006436e40038bf617dc1df88d31d7623041038003067532c61df862700762b564698ebb040d1386499833113624e943e187bf19a2138456a86dd06e6207256ac93309c20dcc49984e104124e944d885c90b5e1eaca43881d0dd227945328a69268a2972270c5cd12660cc44d887f110724e9427086b3102a1bbc9129655199913864d88331126633442e785c90b9a16bc2cc93a50f861efc3d585510a7e1fc441c9487278620743b58799196200240058011244a4cd438c86bf05a20b5c515831b064200f402496bb245e519c0ef84e115a932c64d887f1107232c416882d90d7e2e32affc9df147a4d1451f4cb1926626c440e8799066233443f88839274a0c6c191832119620b5c35f8725296f007c9d84cb1a7864e943e18227290e26c4b5d8933103a1e642e785cd25021efc2a6853f0fe220e493480d3003e026438c8467196140962ab94b6996313848b9913305e23eb256ac3f52bfe409456a8b631962347c5f855ffabfe57bcad655ffa04a325a668c5cf0b9a007400781f303ee333c40a82d105ae0c840694ccf83e600840078ccd82ee0dfa56ec4eb204923be6698add19aa335c6678cd1199a0394477546990e624c2869cdc11b86))) (q (ReplayFast.packedGroup 6 0x1f0ca43831b06465aec37749ed93ce07dc4d881f3001e007468d49e780060c840fb81f503f244448a7910505c644e2376c1f703e607d4303800313624e943e187ab0a9a14fca438cff19a23b3c19082cf07ee079c09984690d3e09c437680f713ea27b44f8939113cd3b3e5028cd103ee26c40fc861503e60084007801d0c0e000c9d287c30a8a15443f888390bba3d4474f88210df24ab409b96629d3f003c00e85cf01b133460fb89b103f218540f98021001e007400193a50a8a1fc441c9487278617749918717065a120c1fb81e1036a16b42e681772d560dfc6688815218e01b267fc1f703e607e400189b1274a1f0c3f88839290e33fc74f8ad52d7620843a485cd1d5f431c16888d09d3f07dc4d881f903e6000c74f88a71d5b3d445024cff99fe1bba74fc1f703e6003c00e89b10636346e16882cf0de6034a67fc021001e26c49d2853f0fe2023c2e693a102ea1472453c00f003a0342377c00303ee07e40f981f513c61bbc85b90d905de42a2377c00f03ea07e400b80851d5d1bb60fb81f903ea1bba368c63f0c8620722fdcbb10cee2d72081cb650cea2d7207bc0f7047e08e41218e9e81ef33fc12082351d59036e3f889b10dda1b44300948710724e943df87c301b6040c04785fb07ee15342a888a7103e20742ca85990b921b74a32872111a203dc79792dd147328e4637919499ff5a747504c6fa1aa0a947a74a3991ae43ac14d8f6091af0a6414f8f2481ef07a480081df01ee09f2453c08f290e4f0c3cc83b28ddb521c9d287f1107226c406d8103011e17ec00187bf27621acc35f881d05a21e944688365218d17ee3e187bf0782207435986dd114d0f0632283730f490efe1df915f21ca0a148c643bf877e0a1c14c90be877f433c1469142820726c43f885cd2742506206dc3c113624e943e187bf0a7e1fc41df93d50206036c2fd86dd063620743cc864505ae26c43f8800310724f0c3b287250016006c0bd86ed18e2437c7fa835723751bb61fa88ee8bf717ec46b46d18b9e1bb441045fb87820efc2fd80db290e4f0c19386d107651bbe8a9912105de46fa368c7f1274a1bbc29f81030da226c419393d500061efca4393c30f322074320863f1eb631bc6368a39068e0054006808b1d3240ec119902698df31b467f8c6f1a3528e6636837f1472333c86f8eaf9d9e090411a8eae9d9f44841198ece999f00fc04548efa03a40d411a907091af0f041df85fb01b61bbc3f893a50a7e040c047832e8ddf1fc49d2853f020626c49ea80030a9a20e4a4393c326461c5c047874706460cb46368821103a17243cc86430c8a119c47796a90eca235c37788d31e35235e8a691b705de446a377c3570dde08d40bc8ff08ddf234c79440db93621fc437793230646036a377c7f1274a0efc4d886010f861efc2a688390dde208440e85950f321914667831b06420ac439089b10fe220842e785990b2a4e942a68551098e026446b80092d7203ea377c6010dde48b431e80d7103e04ac2ca84c70e4117ee1df860113624e943e187bf0a9a1fc441c82831e4e48b4a32863d103e165479585fb01ad3d467b18f51229a0a947994f51851a0a3c7a84f63a16e435c1498f1a9eb7153429f84669e5726c479386411e563cb679690c51e7e0a948b34f2d9e5a0a4c1468f249e5b5b148754f219e42438c1478f5a9e430a4c1468f209e571fc414196a910713c9e1418601000626c43f888392786208440e85950f32191466796a90eca436a667d3a50f8615343f888392d420cb42fdcf650e410efe1e0800313624e943e187bf0fe220e4a4387fb27624cd435586b30d7e208440e85cd0b9e1e942fd86a106ca0efa4efc9df199e3cd41488f1c999f0a5cb5849df9eba439c1479160926724cc14982a5218124ce79d828d1e45235e19780d305ad1b46190806c877f46ec3d2837313be24cc8e28349077e235c42786d12382448c17791548da3188439b86d093bf0a0c86d9001026e41da499d1bd223e0bbc8a845fba74a26c43f8883927621acc46343c193624e943f8883927860f0435985fb118f20842e6808e87834e949d887f1274a14fc08187c32786023c11343318c822072001d3a527863c9c2fd83310fe220e400196a8866326c4a4387f110724e943e188c71e4e2b5400186b3114e277c1e0833113ca29a418289330e8e440c889828d214d24ce7b18a6486630cc44d894870fe220e49d287c3118e3c9c56a80030d66229c4ef83c112664e843d5854d27863cac40f8ccf0b2a17242e794650e42400479783f52a6e434c7968dc5175230eca878d78a1a7323463f8c9519222d6c649907989d2061c48d500181ae0cbcb0d4f2d8b5e165479783f52a6e434c7b290010cee449488582931e5940065d38d772a1e30e27b2c12b098d3cbe1fb95572c353cae4d894870fe220e49d287c3118e3c9c56a80030d66229c4ef83c1126615142ee8799102a4894b2a93b113c6299c79586f92a121d1c9564f2ba6463d8c5304f27875624ca666c00b003605da51cc009002a05da4efc9b10fe220e400188c70d6624cc9d088d10e8e0d249d287c30f7e1eaca438a3919e633a46768cf10df216e43cc881f0b9201bc677934518d9231e1e087f1136224cc9d08003274a20e4a4393c3104220742d785c90b9e1e6446380d713be2b844698ce919de32c62758f7093bf) (q (ReplayFast.packedGroup 6 0x274376511d80824472a5bc0a304f1525e0c99540a8cf1574a98420583d608124a4c2b312914a9e0fb92a6a8b30acc49c4935806a24d29e7c5d5279d398e2b58e62a8330794b2c53b586fa58529d3c5c3274d4ec6ae09300951f05b454747438bc613bc49589570e854e963e187bf26be4cd441c52978a024a5a992c4d7085a12e2261c5ad014b029426152a388e64a8a989d30f0b1e23d254fc07529cd2a3e2d885572aed28ee2398a3a945b1e4440e4a11941e284454286cd153d288e5478a230ee628b2547c7790eea2a3a53fc77b2625283e53f86c90d9e283a53fca7f0d96282a976c9852632200a956c56b0b8a4d32857c4030c26100430690aea45f0ffc2019454a45b0ffc200860d0c0a15c4233846901061a824b5c96b100948963f38a70a15f1c7c2624ec784be086a759c5ab104127de2d989f6925f03dc763892f215e08f475951ef8a6a072a8e5c073243d4716008801f02fa03628e0c1fb13be0a9c4994ce38b7a338a8dfc3b1043905f61ff840302f9445e20184012b8d0f2637483c910393b1e07b8ec7219e08cc88b51bd87fe100499251b784c2448a8cbc56f0a39338e0b681a719c545de15986f8926f027449b48f391e61d0a8b4c7af25d9457e0778481098d1ad651586f50d6a20d2848c88b26324ffc4054e638b8a1472601c0b3016a300a72ec519084d396e345909092f315744bc480d8cae1aec30e4805900a15f440648b5834e22d2729c57d0b1e227a728c4270955393e7288e531cba0a647274e53850e394a728ce631ca20a3472d4429809218fc2145153ac1a35f28a8c65d049218ecacd512584f209ec0059124a29f03840728c52a29b182413e513183ee09f430980249ca70a147295127801e0362101c04704054496300821a9c7738ec71c4e3d813a09e271dce3d050a38ea891c63b2243011c10d511f8cba089a88dc7590675444632e8395044d443631d82672217010410d50db84b6436a884c85d1151441630486f8a1db197411550e38eb2052419c50db8cba018411550d983065162869ce2d0e1a384285fc663044d42de032822499a30bac66850a98d5a1b4a83cc65d1eb541c60308228a0770184112503580c2409e32e8228a00316742c98b929fe30f5464d4d1b8372346a7b1d62901753d6e11480190c393cbe43380ba916b1f9c9824277916a1abc04a82769e57094c794c0611e4f198c1144f1b80ae088a767c44d0cfd3afe326867e9cbf2fb472f8c9a9d5f176c2ee87450e453ab636f861c9b1f176c2ee86bf1b1d397e1e98c7e9c6b069c2db81bc9b1f198c3934d1b90022da2681c66324ed33fe019820099a3176c2ef82dd05d2397c71a80a300ca041256ec3d517fd2a6601a840d1dae02f2548c02d242d2a2e0348065098d2a0635c82b3256528fe75f86d2947b1934313964713db00cc90b45f98cc60ffc0fb8ddf288e002c05380a913da16b22fac5f50bf21b4a51dc42d09ae12ea1cec551106a20dc331839d045910be01e8127085d28ae35986f4944f017c6674a0d8ade17343c7934c93eb1c5421b84c493e3172c23c86e313df106c25549eb8b9e548a4e3c4630c72010c21349b18c6a18f43f149af8abe135c1c849978abe17a24c4c065145525760c983d903c20772477c9891316240c9a584b90a4e0e42468cf4321920aa48c748c79b1e09ea3d5c0430c72118c21246ef8d72190415c86f88ddb0adc02380d88bef04cc256446d8572556206dc7af2769000e9e194870fe24e9441c87bf0f8626c400186ed01b600642368821103a17342e485cf0bee023c51586050022184c00f895d07821c94757874907ea0c8c19680d921b6282c6368a0d15ba265a2fbd3a5290e26c4236881d0dda036c3f888210b9a1dac2e785c90b5e1eac9e186ef11a217dc47789af13e91bbe4d8846d0fe2231a236c46d0b9e173437680db0022184c00f860513621fc441c86ef138e1be406c806d0e8e023c13e821b2c35271e377846d0b9a1bb406d85cf0b9216bc00c93a50f861eac3f88839290e4f0c37483f5011e08ac56a88d1138e2a4451d89ef0cee0c341109116938f57fc4d78a8b2bc627124d7d34513d6578c4d748d1947e2a345408a99138e41e454946ef88da173437680db004600440bb88150b9e184c30289b1274a1efc3f88839290e4f0c1fb808f0e8e0ecc37c82c5068e0dfa236c6ef0fe226c440f85dd0dda036c20193a50a8a16b400886130046007c302801900061f0c3df854d0a7e20e4a4393c3068e289c68188d10df20dcc1d5822b15aa06d44f8832107ea11b24f8c3f703c2034c51e48d19362177437680db08064e942a287f10b5a00443098023003e181400188390e8e1ba4047827d07ee234410d89f11ea128f614082ce944f1bb406d93a50fe2184c4d893a1144d1bbe37680db0c26007c379827d0ddd27d651d89c3283a2a22477ca8b147a50744e246ef8de61fc44d886ed01b6207c00886050dde0dcc10f46ef8de61fc44d893230bba1bb406d8403274a15142d680110046007c3e1855110721bbc4f8966288db23bc236907093e303440f081b48ddf26c437680db274a008c00187bf27861bbc1a38f5093cf15842f4969312551bbe3768a0901b51bb600189b10fe207e40f981f70dda1bbc76789e71d5927b62e685cf2501279e007801d01aa3a7c25388208ddf27b44f389b1274a) (ReplayFast.packedGroup 6 0x23249f4c18b079e4fa2bc9c63f0c7a4d32465c18b079e232c9cd5791808a05da9b2c8ff26c95e3e1b6836f26a55e369a0940caf171b2c83e48778ad21ec443b54a183065282bc3c5c32f0d5e26b39837526a15e1e1de86cf2efa4f2440457858c121bda6cdcd9b09de135c6dc4d9b9b3613746d04a4f948e135c5275783af0625b2985d4c726164f02bc1d34b2ed15e0630a86f6a46f060c91b81c894ff16ec53f489f8b6a227ab5cc5b52d714da62ad9368aeff1dcc2274bd397a62ed42038bc2ae9f3694ba78db0ac17582ca78555baab612b2bbec5c101720702204c4090a1d5dee58d81228baf175c0e6577984424102bbbd20d0da55dd63028024aee713c409257718f3a5dbe20d8522aedb189c103576b82b2545abb1c08302895a76b3380d280a310649609667276e0142296c52d0e2e16542cb84c50a9a20d24bfc6c90b8602d427681c1111e224c47d897f2d395576267955ca4672494bb19232aed31584bb053c18b764f02bb3c0cf028957fe2e395ff29795d9620d92ac88a3114449457638afe179abb0c5b50bcd5d7e2da95ad8ac256b2baec1831c394af628e92bd26a528ee0758a3aaeb741a474e823d205d560607184732b020702b83d57d2e0e1c82bacc1a7030615a49f2444f89ca113ababc7af2689470e20391c2889f16e42038675089d49be64586771b41470e2ad85b90a19400e31f8420889f1594227493b8f6224ea488d1c320060d4487947998f321e2430e444f8a1a244492c926f12ca113abaac4d524995d4e3b992ecae6b01acb9a57518cea539a95ac56b25695cd62b8843108d154963ba973495d315acb3394be90c710c42b88ae92a4921664318858ae9f101c6e346c78d8e52ca429c4ed016e1b3424d45d796360482296c71710a617aa25dc5d708e6038c26a84bb039214b44768896ae9b1a743a74a7f82d229faba5c28521d51a7e31a869eae931dcc40357478f8620f2ba2c3d5298d5a3e58993292d1d5d0e3f88b92a6cb134c0759364ae831c5c264573f80f20682169c6e50c8a0b4ab9ec0472dc555f62ff957cae77181430b87a0ae73199c115570b8bfe5c2ab9bc6050c1a1a7ab9ac7731ab54f862ad93e0ae67097cb7f573180ba03ea81cc04f20715cbe3d795f0ae5b0c2c83456bba5f65aeab95c6010c121a82b94c3712e4f012c10e50d980e64362b92c04b2dd15c8e0a88344ae43089411380670ccd52fe2b592b5297e398a741c0731d05063e0c78552ae3f258cb8ed32927055c6e1f4908a815302a41404435886a4a5ab1bc6032c6d5c666f385acae2f0a6487f449d83e607dc1674499893215ec24e57159ba20f4c6ba571380e64b4e33b92d2ae2305441b18342a783156c9e0570f923e5502b86c64104395c2e30486f4ae131ae4140545b8f5e060ca2d419f80f2067ab83c6010c221e82b40d6ef2d015c1658783d315f15c0e02e8084a5db1f9c97654ad87b652b2b80c6010c221e7ab7fc64505864482b7ec2c50df55b9e15896e6ab3f060cacf56fb8fce375ab7cc7c510754bb697694c6adef14ec2d656f58bba379c04e85ad0ff209f2b79c7612d915bc631e863f0a455bbe30186110de95bb63ba951ea88351044b656eb89a2248ab74c641043d5b9e04e80d4ad831ebc1ea96c0adcb0f5462056e38c8a0872ae8c3d51ba131063d795d08cab516c62045fd8c7a1e7a19dc38707160cec32a85fcab6b2264ada56e1a2ce452c14c90c4adbf22649b59556adbb0fac84156db8fe22082b6cc5db08624a5a43ac3291f4505be43a816eadaf0f341fb56d59ada01d457c56d383fa43aab68c285205d5b3e1e68002aa3f15842f38929123e4daca8f56cd8f624f324c0c7e713015b2e218915ead8b101c8fb47d5a63249642df855b0ee61434b6287d4ad9319143d056c780ea527ab62c489100558b6300962cad87138c58a56c19ca620aab5cd40d2d634db442556af8b1e07329b2c70926c95a86004800b01f554962b8931c897711cc07181c92a4a12eab4ec8092ad315f4ab45693868a0e7aa10c5b928415a3ea78858f289d43662b490d8acf725dc40156638d0e1a4c9af5659a1a254248a2565584fa180410f56478802140c2a945fb8d9a1cfa081c5fb0cf6040ab0ec0c701960092b04d2cb0c6a4412861d0c32c120a741429178ac1346bc148914886bf0d7cb044f4d9e9a142c77a516fac3a0a8c144916eac3b468c14b913eac33180430486a4a19b462c86682a72345585676c91f1048243ca778cef91de20a7477a5193a316464c2858fe0ac2311bc23486392501211e02e803d01111f5627d85b911d917f642385fc8f9b1f3429487d4abe315a40b495f0abff14f42f655fb8baa4ca448b858729e157b62f6853d0a82131cae0c5a903ad56862dc95ec9eb707d47ad507983ea41e246ac7c511a9566e2db8878ab271ec49a248d3ad6a234aabbc7af2cf5559e2b095fa9c3b1dec70e54258b82509250ac1871429555e2b4940aaa8315a4ad052d38ad24b4a052c59501494c462ac9310910b156444255318ad2564a8bbc6b922ed548e01f8084a7071ed49c150258b624092a84c2852c3953aeb0888272c1953662ab94d8a9cf15a4a1654cd8ad253aa426c5b72acd13fe27f884c829713fc0a5475b89fa1d6a43ac3fb10e928b61e28a2c9cbb190c72e4ad58cae2b521cec0670739532e02f96188ddb))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfa7e4cfc903723c141188f009f93416c118903686b33f248dc8fef06b20d2c7f94fc99f924374874835521ad43761a6835b21b93f267e48fcb069e3f427f7d1b91fde0d4c7fe51b986ba0d5c1a891b893bf004c00580849267277c49982ab052a3c5ac42c72d21510ce63ac8338a21300bc884807a888b11142178468b107064cc1885ab03bd620631c86a4a747159c9d1587f87ba000a0d8c1b103ad554647f8b13034e55424b9c75912e561f6119823d223161ee7e1835120ed61e6c3c987b1fa60d3486f587b86ae0d2c7fa5879a1d63ffc1a891bab0ef3b5422591d4b0eb007c00880d48faf18dc3eb87a0b0e7005400d80fe962b1cf42268b14b0e31ccc39c920eb0df0b3cb8482d8b0db61ac16c414f829e06d2c35d70b25952eee2d885b30b6e2eeac34c6771921619e1e3881cb0cb1c943a858638f4a2072c30c1a730bf1ec44655109a2120812c2ec5c10b8637faa99c5612a655d7e3ba87b12ebd43f60d385610b6e43f2c2dc7752ebd61662b094d6b0af4884bbad46902414bae3d787b11a5947c618691148bc7158433a85e325d61f2a879c1f32eea087276cd19d225e08e411b823123e23b6487998558082614e31d821cb0a3141c280817ab09f1d841a053d38b9a273c9e9881aae4f0df4b93584d80aa00a4084807ab0971884328844d0e6e19fac24c0a305013c769fd816d122a224c0dd48d191a23c72028c56d00a160be47f9329305d611e38b9554b08b004c114584386ce0ad4c16834500365952c20c3732dc560fe11f89ec91a360fc468829905363d72468d83f1e960a94468583f854e0aa414e8f429e3b60fc78e8f190556234278ec2a11e3960fe8688f23053e439ac1ed02d1f5e142c811533f8fe24cfa1c5c7b5071560ee360827ab07305944c158378b9a1fc440d5835829e05d23d3c5010a0a1e9abf5c4f12fd560ce27588250e0560c63e2883cb05f12fc25e85312a154a7607a929d03c616542cc84c72757153c0eb48318c6a1a920e7c1cf039a14cc29a858d0b1e13049d58830b05b003400582b504fa18441a257ff8052188424997e388961032ab2d56527055a660b683b71ded581635c92b2abdb16dc2f3554f8ee64be2481c16713051a2634a868926bd226e47f8b132a9d149e44d97e31206149c25f55a18b6a1792957c7930ade4aba94ec1e32bd902962d480a4a537155cb0248478aae5ffa361c5592b411606093884681531b0c054439b87364a6c94e828088eb160423a53d18ac64f429fbd5cf27ed50262809698a12313cca044477804211da6c7c5c3212117e66c785f8a9a3133ca685675831a59d2c15c18727c94e062ae9380aa6b1574a9a48f1899e23c26a3c1ef1a8d13e601784f8899b133441d58298f1e4d42c13c9250a5f0f54297582580e6322ac10c77b1b895abe1ea8707304114be589852f01c25ababf2d5072fc9265e2788996a04b05a481258238dc61d52c10c92523df2c4c994882d105e163c8f7452fa6522c4c1ea852f26793c761518f1cb03f1c0c99985e4b03b012c10f581b87ea4352bb7d6132ede087ac0cc40307fe12cac0bc7e71011513e56c80751941394e27a9598913b0f543838e53105a262c2bfd34b113a212c2bf944ea7bf158c0c183d30f6a4f7ac0ac6cb1011604e2b79354aacb55944c558118e025fb2a3fc07928fd190e32184aab01f006400f840101f6131ac06c183039d5a3e0758d32ac171584b0552339ca6060c2b087af2d1e48cac05c6910d0a1872c04c6cf0935601e23e80aaab9f140cae758058526452a2f4c4f50bd1600e0c19688b003493c40457ff8b621432bfec6cb23d15fee3d785610b6a1dd49e89472aff31a7423357b988f21322b63c4f12d8e4be2a4ac4f100ea5252bb5c08d0d4e24ba7f3d67326a205647f354938ac219d4bdc84ef12525daca4957f791c224fabfac47b04f9553e071954eafe70c542fd564f8d9212641fc964ea71b01d49c6554faa9e5fc629984be953f038454f57ef8ee61f2abf6c4792ad95fae03a8122afd31f141ed883aaaa311cc0719550afcf23fcbf2c9250bc95f8e44d8b13120624944e657e188f2571abefc69d1d855f7609b8754afb710dc26553c582d24f12a10c1832841114626b8451135d225644a83908e8719d43a155758b6e55d471a525ba4b648a2becd6070d414d969b28924afaf1fc44e7946f26b24cd2beac67728595f4e3d893e8afa31fc499157cf82ce1442a11c18328455f36007802102e956d6a4c95b4af970564251550d81060c74bb346998b9e020c9a884130f0e11ac346950d0d315f269a985230ada49ca9d2d3a5106d107620e8522af8f16c40b487792a3d5f1631f9280af870a4482357c1a05e08c482057bf8ed6518272ec04d1cb95ef627785650b9a524abddc2a920c55ee627785e8ac17258cb05896caf6f191c21356b18a2650342bf96b0a10f0b9c843544d8cea5132bdac6a70206426abd9d61904f955ce3d794370fa615f4ab954378f5e50dabd8c5cf019e1bcca3e57af8096085abd6c1670a253d6e3318f5aac174ca49a5960aaf5707e40fa839eada35b4482b57a98f364ad2bd3c1a702ca144a0b5c16b29655e9606e9246af472e240b48bd4af4334c49238d32a7af1e6c9eb579f8fe24fe2bcec597106d5e6e2b088952ec15e66375832505b15e5e1ea81ccaf2b19dc3d8942d12c6) (q (ReplayFast.packedGroup 6 0x411cc57824d20620b947c298b1824e55bac57c283008262b61b58216a71f628c80c828300821b1488e825f271e62ae1b59896a71f04d49c758a980be0212c53c087314b004c068538f9fe6034288dc255271d05260a4911aa58f026496358a38522415ac50c2832d7e1914ad898a104ba622ac50c25d310d625ec4b8f071e060a54787589fa03240a414a901eb13b142c84757c3b13a0a9cbe1589da0a20a3483e42bb8e960aea763c0411d8d626e0219594b133626480c82a5208d6266149828f203d2c8659080b3016e2f02c4bd89720a20a4c83e589785560a5c823589595561dd455d4b21964202e455c5893b1263c0c1428efeb1270a6c1449018b123623478a90690512415ac47c6110df9623614180d686f30de4b09588bb1160a8c14b9042b11741441449062b10f3c14787828b1e05565e2b79352a933061ca4c448b8c66103cacb8204800f01c40034487890e122c09057cfaf9e1b0a0d7c04f035d60861e38b92ac4f10b426d84bea8031ee4a0054778ab61dcc3d79476ab4f4ffc415550bab4e285aa84c5c3077a589a992c3072a1126be4d7870d124a23fc994950b264960560b3850e893f1734280851f0f1e283440d804d093e5652bf1c055030a066abecc77329a55f3e48588ff2ab95e160f3926aaee7079c37f48fd91fa2022ba3c2e322555bb62e181652dd953062de97ce9653243c2c794c0899b2ca4266405182e60142b93c79530255c7601e80870026034ab69c4052a255aee2e384ac837b16f40b381bcac3301ac2b68468ac0f0794977549fa896527aaecc5cd0b5956960709796ab03069c05a84d52b0155feaa888888cdf02cc337550981660492a72c3cd2afd52fe03a97729fe33fc45f654818c765f62a32c6452e4d510e31297e2a823152429e854f0a86581c136845d0d454b2611390bf2e8d4b0e146901aa583172c20984aaa57f47ac8b3927985e644aa8f0d4430bcd24166f386b91209476e69d98211bb1475e00b801d01fd28a68eb8a28a3b314141a250e9a3ae306a514d0e91839288e5118a28a3af475c633877b18ad475e3ba877918b1454678281091d29444676b80c2a1d31dcc60b4df59bea406a873c297216943662ff97849beb410c1478f0495475c04a724a8d9bea43645824a29951a28a43bd8aa2a1b31dccaec46598cee4362213c6592c0e499c213856f0d4d432635186a10f7a4b0a2bcd0c90af2475c39591d8a193476c8f0873723c942e685c961f2a1244ea85cd0c921ce0a2c85c50dd81ea257286bc00d068d42563f896baa11b09849c24adf8dc22b7a388c7112ad941d62de9410a0e700fc134906f825e5c0a836c62d055227b2816c8ff265252042988828a057170c1de9814a0470f5448c4fb787aa48ca7c6c03f02f53e261db96d29d370ef4bbe4e97a8ca1d1ca484e8387c60fbc8ce4e4bae3a249248cc5611231391e38391ee9c8b47a48758a138522459a321c6e70b92208440e8a130b4e190a720c6e30c3911462af842d08a138fe2e292c1297d23761fc95a491431ee441d4781ade2148c9a984a70ada54f2396c65d24ed13de317878085831234224840c812f437487490690582025c27b872d208219744508227071e0fbc83548a18cba089c8a88e3f12a219741c783971c8240747c492c9006e18b4837906d091a08a400980611d2e1124088840d11ce238c454890711ba435c19c8283208a377c83a47a58d4e18dc0a983650ec21a84b03856d0f491cb639690408f03142c94f92790f011df6285929f24f21df2396c8a11c7e391432e872d1c8138fe32e872d1c7d39163f0865d310e46e2450c65d257e41cc396c38f044d13de7db8fb1071e447a04bc0971f850ce639684f6812f437487490690582410432e8e83012e089c8a8865d0c6e1a843a4895107020e5419c8e4511423e14824830120a522861a8814921ae228445f83349c8b3e0481082f520310ce68a8865d0c6e1a843a489510452018474e865d0452004c1cb86370d421a9421e8729212e392c015862b091a1034471890706723e04815811109ef12dc27b433991ce22a41a888c511b9025e741915112a219740a481f12ae20ce4722902d1f1a391cc4492c9006e18b484683f9212a123481a8e9b00aa112420688df11ce20fc4548091012e237482a88c5850609e219cd5711d0645444a8865d029218a4113822922220e041cb80090026018419c88c5117e239c450988b204600dc46e828304fa586421e929f1c97393472592c9211d408e71c8e371d1e4b24015983d2046104449a84851dfe0ac406c588baae2415c86b8f8105ea4082c44c541072e46e28a8c7e10cba089c114839700d24542ab8c35106aa40b28a8ce4b2ae13a0e74192bf213d3a0e32e83a7044d0b067e182c131123a0a160c63b0582454481b42c185820dac10c5151a2a20b048414e838c76410432e86a122a21d2425a89510cba0b0c19282292222018474181b91dce3c0c17c8f109d072abc7418b5ab11362241d6863b043a00248769040b11318ec1d1821d0012409c8205887871e41dab34c6eb095d46e6949822b00ce154a874d0dd0cb241041cc8226a1bb09ac12c90329f17118cc404f839f064194b348f8a9f073e0c17682ff20653e0e7c382e71f05435e14888dc9fe7004c00580889fdf0ae48864fc99f923ed47d782311f613f267e4901f0372) (ReplayFast.packedGroup 6 0x62d61c08ccb075631b43868221214242fc82058b3b15e33bac58d4a319d962be67a85c9315d175e27685d6ad0f10b426c87052d0e53fac57d3bb294601b28d2c407234962b60b39388b157059c0cc58a38b9207949dd58a18b5212aac19c00b043d4d860c987c526c15ffe0f286fea957061c3d894e729565332bdbc0b524425eb692881baab6b060cada576f81c2535a1c5c18b2b6e0e2a36ac73f0fda1fbc36a48f791ee126ab7cd54b19cd4d6e022935b02ed5b7e0378c6cac671c1ca8053cf82ce4f3a907c1791f853da638286c9241d39ee73d94e91ed156f60f194b8a9a31ed41e894d0aaff55fca0953898ace4e229d1c3df2df1242e48b890b2385495e07184db085a060c92b93a2a703060c9c05581a76e584a68fc76b1a3d54a61e68f80a9db16f49f345d7834e03842eb548f834e25e2a21c3cd1a854b8e0d3884d25c6072a576c50715d9505612d903492e3173c4b85341a682066aa05c18712d14a3e3f9928f2c6d4f9601f9528a71f16ccc1948958b6e069c44a5311a6824e7a96ac02f2885175e18780b50bad4a7e3489822a4f701b40a252618032008c0cb9646824701d421680e509b6048ca0a84bea4970724492852b0721438e3dc88a12b7a20da86bc3cf1a853e7e8898f9f05e244ea82fd27b0fc523c620388f0a09f177485f97210b46554a823c32d07ed41161ca90be9f0b0f4c6a14f81834e1574bd64f0d8ac62852749c5631d23061ca054e8f941a1e3c2e686d129d93a060c389692c664cf26a1c5c3077660e26a0c227217e199441d4d09844e42fc3e1949098eb07740ed85510b565942238c227216e0894306800908e131ce00f8023036a573a4e6c79b0b9a128c29197c92b2a435c1bf493f80f2059c988493d87d6000a481c4eb2b312396aac96bf10392386b6f933c915b01cc9a1486fad7e06bc10b486b83c2525a3d9c56300e60c2c26f80e5024621ac43888ff125627323d6c5bd12051e162e095808eff069c0c193e48a27069c28946818e1a5f3a29bc5cd0fe2523a27ec7852669122624484d71a11122667e84d119f10cce04783eb0dfd08ae31a87450ded088e35987470df105be2d687f124c1057631c953c804f009c111829705160a54c5186c505060574c4f907b20b60974761415da05e0574785924b1d8505761b595b10592191c82f402784460a5c14598a3050608ac013902f06d6057478298b320c105761b5825d211a0b2478640278456088c14b828b31460a0c013844b02ba0dac0b782c9042e010473b416f84ba098c74a415d87de406a013c22b04460a5c14598a3004e05bc80d815d1e0905be013822b0446122414b815d02de0f947844275872a42da0b7c2ef05ee0bd47808f111a063b9a0aec36b0591052e09a80d6804f088c14b98a30506052c013802f02de09d40ae8eff1d1e04d4ab782f11f0105760b78275052e0a2c12f82f102b905be14b828b20363a54126816f05e240ca0a5c2230516628c0a5865106660974c51814b0ca2094480b414b84460a2cc51814b06660974244d8a3205d0cce80d824b206509d613a8e9104923a3a13ac25304be405a0b7c28320363c147c380413161052e1178223052e1abc14581ef314609d417882f305de052c0ae906904be40ba0aec2831d1e3a5473b8e81008e4b1a0a5c62b07f2015c340893d127e250c456891d107e238442e8f1b09fa0b04a21840f00f6061c19987b30d9a12242ae815d024221ac43888ff029612f42c1816f0a6d1a0602b862b07f21a0433f984b0d9a510c46e88df11d21eb4456883f10be3c6c03d8187066604841c3937310dd08ae11182952105088ec5186c505064064472843d1a86412c1119897208e011c150904304ba1dfc10b83711f65088e6a1904b0c562394c5190190d8a0a0c1b598a10446098c12e82651d26622c821904f271e621c6a098ae844741541b5862b087a085c16482190012003402580411e0617fc301863b1f663a4c249904f0a163e1446f88ad117e088c82a8c73047640c41158381071e438c8224c7398e64d4463a477f80721dfa6a0c93f1f66011c6a04f8580724a7a6a1d8a32032013c1418647043e3b0c12e836b20860a8482348e5b1464064bb7825d11c9350647092d491cb5dbcc5190190d8a0a0c472904f211a448cc5548e5b146406414188e512bf012c1b8821691cb3e1474998a320320a0c761904b089600bcbb786c51f661dfcc4b8f0309265ffc46f88ad315a00341b596bf04324154301850b11ca088e1aa904506860e041c7903100ae194411d822291cb350c6a085cb035d1dfe761904b0c56011cb7f821720aa0d24285929f11ca257c1b5904710021dfc3ac836120895dbec5190190d8a0a0cc459043310e0a840239047315a0a0cc5190190d8a622cc43804720860a84823837920aa18a47c28e932ede4a141bb863b0c8e413c82598b525ab00bc225840f28861424242817b00364b52bb7c28331464064362988b310e011c82182a1208e3e147498fb3271e412c93997b7094a0dacbb7538f8506628c80c86c53116621c02390430542411c1bc90550c524e3cc5ac8e7128662bac59c63b2b6162be117824b04ca40c4827865108961ce433f538f80560a0cc5190190d8a622cc43804720860a84823837920aa18a494f844b04ca413a7c2d8a320321b141418041271e622c82198870542))) (q (ReplayFast.packedGroup 6 0x5dc7b4c77302ce4052480c9d501625ffc52e489b937e1f241ff890114e257ac52c856b1cc64ab41ba889a920326fc2ef84030a061724c6e87f125b229642d68a350b7a059c0d29543283a21fc3b5888b282e4cfa2d7d2131ed247ea2bdce6306ea4ab21efc901130e5a1a058c9d50c3229440588a490b5e0f7c51a87b1035a267c26b842d201a61fc53c89af0e1a15f42bd500d8f9229c42da89af313e29e21efc5af14a202c452484d70c321f244df93cb124a23fc80687af07bd403652880b11492135c4df93cb124a23fc2db85af0c321f244d783df94f261fcc4f83de8b5f18642b08a59137e3dbc0b385ae9f571ec40c389168a3b4d341be851c91ab142c77e489b87fe004401181752e7614823dec1652a3d02c630c856114a202c444d88d50f7a29627b7c16729a5235653886130c0a15b44df851b2c5e249451a93292c8e235437a8a789137226c8fa8a58913715843ded00d29a502c630c8a510162296480685af94b248a4494936b0c321dcc538877914420f142b095f7146a1dac3de937707b2064c00f80190b5e4cc23dec3d90326007c00c8599265e16be0ef81e101fd02c63b5856107fe15b48fa93510a424d344df8a71149a05642cc85af0a3611cc2688927125223e448f936b147628d499881e1133e5edc3de80b087bf294400f8019133e03fc072889b07bd3da62859012947748ac95495f68deb1c34a8044698ae20ffc00884010032552cbfc846903ce021230cc6f50c3227524f4c1e7297126564f489949413079caa5461994d218642b985eb137e633c52c855d034e1724538930f075a28824d4ca49080e29324d1c08731a507360d381cc9343009c83148ef816e3dba3dec9bf016a293237ac7bd14d22944309860d0c0a18642b988ef03ca5064b03926b0e3a171c37a8a09134226a44d38f6913452826008801f03ca49ac2e380d3149a4e744df48ef937e07942f78011003e634406991bd07fe29344cf8a492b12296230cc61914b91ef630c8a692b7a297230cca690f7a28ec4778011003229e41ee81e1114231d4b1883a7076230344f28619237a0cb4524808b280523be5348a09149a294441384d107fe004430980230c1a1c344779225141a0eb452c8a211f5629248de89bf02f61c74c664a3b9412293451d8a6514a213442d989d526ca179251dc9d514a229a450491bd149a29242af96eb124a23fc51d4fbb8ac60594a064fab8abe557447f91c08f7b1ef47d548ef8b6611cc477902d1052249429483909f57006400f80fd14a2267c26f98d913a91ef65348a09133e29342d98a5109be1794494936b1f5629c41ff8a0d14b2155c7dd8a350f7a15d4b628a489f774034afb4fab8b6a29444cf84df149a26fc2b185e5124e222c47c92591f5629642b787bd146a240c1d889e49f5711cc05a81672982126c40081ba941329a45048fbb1f5540360b389be9f5729444cf84df14ca267c528801f003203fc30c8faa9f7728248de8a49137e267c2db895b12524dac03a919731562962504ca5107fe0044011900d237a59a40be8a49141226fc8cb8a7109ae0ef49e5817714b2249c0b3888b1f7621340f089d4a01b2944008802314ca13744df919702ee403452c58db81d65e5a806c167201963360b69012a32f0ffc00880230ade172c9a698cd0b96465ab5dc16731b557361ff84032d7539261e88e48a80b5014493524b8306069cae6489b8e02589a293c5b7034e137c07185271136492ac6fc1e72c914f9e2db93e6aa771774a9d58db8e0a404ac65c5c90bb2632a544c7731511627e0f083ff0c2e1814a9b9657269a14741ba87a0aa7761fcc4f51f58ada45762e683ff0022008cc6d851c8af715eca9d50fd89ae03ac87e51418e025fa2802c3ff099e101c8fa90050ee6059c4e450bda2ba450414c90bc907b165c41e54518ee65142c6dd8db269921de0c38876b1bb0ffc00880231cc64ab4c6dc79b02e963660718facb1af459c8ca828b23d159a60679668a5831bac96058839cc64ed495643df87be620aa28c80726325142bfcc3ff080215c4bfc58d587fe0044201801f0b8e48f4a42856b2ab612ac37580d093d301d403989e8a4c300440119261075a05d2930c7b90bba0ffc2b7851d0b2e20dcb2883db24c1470649296ea9267470449958c5b18a432c85d82891e3d2096412958c8977060c25d58d380ea3a22c68c5732479633e1ff80110046398c95698cd8f2a05d2becc5612fb1632ea0c989f8fe231cac2ac26730a95f0ebe1989e8f7b1ef4b23c5df0326591a45ac3d511695a2e0d3968b2b1963262d1859d0aa5631e834823920816316c62829b051e44f2c62cf45050a3cdabbad77507213ace2cc8eb2af1b5e340dd58c38b9a4d32c60c637219162fe0258377042d62f62b987e2b17716dc9a28535164962e68ea900b03723db2ab5c3bb0a360594ab558b7855e3b1ac5ac26330815fbe2ac86752fdd529e2ac94a70d8548561b89215059d042e0858e76ae3f61043f14e8f9d1e0ffc5064e8f8ade3a3a724c5632c410cc61b98331043525a633b8e48885731b42158381140a07842389778885731b40f083cd07ba33dc0c3896926e6261ca62842a9c931374a9945d5ae3e5f52215ccf716de0f44c5a98b30f6a17542b181870a363924492892911d64ca4215882f19d61c0407a84cab16b62bcc5a8afb19dd) (q (ReplayFast.packedGroup 6 0x2c9c543890d097d2c9e07280eb161a30f40f081da897b2c642b1816510661fc45938dbd1baa137425e4b278fe216ac591c17f0306077c61e4b198e2e20cc3f885ab0b4e375458c81df187a53bc6d284ef279624a49b58fba9633153c263490d89ae13443fb87f114da2c346ea8da51b624cd4196929e897f158c0b284bda6de4f2a090c0dd0e021fc42d581211bd224349e58925125236f45868b1311fe4dac25f84bd1e1a14cc2c68d7b039221ac61e490d816204843fb87f10b4e165cba39799134a2c9c599933509ae134458c890d16455e66ba380b10fee1fc4bcc8a6d1b7a4cd419684d709a2369494f8db0af331fc46ea57478fe213746de4de982421fc406e8563161a03d461e818329ad048606e87f70fe2165c54387171bd24f2c4988a7114da37544398719061e03f40908cf5015a02d4ba38db09bd313d46ea4a878e021fdc3f885a70b2e02c4bcc84f109be13ac27a8e111bd22a1c6fb890d26695e662b181650fe24f2c49289291b7a23fc9b584bf0a660672bbbc7f11a795d1e378947cae77153441d5737aee65e14b55495b8b6e256ab7bc59729bd5b1617f912aad775f34c3c56b9981a44aaa24c5c30fca165c4459319037e512440356b185e20be48944ff79fee5d1c8ca566ba94605e27fbc1651fed47663f88dcea0bf15bc3dc85ab0b2e1774330905e8a0f141c8ec551588f25454a3e558b82f2562a56ecadd19ed0af615e8938ac9f5ddc062564784964112b21c383171558c614196a8856b0ad4b5456198cc608a4afdc0130e4957de31086d2a0e3093483855bd8082098c04255a9afee19faac4c26530a555fe02197c49a27189c11a86510cfd140e32b850299a71dec3ba8d128a0b335c3b98cd28a07141428186352b5155e63a386b30e41150e01e85430a72119c045557380aa043c03d556b84a640d2aaec04530a1463e29c96f6920f0444483513b8b9612c2483c48d120d3d761438f5c9e87463c89d8f31052a3d0a89dc2ab052e44ea8c7cf4b228a0a4c8c74f239e460a6c151828921813c8eaae8f23050a3ceaaaec28b053a3c5aa32d27328ca4d32901c5ff0c021c7a6f0c4f109ea37828fbd2031eda47dc24891f8a4075574901848f1ef1557624684931ee154e605180faa87b247c9b5943ca5771c7c96d92baa9a700a408b807a920f0b0422488e3120e0ce2952c7c1254953062238d269e9b3d347a34df5b12637d28e1c773238503f618a80fc881f112c20754959aba07f465a44f7807213daa0bc55131112c5608d8b149093078442454038ac255ca9f0c5672929349e01d8d269edf155c7b7539d8ad257da0b7c56702dd240e2d9890298eb0f7463a448b8076122a9ccc55d302938fe2b58e3e858318ac160538d853660fa6a3c2971a8d10463198410a5170ae494547d78f7262f20a4c355029108ae359822a8e231574a60447f88fe1c421b3c36730591d763ae87d6a3f716dcc2e50af880647ea2d0d0af016102962d080a4a6cb0104c5a51b7858646da101c2cd04054abe2e592aea22f445c058433b8a660cea23ac5bf2c9d0ff61fe84748acb15949c652a98f5e57ea92ec5bf301148b627697f2a45715a49cc52258ac65ac26a3c6af1a8d484e0679798a3f7603c05851c18ac6503287ec0832af12e4e2e48b9295d31714574437786ee012c0ba441180761042843cf87296e410a412c5b7104942162759856a0a7069c337503f807a55ba81ec167171140c613298409a4f18cc6938204a05b012421484a72ce25652809c25d058631b2806c62d242d05560aa925ca00b0a741518efe9cc70d441aa91008e371c6c8da477d8c5e1df262fc5cf07953156b358fd29513086410b86012a092926a5b8a4894a318b45484a4da34e3dc415192029493076c0d9827893530f8caf949a393460b8c84349a3a0ba0bf4832491b923640fc170903092370b9c16d905292172d5c1108b7a920340dc82d82e720fd226e842905105de40f230ccc5518be1dcc62e45af95122a52234c5b72ad5078e0ad884082ef156c27d85d3085a242a0b7c4db2a7103f60598120816303f452e816f0162186452889bf030605dc87e8a4882ef060c2b0817709a229340be8a712d724e9c0ac967314b105de2db83ff0802246c90f961914b103f60b786190f9229440088617004618142348a4901fa079cbb996490f522964526879f02ee401207ec16f08d202c40e38a51003e006407e8a49133e038c0088019134505be058861914a229940b781590b5e29242b284d91136078ca9c899e83c7079c0f1489b8c3216bc524856502de05640588a5d137e57b4494936b281916be4df816f02b202c430c87c914a2069c2d79485245a29344cf84d52afd16be058861914a229742b095ed124a2c4c925416f8c3205bc52e8561016226fcaf689251626492c52841e394ca1f240f1416f82de26fa0f1ca492e6e590a0b7c3ff1cc6296430c87c90c2e18140b78a710f3e3da20b7c01f004602c40e381b507fe398c52c85d914ca294420185030c1a1724c65816f2d7629e2058c9bf0162297448098dd14b2059c008802302ee27541ff8fc32016078c2d798d5287226a22d7c61914a227540588a5d113629e43d789bf1202637452c81670b7a4f843b58011004605dc1ff86130c1a299438e87050b5d240630c89bf0f92004430b80230c0a29c44808a590f3e) (ReplayFast.packedGroup 6 0x159c61b83dd0b4e2c1c0e287172ada13349d1883b1b3e03746ba854d00ea4e74bf088831b5621c4b3b41c58b860eec0b280e32eb2159c5838c370b4e36dc25c8d9f0b0635d49ce94fd10fe370444581bb038a02d49608daa8b072434bf444b98b1a16242c1856900ea136c216819910fa23fc7d584b9228235d22b3c5690b2e5064a4593ad0a5a2b146178c3300ea174c26d842d268606642c4858d10fa3eac47f8c21228212e20edc6690a4e168c09096ed14ce29a42b3966303b5159e2b196ed0fee159c1a0877f150e30ea0edc5270242168cb76866903b6202c2b68da30ac65bb42e183a50efe35e461d81872cae11040f08b0a901719a429381210b465bb45348a6703b61fdc3f88597257a5c8c2b383290eaa1d4cbc993348acf158cb7685ab0efe30ec2b383b28cd3076c09085a30a4e0eec3fb85970f7215bc31b816524c219a40fa97cd074e0ec451889e304423ec41f88fd68cd30e9c99a88a107620fa41f583e3209e24020edc5270b4604843f293d903b619a46e241db8b46149c0908165077619a40ed8c35030621349718889079a2c4c450924b0e2e36d20edca5514b2149c09085a30b860f740ed8a8711422c146b987171e1a36d49b584df25e919a60b283bb0b86169c3f285970ef6519ca7e9025291e2454487889312f606ec40580ad0d8a12442588c31150e35ba293c527039234e42d185ab0cd234d4a518d370a36249449488ff14420f7491c853f0a8215b4b2b883b03be34bc0f087010e2e037457796271a6528862d181c91a72149c3348d35294634dc69d85690b4e303c0c194d701ba5d04b4746698a4e168c09087f10a1219a2293c1c91a72288450e85a30fee4bdc5478d351a3e149c69b4d1f8b2e5064bc287d7181e347c5774527839234e450e8a210b462a3c69a8527181e0f740ed88a115de1c0438b8d330f663da2293ca1d0fee288497b8fbb034e059c5108a1d0fee1c0499a87171a66149c9258aef2b560cb4c118d309f772284bf483cd2ca63482547c7b9143a1fdc51092f70b2e15bc31b933511420fa43a941c98fee1fe42cb81c90f722a3c50e8a211f76303c1ee88a1206e15bc1d386371a421874037866318e208848ec5037951e3eec60785a31a6a05e40b38fc303c22bbc18783f51fd93eee0e496f70b462a3c0e48d37281e0e9c6f4c3cf1a412a3e0e496f7151d30961e78af8951f07242d18fbb034e04841dd8de914b62a3c52a856f289230926f4cde90b4607240908fbb034e25844448b13074e4e6c6ba4fbb9f76275481b8a5b2832274a4eaca5d2832275281bc1c91f7604842d183bb0b56500461b83dd11424604a4b8c751aea30341d88c9304420c3481b83ef206546060e483dd0242168c1dd87f703c22c1c1d383b107e20fd41a08d75192601cc18b918923023b041c1903b2225500609085a3077607242cb941924d615ccbc283a7158a30840b294fd186a0fc40e487290d121ee41d883f507d61f745f688a100e60c5c82f8ec11fc2532cc6446378c6e1e4c3f1536fa0ae490617790409f7707242d181210b2e11a43b5877b1bd25f34acb8a549bd304842d181c908d21dac1dd87290d1205e40b28de89067165c2f64455a73634820e4c1c91a7604844198d370ac2168c2d585970a36249c4949259123e51149b593bf1a6a3eec60783dd247215042b681d91a5e0784277845515dd48e669d87f70fe216ac2cb92bd29325c8c2b38d209f7707242d181211a7620cc69b851b124e49649df8d3512524dac3fb87f10b2e34dc69d8561281a056495e856d292634ba7b4c06f18e120ce2d181210fe2528c334cd3b02f21e8c7b48d34839304842d186690776170c3f280e30eea201c4be897b25a2247c0b28af681c7169c6e68165283230ec0d3818312c222244468b1326d6243c0e4946701ba3714bb98b0b01c64e246dd92411b4519a61dd85c30b4e1f942cb866902ca146c493888b263206ec40480ad0d8a1b242588dae8cd31f949ec45a39066168cb7b8ba48b4726fc4dd81210b6a20cc5be87b90fee1fe42d185dd1f760d045c594fd174615bc1d88b5b2e4208848ec8ba725ee50043c9861d266a19a42198437173a2e8426b947ea3b30c3482083f522313eee1d388328d131ee42d185970bba49842b79353269a1f8cb3e83b1009a1a2431b814d084e1a8a6f4cfff07e23f0a0edc7f7150e0d041ee88a1266a1fe43f885ab03c2212419681db2cae0fdcc2494010796032c169483396fa20cc6f49419174937a64198ba50242528c5d1975d168529fe2ae8a7e964f0fc48e84b23874a2e2a419c83316f9159e1ed87c50ace5fa258cc159279920ce0908ba90eea20cc2da87f70fe2165ca8f8c0902b22e2c95e856d173a51d41d28b5a950f5fa438b890d87b61f142d5886b0326159c0ef9873247120ce5be8ba92f8e2e8a090c7f102422eaa31bc6390c6e4d3225ec92512b1048625e81212eee1fc40b28b25030630f225ec7f109790486a0c9777024247643f8851b12524dac78697e91af5159e0c9839f03be0e9468144bf8ef23762090c7f1024212f66e79419187a5ddc2cb84bd097e0e9c6ec44bf8306069c0b294232d12371c43e9773162654ac58644bd83060594b9b8d7b161a0f3cb4585131b62159ca428da4824320ccbbb87f10b5604845919777024212f43948b19016220cc3f885ab1b7a)))) (q (q (ReplayFast.packedGroup 6 0x366e07a84c898170fc46fa4a4d9e46366a4d4c279296e029c0eb44d7878a2df41e383f109ae303c6058d370b6e61fc69f83b5149a34c462f89a91a76285c492892712524ca4445936b275234d498181bf02b259cc69788811ed14c0e0d2858f266253c469083cd260652629d4d3e72a8606949988d2093530f141f884d7181e26a45be4a4d878a0fc426b8c0f181634dcc3f8d3f16fa0ed49d48d3b135326a452654cb82f259124d4c3f1078a17343c7856f135259f29d4c5b7142e2494493932911165df40d2858f26625124a784c0b96fa581c2b58a4d82f2591469a44d7878a2df40d383f1078e0ed452694cb112e2c4c44589252efa34c462f96491a6e16dc42681c102b202b426b8d2f2ce64f9c69a44d78abe135c1c84a4d878a0ed41f88b7d29de2bbc1e38d21181602b405c8d3118be592469b93a90b6e0e9c69d8a17124e222c42681592ce634bc26b94f71a720cb43738a4ca9ef056450b97bd12514ea61e283f1076a2df4a778aef181602e469896491a6e34d498ad31529ed135e27784d71a724ea469954f7834e4f9a605cd21034e302c69a94f71a6e53f62e4948aa9ef069c2de93150381302e37f83a71a6e302c69d54ef834e02cca7b8d350dfe34dc2db81c11112222c5898927299653bc69054f7834e16f40e08889111a2c4c9b594cb1a4253dc69b85c924da34bc0c198aca9ef16f40e0888b124e53be50b83a71a75532e0d39591291a5b3c69f54c38b9a526cac098c2a92f173429151799fb20a8c7795149a2923cf41519178a8ff51fc14482971fd551fe77a828b1df151e613d82790c0260caa3ac3d5187551864ac8d74a8bf56049a64c0b8b6e302a9a1c285051643fa95bc28505363cfa873d14b05ee46ca798d34321a93c663598745256d366e6cd8f190552439a78ccf1905223cc2a24c3d11a414bd697a90caa8871b9c06b4fcfa28a0a2c7e75401962656929d1c23d03fa2dbc6778bff034e5a6a9cbc01b001a0342928d77d24a25baa9a1d14b051e3d3a987d1b125ef0aa47a74c0b9816070297ad199052244f2956cf2521aa0a2486252859032204c48252618b9e035a6c5cd8b21de0a148b54d8b8516362a925c6452b6148e60208216a3b30d0419f86112b71164e2c9859d103546061488feaa28b3f747ec829d1f8945060b285692f1944ee1819363053a0a6c7bc5013824260d4b1a4fc1a13e0fcc8d84fbf86e65afa5f7c07517dd3ef627a95c9244531e67df8fc10e563ef2431d20324fa1c8c901886293ff32fc33a8ca29123062c0b6968a8f8b609c4ac448b92fa22440dd436381c652b207cd71b06c60fa418d80f91fe2122c68d83b289170c6cb8d80f907d20d8c7f887c513fd03e6b8d831b228203e41d380ff98fe0f4464d40f9ae360d8c1f4832106460c6c14183b303264cc497081dd01f2122c07f83992275122e1f7908306360a0c7e1848b20263c540dc8b5a81f303e4032872320820bf4850448b87de0fa4191831b18f244ea07fc179306a41cc28480090096013474e80ff205e423cb6c848b0d4e112c84d514186c60c6c8a09361076545061f483631a371ee44ffc0e3106d0d8e1f4831b074245041b18e5f21150d8e1f4914106360e841f78c7f2116420c1e889ff08e24104177838320ae41dc15982b106c60d9484f8f151f86428c40e8d1aa2830fa4845800306360c8c19083a1192a0eb463f83cf17da5064a9b96571926325c64c8acf2446572c4949499192144ee1f4908b20820bbc17e82fb20ae42846918f8e98f3089411483a1071e0e64331906b107631e463e8707214144161a4806f0119435e2e5856f26990d6e1ad9460a1530f4448c505f97da417c63f8c93192e2d6c0d3979aa0bf31fc5ad83ad034e4d9c64d90378f7231c40719443106d40963759669019e484c16a887b015244ea24dc4ed0d92126a7ddc32d028902062b680812d4d3ec63d785612b5a15f406d4d9b9e4643448a2828f1e95363e2dd87e70f5e1dcca2f93689a3f622cc434b278aea1ee4a3c4a8f8b86530a543d2ad272e4ad252cd2530d8528861f8906893df1cac85449d58c5600d420649218e562482486c0a301fd24063138241242d23f602b823300f522b62ff91048f071e0c3b4486b82565512405c0271e1e414414790288ff3172ca3e47f78c76098435146a18c76098435047a19042173c069477f849e340a165c64105964a1224dc58d0b1e23f424d4689885e3b52334c5a70b2e27ba31bd06907ce46522d1cb272115160e8e8916705de44aa2b3c7f70ff24cd4b30454da32a149e7d484cd85ca44aa25cc0092a4d0b4e0b288ac83b71bac06784b08393155c9874121801653da071c0e3039204842d1852703b6372c1698c3907ba5bb46e988a102ca298453283bb0fee0e9c6bb8f0d29fa21fc9b58dc3111624a4344856f0f2606ec9e5876b0fba1c646c7905f1b36119c24884131b590b4e2b1877e83b7072407185270b460484a0c8c392eb25bdc6e940e381c65bdc07187b903b6149c2d181210fee165c52d8a5d074e35d486b8c3707ba228499a94fd1b8207162b7863681c7076c09085a30a4e0eec2e1816501c615a4bac89d50ace30dc52d82d3038a60ac5438d7485a70f743fb87f90fe216ac2cb81e110920cb443596572be631d41fb80092d5659f4c2483cb2c3a0b4c3d041c581c65d642e183bb02ca) (q (ReplayFast.packedGroup 6 0x1e021acc4c30dae1b8437386e9074a0e8400a83eb018e173428080ef03c20fc49e1832d101e1e1c2a18359071a586c727921d0b5a355c24143598f0e14042cf8ccb06b20e3c1cb98790a2a457430e86671cea3344734435986b231b22a1c0c70f0e130c40786d70dc21ba41d283a1002a0fac2e6850101de07841f893c3065a1d142a186d70dc21b9c374832d071a586c72795cf0b5a268c90e930d0905130e1d283a1002a0fac06383a70b9a03bc0f083f127860cb440e88210f2e1e1c3fa88c705a2130cb0d91c52fba1d4432b880d0d4a0e7cb3989a289870b442a184c28b3f07e4b5d8a008a8731b456e8f5b1db1130e636874d20f20d6656e8ed8818f03bc00a83f1065a031c1d383a1002a079caf78bcf01de07841f893c3065a05e42cf87bd17760d642a184c3167d150e0f08bd502f24f0c0f083eb074a150c1ea8be902ce0c147f6454383c2079c2a1830523392f5660b8fb71ab10d663b5835907d60e941c78d4f18f62fd43bc8b67060a0f540b48fe297771dac0bc8bbb06b20fac1c78d4f17ca1de45ea4d4f876e3fda5ddcc1f1712356c6a7903d017255d23ded5ef27862eec6fe87bd1bf238641db83d5307137e65fa93c509870f542614bf59f6e2f423dec1791bf21ef47b78c168f7b2fd43de8c5697eb0edc0b695671f960e940fe8bf49bfb37f460f8c69189e2d5462d83b701723c726fecdfd17122f945e2942117a937f60d38e19076e3ac41db8e1f1bfa02e48a04e199c324f1c6ad4e19abda24a448f95af1ede35626fccb3f18f72d445aa91691695167e19693232ac61b9c3f993d530c50e3614185990b4a167c2d58eb3120a586c04d838d03692f3e1d3801507d60e8463d80ef03c2079c1f893c3065a4bd45e780c780da1ba4b1182d1018e61925e7c3850dce2f3a6abc6e70dae24e4b0d8129238a268c74397db0c3931ee00a81e103ce30da5e7cbcf18f637e46ab8e1901720edc8a04c7b9f0231dc05c83d51c0131de0d38183262206f25e7cbd717062ef4a108bce9347007489340ef874203ba412c4e310491f1eb0b87c71ebe0a248b247c7853e0a1c79e40ef802a03bc37487c72fba032cac447c7865a005407786e90f8e246e1f882d5065a182a3e3d8550ea9182e09f8d230ea103be00a83f101dd152e14482871ec115262d389f5288d15167a185450a920a247ae45498a8a458414f8f3a8a8b0a84151828b1e69020617690a0802b00541f180808a0f006c1c6c00d01b10cf67e78fc682ab205c7b4408187420cf400a8081065a0e940aa86e9103a4d94c2080cb02750206040832d074a0e9c00a8395071a0e8419e83d9079a4f0c14194ef02aa5f0c196828329de586c3d486e70a0e4d748354507850653bc2a183051f3e4b0c821433d802a0cf41418155296e0f641e693c307c60e341d383a50a0d150e63e8c7717d248cc63d4507865a1ea4b0d81272f861b9cb0d828326ba41ac69b85072eb62fa2283cd3b246634fa261cb3f171248cc5c2439f82f25f349814195aab2065219ec32d01020cf437483c7103a0e949b298410196051219ec081002a05561f183a101df0e944724081802a0cb407783a5010103be19686e9078e4004759881d05a20e841d38e1b2c5a02a43fa80978a025762040cc6d072a4e8a00ac32d002a1d4419683f7078e0e94a7783c52786206440986e72ab202044ae815509ae03bc7f881fd1c7638dc04b8df481df0cb4c6280ef1c86025a077ce611caa0a147324097865a0fdc1e3921d01b200f40a14081865a0fdc1e393c30102025c0aa90dd01e203b4077415595ba422a077c0b1020a28147524097865a0fdc1e383a5078a5564a7786e7010253846fa4081865a005404080970cba1d4a04bc081001a0cb41fb83c5102e206430585412cfa05e404b40818022003c19683f71026205ca1d87c10ed20e3c0408097802a0cb41fb83c729de1d4c48d89a3012d020619683f7078e0e9c1d294ef1026003c008943b102e1f043b4838f078a556437086e7103205e49ae803f01021a944978df518d902861a983551fa500560aa87c70a860cb41d283f7078e0f1400a80ef014215240cad3850ea9028638a85db1032205c40986e70dc231cc05081b50986151428393a90a8e5eaa050c0211d0e1f0419e8768802b4f0c19683a50f8e05541cf85431a060fdc1e383c50e4e17fc32b82192ac6152440c88130142182c00a801b020902862a3854b032a130c0508104873f0cb41fb83c7078a180436b82190a9105563e3832d074a150c68183f7078e0e9ca7783c52786177caf99331265e064c86e85a50162182c393861502aa4e1cb16946b073e14fc9e947c7865a0e942a18d0307ee0f1c1e294f68c17182c3e39692a9ef31b48349041274608e49c2909aa7475f048344543865a0fdc1e383a5078a0ed43d4895d29ee150c9d18549865a0fdc1e395268a87206440b88130dce1b843a2814102864d7401e878125020364009809b013e022c2a1918f0b5a15242335527a9de3da2a7bc2c9042e010409d53a398da41a481793a319954ea640b8813275153be71e94b702814f4e2e683c7078a599ca61967d102e29329d4c76928754c0ea2393d2a5eb574461b4d8b9b164bd2828c167307a3ed41428fb29ed3009c8028f6920c5401601390509ed30a148144f239e464014814829b1e1d3c8e80d97bb1e09) (ReplayFast.packedGroup 6 0x294082848303a600b41df83430c4e14dc37095630e52041c3a9859b0a2a0e5e85f83968b3f002400980d88b3710f4226844b2a7a467a28ac0570ca237ea241c27b065a04cc09383f70ea641141cb9043051a59921a1c32d046a09041cb903b03a73b041468eb6820b0cb463681d3068646b411a8241223204147654343865a08fc11e82311dc2041489a41d3865a43ec86a824304723aa4859810580c252d43a940a5802a12240478543075601bc03f832d2ac64d74c3c8507068501fe244827b002a0cb4052961b020a1c542a18d572e22166c1d5806f0b3e04849ba87970a2a457403f880f2cf2182c3a6814d0cc6065eb2d827080ff029413d832d2c36041400a84890e2a150cb88859b00de39ac9ba851522ba1e5c1d581210b3e1734280956310421b5c986943b0906404c2d68009001a01fc1388667032e07840e983f68c17203cb3c874d0cc2197cc64459b802a1224052827b065a586c38a8d57076631b49d087f10c164e8c0f083eb0b35182e636903b065a5d6c0f083eb15ba5852082c0a504f60cb4b0d80150912558c3058715114a150c40a8104914b150c4e6471580da023c38a481584f60cb4052961b0912147c03683b10e2b31b4817909b047e41a2305c27b065a0294b0d8489002a20743a6860b0f1e28b403683f7076241145e7460b903a1c54047860a8e2b20742a1879b020b0d04c3c969e814b122413d8015065a07cc38a86451a1a087c00880a50a8a1d3408281e100da1734747946f104259e41f086630b372b74452919c820b0cb4052827b0a8a1fecc5780150e2a4ed4686949b0ed604141178729020e0ec4047806f0a122dbcc5c9069063222ec471859b177633ccb178cda8b373d8449a91e8814b1c543228d0d043e01041968145065a1224ab187150c8a343410f800b0082029440a880f020a00340f081b51a9d02962cd8753014a04fa6a7d18f2b02023a686c3ab02091c5608287150756526a38ac81d0e2a0dc4b9249f58a964654c028f4e8e2b041432dd497011d0d662018358820b0cb424488e51d862b7c10d800900160044020804b0cb604141b9949724f5041656f81f3065a09ec2a286d7028a04fc0f08d03020a511c3cc93a10a9611ac1f589f51d561c548a18f49052646324fad18b1e8e0a4c89f471588961c6c6ce41058e2a041232dc8e515be086c0048015044a0cb424488e515be086c0258ec30cb631b41b9949700da631c84d465b865a09ec2a5914b1e9e0a4c8c882f32225122613d832d27aa12240f9910d0cb60784686827f04ca04fc2a288e504361d141d683730012002c00881050a92207c2ca89f52ada1a922a5c54b22ce0a7c79f4d0d865a122432d806d0b9a0994472895f1d860dcc291465ba21a09fc0a2448984f6005419684892c36353c636865b1a9e09ec196801507d634326abc3ad0b3e3a3a686d11f1a19353e13d832d09120964137814507d63436452914b22320bbc8ce48a5914a44bc16e910e914b0b6c171916c89130cb413d84890a335b8428c974b23291466452828721a9122628c87450dae1b9c00a832d1a1a31b4244854300da196e9d190db2eb5122619685190dce1fecc5786d70e8a34344d18c6d0f1a4f5413d861d0cb619749d1812909961222686c78d27aa023c3438543134618723c6c40108061314058451984f60054196881d0a6e1d443ee860b011e0eac03785cd0a8620841a085a730f21464255935c8c170ecc636879b00da42fc9d14537a17214dc305828705424302305d0d1052a42d229bd0b92c3e0a9cb2c427f84ca448a13dc27b0a6e0cb43c6827f04f614dc19692dd0ea109fe68683f10a6e09fc036827b065a2344886860a9a1b14dc19694ee9a0f10042018c6f016109fe2e6853704fe1ef267dc09d11723346931882098f75c5461b4bbb99de0edc5d2427f87e214dc1968bbb102e09fa5ddc5cd0a6e2eea637c4c517eb53cc6f384c684f714dc36b827a97d3541410d4bd58a8618725e7cf2329ed2eee9c3827a96db0f1426b8b6c91af3d5c7a282991e3d09fe3a894f304fe05023c6d6a90e9914de19683c70dd23acc40e90010a6e0784054878d011e14042e685ad0fea386cc2482b726ca04ea3c6c015078e1ba4196878d103a0ecc1b988c7101b1afc3a8478d878e0ec45dd453783ee14dc40680150f1353ac8a94537878e1ba440e8015065a445c3c685372d562b7c3c493350ea120361e3832d101a023c46b8bbb8dd220743ee874d0d7e1c9470d8a018016610246bc80d011e0f1c374881d002a0cb41d983732c460274c32480d878e1ba440e876b002a0cb4bb9878f0f365a7c406866b0ea9203650088d7101a158c5d497a71875235e6e68569174a235c61b4a019402309c5ca8d910ad25e9a500c5631402500c6bc4a0197365e9c61648d7830e5634289889902ca247ca988d5e901b54c44b1960b16262eb4b1f8c3e8f7b24e4c1d88208f0f1d4432b87548a8717343f98787103d1226058980b091245cc90282f3226512262448d0d1a0e138c67d44c3a14a429c14390aa872f0e5c883828522250e5e14c828d22050d6620084c7016103be46b8c6e802b130c37489390029031e090801b00161734b3e94970ada565200ac4c30dce1ba41d080c70b9a03bc00a83f1065a0d6440f87f3071a586c66593752e4659fc1a294970ada0034aca438da6ba))) (q (ReplayFast.packedGroup 6 0x1dc43b69319123e4dac0b181b729ce5334404864f00b21b1a338c5d10b7e294c6e28d730a36061cb1787b1124a249c49487710eda222c48f936b1d36539ca668ced06460f0c1d58c91110219c412183fd232a399c3fe88ec8daf39846d485bf0dae0e846b98dc51b86564c1d58c9092e30ef49bf454992e21b442a44a9f865212bc54f846a8303069c0c04e619cc259240f28c351746069ca428d9d0b8e522c5828075247a15540709236891312246ce4e61890a197c6e04e5592ea4ca4ba24e51ab4a48c4ba24e4f81663c52723ce3d1ec1315e52480268acf159c9d24c1798ae305a436c1bb10da0492721d19507da4742720d6a93076554a70fc5c320564f243374c5b87420d8a62bcb4b18b63164a298c569c3313d4c0f4cdd8b6e33726fec6eb2cd2271c3aa4dfb8b9e0f1c37996da9bf30f14be84d5b86460f1c1fb4d598e064ccc2f44d5781c6554a6a7c3ad1a35351e0478c908a631b6472044c18a620ba426045338a66162c2604d0d94722c6e45c8518887f10fc4ac482381c2616232fcba30cbe208c58d4cd3aaae14d49a24c0b8e1a1374c174bcf924e57b258dc3a707421c520f1c16303c5208e32f8da90742146c493888b124a4ca49e18b1b1b9216dc69a8165074e3714a8f876b10462eee1da83f1037e069499848238b9e50c46e1870729fe1f949ff8823076e1bcc6764b1ba7863724a6e8c3494ab0f544c148b58b6e22d232fc65f14a92b7e064942694ab371c5d18d732bb630d428d892926d6158c9f88dc9011e0f746b98a5519223a4c1108b0503c211c48204add9ec22a7e4ef88c2902b19bc2c7902a887f10fc492465f9b5220546b98ba30a3624949948a2d186a61fc6e48a9f078a197ca7c9430953f4e0c6e14a2d8a3624945899591281e5b3c6e449ff9c9617a249ac57d299d229627a9564902b35cc5d18afb1a691a0e34183dd1a351da605981ba8e2b371c36bcba31b8a5bb469a46839a360f346e38ba3186a350c69a465f8dce28b46e2465b802a370a305c3d51c8d176e059859b860e3d3a2c9c6cb213d0f7eb4283de891313cc0708a9f1636536a1cbc489072d14ee4ff8cc28a0b38f446844c387b251aa24fc3c31c351226939851c877f1f9c3da818b07a64c844c2898726324dcc4018d8710110e7e38387091c2d0e5e9db94652dc65f22164ccd30a0909ee76a90eb0482478a0e9cf6123d20a5c8b3419586b20cacb2d8142814b158c8f040a181ea0d6419681e10286050401e80a5032a1c5c050419581ea132426585a92755029607a80252cea570407940a1a1ba005494e8a6d14ea296c7248a3080ff141c96f4015865a00541e3827b0a4a1ba440e82d5019640c40e94015802a01fc1e283f10f520294050943f032a40bc83b984f268e428c1ae8fc2832b0fc4817835102ab33bc66d931716dd028603f80a504f60cb460580a100fe0f140aa81950dce20641c6808e832b005403f83c502aa0e5c05084d7014a09ec19690c3218e0d4c1aa833d011e4d7402293f902ea1e1c334849e82ab01fc05283f104f60cb40aa40a180fe0f1400a832d0142205c16440a180fe02941e2827b002a0cb405081790b9a4e1c0ca91c526ba1b9c9fc87870cd20e7a0cac1790b9a5f345268813077e0ecc37086e7141a1edc026947b2b29028605280a104f60cb4605807e81430cb42449563032a01fc26b80a507e20f1413d8015238a0e5c4d1850707c60ecc00180a10dc21b5c40c88130f6e1e0c3f1930d0a7214ec90e80d927ee00f40da8471125e03fc9f982db20b9122603f84d7014a0fc41e2827b002a0cb424491c5072e0ecc3ed947b0a3e1a3c34184c30b2e169c4099447001e39444d144c38d061f6c8e293f913464ea4050d0c30142431a24fd1c50042141ca2393f8872f0e5c1a04489949a206440983bf028a05041d987db00ba51ec341808b001e003419f93a8832b01fc052832d04f60fc40ca8df4877f02c41ac85db01ea31ca0cac07f032a204c40c86d70dce4b14370827b1cc202941f883c5002a0cb48e289a30a0e0cfc1f183b300061edc9d487690d064fd4986853b243a03649fb803d036a11c449780ff20910656052807f078a09ec00a832d149a06548638341309e0e5e19f87f3003600349fc80d8832b01fc052827b065a135c1e28015032a0b261d987dd0ea9065652691c50b26430c1a983551f8a0ecc0228179306a4d74be698290ade4fd424f92af288d029603f83c5065a02940ca41af9eee0d547a940a5814a01fc1e2949b07e209ec196872904ca023cab181af213e3c5482b8d47211d06be2e686d72dd24b140d740a580fe0f14a4d832d059256c4925863b2ac64d7432d407f80fe0294023834315be0eac10d4343add2584c40e41d3865a1d54082c20307565802052c32d0686074c244807f014a0054082827b216a1d4c1cb81291f260bc485f84c2872f0cb480d4343872e09ec03f81d306860b947c8812920310d0e244832d04f60054052810503a60d0c2614397865a09ec2448015014a04140e982db09860cb41a1d0bf0ea5074e13d832d002a122403f80a5020a14dc37083bf2ac6074c14c8285068610f4a9e915b088e42f21a1c015091201fc052810503a60a1414c832d04f60efc394875306860e5a241d02d08d50d0e11f8627020e0b947cd81271d7200b428a41d3865a09ec00a848900fe) (q (ReplayFast.packedGroup 6 0x1d40d48ae90efa39fa6a8c453183e30fc3f38a7f18cf528c0d44c1f83ca17bc8404c1b8e0e1c346a84453a10a114c60d8c1d183e170c63381a902ce38fa633c5c5275a5dcc5608c1100ea312ebb98ac10ad648f48478c1288a742146258c6718d6489c0d4923f20d64eb42b58c4708a60e945fb506b98ce489c0d4856b247e1ebc0b28c2b29320f448354c4b82ca421462581790f4628a480a4c4ba10a171454793ad2ee62b1c62280752ee62b1c2b5923d1896423e574877d286542160f297ff2103532c0d4507b8fce376a83cc55d26252a3e3ba8165151e259443f8af6a0d722344c395a6a0a707941fb50498ef61de471750438b864b9a627cc6b18ca313cbbf8c48a07f615476a503dab1606a2816c6751b3d406608a8ac48c9347acb5c8fa8842308443498648a02702c407a8358963b02cc58e500181ae172ca044ff78fca4b624a9c00b12a53fc63f3902a8e830c94bb3441d82e6172c20e45c18b7a17046d444d989b219d43a04fed86da3bf26e1c1671b8538fe2ad87730a21254e23e955a8e831c143a0895311fe4ca4b434ae9a7ca38fa3bec56b0b8a599c069812115d10cc6198821687170f4c1c5403980721df2514ca2921d137061958dc093df18844f74a2187de2882483c02f120d103e312840e8a8f151ca0b4fe38476612a5b6c3c716d92406016890093ab124c4ea4fd5824e40fa1b4c3692de53f3e2de9398858300bc1604fcb8c4e4e32389c7130e1e1c5c058861c9f8f55543878713308e02c49784fc58ad252aa51dc56914753eae1b69214884f17fc213456589e61592198c36b06611e963ee87a49db308bc76c4f9f8ad23eaa238c1f508e13e6e947881c94531f2451449218c9a24827c9c5c320a5042e92a9151021e042a7c8c5c50ad60b64168809d2d390deeb39837b26a13dc6445866e95e7104c5794f5da936620a7adc0e101ca314274bc36d06de4ad26abc56b24792c9e3cd881c8ba71c342e9497f8e1a25fa3c1c2df22cd1a3e88b8e96838b28341ff851f0f1e17342b787b92aaa1fc4c1b81c50fc61acc97d93470f065f3430e44fd8f72355c59384fd0ade1e4c34787e2979f307c57d8c2c8a572134971888b0a562f3a7a4c4ed2a253d1e202975492ff1344bf394d488331064290449b816a126c4bf40a1a2be02827a1d35506e2484a79ecdd70e1236fa79dc2f122cd3cd6178912a9e3f35dc1108cb49e3b105c29046238d92188a75ccd21044231c275bc1651a6d3ac693a86f69b8716f46e14eadabbe4fba752c1b101413a6e2cc93768fff303c3ff8c3c9d1f02e40b38a589d0f02d452c4b1d81722c7273ac2a91e0d296652c81ba9cd71a6c2ba92fe9cd3059c7ff412583720492733c7b52b8539962c794129cc313b47e64dc98b9e4d3a6e3c19b022e06f2594c5c72a2925e62de8978891702cc245902a92f325e459487109b8b05b481e4dc3a5fa1b0a288d5e70a21370634e87548de31bc47564885885a133c4424db581c64b626cec1a7187535ce0cc8073192d351e48e88569a6b3ee483d850b210133b62a59194986b059c0dd4c17a066418411d8e9494af00f47f980d294a70b44b9e82d4945b4c6cbb0491784423f5247bd35f2aa516962d281d691db16640eb47ff82da56ca3fecdbd1b4a5f3c6d8473f81ea5ee235ac0f52715196e22685148c4713a439f433b8a3624a49b5891f124a4ca446487af0ad20f440c3962f1e1a539c9ce94f1070e4aa43ac862302b61fbc19d45d381ca589a2c2c5d30f6219d426c9393085a258c43b88ff0b090ab617a82ac89ab090ca1644bb8ac21226725875e88e70884896438987120b420d4c1a917450f7e58983d52c7d06a60d484730b923984244941903ca4c049368dc91b8a36743d784d5253a196c1ef8db4891306a42398e611b521224a1c80151b3a2c142738075016a12ea244c473186a06a42e48dc329164eb42448b0489773dc4b8e8edc88e7371c23984bb03520794aa58e611b521ad426a8d9c8d6b1f9c0f2954b253a17c42cc93311ae63674a688db4897706a425d847289ab36a458280b500ea3c54b8e8e9c897750646e444739b8e13542398917186a35cc9b384ba8ce31ee44d886b489ab0e9c23944bb8ce23722239c91708e6371c25d8c3526ce35ca25dc4731b8e0e8447644739b8e1ff40d484730a5a3722239ce611b5228b458280b5122e170461a8db508e6135425d87852aa21ffc47b4a2d83521ff47308da903ce552c84b8dc90a5a36742678db48ffb1ff45168b051b8a370c6b997131a8d28b60d481e72a96023c353909b1b8a61a46e14917834e30d2476c827182e3714bac8d348ffb316c6e44715816a421236bd32926f11b1e48c82eb2a011a0e98c888b1d36163ca8441a9974637040d4851b12524dac1d68d351e1a0e9c6b94671875a1a0a0d5c4e90d9206aa327ce910b13574ca0541a9835257bc7308da91b8216cc5d18dc51b8e146c494936b0b1237243d786711a6a059478691e11ae61b1c6e18015074a193c58246c7a68a351a338cdc1174606a46e385891b92146c7308da90b660e846b98e4b1b86005458284eb2b32351a327c07319211626c3f93c3186a28b46b941ab85d20c0439f41a9974637043fd95ef0e2a1b5c2e88e611b5216fc1d086710b12163c0d481ab14a6295c6e28d730a36061cb1787b1124a249c4948b25122e) (ReplayFast.packedGroup 6 0xb843244af180de2d6a574cc47080e3162509c5bf302d25ce12a912a91372e9444d81e72105226e84183f5232a2e9c1878aae8d133ea43448f609127224c5bb8bbf0d9e2f7a449c893315e1b345e148938d9656723b3c2e123d5168e013889a87bf0f7c7774517989e31a21efcf0b0a163c4a19ec6030c221bda0e1c7af0fce51420a8c33d228a0a148c041378b7a4f0448a890f112625ec0e1858f2e9101169cb9790807f00fc141837703fe1fec7398e6f026e145c2d18179024212e4be685090b9a528c51283df26ba01142428adf068660d40a890eb23761d9c25392ab23aa203c01d897323d91d9e14191e919f6284a2d1c517026e07fc1bb8ae92946358c57494a3002a357428f8d5f0f5e420c0f081811831145e09b8377007e0a0c28b8179024254447b080b329462bc228bc28315d2528c57880b31ec2035cb398516826f07fc1bb803f050605947ff8179024217343b383df008a0d0c67d8519026e420a1efc2831ec2168c14191e9103a0aa41ef476782ca3ffc0bc8121050654447b080b30ece2c1a2d1d72521d60a3c2d147679ec20a0c7ae87669583009c83e47938536407a2fbd07d1cea407a0ffc1ff06ee2ba401f85f72ee634da2fbc28329462bc40598f6101ae145c83596728a2f2bc46a280751daa13e601e98a683ff0ddc7378e73007e0a0c0b28fff02f259ac58e81ff0bee13e48ca8d8921d628e414e935d008a47a42e592af306a3ac227cc12102f239bc7398283064e13e40ba9835042e0544875937503fa52543c9851719721b2c65d45f786ee05947ff966b158113e6141804500961d9c7b041ff963a041c01f837702ca3ffc0bc82830e520cb48ca8d8921d628e40ff829d26ba47a424285cb094e12848ee908323aa17dc27c8ed49b1304841419725243609f4c6b4b1d807e0ddc0b28fff2cd604840bc82832a223d840598b1d16624124957981d0ecf43ac154828f23d2168e0d1916686ef00fc1bb84d70ecd15f62e5967c86ef05941f8920f07e200fc2be86ff074e0e941f18165050628841bb8fc32be662fc81781fd05362fc48a08cb68afb15f40bc8d888afb00fc2be8165050614043b385cd1c9a15bc28f878f298659f41d8814d0b4539360b28dcd0ad20f8c7268c372e2a144a726c3f12be60dda2d1c4b907c60fc42d183771c9a40bc0a8973903fa41dc8208383190541d611b90b28ecf1d9c01f43779f8628841bb8175205e011414d8f14a0d70484a885049965e514c596457d850641242be83caa0935aac2b5876707e24bba821c28309ae0f2a81ec1fd19251b5e36587e70dae20226a8c603311d346672190828daf1b5c4ba4d058d9a3de266bc4d91aa533563f3902b0c1625d265dceb123d11d9e14183ca8da31b3c7bc457d8da20fc498043dfa76a43aa01fc03f07be15f43b38cd51a0a32ec66b4d05834e62bc9b38cc9874e332265dc767034e3354a5098ae8ecf33bc65d98ae8afb060c0d38d1919b262bc0b2907912c206a444685c52ee64dac5759389275a34121efc57d007e1d9c69b83df1a7a0f1c1ea8c4a87bf170c52a815902ce06a495a876b20860f7c4ba457d807e15f43b34a8fa5ca536a4c1c3a71af51d9e69f803f0ece260c81e8e27007e1d9cae88d42930700fc3b38165038e389454792f513051d9e3b383a7294606a4a479049078e2ba23b3c183034e1d9c0d4931120e91d9e6a887671bba40f61e386d09307144c6258569078e38ba3b3d77302ca060c0e387672c1e5a244c1887c8ecf15ac2e28767189535460d390791a8625840d488892ee6260e58994db079e038457e457d82ca0f540c181a71306144c2be942e99770f546a14c4badba47421c3c355070d1b4681e83a70da2147a60fc9551a4100fe01f8d511a6e00fc6a88c37007e35446778c4b078e05941d28fff09720f1c65d8107002a0c8460f4cbb82ca3ffc6498b0700e6548c76a4c1f960e43743918cbb1b961c1c60f919099771c8c7108cbb1c1a0c343849190a03330448ca4c4b878e374462590829aaf0b7c7d44c4b878e0fac62591d09aa31fecc5783c71aa22ba42b59607181d35463fd98af078e059481e8fff1aa20e9c368ca0d0f1e4d1c02686d1237e4dd26a8c7fb315e0f1c81e856b2c0e05947ff84b9024230fc6a8856b2c0e5dcc1e381651ffe17246089195074a548c76a923d2d3a40647b04d51878e40f437f856b2c0e05947ff81210a865dcc2e4921918761ebc1f583b323a235445618d572d3a4cdc6114d51a376061c1c193cd22561dac125937488a71cc4a73403f88a600fc69b4ac98616467253fc15902ce604c0d4403f88a6373c5648453186e33bc6e8803f074e1f9c53f81a90ade140458383211aa20ec42ef9721232a3b6689582e505b60b9c7d491671cd3348c8f54d51960e0c843f38a7f035215bc28085df07620f8cb908c4b1db2324a625c3d11ae9307e1868c92807f059401f83b1020e3ffc25c95231daa01cc649403f98260fc41d883e32c9a57cc1bb8175007e5d6c6494c1386062884608c3f521052b262298ac19b9e3744a298dcc8efb2a3c6e6445388a6307c3be8ac91582079cbb99080959363446098ac9263e4eb42e283f115d306a40bc8e689593304403a8c4b0352059c743477d88a6307c6a8877d13d22b223bec16531a21df498f93ad0b8a0fc481e477d989a02d40838c471d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5761728fa8826702647b091e9232a0a8c8ee849116e60b6486887550c761d4409981071daa04fc014877f018a44ac432823711c62d7c160820b0d3a10948ea4133a32a02647b091e923ba044c2488ab2813347a43448099026604ac09a91dd1f523b540ae86ed058646dc8b391e3089a0bc489582491d864754235848d175d057676a90eb07320a0c1489167013a377c06c91eb0092241c8ea4133813247a434480d705620b0c8b390eb026610bc01e90ab01a6295c04f91dd02ba11748f18235163a457a22ed1dd0d121eac22e91d5098e12345dc84df1565057655384eb16bd04ce06b82c305060e648ee4099813204cc04c842f1f5200f480f9194813346540ae86ed008e459c8898098a2e7355c6818766a2cb1dfc58a47678ece465204cc09901a5057676a919523d243ac016823d053a294445488e710ba45948ca815d087a443eab9910ea2cb3b548f4919521d60a7411e8a511152239c06b82d1013a034c0249161a3aa0b048ee515fa1863ea258ac2db2255026604c8d568d6f18d48ee8ebf0df2553435b91eb2ada1cd458a5109847a442402a910ea2a735748f5512da2ce192416e8fe3872a474275fc23d0e8a1a748f58c6d057f0afc6c44e4dac0a3ea26f0c48d1a4d35fe6bf84eb1bc1343e39b91dc9a1717fc1144b159a161344687415da32a47a48ee9127058255cc8ea8fa902ba420c8f1875502522c522a3c72b1d7d0e668758ed51cde39cc8a991d500923934117827b0466057422f84592256584432e8547252e0e64b904e4d809218b476a802d14a222a4455885d109e236c896915f0bfe18e48f1844d0e6e3f8c03d912b00a63934114515f80923b54a9e9281087a15b403d805300aa015c7d4912b12a24c74435512d820e13ac27a96e7225a1b4a8a9d0eb0c5a3b540168e6f1ce6112424682c11a4e239c117827b04662534454912b310a081c32e91eb0a8e1d2488f8229071e01a4c609374a2a30b848f5913385be0b6c7d4912b049a340a05dc0bb09d6030a847c02910ce217489980ba9b1b00a484788592ae523f67b08ed50c7e0ffc21e82bb11fa045c8ee42bba1d63b54141828f0446459c8f586b9150245dc15d8fa90e52478c13d86270c9a61346c6867e91fb3d8483e90eb005202ec4328ebb10b624048f191511f52254447e912aa2a31d2c8bb916721d63d84c2682f9045e08cc8f5912b24fa195c11181f5208a438c95d4031812a1abc7ff86d3006249c2676c2351a26590483640059daa00a421e90eb055233b48ca8115047a2944454886710ba02ec002807a99db477487582a90c5a3b540148e6f1ce6045c2488cf9018a47ac4328ebb242e08bc13d82330c721d2493e86572256151c3ed92668ddf46547b091dd023245441418ced221a1bbc8f18753193a53cc0498fa8a2a31a1431291e3228b3fbc888ced722cd282e32082c51d8d1e6615794f28d0b00d408c848f2b460312317c10d1939124e01a9111081911b621e8ed5022a124c8f4864103e600d420291dd08d6123c062886511c6103431791ed1dae459c35c86ef05721bf4342869d14161e642364ed785b644ac16f865d049e49dc7d44493806a0a8c24989d51dae0312797cf61232a045401a90eb147208f41029109115200147975143858a41f476a8405087a47742358a990e960984846862f2dfa58243c891ec9533045c2478a98a26b43ac76a8035092627541548d2711d209ec11988692256423c4a88fa8a18300d4881913510ca238c86091e30c4a4506223840ca1831d147f790c0a1b743ac3198035040a3f2c103822f0462478c895863521b61974352838f0fba4dd2496c095023232748f1892d0ecd44d608c910301893ca61268f28925b195c133892c98033d840149195022a43ac51c823d0c6630040625133800a534a896c6af22cd35fe89684e92d8532762238c9c99f303149069884993b123c3128a989623045c248913316220c941958cf9193a0aa414b90eb22ce49cc25a91d5225618ac11d82211532478c6bf8091211a0e8cbd951338922045c3948029089a11248f191d50e9249cc8f590eb0d5a0aa4316964ea0fb0254049907d22cd44b658f84ef1621449e226844923c605748ea511385be443e7d48129210504e609c9082a20f0bb48f551038922123c8f4989b23a943ee3a591e2826704cc84150e9896e2f1a868c4910e762efa861c2f923d543063b39166a17b42f424791e92afe475285ec49123b942e676a90eb04f608cc31a911b225542ce553807516b942162489084a157459c12f825305ae44ac21790a585e23ea284bcab700ea2ec2847c093021202ea842c117156541f65408fa8a0930fb4841503f8222477280fc0d3013a1e0a64fc073193d3c4eafd94b49e170b9c8954e75a2560bfc8f54c598e0e3162360c6c130913936117826b04d2097412891e31daa43ac8958627152259046894e0d8e0e1c247064d8985c2459a5f7caff00f22b3a44dc07317dd1a2644d9083174a079c6c491950d122aba6c4c32301ae234c7b04689a3ba044e08c811302361a226b1cb6728ee2da26afd47717812f365e28bb7099e2f326aec2f922cd351611c8231046e478c81f90ea993f01d464f4cbb954e2d8492b8b5c96972d1c5a28407169532e617c8fa898d3101c5ce4c5997c21c245e64c4f978a101c5db4b1d9e5644aa324c2db05be) (ReplayFast.packedGroup 6 0x4548ea80c507fe18fc4328ebb1f962a4467f91e30c6247b408680d923d61acc11587450cae203c089916705b644ac32481f51e324a94978839d24ce1a7a089ce6f29e617e429340d985c203648b3410d86920ffc8ca80bb093a0b3c37980d923d6195c378876130f21f7496640d985da3a147d440bba32a43ac11e802d090a129c8ee91d50c661124693840d05061464474885f2ae6393204cc005090a46548f490eb0c5a0a7476a802d047a4034455884f23ba1cec36986ab0d5e231c8b34083962a459a002c0050132020c5058083000a026406c8f6120fa43ac8ee81130176052c8f18133051e459c5408fa9021a18bc8ea863f044647ac92184b702722ad2099c0bb23ba044c21e90eb0106001404c80d91ec241f4344815316e604cc21884eb217a47545548417025e088c265414ba3ba044c21e90eb0106001404c80d91ec241f43a586350f5645dc8ea9167051e04ca05dd1dd022610f487580050132020c06c8f61006641f43448e6f1ce60a0c15980bb22ce219475d813323aa1eac021846123c6189c4f6822f046a44ac79591eb05f23ea409792773152199a099c633091e124a089c0050132020c06c8f610d12626c88191d5175e13bc22390fb177d0366163814a810702640028689232a04cc3208041031e478c8ee81130e7a036413b843d0dde475422d82bb0436020c5548ab3156e152c268875317ea2ad215dc133013200148ca82b922a2459a13bc0d91ec247740c791e302660264939910323aa111c5d7420184360934785418f8266465404c80051fde44343d5916705060b348ea8f6123ba1bbc21e90c1125904ce8ca8099000a1a247378e7321d6477406c8f61147200cc09991d507fe1eac31f957f3136010c8f1856d087a116c313873d1f9608fc51e88a9115647ac43388db0d664a6405d8d130cfe3ea4048912b0c9607d4606861d0f82063a099d0eb0066044c04c80050c66123c34280c5087a219475d90da81b3465404c842f1f52001445c87828133001476a809901b21904162822323d604cc7b091dd0f1a09dc8a191d520723b0c2b68261049211bc895843305e6080435c916684e31fec13087f7211a1a8410d8ec3087a0d243e48791009647548f684f71ffd04ce32082c504461bb4023820322ce4b1c12496b11f51036604c8ed5000a1a2487591dd01b23d8483e813323c609c421e88fd23aa18cc54c41339daa477406c8f61022e0264002907d21d6113464e813323aa18fc15d42718e9618d488d91771afe44ac8b382f323d64d2418e929481b3026400282c701ae04ac7d48271057e11ac024863f01b2088c04e9152857f3ea48ee80050d121d2c9a491eb248612dc5dc84e9178d09c60028099058e035c8ee8ed50d12449c5d784e917621d2c195827b16b904ce0168f631201026676a80050d12465404c81331ec2477413b82bf23c611ac121873d07fe40e42b6931d08de10cc138820102a61ae42a5427184ee10f408a8283211e09c215fced5013204cc7b08005232a0afc09f8393073258142a54399a3ba46540028393269247ac39a8ed5013204cc7b0827708da2ddcbef91d487273b5404c81331ec2477413b9195000a19040f98283057211b48b391d507fe40e417091eb0e8a195c51585430db90afe8ee8277232a0454002864103e61a24559898f091e134427491d5156a2adc81c804f08be11fc34e874530165c3410d956d0f160ae42ca84811f564d4a13bd27323aa123c2248bae840319040f98bd50df9054e5b984d116e904ce8ca80990dda459c00282cd008e53846ab4099a32a3b547378e7321d608f404c8107026610f48ee82011ec228e4797908f23aa22a47e589ed19fe478c318834908be11648f6925f30f2054c2a98393309d080676a8099026610f487591950402478c235804904ee0a0ca52851884ef08f401682bf120108068ca80050d122c6c21e90eb047a00b47378e731d7e1adc13b91d507fe0afc54882010c620d248f6925f30f207e43b087a50fba1a3436e9680857f22a442e910e84ef041c884413381323b548ee813314723d84083919521d608f43448277175e423c274827084ef041c11e802d0d12138c27780c510ce09c645e83188267477476a919521d608f4002912716ba04cc13888b9225904ce8ee8ed5224e1a245d784e917624654002874523d62c6c00282bf16e1026676a919521d608f434480991ec228e408a8ab3154e04cc21e91dd211e13a44548ab71f961a748f141338d122acc55884e323b9026687591951daa001434480d7050602648ee8113156613442748ab5156e10c475f84828133465476a91dd0226449c55840058266001409c91e901323d848ee8491000a09dc559810d1f520174ade4277800a04cc09c809923d23d848ee849121d60aa45b982d70d122acc278810d09ea137c5d78fa9177e2ee4051847f050100168f480991ec2477424881331daa42141cc800504ee478c2358737177e0cac1928ec284ef3b541cc8005087a477404c8f61022e47a48428029092204cc130842523aa3b0c14182af018a459c13b8860884b18ac54c80931f5204c48414399a3d202647b091dd092204cc3448b11175e13bc5df420b84ba086a002c13301323d848f4843d000a44d48ea413381323d848f491950546477424890d116e61d443c382d505b204cc8388d230a4d)) (q (ReplayFast.packedGroup 6 0x2a047d481532ad65b120a3c8e31d7607ac1fc8633082221041038509028e05841a48f8d1ffd054e03090eb027200045408fa923d63b540a98233129244aa0a9cc6d05fe25ca09cc06123d60004159916701330bdc0a94061a3d60004002848523d21ab40308283013204e48b381ef052e0a447b090eb236e5ccc12f911d1d8e478c8f68ec30c3e19348ea83f9029504e614181391d8e12d4300912b256604b20a5c95f06c208047ff4139a3d243ac154814b1ec10266030828323d647a43568001000a121476a81390132459c0f782971ec2011c8db91e30c42193412691d530ee044c01788dd045e5bfc10b91ed06c21d648dd424d9d86092493c4099800212d404c4139a3d20184875829122ce0aa41418e4682273b5409c91d480c347ac8f48001000a121403091e313de252c4718113049a3b5412792bf04be62dc15786450c8e47b48ea928712be3ffa127c04104be12d48b382f920de3ea2126c11323d6001424289ef129a219c4a588e300024b548ea824d22560bfc95f8fa9055e52da126c001000a121412484b51d86459c1618f61012a00a40614113a3d6001424289ef129a219c4a58ebb000243ac4808ed50226459c17c8fa9047e3d840f69278847f00cc95041ed84a6017443597ed0b01044e002848513de252c75d90eb12023b544a688670002044c895823520da0bfc7b08fa905623f52089d0eb12023b540008005090a094c96b903b126e3d84019976d0186024c7d4838f20e661e2030d1e900c200048f58005090a044c130863b0d5a12d4157912b04364e1476181ed0ca6012c8ea8fff07f218ac1b9836123da08068dd92870eb25792030d1eb0002044c002800123d647a40308ed52ad644ac096826d025e017448697ed0119052e09a803d24d101868f580611ec208040a5912a8403000417e8153a09247420a5d0eb005a18b40008005090a25447d4810919f24772030d1eb00020184089d167257e04364a88cb880c300041588061013344ac17f814a80c300044a882551f52447c1ca830123a100068ca811300c2000404c81530c82010415c94f30219054e89991668227000468690eb232a044c8f1823f23ba0004002848502a501860008099232a47ac03082831a1a0104320820080c346548f58d8923d601841268753000247748ca873505722dda126c001013245148ca4061a3ba00048ca8005090a43ac03091e3047e054e0a98f61094e0366a6091d480c346540308fa901b21332030d19523d63c2c0308098825b0bfc7d4410d84363ea412684cc80c3096c396400181324654002848523d2018412791e30e7247743aa810d1ec20a8c08c800123d63ca489582e51f522adc060c12d2105000631089ef19f225340008867018104368ca80610132095c08641279faa3ea2086d1e923d6093c3aa919523c61ce404c8061021a049c7858041049a5c0a12bcf2922560b6c8b382b725b9093e0308099000a18ec1339855049e095c32b84af138e3e2cb94972684af093c030809930aa099c31d8041000a39bc7398751095e271c23186a30d4e109c5139726849f46540308099221a0adc8b38267206a2c52030d1e9232a001424290eb053a477408991e300c23d840a9c11900664ce47e54061a32a3b64875919502261d548f491dd0e760264002951b053a01840a982d116ed054e35f8e1b25b9018604c8061232a478c11f91dd0e760a74002848523d604344908127087a095c0444113a32a036476c410da3d647740028fa92f7243a206cd4150133465400284851daa026408680d90506477408d81531ec2152c35c811323c6090c226823d25663ea211ec0290126613442c80bc82273b5400291950132043406c828323ba054c2a5811322560b9c8f594f302b9054e08d84a704064754117802f089209fc8f1873d0c4a1454125912a8227197412798450345036608680991daa4654002848523ba046c06c8f6100520314432885b02a6044c8f18243089a534c6c680571f5244ac1258d02822702648ca81132221063e9238720822704340028099232a03640a98745057253cc0894153a32a47ac6c491eb232a3b548ee811b057258147d4813f2f7212dc57140d99daa477400284a7059a080c8ea844901b211ac5b840d9849e44ac17380d923d5043604c8ed5232a001424291e9021a3d8401482a3022a031443288691282213c8ee84af0e76013c2fa818f02a6478c31082431d9d054e7b082a3005200142428115018a21a442788651086216c0a9916723ba1cec2fa804f0c8e39b4738866b047a44ac02b82371e3601ec21e844310f621dc13295892e525c9c5b3423d8d7e195c12798450501063e8ee91e923d662144f7862923c640c48f6415385461abc76b91e30e7257da099c2e51a463ea2089cfa9099a195c31d9489049e491c351410da3d202648ca810d0506635c96e8ed523ba046c002848523d604cc761822f0226478c310844d0a8e250c4848339029752dc7d44133a3aa18ac76a8005090a04cc8f18243027361dc96a97f70a8d04ce8918113849e3c2a086d1e9232a477439d811316ee1d443aa8099021a4652089d1951daa477408d91e90e76026400280cf056e2adc8b387510eaa355c04c916523290436891824f2256036696e80bb85b6459a04cced5232a00142428e6f1ce643ac016823d013202ec7b08a391802) (q (ReplayFast.packedGroup 6 0xdc431d93651ffe47b43c38f8b0d4a09368ea84650a1614840d4423f80825b8a11ec28301a108ce2cc98a08457343c8f1414b9bce1c8c96d94f30295081e2cb9282840b165ca97420193be0a020f7c5992abd05860b0912a83db019c864418f9e565fa481d41758c7649fa0a5c661098d05261f69896828f089c11285ff0012086a09ccfa71dd60aa47ca4013844a089c009914c825b60ec41a4127b07620e208bc56b072d04265b48221173103ee070889a81b332ec59e40bd875a085a053c3d31871024631d927c8113195c31d86a480c31d8cc64405ba97a014e29e923c8077011c02784b2806f01d46f74033853a477a018c30b156d00a63168a3f14a1001608d88a28003000403080310e8e1acc0198a0b058a190476a86f70076478c002822f0476086c89580091e4d0016000806100621d1c01982c50c821acc37b803b23c6282c76a8005090a00dc7b0907d0052014c895805723ba045c22680bd10b201ea01dc65704e100de12e82028067018400080310e8e00142428e6f1ce643ac019822f006e3b54795912b046a478c31a9411252a2b5421e846508c61f6c8ea855300b600ec319840d22ce23a443480891ec20a3c11f4089807a04d4c544037a1d61acc3a3806b046609ec85c912b0cae25440c74033a1d600c40308001000a121401b8ed500b6459c0448f6100660a3c11f88651d76485c102862723aa478c136846325290226795912b214a0b1c7ea405b806251640004037800201ac01b912b02c200c40308001000a39bc73981f705662a0445c81a31bce3ea47b0801f014e04b431a865713d608aa01bc0610062000400286632af211e45458251045100c60308001000a12148f4805b23c6188401b8f610122022411780d91daa477425787370c8e3b0cc5b9729050600c48b340d9811208bc048800100c2016c8f1823b2256340c25a96471f5203168b3809585ea4742044c091000a000403091e900b6478c01b8621090a025476a8f2b04be0104895865123ba12bc39b86471d8662dc14191670d5e0bc43698fa9129604bc02e8941011210f433f40c3855e0cba04ac005000201848f4805b23c600dc7b086210052025489591dd0e6e045c32d4095800a000403091e900b6478c01b8f61012212141248d0302123ea2048c05b23c6018400090eb012209ec11a8b1c81230014000806123d2016c8f180371ec200cc154848520da22a4433823f0186459c0488724806f1884242813922ce07bc357803721d6011c1618095045e5bfc10b8ec323da47541fc80c51daa3cac8958651029503161178ec323aa4b5446f895f06c222fc7ff81492375025601b90eb058604e48b380951daa3cac89582f1024d025601b90eb0586011c2428053225604e48b382f1258e3ea2029c06b0cc6092468182291d863ea402991d530ee4b5401788e910be40fc03d40378272459c35784850522025476a8f2b225608d4795912b0272459c14886af0c420bc47d491dd0e6e1b4c4a58ebb201a00dc8398ffe812b188424289011156213c68786d280b747a40308001000a1d2432b80d9225605d47b080c500b61fdc103800100c208bc31d81ed22ce195c3a487f7087a1a8400284850052025443288e313aa47541d688ae80b70314117800100c2036489581750e9243ac1198ed500b6459c16b82f11f5204bc197405b81b244ac06290eb04663b54002800100c205d47b0803323d20aa411786570e92121493280fb1f52491c02d80930d46030c31c8865028e475207dd26508f24b6c097805d014603ec25883f52a6d0316002800100c2036489581751ec2195c3a491e9018a43ac31d82610fee07b48b38201040f3b5423184ae840300142428057005207ac432809483db0abc35f8be8812b025414b80c283d710f442d94d323b90316002800100c2036489581751ec2195c3a491e9090a0aa4019906d1152219c11f80c522ce49943fc91dd095e045c4e38ed4828f00ec0a34175827205868b38153a1060fb417791d082731afc49b40d980c2195c0008749000a39bc7398255217e08a403480672192180439084791515018600091eb00c2036489582ff1f522a0495f410d8c9a3b5424284a723ba4754c3b87310c4a56a496a40d9821a478c000806101b2282c76a82c50492080c7618f6123aa61dc83e86251532477206cc06123d6000400290eb01b204348f18139225605847d48a8122ce0a3c7b084a702a647748ea88e70e62111c4a18d1282c304e473a41538c4e121425391dd23aa00ec8a04139a3d604348f1864d21d6189c06c806100020014242813922ce0a3c7b084a723ba4754398803b088e1034473894305f219fc7d481ed04f504e60308949000104b68f18005090a3b5413d8109821208f422691dc821b0184000810d257e0004030810d225647ac540812c821b47ac4a88fa91292357206cd0eb00c20014242810d23c6189c09c916702a644ac11a80d91ec208fcb1489ec81b3121425380d923b9054e03081531daa47ac000825305f23ea417b8fe3216d054e0028485120222a443388e7047e4b540b04139821a04e403091eb00022a047d481532d8905868ea84a71ec1054e87591e30c4e001424288b903463d84009800b0036024401980c310ca3aec90b976d045e0d24112838f02ea61e2086c15322ce4afc000810d23d5054e000806123d6) (ReplayFast.packedGroup 6 0x9362ae864e84931574a7681672681090e72a8806845b5ad4787422b80f2529a0f6c4f30cea01d4428939283d725ac9df416189a648020aec7b128e1051e364814682932aac55e83bf1559051e2b4893a82231b24509410f89da1b34477410d8b7223c2062c5bf1b5102562ad87730b761442045c167026d01a60598c7680cb314426d8c4480ab1dcc4bc402d80e601e458b40058ab6070a000ced5000a0584000802d065a1d1c194874b064647ac8ee91e3089a01946368055150208ac8b390eb051e04347b04055a3d63ea408884b700a901960008005005a1d2c191832902c2051c13d405595a2490c569402d80020c0c0b08005005a51648b380551a06254411591eb21d609ec0328095065d019609583211ec20a3c6364055800a0004a2c91671f52430c0168161000a1accb0c8149018900b60b0825100033b540029195000200b412191e30e8a47ac1758c4a805b01940008161005a3ea4681872d0ea500b60328001232a3b54883810f00aa1ca4002874523ba478c226802d10ba22f418c82df05065aa48b3406580d247ac124806480d301940ae816080cb00048ca8ed51f52441c7d49195021e01948f1822f0e5200148ee844d00d2459c45c8f61309a217445e9631063101a67d482df232901960028745045900068ca81611daa000403291e3048607ac03480dd1a0607b48f58733196a09340458ad6849b07845f981830ac6535a0f5d1951daa01948f1824302c20014034815d23d61ccc8ee844d05c2459cb0281eb11720a0c8758a3d1ec105761d28c0c80d346547d49107232a3ea40b080050d66198c17482df0e3e05748e8406582c201a48f58065049346540028e851b1101968f580651f5108b603291ea80d339cc737800504b201a20aed16707b63c4a034c63500d20572016c00529a601ec7b0802d040643aa086c10d01ad05861168249000a2a040b04249845a44ac8ca800505b63a148b3422da25615347d4800528b23cea115c249058a051eaac83a1028d07b613a83f683d70ae4b0241538bfe054a0d8c641059a1bf20aed0ed0032197496586350d4615d40fa86b30a063abc3db91b882a7182437e41498cc64a3485f41339d463a2c1a88ecc823700bc2074119a72e06d2021c08d2e0615d40218466822706340d840bb9dee3d642858f5e813343848ac828f1ead00a6c4c8f06800b00a4002824b013101961769194805300a460880650d7e231a032c09918224654014800523d60bac17691d11f520e6c032808f07620e941d5806f017608b4abe9374813330448ca8029000a58648f582eb05da474413a8fa881070aa47b04029805247a4041815d2329020e01491e9000a020c12a822a8053001404c824b000a47a48b386af013243ac14880290ece04641d28c0d1f5100a6117800104a60c6c19383291daa2b940148485267502666089167000a45cc8ca409581f20bdc7214083a2ce00140418d031f52411404a4083a2ce02648f540698cba409c03481ec80af0024c524005a25600148ca805701050306141827c810700140419194800b44ac8f48005060603048f1811b22ce044c39591eb1a463ea417d8d18822708bc18d832702263d841948303026643ac0a4879923d60bf468c41499f520bfcb5491ea82670aa46768d1515ca13c48ee41138c424b7406b926923d61214024803d0225046e0a9912a82331e0c8ca40c184d6001205dc5cd0d822082044c55f104900e60a488c0800b304489580890072478c00281330176465411c8f6123d21ce48ee811905ca2b5c0608fa8817746548f1823918da02ec08d4133982244ac01c91e3000a46548f4811b00820a0cc6b82a3043652c47b0411ba32a08e48f490eb053a31b4168805785ca0b9c7348fa8800b465411c800500ae31b417391eb026608e408d4057a32a47a414198d705463d84a589120800b3b548f48621232a1ce4875829d005a00148ee4039982244ac044824f00ae3b5401c83ad30a9057639d91dc8073015c76a91e9232a095c044803918da43ac16c91dd04ae057421e84631bc2475202bc089000246548f4824d00ae477208dc0bb18d9015e02b803904ae1cec08d8cb505ce0c648f588bb02ea216c0f5843d00f600ac12dd7ad0a3509368f4919504ae00e4875824d14a210f445488e705ce47ac93f863922c1093e8f4919504ae00e46368e731cde1a9c21e824f1daa118c23291dd23aa1cec2468de1194e43ac257951b019e62a4a40424f8d4e10f48f4919504ae00e4126809105ce47aa126c057232a47a4875802d14a222a442e807b0117046c8ee4039846208dc6a290eb1daa0d2431d93652e520d848f68fff23761d6412687c9011610f4231803923a909367ff91ed0d4e118c126408981121d548ca91e90d36095c0458c6d049e3b543a8825b026704cc16a425ba32a05762c0815c849f1a6c04582570e52477408d831911763aec4718a51058243ac8ea927310f622bc3ca83713025022e7398e6f046208dc8758ed500821f843ed808b00be4ac2044c755232a47a412780891daa1d441728fa9018247a48ca825723ba195c7c591d504b60104b81425b98da47a487582d91bc210f42c0408984ae31b4394805705ce47ac8ee811b063222ec75d8a5121d602240f58f6101770adc05d425785060a8c14e8f61224643aa127d195046208dc6a290eb1daa)))) (q (q (ReplayFast.packedGroup 6 0x12141e180d71e2a0fcc2cd411f8786047c67a82c305c233cc1da805503520f8c1e182f10162281416242e18786047c67442118ada3c7208fc2c3023e2c04170821116150b7e371929f082a1a4454f4211961a0ed402a81a906f60f8c10842c58b96159c3ce841b06da148a108c5b705e202c44cd8b0d15fe159c3718055110206a4567879d0836084212dc5cb2ee1047e16182c505be0fc408f825b05f5047e2db80b3076a096c17684f112b601d449389291262222ca22936b10e607040dd811f0b1e069c0b380dd035231d42e58c3d293e4be2176cda52ed2249c4458f93185e0f74176425b81660ed41bd865f02ce096a17dcda309e2256c03a893110e64c92178c7172e765f82176c5b70166022cbb481a9124e172c445866f037606942c7815925f21dac9aa85230a7a15041ff841b2fc2077c8eb856685bf0f0c06b8e4f0786035c1f985da858b0b0c0fd82c51b9a0b7c0fd8dcf016607ec1da808b03520dec6cf8a5d14b60bb41f1856685db172c4f8879d083636dc9a692572cae30da16fc1fb1b9a07ec6e781fb07ce02cc1da808b03520dec2e58d9f00ea297452d856713e21e7420d8db70a460c1c26d815910d90b160fd8daa85870f0c16182c519ea33c41e18ae1078633cc1e182df244624a41da805503520dec2e582db19cd0b7e1e181fb076a345c02a81a906f633f4add83a119bd0b6e2798075123e51149b582da858b0b0c16f8b091baa0b146e982c78b8602cc1da808b2ed206a4493892906f6172c16342df85be0b0a173ccdd124e222c98c881485bf0b7c58683b50d960b8428d892726322014585877303520dec2e5949315fd0b860fd8b0685bf0c5451042dba93e1592166c1fb1b9d0b1e445944526d619bc0dd8da10b1e0564b6342c583f6372a161c3c307e236c437d80d719d2164c7278b1e8583101c6f542bf87c6000a13dc4070b7209ea0fdc3f103f617cc9dd853f0b2e0f8c41b4127ad52049a15dcbcb1576495c5da42b381ae234c7a742af834e370a0fdc1fb07e252e213bc1a7151d09ae9b890030ea904362ac80770219096605b86d084af01cc85942438fce2eaa0fdc5e1076a090c12c81fb04ae090c504826b0bc20ed401f83c32ee606a46d18cf302ce1b0c487897b04ee163ca848dd884af095c1358dae83f709ac0fd8b0a84d717841da8243007e0f141354277880e0aba135c5e1076a090c01f825704d609dc1e19773035237746d98cf70d9e07aa157c1671f9e494c694427784d60ed4bb981a91b1e095c121826b0bc20ed401f83c3315e5dcc0d48a091b6202e40b38a591b4909ae0fd8b0f048617841da803f03f609ac1da8d8f03f62c32135ce971609090e1da825703f609ac121827684f710b49514277957209dc2e493ad29462ecc5c28bc117a205e40b48407201655ec81c8421084640547e98603001a0d4c1a28ff484ef2f045f185bf170a2f94504977317662f4420385590ef6579c286424383f6095c12183f116da1bfc0d485c929162accb978abc848709ac0fd8257076a090cbb98ab3157a2aacc4a8abb0b7e1ebc97389772455090e159826b03f6095c1da81a90f46090c13b827b17cd09de50481a90f5e09dc15742b384d607ec12b81e50dfe06a43d1824314124a741598be7179a549490342b383f609ac0f286ff0352090c12b83b50f5e28240f286ff03520abc06282b2855f0abc5e14243957a090c55d42b9a3663dec144917c856f205c8d8427baa4a09ea135cba903f6095c1da826b078a2eac5578a092ee62eb413bc1a90ee6156c06292e712ea25f499489130a1a5d145a5426baffe095c13580c5078606a40f281fb04ae0ed413b8a0905670acc5d6877325ce25f448991c317390ace6c78bc484ef095c06b8aa904eb5ad478a426b878a2eaa0fdc26b04ee17841da837704ee095c0fd81070786035c6d780b51e2a09d413b825703f60f0c6d7806d20f607946ce978685633f0cc4e90a284ef07ec5d4427583f609d40d48257020e0ed413b817905620f1c1f880d7315e135c590816d1ddd0ac60d485c11c0e359c0b3855d016a06ec743888d1bde4dac4878a150e22143c6ca8405056228a40f283d9265e49b2158c1671d0e37bc3c282492e6a385213bc3c51bb109d65f183f10f51090e1da8d8e83f7041c12b827704861fec1e283c707e24bbc0bc80d7315e06a42aa80b709ae1de41da816906be3bec1f781fb102e3bc2121c24304ee02d40d485e1076a00fc12b81070786035c0b38fec848706a4121827704ea1e8c5f3877304f705e4bd1901484eb041c12b83c317ce035c5bc877304f5090e0d487af04ee0ed42dc827505620abc3f3877304850ac608382570786035c5d5877304f62dba13ac2770b721ebc1da8275055e1dcc71f962b03ca05a459f42afabe22e1a13ac5b9020e095c1da83c301ae09d43f38773100e25f448991c304f601b4b7c427b84ae02dc13d4275820e035c5a998af03ca02dcaa58275176909de2f083b504ee096413b82571b52095c1da80551b6109ee3678f7d1ef25c04962427784ae2e7a13ac075080e39fca748f6c84e3352492b8d5284db1c1c79e405380a64912135c3f10dfd09860f296488493069c0c1824884b30f141bb425787e2592212ad52d29e9018e0319244818b16ec0624251905a20bc3f387b51af5093e2ae8167268206ea0f5c77303d5) (q (ReplayFast.packedGroup 6 0x6940d485cb0a025bc4758431983f60f0c6778ff112ea4ca49c18d7521ba36dc1d6951d1b990beeb579228858f566c6bd41dd83ba375402c83ad03ba37746ec8bab12b224ac4ab89271116249499483c319ea0ed4383830929fe51342c78da527ce5df40d4837b1b610ab64d4802683bb0c6417d87e7055a16d41da83c3174e33c428d8563124e0bb444593190d061dacc0b8dad058e2c240ee94dd187107760c983d903c20772163c3c319e20ed405982c7037629fc6e941dd83ba52dc013435f83c2130a18cc2ad07460c6218dd24f302d0c6617d87e70b6a0ed41e1831b04b64be436586c90ee633a40d4837b0b96524c67342fb85f601646eb42fb80b20f0c18c83b505f50c661e183b5175a376c67b851b124e015434181a91b660dec2e594931b4d0ab602c82ad07860ed417d83191c9235da18cc3c30b6a0ed418c8b8b0dae2dba18cc3c31c920c6466d4339a696146a17dc5b5175a375c67b86cb0a36249c44593190d0620244028db305f64ffa18ec55727e10bee3b58a7e855b01641568dd31aee2e9c531805914be0cec6eb42ad878616d41da82fb0fce0c6c18e82ad19b50c763f38563078616d41da87b51b1e06a418e86cb302e25d44be897b26524d2c48f882908a60e4218ec5b5076a096c9c886c919ce0dec674431b975233cc18cc51b249e3fc217dc3c31afa376c5d68cf70f624f8c28d93910352249c6d3868306f636ca17acfeb2346142c8d74059875a0162178cb9916d22aec7298bde85db16d451642e799b62dbca318bfe85cb1b040ef42e1aed2249c47c85b50d9e02dc275956904b500ae3f5802a858b170c17340bf8b865da47b8892680b302fc02c812787862dba08fc76b0ee610740d44059817e2eac05f8ba9023e016405f82c5024e2d0c1ee81e105e1049e1e183b52ed224a4498887316860f7417081a9024e0b941f9953726c2595ca4c8b8a85cb2abc18383c32296467415982f506f65fac5ce42e1aed2249c98c85b52b965d247fb8b8a80f701d403d42c583f602fc5d2411f80b202fc08f8b4282e705cc0f5c56d0831047e5d386cb175207ec5d285b50ba226e44de83b52ed2096c49289271252161c2c587e90fd623e498c891f26d620143b987710352047c557802b03c24d845c5411f83f62e9418a88530e862e7c1bd8b9c80f713c4a4f4059817e2eac05f81fb174a2ea4bb48925162623241d08b8b079e057474182e5301900aeac994e72ea253349ce8f9f0cda00ac02c8d4700f503ae1d58b5a817f0f0c0f58cf5023e0ed405f80eb058a146c49482e119e503ae19683c303060b142b1940f29ae0f3416640bf878607ac08f80bf01d633cc1e1851b125233d41da82e180aa06a45ff81e102c754dc9b096572932336a075c1eb058902fe1e181eb19ea047c0c182c50ac6503ca6b82e119e60f0c16285630306535c0d385c3076a146c493888b0382024c42681631256255ca078107140e280c678830101d203ac17482f503c633aca26886519ce02fcb6584e904f24132170c3cd07e60b3609382fa858b0f0c16242c381ea1ad42a781dc855b1b2c12dd8012ed107ae08f81eb059a096c16182ad05c20f7461e42e1859a096c156832d0786049c18c836f06da0b8461e42ad87c60ed41568a6d05d90b0e08f81eb03c230f408f81eb04b60ed416683e7222e4c540d482ad058629b42b342ad834e0cb42b18db1055a49443628dbd0e2e1d4212dc31b07e2096c1f283dd2d4a318a12dc3c304b6049c1f7831986de0db41b5831886370fc416683b5262a06a4b4a825b8786049c1f7825a85bb009c84f425b87860dbc1b6836b1ed237d437d84a90f0107ae08f81eb04b60b7418d83e314ce0cb488b856707560e842ff8c97044e35e418294288637299c19691170b860f0c1da83e703c2049c2b38c3b063606a41618daf0d9e0ab218dc1670f5a09dc18080eb05ea0ba48a387171b750c667b48df5035210a482842dd85ba0f8c178c32d20d20f0c093836b2da10b7688b832d076a01540d49769124e1a0c1e183e703c2049c16e8c3113a60b0c2b342dd8306616417d940e84b70b742e183c3076a374c36583090a363f0449386fb11164c6440488050b1e1f949ff876b27ce05640d4935504b614fc37b86b310690b761f78319076a01540d483c320d20c6c17883dd1492422c16e90568637158ca07818305d2535a18cc3b500aa06a42b183c307e60f9c0f0812705e2503c0c194d705f70ba417a914a85e35da44938683187230c41bd85cb292630ba0f5c11f03f607ac6e681fb0d9e02e41da808b03520ab461b81e12a6e595cbc742ad8172069cbbe8889111e2c4c45b963f29b60ba415642e1aa6e595c9a941eb823e07ac0fd8dcd03f636ac0fd8a5b05c20f8c176d1170786049c2b383ab074217fc37182270b450b860fd8a5b222e0ed41f381e10ace30dc16181a7277a06a2161c5cb0dc6106c3ce86692c964d320f5c3c303f607ac24286cf0df60b0c6e541eb83f60ed46e58dcd1b561b2c0f581a903f637346e5837b1b3e19d436583c306123f0486c869f21360fcc8d642c386123f0208fc3c3023e121406b82c315c202d478a83f307ce3d3c7b3812705ba3cfa162c1fb19dd0b0e08f82c31bb22c2c05c81fb076a37342759221124e222c47c94250b1a4972161c11f05862c340fd8b072ed21a0c49342c38172) (ReplayFast.packedGroup 6 0x95e1ee8d4e84a7322c64b8c7f2a864e74be58c9082471784091418f820e095a08cc253031d026e04d8118883f11f4bfa40bd808e02f21edc3db264509ee267827a822f171408b441d80a2410a1bbc05106ed106e0288c5e883307ec321441783f62e4a20ac05127410dfe028837e879701441e5441180a25572207c1fb267d10360288f4287f701444e643e78b6625fa1edc17d0a910f1611d8514877f0c94812439d864a37f20e0c76b0f3607021b5c36b1bb50e6e6ca8cd3190d0cee7498cd31af10ce6ac98ace86371bc416c412382460eb41d08d771bae049628d89290f6a17440c38563124a4ca41e8882b0b0e23ac1fd8a5f0676374a091c123024a0c6c19c83a1077d0ce61d083ab07390c6e18d83ad1bb50c6e1d6839a824b048c2db83a10636256449289290672049218dc3ad0a36249418d8dda878715b4a4c43bf8a3624a4092c91f26d635f4ba8939d2a8604946d3439d8a362494994870729fe1fb43f787e50b1e16dc3d79345270624ac4ab892724b2222c0288acd13ba276c18784f526fa51344f3866d0ce61b1448e93d711be06a47e789d503790e6e28d892526524e0c1cbc3a11af10dee186906486d735f4ac98c9a86734ca43d794af268a0eac07f895d21ba03746058c8e86374ca49c18d7912ba437406e8c0b1b750c6604b81a8824b056425181a88247048c6ea81250247048c18c834900de0c3464c431982460c6418d830f161d0c6e1d08563061a0c3c9f883ab15990c6618183a100a20d240f083f700de0f341868319024e326a18cc33913150b8620f81a88247048c6ea8123024b375c2b183a102490b161908327085504969f88d768247048c0928cf5058a146c495895712524dac2db83ad07560b847178b3b19a6331a170cb0d1bb2326427a867726f90b160f0832120d1049602882c5075a146c4958957124a4ca418c8b0f075616dc0928001093601ac0468fbd01ba0394170412589ea146c49888731bb6326cc5d807302490c6638395010c462c2c6d783ab09ea325c9be80730f6619e47de8dbb2f4a368a170cdb3248e36fa162c123069201bc0f083a120d20c842158cda824f1c1c128412382460c2416281e1024e0c1c599412782460c2416281e100a20ef4000851b00d624a49b583a11aee53340938dd2858b048c1848dd500a2096e1de908283bb01441fb412380a20eb409183a11aee40641de8e291c5a2a7454d833a82470eb4091856304b6146c586892b09ea07744ab8dd91bba4df406e80e50e0e19d46de922d1b4a491c6d841c19ede06a2093c127058a16dc12d81c0858b375428d89271116158c1de96fb0d060bb43b58b09016606ec53f8dac84b7146c4939319058a3fc458741dd8b6e02cc27a9774838337744528b0c824f35dc57c82c51af5048e1d580510742048c0f0851b210624941de88c91932502c6ee412383c201446bb82831af635f41de83190d961c1c49c96a923c901461e28050817f0ff424a40598e1a048a028c05103f6373c05f805100b2377205fc3a100a20eb45d5808b94de29ac6ec833b1af501560b38baa80a30154028805903f63742040c5692e7d01ee37580cf03dd015602a8051078607ec67781fb160e0c1c510405580a207ec5d281dd065a0eb43f3805103f60ed42e183a11b9a35d42b4839a80a3015402c8051187e0eb46ed9769124e222c0c185b503ba0ed40408b0f175a0cb40d398590382037405683f10281015602880550786022c093405580a201542da807b16862abcc13884a80f70a0c3f383b5075a0e5c0d485630a360bb449389290d0651149b588b5158a30c41bd85cb00f630ba02ac05100aa0eb45a190231751022e45a8bfe80ab01441d681dd065a0ed42da851b124e4c64c0b86c5124a4ca43f387510e025404a3a882c80a301640288055161e020602c83b5078633dc5d680b3075a376c045976905c202fc0d489291b66163ca22936b0b960dec97c807b1b4d0156028805914ea29e42da85d103ba0ed41e18cf7175a0eb46ed976900aa02044928927125206a412d93190d06247c9b58587100a36cc08f837b06be369c7e28d7c80a30f0c1d6831b0fce16d41da805106d62ea45b78aaf2ed24be412d86cf12522e7ca22936b06f6172c03d8b9c86d70f0c1d681dd074216d41da85630a36249449393292632605c1cc89192a020dac1e88cda86d71c041e686c506d60fcc3a84399a7e235e2028c3ad06361f9c2da81dd076a0cb4809839917521ebc2b0805117160e6e1e89437298a19ac4c29319302e1b143aa4051937607841ec90dd06be4cbc5d08051135e2e721ccc3c3065a07842da83b50a36249449393292632605c0408cf31232540436382f70602421a18dc31b075a0ed41e181a9072f155c3f3922905da249c3b9888b175233ccb4b8c3486370eb40ee83c303521f9c2da83b52a9e33cc914808106350e4e1418df503463c8a1c7d36322764bdc7e0436f85060ab449c836da2764c3c9b142ad9e624adc95641d5ae0a2b2a040c283076a078419682ad004e0dac0ea96a90c6e02047c7436b8506315a156c28305590c662da851b004e0c6a0eec1fb03ba373c0ee805903f637440ee81fb1b960f0c18c81dd03f62e946778cd5186d0c660ee81fb1b960f0c2ef87e703ba07ec1da8ba519de170c3658319160e0c54245849b1c3e3f040ac81671b56))) (q (ReplayFast.packedGroup 6 0x44628d892926d600ac08881270ac6078410e8d7d142a34fa10ec24702ca3f0c0bc93470e0e1e3c50690772142428c02683b106a6480c10e902e824b0494391826d21410b7e27786752a65049e0f0802b12ba43741d380dd024e375c28d8925265223fc69c8dd31b721ebc057870d0a6620a2093c7230a36249447f812705be3cf46df80af09ba5fc216fcd550e12137484941278a3624942db8c0b1b765d5c1d28c8e824b35dc2b187230a364284494936b142a0b7a088c1e1024e0b8c6bb802b02220b840928d6485c700ac088824705c3146c494936b0ac628546bc96ed1af5091e28d89252652091c690412783c200ac86e93310e46069428d90a1124e222c09382b305bf306c6b242b38a36249c44589611ba9049e1cf89610e0e1c246aa41118a3624a49b585630056044450a8d390a3624a49b58563142a249499482468223146c4929329005635dc6be81112be60f3409341118a36249c98c92590ac634846bd94670fce0eec176811103521dac6b7856f0af9091e9c18d3e838315bc3ca840c82bb59a420983be81ef033c18d408b8fe21052015c3ab0056070404580f730fe00541e483a10ed61e6c0d481670e22245442a9543191252ec57e40f7811600ac0e0832301ee16dc12383cd07b20f746638d99030e08841598b3b1d26240c220887d1c1637cc46486eb264e057471742b3830e16dc0f083ad1c5e0574466934b25a21794aa194cd273a02040d4806b02b237ccb3981431c1603d42688e16848f0c8c10a82b307420b7c1708247198e27f44fd8566848f01cc185807104423a4c44188b3048e19ac3aa86eb1c162a0c542856685c3290452185671b310b7e59d89a7134a159a159c051058a377210ac0510c0208543728e1a811700ac0e0808b04830f24374832300a208ee1b98525101a127a108cc991af6193c586408b811603dc1d681eb8ac616dc28d8929123e4dac6ec87af19322c341858881297601cc03887cf1b4a01541708db081170e8401580150115070607b802b074207040f58cf518da61fc00a8ce515d6158c28d936d1d2107ae0e083a101ee00ac02885b703d661fc00a8b0f14ea326c6be95991206137c6d983db1b7d07ae6ee83dd058a29b45388c991af62c342b38305016606e40f541c1874203dc01582110bc233d402881c1103a08ecafa81a884771b9c028854307f605640aa42118056084400a80510382207449c86e701ae152c46982b307ea3c52108c3a101170eb407b808a83d7369416f89031b61078e56e800080e34884a3480708373256ca3494be836f02cc1de81ba830b5334a7381eb047644620b1c70d0f6504761de97691252247c49393190ac216dc2e887732fb2200c3e581b70faa27ba07bc051005603dc16283dd07420d2403783ad038e178428d892926d60474af581a903720ef40c283f50646058a0c2c51b12524dac48f8563104e09040f18c7f030a2b220f1c51b12524dacb1793171d2606b43b5815913c6279464582110acd0616494936b18fe28bc51983d70616555ca5d80b511b2061406f81e284832be44cd899f159e2b84a7394cd0ace07ac10a824121a9047608e8b0a858b0f740f090468373000481d912b23a20b8c80c40f787420d2403783ad0056014407b83e907ea0c8c238908b14924dba07bc5630372146c494936b123e249446482c5193635f407b822129ce53340f58b0f02ba19ac03581e1079a11c460b42c58ac606e428d8929124a4ca446489192a0203fc380943d28160bac37a83011ada40646b880b5248603d457c41eb89aa53320dcc3991bb504766bc8e93192d03de64d8e931af902d6498887312524dac039811d297501c62758fcc8057048c1ee800300563754038802b069201bc1d08d770a3624a49b58e93192901c601583ad00e20e841a4806f024635dc0c385630a3624a448f936b034201ac58482831aee0f740f082c508e2374c5328a61192a539c424821301ed01c60158b0900560e846bb834900de014421583bd192a0c1480c402b82460f74001802b075a01c427a83490b6e01bc1d08563279624944938929126223e448f936b10e60e6c0c38e93034206749cf8441198627f44fc89fb02b206a465194e70f6258bc2b696730ce619b43b59499147632ac1088595080a02d424b8499249a0ff439c8487195e1d5c06e8719099101c61d583a100560eb402884f52b42249c92c81eb192e4efc0d48071061e4062038c4f52b42249c92c93bf12524dac48f88f913c231fca6695bb273a58bca738071191606e43b8876d0cda4c1c23a8c8c83d713d4ad0892926d616dc19d402b8756048c01581eb0b6e0eb41d08339161507ae28d892926d6247c2db83ab072e108cac99543273a58bcba881a902b21dac4f189e503d6322a211c3ab07420e5c2118c7e872f0f740f08d4f07420eac2388321072e325c210c30d28510e5e1ee8d4f072d0ce619c8af880570eac1d6851b12524dac48f89272632249409183dd000616dc2e8842107422c2c2128acd15b631b44c889932c5e40ac3b8876d0b0e00aa212d59315f110861d6851b1252247c493812307ba000c02881e1074211c4210842318da326463f95cb0d06061c3d89751035232347f38c8a8847146c494891f0b6e62ecac9943d2a8205640b38a31146a35b43b581a903d707ac4244421992e33cc6bc89711bb1) (q (ReplayFast.packedGroup 6 0x39c0d28d3c81cf00d400a81a9048e024c0d38557039234fcacd83a70375024e01a81a9075a01441a48247034e155c2db9229124a249c4948b1324b2247c1718b0b13362c3c4ce89992baa047458683d531b65e5c07381cb260a47bc58180dd01d206243f787ed0e021c2c1ed924316022bfc0df8092823b1ebc98c93290aae13ec2db85d10ee65f64a8094d90fce4b9c3e5815f0c9a18942c8811d0d62251c45f891d066a1d6a171c32d2452155c494936b124e222c4928b13034e059c0c194db037a066c06e80ad00d604fa123c007158a005461e8247187e0b8c60780e302da1deca56929b1842245442a8f0c85c7001c1d095e31841091e0038015187a091c61d87731edd091e0038015187a155caf483ad181d06360c5877919c500d601a81a902d6091c0c6426da452249458981a70056072422a418d800e063400183cd281e303cbe38c3a831b09440d3818d005700ac69e418d83920632128c0070ffd091e01a816b032f346c1e681a9281e065a10ed39b1af507ae9cd8af882d705ac0dcd5e1035105ae0d48007245224a49b5803502ce0eb461d97d9273a30f49e18c20806b06a40dc81eb006a05ac17d8ddb24b634fa0b5cdd324b634e201ac1eb037206a41a4821d02d6375c5398a77048e10f4914892926d6249c92c888b124a2c4c0d3855702ce3dbc0c194db037a3f3c9ce98bb0069091e6eb81a9245224a46d38675283505aea6e81ea812752cc0b58408806b1dbc0cd97e30126613401a8857117e20fc19b84fe843b48a44928ddb0c16374a0f5c1b90352001c61d8c3f0f5e07ac6148c0e83d7001c61d8c390f5e001c2db934503c70eac5f641bf88161ddc42341bb9af657a469041b9875a06a40cb94dd245224a49b58dc523810696914892926d605b48e04197800e48a4494936b0aae303c50a817f874e30820b5c15f02d5058e1c482d882b713d4baf412794424062092cdd91a7641ec47a40fd9af235ec9858d7c81bf0edc69c40b58bbe42dc2d2972081531eeca41402b82da12fc4b340078056001c1ee8d1b30fe038c05494ad05c102a6015800707ba346c07194ad2d3d028629f87bf2579001e00381250ac601ec2db851b124e24a448f936b0142059450a8d7d15f252ec63f83b11af245a457b81a9014a1dacb6a93510ada35bcc61840509d6544a050c00700f600ac577806f0a3624a49b58c711d263482003c1250142001c0b2807b005616dc28d83a7124e24a4445936b17760e9405486e9103a1daca8f8d73161502a60b288e5015205fca5d8c6c81532b3c7c48ae0814301ec00383a70b6e02841d2851b12524dac0b294bb123e249c2db8c9b192a325c27a91690f5e2bdca8b81ed035202943b5866b24de01ac9a8846b2da63232050cb0b161e2c243d79345074a2b3a04bc6c10152612404b962c800f01bc00340718a3233ec51c4007805601ec092800715de064c1ec85df00e20f1c3748323103a3acc3b58a5303be3dbc36080a9063101c669f851b0142332c2f096b3016631c40dc81e302c601cc69780b500e20374bd040a189ae332a003c1a5024a0e9c0158d3f0a3624ac4ab89271116249499487fb1a7213d407e80070e0e34ec50f8a1b032d001e07e84f50a3624ac4ab892526521fec0ad8707061e4df469d8a1f143619b433994ff024e02843f787ed01be001c03840fd89ea146c4958957126221cc059831501fa06e406e80e50e0e34bc2fd97a0834b01ec0158aee832f53fc73280a0824b04946ee802b00f6146c494936b0ac634f450a8d7b032e0e940f5412580f600ac0d281bf024a34fcb768dda824b146c49393191116249447f85b7024a05941dd96ed08d2605cbdb81bb1b5e1dac8ed86c5015a172c9a8947d1b46174c6dd41258a3624c44398925265234ec09289190d8e5404699870106021c54bf58d312fda34ba0dfcb0f0fce2bbc9ec8b0a834b146c494936b0ac600ac0d281bf1a7e28541d38d7c837f146c494936b124e4c64445856300f616dc0df8165142a0eec2349079302e5edc0dd876b03521b1405683a71ade172c86b935128fa10146b696d508a235c20dfc51b124a4ca401583a72892531469041a580f600ac577851b12524dac2b1807b142a0e9c57c41978a3624a49b58563142a260a0c6c51b124e49649df8d3a82ff0edc3b4412792b224ac4ab893110e6249499484f5061e03f438a80a1a6fa1c1c18786730cda1b54a7f407b805601ec1ee8d1b0142049cc3f82e0824f01ec1ee802b0142346cb4f411187ba346c0f095f330fe038c88b832d2a6e52b4b288c752cae0eccb5587bf01da2624b3e84772d921d740cb40a1805636d403dc02b0222049c28d892926d6158c50a807b124e222c492932911fe0784050832d002a35f46bd8d7112c21f9c38690690b1a20b42608828824f00ac088807b03c2028400a8d3f0a3624949948563289209443868d5327e2349203dc51b124e222c0f080a1002a16dc4ae933101ba0694093816512c206fc6de8ddd076e0f9c67a807b1b61049e0f083a70142005469f851b124a4ca46998d3d024b1bd469d40a1824a153c0c680a0824b03d49968ea4822300ac09385630a3624a49b581111aee285469c411180560784093812501ea146c494936b0ac604440bf8d7d142a5a7a0bfc51b12524dac49293290ac6091c50a8d790f5e02bca57817f2b1d) (ReplayFast.packedGroup 6 0x35ea057c0e70112001c61d80af000e303c9ee8c09187e0d8c61040af800e039c0448c3b015e30c401a85b72ed2249c4948683123e2ffc1d08c2102fe30e41918c212ed224a49b5891f0ac21784a7394cd0cd601ac1d5905f1102061461792932ce105fe2b080072faa078a073c17f034e02240738089034e05fc0cb83630481065e0cb8d3a82ff066c04480af074206ac0d285630692001c2f0851b02fe503c492892712520f345898683123e4dac037905f222e0b9c19182150ace07d40c28a308357146c05783a1034a24ac4ab89251626503ca6d81ab28c635da0d2c51b124a2c4ca318d6e8337001c1d08789281d05761b58dd68113001c0ae8c3d034e057401a811d075a346c1e680e3295a02bc5388a6d1b6235ec0c5948d011222646d2937309fa0ec46ea8c9909d208849fe889482bb0eb40d2811d075a346c1e681a7113d02be0e681eb1bb205740e080e3037202bc4ac8925162652b40cd41eb8382057407181cd0372069ca5680e7832e069c69d80e7097907060e681b9015e07046ec87c51bb907060dc81a7032e07020e6c1c9039a37740dc80af0b6e0e9c6bd82c72fca399c2af84df0e023694bf68dbc839b06e40d3815d074e065c0e5cc1f1a7d07060dc815d039906e60ae8007187a303c0dc96ed187506e60ae81a5874e06ea0cdc7031af5057605783ad02ba066c6ec81831045066e0ae8007187905762f08007015e0eb41a4815d074205fc4ac892926d6060caab826c82ff576c6bc415d800e02bc01a817f075a014461d851b124e222c0ae8c2f2ce64d440ac837d036e2ffc19186eb258211ec70d415d8a3624a49b580072c7605720c6c67b24dd05fe05783ad02fe158c0c1976e82ff001c05780350b9630ec61c851b12520b6c617930702bb0e8461040e980a2484c3759669038208243aa878708266202057c17f000e25644928b1301d230f40d38183015e34f41d0821c81d305fc4ac89251626066cb7681a5034e03a422a81a5034e25644928b1303d601444ac89251626536ca0783cd006a0cb40c6815d05990636b768035000e16dc2f082e3031a35f49838da6831b060caea87af1fce35b2074c17f034a5bb41d0818d2dda03a20d2d6ed12b224a49b58035000e091c6109307299a30bc03c806f17d9066e0bf803512b224a448f8251033637540d28d7b260e5d446d241a5830602bc1d08d3c833709440d3817f12b224a448f81cb006a5bb415981b915de0ba4690819b2ea20692174c1a70372038c4ac89251626536c06e940f079a24ac4ab98310e020bac0d282e928990bae3e49351248e5c1a159c25102fe2564494891f006a0e841598b0915f24c1cba88afe85675bb400385b70bc2066c15982e3910209b20cdc959124a2c4ca6d80dd030624a49b589271116158401a80070bc24c1cb398d7702b238d40cd98bb015a01ac82f8327027d0aceb7680070b6e17846b68da12b2609b6037905e84a305fc00389591252247c01a8c39187a091c61093072ea230ba123c0072dda0e8460741cb82fe001c2db8959124a4ca40e582471baa3774bab8183193202bc1d58d3c848f001c0bf8959124a4ca40e5800712b224a42f08561006a16dc12083a103060eac82f943d164a0564b398d6d10f2369a120d6ed039b03a469f41cb987e30e4b198c3c82ff05fc0e480071bb230eca079183000e36740cb83a11a7507261d68d1b079a038ca56940f0377001c6078afb184105fe08e8ddb037604760bf811d034e37740cb83ad1a7d05fe0bf88b50ac6060c16383a3015e34f20bfc0070a3624a49b583ad181e3c340bf41bb837622d46ec41a5834a34ba0dcc2b31a7106966d28197a80a146a074c8b51a7900d601a81a9005603a40d281b9034a06a4015812500060f340cb41b9834e155c2db85e7124e496449281b927f6500469f41b9834e155c2db85e7124a50046ed41a5806a06a407485570b6e179c4939259000e06ec9fd8c0e806b06e409280350482001c0d48557024a00d42db802b0bce24a448f8093074206940e481070bc2300c06b81e91e2907260288df90dce30b4bdf881c834b001c01583a1104e041c2f083e129d607a484540938352155c2db802b0bce2494589812501d2001c6ce81c9039607340d2960f0125073607481ba839306a4015812501d24f0c0e441cb800e36742ab85b70bce249458995a50375065e2ab85b70bce249458981968393155c2db85e7124a06ec2978dda837f338443c8d1c8377001c61d41a5a9ca000a0cbc0e1039903a60d481670bc2001c0158107075a03a2092c1b9035204941a48250831b0d8c69f4189842a159a0afc167112e2264445936b1b8d04960dc8007181e06a42ab80070b6e179c4939259075a059c61e8007278230ea08ec007187d024eae28d9680ab2ba4626402b8352155c01a82470056015407194ad012609b400a800316162bbc57c83cd0319039e5898454812700ac0cb8055875a00ac0d48035048e01545859229124e4964a0793bf079a000c5864055874200540d4922912524dac0498dd900aa600a049d229124e49644928b13034e4e6c9df8d78805700d40d4809301ce091c01580151616496c577402ba45224a448f8927124a069c2ab802b024a072450d8a1f1a7e566c08e40e7812606a400385e101ce2bbc0b680e982f207a47e140e7812606a401a8247002a))))) (q (q (q (ReplayFast.packedGroup 6 0x7341d081e2839b08bc1dd8185000247441b18765207646ec89583831ae906860488323011207341d381a0839b02240e683a10469073604481cc848f1df469b4241862e13d48d3423597522abc5d58b8b1d264db4bb4415b82b62aba0d0caaf17562e2c2b18e9326da5d820adcba917562e2c5be815b174d0246048823503420e841b18184846b02445d281a1834202241d383a1076a0d8c104cba917562eb45be877528e5068662d808907422abc5d58bad03422df20e6cba917562e9c5be81cd2ed10806185817f844205fa048c09104120fac1009068844f058c88c4209812208246ba822f04420874100817e843b0f446e84209845e35046ba8221223208061858b0682ff44544a290bf216e44f48cd82f91f4105ce0a48b8a8123024404481732cdd0246048808902e70c2c5574091811202445c5919d02930f445d6409181120244117919d029208546a09119044226dc4da8566812302440b98339144105ce0448031144105260718765259208048c3409181220ce4b3781e3075a353c0c28196812302440448031029259bc0bf85df011200c41178173075a1f7cc2783d7230e4674100d643223105fe1f0817e829302240188091045e05241ee8d4f1a820ecc178837506ca0dccbb58201303644641cb82352ce6091a100d05d2066590c82c4149811200c40f49068812302440a48197030a0eb40f1cb0703bb372c6ba97131b99065e5ed8bd905f62e520c2c3bb007d05260a48007006259bc11780910292001c0188173075a40648ce8185128a42fc8734185806246d41179119021220048d881972dde0d040c29186832f08bc36f8197115e129c1d18201059d065e86b81a902f21c6a0c2c34f1d7105ce178965d0ac20b342da934506762f820b1c945217e42dc8a591b305f23e8a0a4c09107c2052419c92f52339052604883e1045e02240f481dd0291024604883eb02c60ce48344163811200c483440918bba08bc6a7821d076606141048d41032e02446e68339038219dc6e540918a021774353986b02e615b40b1948106e202442a8883d2f91065e003819700630c340184197800e08bc1d9919d072e44641b09643230d061611781e904a2065c19c901920ce373c400906330d65c2c8308227030a09048194197845e02240cb838b06160cd20cbc22f044e40ec1128665032e078a19ac22f20660e2c084965f066a16d48e543bb9b9e0eec69b433589d613d45df421d9a9e08bc1d9842b04124d443539105043a373419c822f03823b2c33b8c9f165508766a7842b04124d441178007043a040c178cbe30b6a0cd210ec0071a9e08bc1d99351220a1a9c0e0840b1dc108266a781a904120ce48da8dcf0ee63732104c1a91a9e001c2d88335045e06a42d882f10ee610b4104821c885b19ac123442b845e0ecc0f4825126a21a9c88281e306723a548308c9f161219dc01641e3845e1a9c04481e30206418474c840b861a425a128c1e9045e06a4128842b165a102c62e442b83d208bc21586190ee6102c597442b8672419a128c251048e19dc10ec21d1aed109e186919c884b0c3448b4423898e132421b92da814b16dc05243a387460e6cc3e9074881b2dac5ab916916c5102e039833688130eecac28fe11fae1f7411c8ff887fb0eec01f42d38b860eec169436b83060dac5f388e117c50dae1b58c66866f0c2c0708e95066e3e1a1b5c1831c3a0dac1ea8b8887f72aac55c8abd154a0acc55d43e7835205e4ac343dbacbe0f6c2ae8e1d05990f6e5558b3f16f63a045c443d7844e447cb9085ff0f761e9c3f143bf9dca3b6c2858e8c87470e6c75482311d690e6e765987d21a90e661b8837320721c6a1cbd11921aa61f411a8ecb235a277cac1986c87172a9c5528aad03722ada1c4cabb155a2ae41758abc86d72e1c5c2947717110d5e6b18b6a86772f7c1758d7686730c2c1868b2a866f277cb9842fd879e11ca122c3d5158506862b1976112524dac458892526521f9c1858073297640640d083570a6a091441482fd27290cd65cb8bdd1ca62ae218dc7af24550c3e3d787e7061d0c665f38b5327be2e62187c7732cf64da2180cb9b171230245f242fba8160f4446794c485db069c3f389551b225464a2e42eba8160f449b98987298d0ba69f597d285cf2dac59e93df16b106ae6328c2d1ca62b2a0a4c1ab02922d047248b52829305245cc8109071505262da83d518964174844880106160522171c5690c9d0b365cc8abb0c9e2f9a163c3bb03fd078e5f18ab903c62d42159c5692dc906963d781a484db32dc0038b66830b32dc62e81851b2109460d480350b622e5c55c8bdd1c322d42123c1a90ab600d49148929123e50b43e687731731090633b8f1e841319dc104421d835200d4ae58bde84130c348d541eb82ca62ea0f1c5b500e6039a0e6c7752e1e24a20e0d09b07ea46b20dcc3cf044247c20d5cb9b157a2f845aa830f2d050696bc1922a8337066c5f28b51172e4f7c5eb419b834a066c5a641a5834a060c0d58b992ff62e6a0d5d3df18122f9a0d2cbdb172a53ec5ec419b96822d3c5a987b10eea16d4c2d85e313ee13745a28b47169215b42188af2832f019c21a418584420f3c897417f83d20fda073c5630306221c42540af895622e42564089815e001c61e80892a7e34f2044c0af011237640038c3d12b2249458983a128c6) (q (ReplayFast.packedGroup 6 0x2a6c3f87f1127a34243d096a11f0502961d080a480a7158c2b48bd6806302440298d110152063404883c700a6013401a8031074e05340d48d75049a2c1a026c5010ade17343c78a0d0a3e150c8ae804c829b37446eb8d7d161e16dc72940a98122014c1e3822f06461ba440e87dd0fbe1f64529874d0d7e1c9470d800b2e3d013640f881d2cfa5f3402686dd0b3a1bccaca814d0151063602983a7014b2e945578ba71716158c749936d0bd1014e048805307ea1ea40524163845e0632052c163014a2ea20b1c053064600c40b18235046e066610a81ea82c7014c1918031012f2eb45d28aaf174e1ebc0dc4053845e058c04b81990766078c6ce8d3b161630ec0b294bb10fa21fc589888b2b3e536ca098dbb01ba014c6d74199812e058c052cd3b161637340b280730149045e6ed8d791ba62c2c6e684f5000e16dcbf28c3a812f02441e3822f012e06643748417103a294c3fa87f3022e0f044634117a8721ba42b5923d022e3e420ccc09702c600c411783b303c606643d781a115de34e432c8c0e83431ebc6148c66833330fc69f8b0f034e05940399423033206a443f856b111648f4a098db2812f08bc1d98163006202441e381a10bbe0f640c98097046f001c11ac1eb1b962c1c69b87af0cee01cc2b4816528821f4a0d0c22f0766058c0188091078e07a411a86e91ab620741ca81a0846b07ac3d78215186e372c32c8b06842b1ebc2db9345187254fc69c41eb9a7e375c0f58dd084232cd4afe8f7e83bf06e461c41cd92c625b4a83934b28c1072e5838b0f15f257545624163975208bc1d9809102c6078c0189439175a2d0ca2d8b9c812f1ba440e8eb314a6025c0ef41b98ac219dca1a85e8834308bc8349041274608dc11f8e9c82c708bc1d9803101220f1c5d68ba9174a2abc5be9169035217340b183d9032606843749821103a3acc1728a52834309045d34163974a2ea45d681e9168608d491983cd1ab500c6048822f2786000c49e83e91a1206840e2930102f206a40e58031006a058a018c0310371072e1e386e906ca3f1cc3341b9845e3ed4819816912150686117817e82c72c1ca158d74812308bc048816303420fa419183f50dfe06a40e581cd074206e4a0c8210839b1bfc0d4822f039a08541d382119bba157410842158dfe07340d482018b7a34f46ec8ddd1baa1de40b687af2c7907360d4822f2832353c0718c5b0f464b2469e8d7b1bb230f43bc82fc8397058c04881a107ea1bfc0d481cb07420eb419b9419042a059c03982cd0332061c43e94a91192502c6ed41cb8122058c0d083f50dfe42020d0c163012206841d683a7039607345868d3d1af637740b28589297507361d383ad2832353c1e683eb0bde551c0e681a8839702440d0816304020eb41b581cb03ca17bc0d4817906160d3a0e5c3a7075a17840e583fd181d072e0d382d303950dae2b983a7075a07ec2ec822f15de05941b58ac503ca17bc1eb81a902f210221b5d7051a85080604881a10ae60e9c1d6816303f608bca0c8d4f209e0f341f585ef035205e41008d212ca6303a100c165081106860b18091040206841d08b0d03c634f46ec8c3d0ad205940d39423281a06a443f856b247a222ca098db0834308040d0822f1bb237742b48210869f059c7da420182c60684048820107420d3a0f1c1fb03c50d3e0fd834f06d61bfc1fb81a907ce0f3469f94771a750dae0f2836b06ea069c1698e511a750dd6607945318750dae6ed8d3f2eb230fa1a7caef161e514c58542018342024410a820107d65cb2100c1fb07ee07941008d791afa56fc6104201ac1a08bc100421595f22c3c1758b0a8343316c048941902c606840dccb0d187a35ec0d383cf06d506860d0809102c606e410a834e86cb007400781f303ee127406986eb05a10d3ea0c852d0202445c1a78ac513a630cc185856701ca0fac7c3434fa22e069c1a7836507d61bfc7c081a886cb159c518836b13350d3e0d383cd0ace299cc2f8a30837350642ec822f066e06a4280856b0dfe5c841f58365034e0d3c0dc836b084e35da1b5d48d11324dac7488529119506e657c81b916110d9661d8ac518425c4c61c434f834e30941e78d7901c215a40399236866f0b34a8792b918750b36af58d78839b2c3469e8c3d1af622446d8416382c60e9c0e683e91a9e0bc45d541cd859a02440b183a7075a07340f283db18cd073611785d90ae60f5c0e642f1975a0bec5c542cd8122058c2b983a7045e353c82783eb039b2abca158b8a82c702440b183e906460fd45d481cd046a0b341d08334859b1bfc11796ab265e49b4bda41cda83208bc0bf83a1059905fe1b183b282c702440e682f1074208bc1c4817f07d6552cb2486ff061644140d4839902c60e6a0bfc30b02fd0bc617880910a5a02c4a0c81cd042a08bc55789bb168601cc2b383eb066d0bc60e683a1012208bc01882f102fe0f341f586ff02c606a488c8221172e2e6ca3b810882ff07ec1fb919d02fe0794a75433597522eac5d682eb17150bc60e683a101225064166cba9155e2e2c5d38b430f6219620bfc22f02fe2e6a0e6c1cd012109465d48bab28ee2eb211acba9155e2eb45d38b430f5e19620e6c1fb03420d8c0e681e387b2414a0e6c3fb06d62d0a0d0c22f076505fe0a4817e812302441f4832307de06845d281cd075a353c0c241cd974a) (ReplayFast.packedGroup 6 0xf349e1987f016b35d4b298c36814b02449e187f1082a07140bf405396b62e940188091002a029405a83a7175a2e9c5d480530f5e19dc3e9896312da4ca49a5875f173e5ec45d0893512d102d65ad80b5171503e65a193df175902d601883210122005407c4067844a42dc03381d7016a1f7c74d40f9974e08841868226814b02449e18d09127a00c400a832116b62e2c2108ba6812302440448c93012202246e780a50122022407c83a1075a37346e882eb1ae903e604880a5019702240c240a58122022464980910112373c04880a5075a02246e68031014a014407c81e107420244044832114b629746ba88490f624f8c004800b0426032c0d493db059e25147e440f98122022405283a1075a37346ba9861186d036e0448dce814b0d8c0488089077600c419083b301c6353caa983e3217e029205fc19716c502968ca8001225608c411c90eb30aa478a048cbab174a2d6c04883a1075a0cd41d68ba907422e2c02889bf137600c419080a503c20f74a35800b0426032cc3740a596860ba4bb4409196b62e945d58091074e2e2c05282fb175902961d38b8b16b6038c6a7955307d642fcbbc409197562df41d98ba906c606945d6403181225a3406d8031014a0e8463f40a58122036c05f803118fe31c41d380a5192e2fb4a118c6681b70244b46809101b6172405f81fb00622b3c07c8c9b03120eb464b8569031a06a42b597a92c0e05640a6418d83f6172407c8c9b030e507c9cf876b10fa0f24994938319290626018809103f602fc06d85c9159e03e464d838118e20ecc0b2804d260206a40f2855d029b2fb41e9851281f361fc0018dfb2e862fb41e68c8d0bae325206dc381017e02440188c9901b6326c0c380f9075a325c9d381a90ad61714a4c898701fe531a07cc18707020ecc6388e1d035217bc0f28f8517d9036e01880bf012250645f680db075a40da06dc031012202fca0c8bed159e062c4f289e307020ecc64b93a7035215ec37f840507d60fd406d81891929036e2e2818b21224eb464540bf817e0e945c58091017e023c2b583330762036c00196070b8a15ac5d48bad2b6a2d0a06dc091017e023c199806f07560ec45d58ba90eea15a43d8818701b62eb40a48c4081b72ea42e280e3106e2c6405040a583ca03e40f14091806202940488c93074a35d2048c0db014a02441918563011200d400383c70dd217340f4881d3042356c3cd87f5079a05341d2806f2f4e30820a6c3c714a60a0450088c681b7029459180be814b0244018818701b6053405283c70dd220743b5818d076201bc0b296cd1b990636018809101b6053405283c70dd220743b581870702045ca0f879b0351053606d814d0111036e5d280910646158c05f83b1011e0eac0c683c70dd217341b2881d2e8660843cb87e50ed62ea44df80db1759063605f806f07622eac6048ba8829b0f1c0488381006a001c2e6974303d20f846ad40dbacf2036c3438ae6812305341d2806f01222e2c6ba80072a7e3082048c14d00de023c1d88091031a2bec0b285cd1b962c1c6e68569142a21fc3d8818703da4f346cf876b0ada4c1c9a68dab080a3d220c6cba5029a0ec40298091011e17345d48aaf174e17a4a49892907862e720a6c091006205345ad818d07420eb46428c83159a35dc2b48959000e00d44948beb0b9a4dac16d940d2f9632020c6cc93000e05ae638815baa7e2fb20a6c09100620e0405f8117159e324c0c380350b6e110498b81590946322a08bc3c70766013401a8c92817f00c45ad40918062024404480a5814a0eac64940a5811202941d880a98776091c6e740a58112324a048c03101220eac1d083ad154e26b45b48b6316ca2d645b380532ed216d427a81870f62572c49289272b5a54cc90f95bb035223e43b8876d0cd6040c336806b2f1211ac5af84050d9202fa048c03116b60ec41d2815b174900c604883c7006202940a68031075a0e840c68d79012200c40528117015205ac03981ab031a17240d083ad187506ae1e995911f0222640d4936b28965ea20c6c16b012200c405285c9075a0e84117818d1aee0c5c33b81c1275a1a9a0c6c0a905c605ae01883ad161600c41d080a90ad22c242ea8af88153024401880a501520eb46ed8117012200c4052816b01520e841e3818c8343079493691051d3906360398dd71afa0c5c33b94cd11062154438896f2a621dac40e86f31cc236ca0b5c0a9075a0e8459c8afd0ad205acc518aca82d75c14289965302b25ea40d441178122029401883c7022e053619186e9082e0f243fa83731c35045e01883ad0742045c5d48ba71716048e2b485d4822f024401880a5175a02a62e483ad074208bc001893d1a12103c1f4926d06e65daa052c031075a0e8404883c7045e029408b83230dd20f243b583730f36588c29281a92bde00d404e87250e9a19ac05481230e2249644b2814d283a36420a6c7af0fa1048ea0e8d92822f029401883ad074202441e3814d02d6045c3d7812303ba01cc00385b701ce077a091c1170396048c583416b81220f1c01880a5029a0eb41d0816b00e6063400385b701ce06aa0c6ce251b264b4c710416b9662084459c414d875a0e84117987f00061fc449e90951a120fa420a816b067240cc60b90611e3e277cb9886771f0e31740708b2c814b00c404883c7014a0c8c374823b0791))) (q (ReplayFast.packedGroup 6 0xa7c1498fd90a1644fa038c0c501ce0e840188071012e001c665953f17fd025e0d5807183fe064c1ec83a1074a0e9c9e1816b0062025c00a80dd1442049c472807107ea0802038c0ef24c201c206ec5e101ba06a40ef8311081a2d9a06ec303006217344378213205e4b84142829d0726415c45c909e812f0e841d283a7278605ac5ad81ff07420e941d393c302d60e9c1d285e1175a2ea45d38097028e03744ae41ff87420e941d393c302d617840ff801503d22abc18382018062288409388e5042240bc49c82a7213d05ae0b58303006a1734018886f042640bc09382a70402084449c909e82d700d42e6803110de084c0038071083a40bc0fe816a842700c41f883f500e1051e0038b5b21ba1ebc003814712c6302c5d042018b6e0edc1008d388423415c16e8293051a1b8478a9121205d08264d082872009080669f8c712eae34ea0ffcba7175a22745a141eda05e07f45ad41eb855646c20efcab9157a45a455541dd9e0a3c1c14c8efe83ab0c1486590b505de429a0d5c03116dd03161d087fb006206ac1d383630ff602242f080c5039b0ee45be41cba93612bc3aa86932b6106e679181b91ed1071646892cf0a6d070e282853683833b0c28e41bba936517a014d8992d6e00a20dcc09d2a2106ae0448b6e834b40bc84f82a91e2906866b48d651a964bac2f1419d869206ea0cdc1fb01522e920cccba709d22e7a0cbcd8305f632920c6c1a72a9258fa0c4c4e50cf224fa0c2d3f1184505de6cc8c6b079e503c6354091a4da165404841658582380a0b1c18305d9057607080e51691053ea518418829b272c01a8a968197032c0ea41478ad24fb209dc6791bdd045ebbd980c822315a462040fd9a564f7c60e40f99c96488a07bc18517b1039e0448baa81970f4412240c584122e9205ac377210502a61da837680a71ebc2de855b0ee6070ca0393b8809b2dac5b48b5f16ca03143b986c925d900c6018804d0762023c1d283ab00de5dcc0298015015202241dd80b5022207fa05ac0891b9e30dcbac8dcc81530054054405380620134047977300de0eac1d283b1016a014c065800730fe00fc6e58dcd1aea37443d881870ad208749c18987123e4dcc6c395ae8197032c61b8dcd0ad25e9c1e680032e29014e0298031009a023cbb983a50762039cc3f8ba517522e2c5d38b9f09762eb2073c04d011e00c4bb98ba5078e014c018804d011e5dcc03783a507622ea45c58b9f16861ec4b2f85b301ce4f440358000816b01341d883a500de00c4047977300a602d404491fb07560eec6e78dcb1b9a35d46d58775028d02d602683b1074a01bc018808f01535dcc5d28ba9171630245d5405380620c8406780530dd602a448d87408153014c3758031009a0c84137875480a7013404785cb0062033cbb9806f07560e941d8832100a60f1c3798dfb093a2634c0c82650d3202d405491f3103a081472e81650196403c6e5902d1b99032ea9f81ba816b013401880cf078e1bcc4c6826303c20f1c06783210de60b5409d86c123e502a6018804d011e5dcc1d28ba5014303e45c5405380620134047977300de0eac1d283b10642014c1f883eb03c20284065819a8143033c24e85cb0a0217740718837107231cc3e187bf014203dc090814f041a4bca029c04d0062023cbb983ab0762014c04480a880a700c4026950d011e5dcc1d883a5174a2ea45c58b9d174e2eac3d885b505bd0136018804d03ce52e40298031009a5dcc0d481e716b6059c5049649191632349c08bed28324a7464d8681191d02966fb93b310f90246431956c80cf061c115405380620134bb981a903ce0c8402983a100ce02446bc8167030e02946ec85c931be49b46d7822b1b45029619081e7014a0bec6ed40a583f6506461d952907ed02460f387a90742079c0fd83210122637caa583f7079a059c07e8187014a36941158db0814b58e4a36867b1b4d02461d081e703f60c84a0c8a092c920fdc1e68091291614b42f985970a7e20d438081671f021ff46108c2f0cf651b2048c1631f0230f4a368c2080cf53f45c5818717521ec4bb981a903ce07ec5d5877300ce522cc6f954b07ee16545cf85f3173a0f340bb853d04a2571c5d0406797522eac3b98b8b0f622e9caa0896311920bc4a0c93e91685014e018804d03ce0c8402983b318b61ea4bb981fb00ce37641f38d3a80cf5dcc0d481670f4605e40f381fb00ce080469e98df2a961de4ba7826b2011019e0d483e72c7234fa029c031009a5dcc0d481e716fa2ea41d98c5b02d22eb49d787a917550136018832101220f1c02980a5029a05741d683a7009a045c0d48179002a0e9c6e58d7502ce02d40f08067084902d663d80b482bb0534649814d1b9a00c404880a5029a057400a8dd11b961ebc33b85690fa6258c994818907424e0c6ba41899b96078419083b321ba3834391837a82bb053405280530062024400a8dd11b9630dc3d78677030615a43e9896d039a4b441d08eb7033905360298091006a01340a68c970062014c0488015000e00d4026814d12b224a49b580350b9a32540b594930742094a026c3c7075a01320a6c053014a001c0a6815d074234eca9f8c3a82bb376c61d93df1af10536018809100a6029400a8007029a0e840cc414d8b6e057450b87af124a4d145898c392b2235da052c053014a00d40d480910006) (q (ReplayFast.packedGroup 6 0x2de05b803100da07dc0f99167029a03ba05bc1f703f200544cd803100da07cc007801d02aa05b4373960314963d4405b834b1e2d05b6018806d03ee07cc0774155806201b40f981f5052a0a340a690ef05de42c20a6c015133600c403681f3001e00743739603149613ac79040d5943a00c403680d5076e26ea06ac1f714c2000c53a86150c1e1c7c06a870722c503565308a750c2a07d4307871f0e0e473c177912881a70f540c640b58b2e577a058d559042e011c0a3402b806224e2011c0311c7900661f68028802326fc00c800700e202d40b680d507fe008c0ac94970ed60044b1789d08023004405a80d507fe008c0ac94970f360064038816d0ac2566ca9f8a18802302d406a83ff00460564a4b879b0ed647d400c85b7000e01c42e6953b002200ac4ec953f0341008e06a80b523ea0064038816d0ac21734a9d8011016257b40118929154229ec522891f2ea102c600c800700e24c5c4e84023803201c40b68561006201b405a80b107fe55d4acd80ad0172372451b401f876e00fa00cc0b5039e2972008c0b5002a02d40be8011003e034c00c802300620144008860500da087c068c3ef0559006600c80238c26007c14040198022007c05a817d01a60354011801901a21ba40718147063e2c9c87940d18022007c05a817d01a601b406881df13e90346008801f016a05f4069860501c6082c0a340b5816a05ec018806d0c26181437e89f301a22a544e18a7d0d9e02e47bc40d181aa0ffc0fd988302a902d60bd803100da035405883ff0022184c200801f0c0a172c10080d124760534bb986f7152a270cbf083bd016905ee03880310c26181404489b70412080437e817b1381080606a83ff08060802104c0d501620ffc00884030c26100400f860513e603442e586b5247626ac37b93df2b8e272a100c5cb0959077e30282230f1903560ef803100da03540fd80110c261814100948b03ce0d643c685c729c253cc37e98968403077c018806d01aa07ec05880110806184c20086050412080463786fd30ea051c4998329043508260ef803101aa184c30286f7245e2844c3a821084035734b24814d31a905b60158a6881ab05b44e1816d006201b4100820901aa1b2c4e240d581aa00c4309860503be082437b803100da185c015860503be1e7c05884030c26100400f821124223d94511805104fa047206ac0310c2618140ef82090dee004400f80d501a20ffc25740d5841200c4309860503be1bdc00f801101aa08045078211806201b430b802b0c0a077c3cf8613003e3de49088a2300a247a4149827d22f50826100816d222e01c40d489cb063a26da100c16d03be27220bdc3ff23ed05b6018806d03be049454a83bd00562a4c2d781a90c2e18143cf801100460804028817b144a087c9fd816d121e3f4409b897b05522012100c03100da077c0928a95077a00ac54985af0c2e18143cf91ec83bf08040ef90af002a16820e7c5c9039e0806c5189bf000e29720efc9bf2a7600d42e48a5c839f522c857414d82520d62042c031071e01b2015c14d0062077c4f9802b0c26181437c80850022007c13e81cf064e086c1008209290d077e018802b010a0ffc309860d0c0a0d643c6871f04221bdc257812903bd08462e7953a829b1684015c08513d202148098107029a00c4036832d002a341c1089197035200ac4eb8a9513860f541de87ac805701c401589b727be26aa0a6c085222e00c419680151a0e05348cb82118062184c30289f30dfa073a0ffc2a721a902160ff85a1215e184c018801f04fa0044068806d0c0a084404281cf0652086c0aa83f31015021604287470f1902163098031003e09f40ff80110c0a0eb410f83b10022183400c808504523aac00c860d04520044042878d237a3c6449789948423184c018801f04fa0044068806d0c0a1e341ac81d10762086c10487471be9082601881cf07ca0552100c6130c0a0f2c37e815483ff445c0ff987f215d07fe00f803104f2004406886130c0a1bdc0e780310c2e186c30283b107d20cbc38988a083bf00c403680190046007c0089131004e184c30291170dee427a0e7c03100da00443028147149a014410f41c984122b020dfc035007d05ae01883ca82ab184c00f827d01c5051e2a282d500d904760a398d722960a548d840e385ae24cc03640938ac601d427889971252247ca22936b293e56ba045c775246901b60498b6f006a022c0e4811d0a3e0564038806d02a9024e677806d811601b42f783ad0126038c1f592e881272dbc036808b0bde0794c5787fb0bc20b1c5fd8cd912aa3322036c08b00da52e2045c16b0116024c0e78cf500da1e8c16490a28127024c677416b81261fecc59409396de001c5ff807119b62dbc21f8cf281172dbc1d081df02d6345c00380930b6e301c044808b0ac606fa0b5c1df02d60e840ef81ff19be2dbc60281a70f620d2446596de83ff2dbc0ff8007087e2ffa0ffcb6f000e25644929329006a0e845fe808901165b0467241df96de33cc1d08cdb316262bc0ef95dd12c9077ec57949d3161073e28498b0835716d44c04193a462073a0b5cb6f000e33ba0a3d8d7050e0a848bd40ef9c8a03bc87f8295218903be14682a722f5039e0738ee905563e62073c2a7054a3bb206ec0dd054e0a9478740dd9dfe0aac81440c5850e3bcc2858f38812f) (ReplayFast.packedGroup 6 0xa540334091827614ea033d0f922ea3b0c6f380ae80a727a40268a0900aa0cb400287230606079c0fd803100da019c1cf8053213a1b347038de309b237da033c3bd2f15014e70b8e0b073e1b340b0400580aa0cb4193977303ce52e4002937b012100160f387a929724a740268055065a0c9cbb981a9006201b435380670df6001428b80531c5a37b470283bd055d014e02980b90cea037c0a98cac817337946f98167017204da0a9c6770b7a037c705816700f2060c3b9953480a7331470481891be100160188055065a079c3d4977300ce1beca5c83270d4e4a7402681a900da014c002815302ca08446f780df1c0d0596018806d2ee606a402a8327009a079ca5c87a9065a019c94e86fb03f6077c029415399860ef4100400582a600149e78ca2800b19d406f80051955054e3d78677000a054c06f8181189900162de800482a71ebc9f18181188d014e35381650336014c4228c4280a7054c33d80ad0172014c701419b8b7a38a463083bd02ce29520b2ccb3197e2fcc1de948e800b0ef4002415382ce4ebc10540df89ca1b348fe404d80aa0cb419381e70062282402698df29721ea4353819b11261bec9054067abfe480c9488b28809b079cb24806700aa0c9c1968b650e0e28245ae97730352079c018806d16be1b3413d8b61253a52e43d48b3d07aa0132033ca092ee606a42ae8055065a2f841938b6b060600c40368bb700f219e4c6f8bc5189e139436688f308ad015602a8bad13d20154bb9808f0352079c0fd806701be0054b6b835681bf0154bb9808f00ce2d9c0d481e7006201b45b287a9014a2da2033ca0900aa5dcc04781e703f600c40368067002a59241fb83cd060a06a40a9826b01be19ec8d28bc082a72ecca3b8bb481bf06a403c80df17a6101c6af40df806201b48d08ec502a6443486640a58b761b2c187406780aa066c0f39773011e1a9c109906080ab53f4bb9808f03ee3264018806d060a5dcc0d481fb03ce0fdc1e68f812a9615740b398df041207dc27d821501be52e413580550742019c7038de3189a36143d7929d030e02940cf4067aee606a40fd81e707ee0f347c0954b02ce019c94e8dbd0e1a1ff2033cc4700ce30aa02ad6ab02f2078c02a8fe481bf079caa581fb2ee606a40b398df03ee023c018806d02ca0eb406f81f8842b5dcc0d48167006201b439486fb1b6202e43668feb26b63d2a109c031060a01b2105cc7718c5059601886fb00da1a9c108803304163b0c4af831302ca401a108c13b1c5219ec6f5413b8cee04ea105c03100da3fa44af8032841307dc6ee420199423a3c65441f9aee606a40f381fb075a05e40b38fb8833f059c0c3819e83ef00c403683bd03ce07ec84141f58b765d4a09bc3bd026d00fe1de803e83bf0ef4bfe404d809a2d9a0e7c6072f01073676f8ed105560a5473e89371d7900ce0e690e5006646320e6c1cd05320a9c8d441cda1ee0a84867419b845e040c5ee86791765054e0a988308317066c0c5417b806205ea0dfc03100da0ef40df41c3806228e403641b5951202c20d0c3bd0399067601881c300d9007e1a4801e833700c40368273055a1e040d4871b050a440487a850b1fa5063638d818b05123df446a8f6c831745fc7ef850b22e105f6920908a80430fcc018802100d905ee6fa806c82db3c4478182f71e11037600890d90dee185435988f680330f94018801900d9020e04190eb1e4a0aac87f408381ba020c8f440dd854e03720aad02f051a415a0a6c03101aa01b206ec2a51ef1035606e85f680ff01fc8a480d50a1645e203fc28b052e3d3201ac07f00620144a3c83f1006201b40138034826746147a9828922a900d61f88035213d0346a3f8fdc810b00c403684d7079501fe01a807f006201b41f783f11ed101fe01183ef010a00d6018893901a200d4018806d0df6135c0fd903d07de00c402880d12ab21bec1f8806d102e20646fa838d00fe10a4c1e81a881a3034401a80310df6205c40c805103f601b41f783e3011e0e94001814d071a31ecc6240d1806a00c437d80c7b0fe066a01ac0310df6014406381a9006a0b2ca4d83f1102e0ac201ac03112720344063803500a200c4b1b807106821bec03684d700fe0f8c00181731221031e01886fb1032205c0a68051018e0e340d180d180620344036403580e204cc018806d0df6205c36283b5006a001c0aa8d7709d2308405c85b3034e5df4447888b11f6249c24c8391080a1554c61415580621bec099806d09ae0ed40aa81a72efa22349b58f0c82ab00c437d807100da067426b414d85965f22099cb9f00621bec40981fb026605346c194ad015105360388d6e82672e7c01886fb07e200c403684d7102e07ec1da8dab000e30c40c582bf1b661ed41e995b70a560e1c85140d5a2de3ce205bc6e900d9008682b902f051e3c5200ece6318a9005e168853700d9003e00783ef002e00c403684d703ee07cc1568e9f134602dc00e90d522960d4c14882b7236900760fb81f32d4607ec0f98021003a4d0c14288130942395c72c8a5b137616b400381b4816f07dc0f981f921be455c1429186802f05ac007c03100da28740078017016e07dc0fa8582816f0ee4536400f801e005e1f4803100da07dc0f98518801f2874018806d03e6003c0fc801701aa005405b899b14b650e452380872f9a26ec03a83b70265)))) (q (q (ReplayFast.packedGroup 6 0x34c61c81e51e2a01147e140d382ce16f4018806d0166034a07fc30707aa3d1206fc28b05120a148e68f572c02438206bc03100da148403f40c5826a230a05fc25d04c60eac047806f074a0a0c4a782831eba00041dc83b701ae037c5d583430b9a002c05f8047018a0d347ec82931de9037e141972528f2047206bc2831eba00041db83b917560a1c14f8283068617340058047009602fc062834d1de5031e1c288d711721382062c0c51e820a1c79940c5853e0a4c89c40bf83463342054c03100da068c4fa40a7805a513a04dc295227901fe0d4806780ce01fc14f82a11ed63ddc2858ef8811700c44af8ec31f7e525c004806d0116002c023881d034606a401183f5012f34d41ef829320963ecc285905480471f1c011919301760a247ed850b22b5022e018833080ff0bd41558f4c8047025c0628f4c801301441f883ef004607ec018806d09ae01fc045801500120fbc04d8b5b02b6324a04dc3f1006201b426b81fd20360c4c6bb83e3000640840538dd6811701fc1f7800907e20144018806d017e022c71c8e37203a026c79192851be9026e1f88e371c7200c403684d701a2026c054841b1f5e55c440b88112e323da205fc03100da476419f93971be9022e1f783f1006201b426b80bf20b20d4c1a890671f6a205c04540bf806201b426b83ef00120fc414d987b07e200c4036808b102620640548df51c6638c448240a987e2022c409803100da034404d8411117238ec955408b806206e4036407f87de0fc4018806d09ae0144011836300e200c403680a903d9008e018806d2ab25ab45448d1e80130fbc018807f01a2106c1f8802300a25ab4c3f800f00da135c063800907c657cc19f812520d6022c40b8781094e02fa045cd8b218e05441a8808a81a300c401a801501ad0026028800f07e200c4004805707c6037a063c071018d02fe0c581a880ff0fbc018806d09ae014405f8ec32ab2086410b97af2d7e2a24a4b8603001a06a41a2807f05ea04cc06881af06aa0a248a440bf87e202fc018806d057a3c8a05fc3f102f5022e11281d501fd019e8c980bb05463fec8e9850b23cd015625c8cce807f00145d280051ba200c4036801f000a015401f8e23075a358201fc005006201b401f83ad074236441d582fb04d9015662e83ad1831014e029805501160e8400280670f5e04ec05f8159184e054cb1c81a902c22fc40c393070ca905861d5808a82b304ec0a980670f9200140b14153800a2e9205fc08b000a0e840a983ab017d054e04583ab006201b409d83bd0116054c0288005006201b48ca83051925054e0f08051000a00c403683270742096c05f413b800a373a008c011136504de00888f6824b004456f4123802214c208fc0110acd0446008943a8213004487140fd8022532207bc0112fad03ae0088e5a81bf0044a3540b98022511a04ac01126bd024600886da804b0044012408b8122019c002803100da022c002803100da00fc5c183d102210246002803100da024401f8b830022019c048800f000a00c4036801f0eea0c6c1dc8b9512ca4c6440286c505662d340f0835f266203340f74091800a03da045cbd9003e358202ac08b00a602440038bab00ce00c403680710f920154b4f4091802201c4045800703c21584029806701220b0c04a8b99136a2e44a35870d023e55da04ac011011607840298067012201c41d584710586001c2b087af012a02e40d594c728ee261c0d4891f2f1256bc08f8a4f28d502e602983d100cd0256018806d16d204241e8830502460cec19691148123001c121807117160f343d7882b130e4dcca0580ea8117014c033808b012242a40388089168102460298fb700cd022e038808b00ce0c6407e89591252247c2db81250ac21ebc3e7876b26a20244623888107562fda048c12512b224a448f85610f5e1f3c3b5935126d64f7c0c18d8101020eac643408b80ce1f24018806d00aa01c4170831880ab1ebc3f3805480cf019c0028e2717ce001c038817680cf019c0028dd080cf01c4033808b175a049428d8007125230b448f930729ce312433d83ab17f1022e03887c90602001c5e7406780e21f2403383012dda503c1e78d2c80cf16d4425892926d6071c038808917364e74ae58159035259cc5db888107560b9a029c00500a638040448bc480a700140338dff1786001c029406780ce0014018806d177a007c6a683a100de065a033c08b0122019c5a34091811601c42b480070309022e03893df01122e3a033c071006201b43d787e700aa001c5c782eb00de2d7a02ac3b90115014e6ff8bc3189a01c455f8d84809b1f9c3d787732cf65fba002d77303ce06a402a832d009a0014029816700ce024470989e91c1e02543d48e108123079ca5c809080cf019c0298005009a015419681e7006201b41de80b92602434a05cc055065a00140298db901230134bb981a900aa0cb4029806702ce2824193870d1bda3304715867b31be2214702406780a6282402a832d000a1c8c02697730352079c018806d00ce0ef40488327065a00c403683bd03ce1ea43538cbf04224262048d3012a8e37ac7088e0302ce5f3a033c055065a001439181fb03ce41fa029c1e70f52015419681e70062014cb2486fa80a7282402a832d000a1c8c026832703f600c403689e90d4e014c2e38579077a0e7c0489209054e) (q (ReplayFast.packedGroup 6 0xaa40558031095602d423e8837047e0fb40ce40ab8dc60fac08f40a9a946171c0fd8953095e12b42d3883707da02a204dc08d00d20ef40b38e8b012a3ff2034cc1d00d22bd204ac773197901262e38197015e025404e8049047902560cb85c70962068c91e85710ad6254a043ced51dca2004771407d8062065c12684392a7258c4264407b80fa021c03d8ea0810f0a741508ea280fb3b2475382991da501ee1538ec080db01b40ee829f0f2501b60ee905b054a406a031cf3f05163de2030c1e30e99017e02f881701a5017e110800b118a014412083f11a3d0176131826c8083010412a808680830174031403f82fa415a00ec01d21be47241ae8ff4804b059c3889253036d007e00f802523320a1c8b540258542026a00fd1cd22b20a2c8c4400d8062007c02f800d00c20942006c03f001a071c020802480c3014411d404180f61c8c0f080410505017e006803f0e4607840e385cf0506009403d804198b2428200fc00d007e1c8c0028031038e010400f85cf0506009403d8c59061245f48d9812f02563dec149816b0001007e02080f1006207cc00f80cd024a017c069804f0246076a02fc0310116013c028822104365804756404f817e00c200fc00d0082013c01f803100c2022c05f803109ae017c003801e80bf0a0c391805f006101860068041009e00fc01881c7004a01ec391828300bf316415c404f80620c9c095819b011612bc256864108f604ca020c1f303c2044c030804f032203f409280410279013e0f0811300c2075c2d4859900620254027807d03360a5c32084aa809f16a42cc8031028604f41938203033612aa01fc1e1001a03d423c86b501e6108c0898061012a153c4764025890a014c01f400d801a00940b18161019e04fc027802502c6088c457805f01d221ea02fc025019e058c111800d027e104c129404f84ce1d52012c32d001a07cc0f081130282050c02f800d009e07cc01281d7033605441194061819206ccc03405f80be0492012c14101920092027c047008204fa012c113032900360f080ed004a05840d1800d09521904027832b028a01040c4805113e9013e00680250952058432082971f75009600685cb004a173c069804f025204c42578147033621ec0f6974c809f009400685cb009e12940cd887b06565d8a027c00d0b9e009406984af02561d440f681c8804b00342e5822310f6370407680f103e6088c0278025024622ba006c061015600340a8815702c601b411180cf08f622bc0289849028d055e03080ab001a05440cd8181095e18ec095875482a319040c0816081570cb403081f301e204940768025009e088c25781b900a203b40d189f480c3018419580ab04ca1d3a055c0ed01e207cc055820f058d02ae030832b0f0e0184055815702a20cac07a81f30e4e1d5408f985503a209ba0abc32b039502ae07680f10d7a1aec0554061865601841d7815702c101860b0832b00c2055eb00820d008207e2030c6e701da03c40f9820f004a055c03082cb094e04a4b1281710a4659242bb417182e20b22165c0ed00a205840d182ca82af0df41b48156859317c42bb406181da05840d1864101e2018405584a1059201040c4805105970cac4fa42c981e20184076832b059202ac25081f885930cac25481f983c20512055c5df15da02560f98025024a0b2a030c32b0db219040f985a700c24d5c34e90fd08660254393875280c30b342d3832b02c207cc055874503f21a1c6cd806101fa0324076813e8157058432082cd0b56169c19582c9019203b405596310ea50b362d38597008e0b2e02784ac859307cc0c482c7804a048e1b8836102ad0186091843b00c10b06312844b07890afe7aa8efd06aa3df2141cba7008a001c61c804500e235dc9ef8dd6818b0a0c06242bd85063efa15bc2832bad06d614181b485670a0c94842b18506354206ec28301b9073e14181ce81630a0c05841db85065ab20e0c2830381072e14181ca83770a0c0dd41c585060712036c1db00d903a6074806c806300c403642af85063902156c28309f1052e141814a85530a0c45340578506015a14dc283288504b6141812c852f0a0c885429185064482009c28300250a3e141841e84ff0a0c19e427d85065eba05ec283017909ee141935a84f30a0c800427385063d72137c74100d909b6141923884d70a0c283425d8506167a12dc28304fd094e1ce806c84a30a0c3de424d850631ba123c28311590916141988284830a0c925423f850657e211dc28328f108e61419396846f0a0c8ec4235850638f20d1c283034508c61418a8884570a0c4af4227850662fa112c2832709088eb34806c84430a0c1bc421f85063e6a10ec283258d086e141949a84330a0cb5f421785062a8a10ac2832b61084e141983a841b0a0cb74420b850624e2104c2832de90806141965483f30a0c88641f78506448a0f7c283224907b614194f283c70a0c6ef41df850655ba0eac283223906e61419558835f0a0cb36419f8506538a0cdc2831d85065e1418de683170a0c93141898506087a0c2c28304310606141821a82ef0a0c10b416585060cba0b1c32500d90586375806c82b70a0c37d415985061bf20a9c2d900d90546106806c82770b3c036413385061bda069c2830795033e067806c808b2e9c6e58005161200c403680b3000a375ca5181a902ce) (ReplayFast.packedGroup 6 0x30608381011d1102fe0838101011a03640598e7701f63b9a03bce5f019653ac6d380770cf60732055c0390dfe009403487c9006207ec3d49701015602c45c680d4816300c40718017065a6232055c2b10bf9028e01881fb011206a481c808f011608ac03380998d7219040ac4089806215ac2e28273075602fa032c02503f601940a3864100d2008c2e293ad150d008e0328031035240e4047822b004501a60188373057a09cc047403987ea00e40fd81e7004a00c4c46820b13e900e60f38025006262340fd8147006258c43a8402d852a3de2009c19704264a244624007810a00c4009800700de06e40bb818503b6002c3008281312d001e0038025006203dc083988d002600c40428029010a00c400980f7000e552c016945901a900b6083808500ca0124037970901463fcc085401387d6001c012802d006203dc0838085002600e403783b3311a15cc024821b043209f406b40398026001c012802d006203dc08380850652623401c81e500d203dc0838007004a00c4c46808501c601f4080808901ce04e2044c0e101ca3052034c2310162230201cc007005a0ca4a5c83b28027001c01680130dfe17cc2b996aa8027001c0f280f7020e0094018988d041600b404280390162004a01cc031010a01bc034401380620ca43a381b900720264152828d1e6d001e0098031010a001c00fc0fd0a31001e04280890182007c0098007005a1d1c1f0800102324afa044c0c1000e00b41f080c7003e004c07b8107010a003c044868f01560192044c0311a6e022407840c7810a004c018801f03720ca407e40c1803e00c4060806f0371030604280c701824742063c007005a02c2060c0130062021406384e10652004c0428031018e138400f8747005a03041528038818f034c14c90ba8183007c009802d006203dc0428307018e1d1c01c828d22d900e685d90f105f20bcc7cb90b72159007e0098007005a00c40428039018202c400f832903b647440768295051a43ba076d0bb054e45aa060c0130062021406080fd002d030601c80130062021419483ed03b65f0a01cc013000e00b40188085028e00e4058cde9181d026e018820b0339004e00380f7020e07a4009406da32a07ac7a740138062004c45c809d0182180410a8031010a03b2009c03101ee0c1c083802d010a026c0d1800b0146083403683290e8e004c4ef800101623c0477382ff1e2102c6016803101ee02cc152890b202d026e01880d504620ca482d8f050556418a040c1552105001e69b800716f901a60588064805b00b40388d3707b2079499793ba805b303c07b80e1022200941d38031005a0d8c0348b81170a2e245c383d50d9e07d4633406981ee041c0128031311a0c1c04280b301024eb42b885c518ce1e8c0bc806902025a8403e84312c225c0c1948f4d04360192034c0f7006202cc08380851dd60ef4034408181ee00c40128307294603dc01880b3020e623404287a3035205e404d832901023d32016c111181e4f0ca1c80ff01ee03840188307004a2e045c48b7f07aa00b207fc1110f5203dc0838111004a00c4c468c0f016650e49e1803101ee041c03783f5011a0fac07f8c7d006203dc18880731cf104460388d36805b01d40164043a94615cc01292490d3610c498e8e6b088a010c13490392afe012207bcaef065a00c404280f7047603f608e960113e903de1968031010a34341968031010a005c024809d035d03c60d08b8680b3182402c40eda106427c153902e80b3184402c40e995ea09c460e40df804a6232069c28701bd033e108853a8193231c00b402f805e0b0205fc1c1037502f61478030817302f401840b78afe25b2057c7f1082a003c07b89cf0ec21c4a055c29b016d02a66348ba28103400c81c9561009101964fa813a80b3044405c8820809323440a9402d89ce045a012c0250b8e63440a798df00922cdc55c8031275a319c13083bd29462b1c124802d011e2b62024d8df004a2abc02480592c72319a02cd8df004a053c5864049804a01942e398d100b20124a458b3880b3009403285c7029e522c59d4049804a0194c6f8abd18ce09843b993c71595009613081070b8e009423c9485006248f4a51853d248a5a840ef955a808311e42e38040804b053c012914f020e040402480650b8e053c70b93ad1f5a136c6f94049829e00948a781070202634402c80490a6a14a43d7933d17c6319c0d3815f1f59016601285c7029e314c01893ad060e01646234049829e14bc44480491796069c0188c67016606f2024c3d50e1a064c4174025820e0194c6881fb294652140188049004a3d6c0d485bb01022ecc6228167077a09da040cf5b020e040403a80811792314405983bd0306093a040c4db1f4a3e741de828700b22f92012c031290a528c0d48773004a0c1c083815d020221d4083808d031e3a22032c08131be634458580310102637c2e393ad0a5a63440a781fb18ce50640808ba91eb616f40b380ab077a09dc0328fa48103528c2e393ad0a5a053c04081a902ce02a4018941901561dcc01240ab9b4a36f40b78c3c815300c4a5180810352637c0a79419161a1dcc1de948f15890206040941916850206c6f923d0aaa171c9d6852d029e060c63382bb0b761dccb4680a9080a143448a885516b602045ce40a9a47a171c9d698df0a7e592401881fb0152))) (q (ReplayFast.packedGroup 6 0x15840388b8b09122e7a020cba700562e945d485610081010e0158ba5175201c45c5804d008606a42d880690ed6542a021c04d0dce173c5d68ba900e22e2caea8b430bbe12140218aaf1376017402c8062809b2eb45d48071171615845d581732c41010e00a8052803300645578bad00562e9403880f9171500660158ba50e5201c44dd80a1001a00ac5d28ba109ba2eb438287290e464812006c1e1001a00c423c873f01ea0b0c0798113024a052c00c814080832eb403889ff171500ae01598d1005600945d48005155e00c45d38315175a52145ce84d91742528c020402b800a00c40108b9f2d6a62340158ba9004634145d3402b80862e8400280312d6a2e7c0108aaf009a00ac5ce805b0dfe0ec40d4810d16b5016e0f29257168500ae015954a809b010c5d08031000a6234b5a8b9f00422eb45d386cd0e0a1c8c7ba404380620014c468b9f00422abc0fd805b00ea010c0264075800a016c03a8031311a5ad45cf8aaf173a02a427383b1017e39ea03ac031311a008401785ee80b700c4002988d173e00845578ba9004601360878ba680832ea40118ba7000a2abc0fd8031137606a402685c900824eb43b58b9d103a087c33a84f30042024402d865723fd01365578031175601340108b9f311a0962020c023174e2abc2e493ad173a113c2798075173e010476e404d835200c45d68ba90f5e2eac12185bb0ee601f45d386cb009a200c5ce89752652533ca909811174101f65d481a917562eb40128ba500e22e2c0a4947680d31b9c40e808f0011018e0388b8b26a206b45ce40598f3600c40dd879700c60164034406380622044004832904f2017e02f836c80bb005455780250b9614fc2b7856d173a0174bcf80af292101765d48ba501262eb201ac0071a7100a689d802900c63de403e82a11ef60ad47b0402986060a8c14f828923d245ec042805f242200a40258367006900a6151829f23d2014410d91f9031205dc31d920b00ba092c7718029226d01f689d830300c63de439786ad05423d84028808500be086c7be8f6d0c520fe4044822f00fa0624301863b30863dcc7aa864d03e21d6433e891d04c61de446f811b1cfd01f6042804b00f90226042805102ee089c03ec367057d01ce132822480d3020c032c2b701dd009e013822c806b471c1aa9010802300441fa83e900e5004601880350112023c1158065207201a400881fb00fe00d403280110156180404d81fb03ce02cc0184035802207ec0ce801103f60fd405680e3006a14fc2f9406580225064007806500fa02ac05a807b014d02d6032807d015602b6008803103f60fd495397c2814f637c032807d0156004401881fb038901ee0569485004a00c40fd80cd007a01eca5181a9011e1a9c0538033020631dc35440ab808e02aa032d4850b8e00440fd80650092051c044887b017a12ca032c5c7002200c40fd83e907ea019437f85ed2c62023c29f80e3106e066c10240b3856e072203ec5c7002200c40fd923d277614e429f83f507d620dc2d580b5040e191c1048016802300c40078021004a171c03e840f04fe021c0f383eb0022316c31f86412eca5aac91e853f106e169c2568239068e5e441bf4087ac92008203ec0210b8e009431e93bb002300c449e83eb039e0acc008403f810e033c03e4035806258c4096401b864e6232007c03513d2003c01883b102c9003e01a87b90ae600c49d8800f13620372007c00f03f601a40ce400f8fae103c00780350ae607ec06080b3075e09943458697075204dc06380eb26b20cfc00d8725007d031e35f86b3002d02ce06080b30fae5bdc01a81fb2aa649fc94a81750c020322060c0c10b2e0fd493540c187d24ba205fcbef00ea6092059d54b0fae003c34a83eb021100fe00b923d0ce1003e1d6800e806b00940fd83ad1a3600c401089e9055e62340a383ed297100be2b981fb00620ec41fa804900d2066c11580d680570fd49934029822a0c24017402180420fc4018803f005627d41fa8021805600a40188021009e190414b80b3006a00fc7dd803131225ad41f4816c805300c40108028815700c40c483ab0301008605f80ab007e008205fc0ab007e05ea055c031006a01440dc8329015605aa059c6b3007e00d43a3803102f619040ac80ab802a624201ac031006a00fc4fa8031006a056c01f80ab1e5900a601f80288163013c04540ab81160c9c13a40a3820a146201fc8b9006200fcc46832d020a028c28c403f807e00c408280a3163500fe0188247311a09741f483f5064e22e4114803e814703440b5409bb11a00c203ecedf1da20a5475e40778c82012c0c040738be64eec29f979c80cb20ec41c853f106500e6041823501dd008e01c86ff004a1f2401881fb011e02ac032800529161ea419685f318b6165c0bf853f106a58c4387802304d609ec039837f068e0ac400b40738362096c3aa406580721ea40128031311a019401c86ff035202ac0fd8aaf161a1dcc1de96bd1ebd019601c80650a8217ca032c03900e6041c05580250062623403283e903b216649dd4065804a07ec03280a3013501ce0128031020e623405580390dfe023caa581fb011a01cc03e852d277617cc01185950a7a0fa4a8184c7098a5a843a38749016223040bb83a100ed01ce01c954b020e1bfc047808d004a00c4c4680bf00e603040ae80b31ced) (q (ReplayFast.packedGroup 6 0x24045800b0036066c00a8077042e0632005c001006200740cd82450012022c00b8165035200c40cd800b0032012c66681810c02003a005c08b00621914b8081810016003a00dc031003a00240b24007800e0002004c001001200c4012802316420084c4683f5003d003e14080148013003c0048031003a066c045930900ee000401893090042091401295470352085c00d400f806200740f74009803a00c41488601171a00c400e82910c8a07dc05c820301160004007809b290a00940468008803f00a47a74009801200fa00ec009009d006e00480968033002403340158012051a006c29d004d000e15081fe8003002401a80310002047411a802a800300d400c80030002007400c80350062000c006808b0066006a000c00900620034023821d00023ea48b3813504be015c00a8f34801b002400681d280070064018800300de07ba00cc009006a00e40184003801200d401883490006009c000801903aa03bc041809d01890066004801f232a00ac14e82b7007a0064875400380620edc0014035806a00dc00e8c12806f00c410580090062028c4fa401d8006007406d4035801202c4018820b002500ce00480310b9e094400980090161004e0048013010200c2009c3f5002600c2017c009232900b600490ea804f00248f4401781320094945401380121462007c09b290a02fa006c00d22f60aac79f400d852600b2004c3f10012415c0068f15076a00c41448126801b0fc4018800900a20b74b0083ef0012415c817828520d1002601883ef041601440b5800907e2023c2e6800d01a2003c40d818b02425f24791400f801a05ac068805e801b002404783f1046a01440b585cd1e46065c10d803b09660274100400783f60044002800f000e551c0068031311a00840a6400d801e1bfc0134007801e1ea400786ff0352001c0088043001a06fc69e400d806a00c45c380a51711001e0188007076e00440064007801e1bfc00380310026003c04381fb001e00c406a800f0dfe00c400b8011000a023c0b28011000a037c0184017801e1bfc003803103f6023c0c2802f010e005c04e8281018e1d440fd80c7002200c42f080452e5600ccc389194805f001c018800f0dfe07ec04781850385003ea5180070062004c0074027800e00c4009c08f0309003e1fa81e50022001401881fb001e0714024988d0b8e537c03d400f804252142e3803103f6146401080311172254c0d140078062004c1398007011e09f2003c011000e07ec00986450c8200c41398005006e00bcc46800f011e030c013402f806e00442f08007008a00bc0fd80130c8a190440e863b0062086c13986010bfe0014a2b94850e3a34045468031062a06a402080430ee6352466b8d6a808305a463c4037802217840038045005e07ec00986450c82207431d8031043609cc30085ff000a07940d48041311a515ca42871d055a00da020c031002609cc0d481fb0c8a190410d83f500cd00de6808a8d077e01043bd8779006d010604a80e8800f00bc0fd80130c8a190440e803104e6004400280250046001c018821b011e09f40ed81a9164202ecb4c83b917c500be00986410062004400283b1017200bcaa38231004d004e00980870081010e6b381bf1709004e1fa80410042171c2f58539006207ec2ec80130a310106300803103f6019401881fb010500ae014806c8027004c018400fa56a003c03f8030803b00c41de8002803318040c440159a160a42007d03926f621ea001c00f175200340088ba500e22e2c00a8561155e000c5d38d59168661fc5d585b51ca630245784003802a2abc0078ba9001a00445d2856100e22e2c00c8bab30fe000c5a1938f173e0f8cbe84019801e2ea40068011174a00545578071171606b4ae58b9d03524c1c0204015801e2ea42b4800d006200445d280711716006400a987f00062e9c5a183cd06125e5474180b7244a312c5ad835b00dd00660078ba9001a00445d2807117161ec40b58bab0b6a00641ee81e1058a0fdc63a8ba7064e03d45ad8969174100662da800f175201c45c587b11686212c604892500de23249f48b5a801f00c40078ba500e22e2c00e8ba7005605ac5d5801916860f3c1848d19075a068200cc00f174a00ac5d5801d174e01c45c5856304ae2eb400c87b5033205cc0d5402b803a2e9c01883ad16fa0ec45ad808b03fa00acc3f801900422e7c36690fe805700c40078ba5003a0eb45be83b116b607f45d38313011601c40508d4f127a0fa480d401d80620eb41d8801d00860024015404387622d6c1d6800f174a158c0388b8b065a0fa45578d1b0c9e2eb2015c01f036a28e404e88b900c1007601883b116b60eb45be81fd001e2e940388b8b030e01cc34d87dd173a01e49f08ea9155e015400a832d003a05ac11b8518801f003c0154009801205aa020caaf00622e7cb5a988d196100360158031001a010c5cf80412d6a2e945d48561155e13ac491892926d6247c49388f90b6601c45c58187035a566490f8b9d16b601ac04794e70cd615b4b488a3b1e8e2e82020c00d00862e7c0158ba5175215845d6807117161ed4018801517564f7c5a181e1029206ac17584e316b6067c5ce400d80562e945d48561175a01c45c587b513762e9c0208aaf014201340068ba10e0a13742c28fb1173a1dac9a881a90b6205cc995404d974e) (ReplayFast.packedGroup 2 0x800300220012001c00b07ea001c018836f00160fd40038031000622e4004400b8012001c018820b046a0692004c0070025000e0048003001a00b2001c0032e2d002601780032361001e00383ad006200740cd80010012080c11f988d013e5152004c001006200740cd82450352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40610 : (runProg 6 (evenMask 217) (s40610,get4 s40610 0) p40610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h64 h76 h78 h87 h92 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3176,Z7267,(R u1 Z4 1)⟩,⟨Z904,Z4318,(R Z7837 u104 104),Z904⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5213,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z5831,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3434,(R Z7368 u16 16),Z180⟩,⟨(R (R Z1094 u87 87) u93 93),Z4640,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1931 109),Z5354,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,(R Z6732 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z350 u87 87),Z3683,(R (R Z7488 u64 64) u128 128),(R Z350 u87 87)⟩,⟨(R u23 Z1168 23),(R (R Z4851 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5478,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2787,(R Z6918 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z3880,Z7634,(R u43 (R u12 Z516 12) 43)⟩,⟨Z1360,(R Z5119 u78 78),Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z5678,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2972,(R Z7053 u16 16),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3208 u128 128),(R Z7299 u16 16),(R u65 Z31 65)⟩,⟨(R u23 Z941 23),(R (R Z4428 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1778,(R (R Z5247 u29 29) u93 93),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z5865,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3488,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1110,Z4720,Z1110,Z1110⟩,⟨Z1979,Z5387,Z1979,Z1979⟩,⟨Z2676,Z6781,Z2676,Z2676⟩⟩,⟨⟨(R Z377 u16 16),Z3735,Z7517,(R Z377 u16 16)⟩,⟨(R u96 Z1241 96),Z4880,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R (R Z5587 u29 29) u93 93),Z2205,Z2205⟩,⟨(R Z2836 u87 87),(R Z6940 u104 104),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4020,Z7668,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u96 (R u92 Z1440 92) 96),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u109 Z2322 109),(R (R Z5721 u29 29) u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,Z7110,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1005,Z4506,Z1005,Z1005⟩,⟨Z1841,Z5280,Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R Z6252 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z271,Z3557,Z7419,Z271⟩,⟨Z1132,Z4771,Z1132,Z1132⟩,⟨Z2022,Z5414,Z2022,Z2022⟩,⟨(R u113 Z2725 113),Z6820,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z403 u104 104),Z3795,(R Z7572 u104 104),(R Z403 u104 104)⟩,⟨(R Z1302 u93 93),(R Z5061 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2230 107),Z5617,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2865 u64 64),Z6971,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4160 u78 78),Z7708,(R Z695 u16 16)⟩,⟨(R Z1545 u32 32),(R Z5169 u78 78),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u45 Z2338 45),(R (R Z5738 u29 29) u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u107 Z3041 107),(R Z7185 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,(R Z7338 u16 16),(R u65 Z117 65)⟩,⟨Z1028,(R (R Z4538 u29 29) u93 93),Z1028,Z1028⟩,⟨Z1878,Z5307,Z1878,Z1878⟩,⟨(R u113 Z2613 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3633,Z7453,(R u23 Z308 23)⟩,⟨(R u23 Z1152 23),(R (R Z4802 u29 29) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2059,Z5451,Z2059,Z2059⟩,⟨Z2771,(R (R Z6877 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z469,Z3854,Z7601,Z469⟩,⟨(R u92 Z1335 92),(R Z5081 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2248 43),Z5645,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2928 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u96 Z811 96),(R (R Z4269 u29 29) u93 93),Z7788,(R u96 Z811 96)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5189 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2435,Z5792,Z2435,Z2435⟩,⟨(R u92 Z3098 92),Z7229,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3182 u64 64),Z7276,(R u65 Z19 65)⟩,⟨Z920,(R (R Z4328 u29 29) u93 93),Z7843,Z920⟩,⟨Z1746,Z5220,Z1746,Z1746⟩,⟨(R u113 Z2511 113),Z5836,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z190,Z3451,(R Z7375 u16 16),Z190⟩,⟨Z1098,Z4676,Z1098,Z1098⟩,⟨Z1949,Z5362,Z1949,Z1949⟩,⟨Z2662,(R (R Z6747 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z354,Z3694,Z7494,Z354⟩,⟨(R u23 Z1205 23),(R (R Z4855 u29 29) u93 93),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2155,Z5483,Z2155,Z2155⟩,⟨(R u23 Z2797 23),(R Z6924 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u43 Z525 43),Z3884,Z7652,(R u43 Z525 43)⟩,⟨(R Z1384 u28 28),(R Z5126 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2308 45),Z5694,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2979,(R Z7057 u16 16),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3232 u64 64),(R Z7303 u16 16),(R u1 Z36 1)⟩,⟨(R Z985 u87 87),Z4460,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1782,Z5255,Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z5869,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3495,Z7400,(R u65 Z239 65)⟩,⟨Z1114,(R Z4753 u78 78),Z1114,Z1114⟩,⟨Z1989,Z5394,Z1989,Z1989⟩,⟨Z2680,(R (R Z6792 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z381,Z3760,Z7536,Z381⟩,⟨(R u96 Z1245 96),Z4891,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u43 Z2213 43),Z5595,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2840,Z6948,Z2840,Z2840⟩⟩,⟨⟨(R u45 Z625 45),Z4048,Z7678,(R u45 Z625 45)⟩,⟨(R u92 Z1448 92),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2326 109),(R (R Z5726 u29 29) u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2998,(R (R Z7144 u64 64) u128 128),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,(R Z7324 u16 16),(R u65 Z68 65)⟩,⟨Z1016,(R (R Z4520 u29 29) u93 93),Z1016,Z1016⟩,⟨Z1850,Z5284,Z1850,Z1850⟩,⟨Z2574,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z277,Z3572,Z7425,Z277⟩,⟨Z1138,Z4782,Z1138,Z1138⟩,⟨(R Z2046 u104 104),Z5431,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2748,Z6825,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z414 1),Z3811,Z7576,(R u1 Z414 1)⟩,⟨Z1307,(R Z5066 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2235 107),Z5623,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2873,Z6977,Z2873,Z2873⟩⟩,⟨⟨(R Z746 u16 16),(R Z4184 u78 78),(R (R Z7732 u64 64) u128 128),(R Z746 u16 16)⟩,⟨Z1563,(R Z5175 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2358 109),(R (R Z5742 u29 29) u93 93),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,Z7191,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u92 Z1032 92),(R (R Z4544 u29 29) u93 93),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1885 u104 104),Z5311,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2626,(R (R Z6492 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u23 Z317 23),Z3641,Z7459,(R u23 Z317 23)⟩,⟨(R u23 Z1156 23),Z4811,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2063,(R (R Z5456 u29 29) u93 93),Z2063,Z2063⟩,⟨Z2775,Z6886,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z475 12),Z3861,Z7607,(R u12 Z475 12)⟩,⟨Z1342,(R Z5086 u78 78),Z1342,Z1342⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5651,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2942,(R Z7016 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4280,(R (R Z7793 u64 64) u128 128),(R (R Z825 u76 76) u78 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),Z5195,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5800,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3111 45),Z7233,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3191,(R (R Z7289 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z924,Z4364,(R (R Z7851 u64 64) u128 128),Z924⟩,⟨Z1756,Z5238,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z5848,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3456,(R (R Z7383 u16 16) u104 104),Z194⟩,⟨Z1102,Z4696,Z1102,Z1102⟩,⟨Z1959,(R (R Z5367 u29 29) u93 93),Z1959,Z1959⟩,⟨Z2666,(R Z6765 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z360,Z3712,Z7501,Z360⟩,⟨Z1213,Z4868,Z1213,Z1213⟩,⟨Z2178,Z5494,Z2178,Z2178⟩,⟨Z2816,(R Z6929 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z556 107),Z3985,Z7657,(R u107 Z556 107)⟩,⟨(R u92 Z1389 92),(R Z5131 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2312 45),Z5699,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2985,Z7069,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3237,(R Z7307 u16 16),(R u1 Z40 1)⟩,⟨Z990,(R (R Z4470 u29 29) u93 93),Z990,Z990⟩,⟨(R u107 Z1815 107),(R (R Z5260 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z6038 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z256,Z3510,Z7407,Z256⟩,⟨Z1124,(R Z4759 u78 78),Z1124,Z1124⟩,⟨(R Z1993 u104 104),Z5403,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u49 Z2693 49),Z6798,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z387,Z3764,Z7547,Z387⟩,⟨Z1254,Z4897,Z1254,Z1254⟩,⟨(R u43 Z2222 43),(R (R Z5600 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2846,Z6959,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z657 109),(R Z4138 u78 78),(R (R Z7684 u64 64) u128 128),(R u109 Z657 109)⟩,⟨(R u96 (R u92 Z1457 92) 96),(R Z5161 u78 78),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨(R u45 Z2330 45),(R (R Z5730 u29 29) u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3009 43),(R Z7174 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z87,Z3335,(R Z7328 u16 16),Z87⟩,⟨(R u92 Z1020 92),(R (R Z4528 u29 29) u93 93),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1859,Z5295,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6304,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3598,Z7430,(R Z294 u78 78)⟩,⟨Z1143,Z4790,Z1143,Z1143⟩,⟨Z2051,Z5436,Z2051,Z2051⟩,⟨Z2756,Z6851,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R Z7582 u104 104),(R u65 Z440 65)⟩,⟨Z1315,(R Z5070 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2240 107),Z5634,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6983,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z758,Z4208,(R (R Z7775 u64 64) u128 128),Z758⟩,⟨(R u23 Z1590 23),(R Z5180 u78 78),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5746 u29 29) u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3076 u28 28),Z7200,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3395,(R Z7348 u16 16),(R u12 Z152 12)⟩,⟨Z1038,(R (R Z4548 u29 29) u93 93),Z1038,Z1038⟩,⟨(R Z1889 u104 104),(R (R Z5341 u29 29) u93 93),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2637,(R (R Z6599 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨Z331,Z3653,Z7465,Z331⟩,⟨(R u23 Z1160 23),Z4833,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2067,(R (R Z5460 u29 29) u93 93),Z2067,Z2067⟩,⟨Z2779,Z6902,Z2779,Z2779⟩⟩,⟨⟨Z495,Z3866,(R (R Z7617 u64 64) u128 128),Z495⟩,⟨(R u92 Z1347 92),(R Z5093 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2273 107),(R (R Z5656 u29 29) u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2957,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4298,(R (R Z7811 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u92 Z1663 92) 96),Z5203,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R (R Z2485 u104 104) u128 128),Z5815,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R u109 Z3134 109),Z7243,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3204,(R Z7294 u16 16),(R u65 Z27 65)⟩,⟨Z931,Z4424,Z931,Z931⟩,⟨Z1772,Z5242,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z5854,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3463,(R Z7389 u16 16),(R u65 Z221 65)⟩,⟨Z1106,Z4712,Z1106,Z1106⟩,⟨Z1966,(R (R Z5371 u29 29) u93 93),Z1966,Z1966⟩,⟨Z2670,(R Z6774 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z369,Z3719,(R (R Z7511 u64 64) u128 128),Z369⟩,⟨(R Z1227 u32 32),Z4874,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2201,Z5502,Z2201,Z2201⟩,⟨Z2827,Z6934,Z2827,Z2827⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4005 u29 29) u93 93),Z7663,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u92 Z1395 92),(R Z5136 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2317 109),Z5707,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z7078,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3261 u128 128),(R (R Z7314 u16 16) u104 104),(R u1 Z44 1)⟩,⟨Z996,Z4492,Z996,Z996⟩,⟨(R u107 Z1828 107),(R (R Z5264 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6236 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3546,Z7414,Z267⟩,⟨Z1128,(R Z4765 u78 78),Z1128,Z1128⟩,⟨Z2017,Z5410,Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z6809,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z396,Z3773,Z7567,Z396⟩,⟨Z1278,Z4902,Z1278,Z1278⟩,⟨(R u107 Z2226 107),(R (R Z5604 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2853,Z6964,Z2853,Z2853⟩⟩,⟨⟨Z688,(R (R (R Z4145 u29 29) u78 78) u93 93),Z7703,Z688⟩,⟨Z1537,(R Z5165 u78 78),Z1537,Z1537⟩,⟨(R u45 Z2334 45),(R (R Z5734 u29 29) u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3031 107),(R Z7179 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,(R Z7332 u16 16),(R u1 Z92 1)⟩,⟨(R u92 Z1024 92),(R (R Z4532 u29 29) u93 93),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1866,Z5301,Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3609,Z7436,(R Z298 u78 78)⟩,⟨Z1147,Z4796,Z1147,Z1147⟩,⟨Z2055,Z5442,Z2055,Z2055⟩,⟨Z2763,(R (R Z6862 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z459,Z3830,Z7597,Z459⟩,⟨Z1325,(R Z5076 u78 78),Z1325,Z1325⟩,⟨(R u43 Z2244 43),Z5640,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),Z7002,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z773,Z4252,(R Z7783 u104 104),Z773⟩,⟨(R u96 Z1604 96),(R Z5185 u78 78),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5750 u29 29) u93 93),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u92 Z3082 92),Z7215,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3412,(R Z7362 u16 16),(R u12 Z161 12)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4552 u29 29) u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 Z1918 109),Z5348,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,Z6719,Z2647,Z2647⟩⟩,⟨⟨Z344,Z3672,Z7480,Z344⟩,⟨(R u23 Z1164 23),(R (R Z4838 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2075,Z5473,Z2075,Z2075⟩,⟨Z2783,Z6913,Z2783,Z2783⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3875,Z7628,(R (R Z508 u76 76) u78 78)⟩,⟨Z1351,(R Z5101 u78 78),Z1351,Z1351⟩,⟨(R u45 Z2297 45),(R (R Z5660 u29 29) u93 93),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2962,(R (R Z7033 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4305,(R (R Z7829 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5207,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z5823,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3145 109),Z7260,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3179 u64 64),(R (R Z7271 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z905,(R (R Z4325 u29 29) u93 93),(R (R (R Z7839 u64 64) u104 104) u128 128),Z905⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5214,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z5833,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3436,(R (R (R Z7369 u16 16) u64 64) u128 128),Z186⟩,⟨Z1095,Z4642,Z1095,Z1095⟩,⟨Z1939,Z5358,Z1939,Z1939⟩,⟨Z2659,Z6735,Z2659,Z2659⟩⟩,⟨⟨(R Z351 u87 87),Z3684,Z7489,(R Z351 u87 87)⟩,⟨Z1201,(R (R Z4852 u29 29) u93 93),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5479,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2789,(R Z6919 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3881,Z7635,(R u43 (R u12 Z519 12) 43)⟩,⟨Z1371,(R Z5122 u78 78),Z1371,Z1371⟩,⟨(R u45 Z2305 45),Z5682,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2973,(R Z7054 u16 16),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3209,(R Z7300 u16 16),(R u65 Z32 65)⟩,⟨Z960,Z4448,Z960,Z960⟩,⟨Z1779,Z5250,Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z5866,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1111,Z4724,Z1111,Z1111⟩,⟨Z1986,Z5388,Z1986,Z1986⟩,⟨Z2677,Z6784,Z2677,Z2677⟩⟩,⟨⟨(R Z378 u16 16),Z3756,Z7518,(R Z378 u16 16)⟩,⟨(R u96 Z1242 96),Z4881,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2206,Z5589,Z2206,Z2206⟩,⟨(R Z2837 u87 87),Z6942,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4036,Z7669,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u92 Z1443 92),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2323 109),(R (R Z5722 u29 29) u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,(R (R Z7117 u64 64) u128 128),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,(R Z7320 u16 16),(R u65 Z65 65)⟩,⟨Z1008,Z4508,Z1008,Z1008⟩,⟨Z1844,Z5281,Z1844,Z1844⟩,⟨(R u113 Z2556 113),(R Z6264 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z272,Z3559,Z7421,Z272⟩,⟨Z1133,Z4772,Z1133,Z1133⟩,⟨Z2038,Z5415,Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z6821,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z404 u104 104),Z3799,Z7573,(R Z404 u104 104)⟩,⟨Z1304,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1304,Z1304⟩,⟨(R u107 Z2232 107),Z5619,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2866 u64 64),Z6973,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z696,(R Z4172 u78 78),(R (R Z7711 u64 64) u128 128),Z696⟩,⟨(R u96 Z1556 96),(R Z5170 u78 78),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u45 Z2339 45),(R (R Z5739 u29 29) u93 93),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,(R Z7339 u16 16),(R u65 Z118 65)⟩,⟨(R u92 Z1029 92),(R (R Z4539 u29 29) u93 93),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1879,Z5308,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6460,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,Z3635,(R Z7455 u104 104),Z309⟩,⟨(R u23 Z1153 23),Z4806,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2060,Z5452,Z2060,Z2060⟩,⟨Z2772,(R (R Z6880 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z470 12),Z3858,Z7602,(R u12 Z470 12)⟩,⟨(R u92 Z1336 92),(R Z5083 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5646,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u113 Z2930 113),Z7011,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z812,(R (R Z4270 u29 29) u93 93),(R (R Z7790 u64 64) u128 128),Z812⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z5190 u78 78),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R Z2456 u64 64),Z5794,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3099 u128 128),Z7230,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3183,(R (R Z7277 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z921,Z4340,(R (R Z7845 u64 64) u128 128),Z921⟩,⟨Z1748,Z5221,Z1748,Z1748⟩,⟨(R u113 Z2512 113),Z5837,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3452,(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1099,Z4680,Z1099,Z1099⟩,⟨Z1953,(R (R Z5364 u29 29) u93 93),Z1953,Z1953⟩,⟨Z2663,Z6755,Z2663,Z2663⟩⟩,⟨⟨Z356,Z3707,Z7496,Z356⟩,⟨(R u23 Z1207 23),(R (R Z4856 u29 29) u93 93),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2175,Z5484,Z2175,Z2175⟩,⟨(R u23 Z2805 23),(R Z6925 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u43 Z531 43),Z3885,Z7653,(R u43 Z531 43)⟩,⟨(R Z1385 u28 28),(R (R (R Z5127 u29 29) u78 78) u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2309 45),Z5695,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2982,(R Z7065 u16 16),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3234 u64 64),(R Z7304 u16 16),(R u1 Z37 1)⟩,⟨Z986,Z4461,Z986,Z986⟩,⟨Z1784,Z5256,Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z5870,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3496,Z7402,Z244⟩,⟨Z1115,(R Z4755 u78 78),Z1115,Z1115⟩,⟨(R Z1990 u104 104),Z5395,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨Z382,Z3761,(R (R Z7538 u64 64) u128 128),Z382⟩,⟨Z1246,Z4894,Z1246,Z1246⟩,⟨(R u43 Z2214 43),Z5596,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2841,Z6950,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z627 45),(R Z4124 u78 78),Z7680,(R u45 Z627 45)⟩,⟨(R u96 (R u92 Z1450 92) 96),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u109 Z2327 109),(R (R Z5727 u29 29) u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2999,(R Z7160 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,(R Z7325 u16 16),(R u65 Z69 65)⟩,⟨(R u92 Z1017 92),(R (R Z4522 u29 29) u93 93),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1853,Z5289,Z1853,Z1853⟩,⟨Z2575,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z285,Z3575,Z7426,Z285⟩,⟨Z1139,Z4783,Z1139,Z1139⟩,⟨(R Z2047 u104 104),(R (R Z5432 u29 29) u93 93),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2749,(R (R Z6828 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z429,Z3813,(R (R Z7577 u64 64) u128 128),Z429⟩,⟨Z1312,(R Z5067 u78 78),Z1312,Z1312⟩,⟨(R u107 Z2237 107),Z5624,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2879,Z6978,Z2879,Z2879⟩⟩,⟨⟨(R Z747 u16 16),(R Z4188 u78 78),Z7771,(R Z747 u16 16)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5176 u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2360 109),(R (R Z5743 u29 29) u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3073 u64 64),Z7193,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3392,(R Z7344 u16 16),Z141⟩,⟨(R u92 Z1033 92),(R (R Z4545 u29 29) u93 93),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1886 u104 104),Z5312,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2628,(R (R Z6532 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u23 Z320 23),Z3642,(R (R Z7460 u64 64) u128 128),(R u23 Z320 23)⟩,⟨(R u23 Z1157 23),Z4812,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2064,(R (R Z5457 u29 29) u93 93),Z2064,Z2064⟩,⟨Z2776,Z6892,Z2776,Z2776⟩⟩,⟨⟨Z477,Z3862,Z7608,Z477⟩,⟨(R u92 Z1344 92),(R Z5087 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2269 107),Z5652,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,Z7018,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4292,(R (R Z7795 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u92 Z1657 92) 96),Z5196,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5812,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u45 Z3113 45),Z7234,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3193,(R (R Z7291 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z926,Z4366,(R (R Z7852 u64 64) u128 128),Z926⟩,⟨Z1768,Z5239,Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z5849,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,(R (R Z7385 u16 16) u104 104),(R u1 Z195 1)⟩,⟨Z1103,Z4700,Z1103,Z1103⟩,⟨Z1962,(R (R Z5368 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2667,(R Z6766 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z363,Z3713,Z7503,Z363⟩,⟨Z1214,Z4869,Z1214,Z1214⟩,⟨Z2179,Z5496,Z2179,Z2179⟩,⟨Z2818,(R Z6930 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z557 107),Z3987,Z7658,(R u107 Z557 107)⟩,⟨(R u92 Z1390 92),(R Z5132 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2313 109),Z5701,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z7070,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3252,(R Z7308 u16 16),(R u1 Z41 1)⟩,⟨Z992,(R (R Z4471 u29 29) u93 93),Z992,Z992⟩,⟨(R u107 Z1818 107),(R (R Z5261 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z6040 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z3512,(R (R Z7410 u64 64) u128 128),Z261⟩,⟨Z1125,(R Z4760 u78 78),Z1125,Z1125⟩,⟨Z1994,Z5404,Z1994,Z1994⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z390,Z3765,(R (R (R Z7556 u64 64) u104 104) u128 128),Z390⟩,⟨Z1270,Z4899,Z1270,Z1270⟩,⟨(R u43 Z2223 43),(R (R Z5601 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2847,Z6960,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z659 109),(R Z4140 u78 78),(R (R Z7686 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R u92 (R Z1463 u76 76) 92),(R Z5162 u78 78),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u45 Z2331 45),(R (R Z5731 u29 29) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3015 43),(R Z7175 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z88,Z3337,(R Z7329 u16 16),Z88⟩,⟨Z1021,(R (R Z4529 u29 29) u93 93),Z1021,Z1021⟩,⟨Z1861,Z5296,Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z6316,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3601,Z7432,(R Z295 u78 78)⟩,⟨Z1144,Z4792,Z1144,Z1144⟩,⟨Z2052,Z5437,Z2052,Z2052⟩,⟨Z2757,Z6852,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z3826,Z7583,(R u65 Z446 65)⟩,⟨Z1316,(R Z5071 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2241 107),Z5636,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2891 u104 104) u128 128),Z6988,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z762,(R (R Z4210 u29 29) u93 93),Z7778,Z762⟩,⟨Z1591,(R Z5181 u78 78),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5747 u29 29) u93 93),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7201 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3399,(R Z7349 u16 16),(R u12 Z158 12)⟩,⟨Z1042,(R (R Z4549 u29 29) u93 93),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z5344,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2639,(R (R Z6600 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z333,Z3654,(R (R Z7467 u64 64) u128 128),Z333⟩,⟨(R u23 Z1161 23),Z4835,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2068,(R (R Z5461 u29 29) u93 93),Z2068,Z2068⟩,⟨Z2780,Z6904,Z2780,Z2780⟩⟩,⟨⟨Z505,Z3868,(R (R (R Z7622 u64 64) u104 104) u128 128),Z505⟩,⟨(R u92 Z1348 92),(R Z5094 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2274 107),(R (R Z5657 u29 29) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2958,(R (R Z7030 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4300,(R (R Z7817 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1665 96),Z5204,(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R (R Z2486 u104 104) u128 128),Z5816,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R u109 Z3137 109),Z7246,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3205 u128 128),(R Z7295 u16 16),(R u65 Z28 65)⟩,⟨Z932,(R (R Z4425 u29 29) u93 93),Z932,Z932⟩,⟨Z1774,Z5244,Z1774,Z1774⟩,⟨(R u113 Z2520 113),Z5856,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3464,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1107,Z4713,Z1107,Z1107⟩,⟨Z1967,(R (R Z5372 u29 29) u93 93),Z1967,Z1967⟩,⟨Z2671,(R Z6777 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z372,Z3721,Z7513,Z372⟩,⟨(R u96 Z1238 96),Z4876,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2202,Z5503,Z2202,Z2202⟩,⟨Z2830,Z6935,Z2830,Z2830⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4006 u29 29) u93 93),Z7664,(R (R u12 Z587 12) u16 16)⟩,⟨Z1397,(R Z5137 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2319 109),(R (R Z5718 u29 29) u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z7098,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3262 u128 128),(R Z7315 u16 16),(R u1 Z45 1)⟩,⟨Z999,Z4496,Z999,Z999⟩,⟨Z1833,(R (R Z5265 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z6244 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z268,Z3547,Z7415,Z268⟩,⟨Z1129,(R Z4766 u78 78),Z1129,Z1129⟩,⟨Z2018,Z5411,Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z6810,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z400,Z3774,Z7569,Z400⟩,⟨(R Z1279 u29 29),Z4903,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2227 107),(R (R Z5605 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2856,Z6967,Z2856,Z2856⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4146 u29 29) u78 78) u93 93),(R (R Z7704 u64 64) u128 128),(R Z692 u16 16)⟩,⟨Z1538,(R Z5166 u78 78),Z1538,Z1538⟩,⟨(R u45 Z2335 45),(R (R Z5735 u29 29) u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3033 107),(R (R Z7182 u16 16) u104 104),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,(R Z7334 u16 16),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z4534 u29 29) u93 93),Z1025,Z1025⟩,⟨Z1867,Z5302,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6404,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3613,Z7440,(R Z299 u78 78)⟩,⟨(R u23 Z1149 23),Z4797,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2056,(R (R Z5443 u29 29) u93 93),Z2056,Z2056⟩,⟨Z2768,(R (R Z6868 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z460 12),Z3835,Z7598,(R u12 Z460 12)⟩,⟨Z1326,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1326,Z1326⟩,⟨(R u43 Z2245 43),Z5642,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2916,(R Z7003 u104 104),Z2916,Z2916⟩⟩,⟨⟨Z774,Z4265,(R Z7784 u104 104),Z774⟩,⟨(R u96 Z1605 96),(R Z5186 u78 78),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5751 u29 29) u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u92 Z3087 92),Z7218,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨Z164,Z3418,(R Z7363 u16 16),Z164⟩,⟨(R (R Z1090 u87 87) u93 93),Z4620,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1924 109),Z5349,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R Z6725 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R Z347 u87 87),Z3675,(R (R Z7482 u64 64) u128 128),(R Z347 u87 87)⟩,⟨(R u23 Z1165 23),Z4843,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5474,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2784,Z6915,Z2784,Z2784⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R (R Z7629 u64 64) u128 128),(R Z510 u78 78)⟩,⟨Z1352,(R Z5115 u78 78),Z1352,Z1352⟩,⟨(R u45 Z2299 45),(R (R Z5661 u29 29) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2965,(R (R Z7035 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z883,Z4306,(R (R Z7831 u64 64) u128 128),Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5209,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2499 49),Z5824,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3158,Z7261,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3180 u64 64),(R Z7272 u104 104),(R u1 Z8 1)⟩,⟨Z906,(R (R Z4326 u29 29) u93 93),(R (R (R Z7841 u64 64) u104 104) u128 128),Z906⟩,⟨Z1731,Z5217,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z5834,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3437,(R Z7373 u16 16),(R Z188 u76 76)⟩,⟨Z1096,Z4644,Z1096,Z1096⟩,⟨Z1943,Z5360,Z1943,Z1943⟩,⟨Z2660,Z6740,Z2660,Z2660⟩⟩,⟨⟨(R Z352 u87 87),Z3690,Z7490,(R Z352 u87 87)⟩,⟨(R u23 Z1202 23),(R (R Z4853 u29 29) u93 93),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5480,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2795,(R Z6920 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3882,Z7639,(R u43 (R u12 Z521 12) 43)⟩,⟨Z1374,(R Z5124 u78 78),Z1374,Z1374⟩,⟨(R u45 Z2306 45),Z5685,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2975,(R Z7055 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3210 u128 128),(R (R Z7301 u16 16) u104 104),(R u65 Z34 65)⟩,⟨(R Z983 u87 87),Z4452,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1780,Z5252,Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z5867,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3491,Z7398,(R u65 Z233 65)⟩,⟨Z1112,(R Z4751 u78 78),Z1112,Z1112⟩,⟨Z1987,Z5392,Z1987,Z1987⟩,⟨Z2678,Z6788,Z2678,Z2678⟩⟩,⟨⟨(R Z379 u16 16),Z3758,Z7534,(R Z379 u16 16)⟩,⟨Z1243,Z4885,Z1243,Z1243⟩,⟨(R u43 Z2211 43),Z5591,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2838 u87 87),(R (R Z6945 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z618,Z4042,(R (R Z7672 u64 64) u128 128),Z618⟩,⟨(R u96 (R u92 Z1444 92) 96),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2324 109),(R (R Z5723 u29 29) u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2996,(R Z7139 u104 104),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,(R Z7321 u16 16),(R u65 Z66 65)⟩,⟨(R Z1010 u28 28),Z4512,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1847,Z5282,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R Z6286 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z273,Z3560,(R (R Z7422 u64 64) u128 128),Z273⟩,⟨Z1134,(R (R Z4773 u29 29) u93 93),Z1134,Z1134⟩,⟨(R Z2043 u104 104),Z5416,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2734,Z6822,Z2734,Z2734⟩⟩,⟨⟨(R Z405 u104 104),Z3800,Z7574,(R Z405 u104 104)⟩,⟨(R Z1305 u93 93),(R Z5064 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2233 107),Z5620,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2867,Z6974,Z2867,Z2867⟩⟩,⟨⟨(R Z697 u16 16),(R Z4176 u78 78),(R (R Z7726 u64 64) u128 128),(R Z697 u16 16)⟩,⟨(R u96 Z1558 96),(R Z5171 u78 78),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u109 Z2356 109),(R (R Z5740 u29 29) u93 93),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3044 107),Z7189,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,(R Z7340 u16 16),(R u65 Z126 65)⟩,⟨(R u92 Z1030 92),(R (R Z4540 u29 29) u93 93),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1883,Z5309,Z1883,Z1883⟩,⟨(R u113 Z2616 113),Z6462,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3637,Z7456,(R u23 Z310 23)⟩,⟨(R u23 Z1154 23),Z4809,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2061,Z5453,Z2061,Z2061⟩,⟨Z2773,(R (R Z6883 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z471 12),Z3859,Z7603,(R u12 Z471 12)⟩,⟨(R u92 Z1337 92),(R Z5084 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2250 43),Z5649,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2934 113),Z7012,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u96 Z813 96),(R (R Z4272 u29 29) u93 93),Z7791,(R u96 Z813 96)⟩,⟨(R u96 Z1653 96),(R Z5191 u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2457 u16 16),Z5795,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3105,Z7231,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3184 u64 64),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u65 Z21 65)⟩,⟨Z922,Z4352,(R (R Z7848 u64 64) u128 128),Z922⟩,⟨Z1754,Z5235,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z5846,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3454,(R Z7381 u16 16),(R Z192 u76 76)⟩,⟨Z1100,Z4684,Z1100,Z1100⟩,⟨Z1955,(R (R Z5365 u29 29) u93 93),Z1955,Z1955⟩,⟨Z2664,(R (R Z6763 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z357,Z3708,Z7497,Z357⟩,⟨(R u23 Z1208 23),(R (R Z4857 u29 29) u93 93),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2176,Z5489,Z2176,Z2176⟩,⟨(R u23 Z2807 23),(R Z6927 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u107 Z551 107),Z3886,Z7655,(R u107 Z551 107)⟩,⟨(R u92 Z1387 92),(R Z5129 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2310 45),Z5696,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2983,(R Z7066 u16 16),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3235 u64 64),(R Z7305 u16 16),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),Z4464,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1789 43),Z5257,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z5871,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3498,Z7403,Z247⟩,⟨Z1119,(R Z4756 u78 78),Z1119,Z1119⟩,⟨(R Z1991 u104 104),Z5396,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u49 Z2682 49),Z6794,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,Z3762,Z7544,Z384⟩,⟨(R u96 Z1247 96),Z4895,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u43 Z2216 43),Z5597,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2843,Z6954,Z2843,Z2843⟩⟩,⟨⟨(R u45 Z631 45),(R Z4125 u78 78),(R (R Z7681 u64 64) u128 128),(R u45 Z631 45)⟩,⟨(R u96 (R u92 Z1452 92) 96),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u96 (R u92 Z1452 92) 96),(R u96 (R u92 Z1452 92) 96)⟩,⟨(R u109 Z2328 109),(R (R Z5728 u29 29) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3002 43),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,(R (R Z7326 u16 16) u104 104),(R u65 Z70 65)⟩,⟨Z1018,(R (R Z4524 u29 29) u93 93),Z1018,Z1018⟩,⟨Z1856,Z5290,Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z286,Z3578,Z7427,Z286⟩,⟨Z1140,Z4787,Z1140,Z1140⟩,⟨Z2048,Z5434,Z2048,Z2048⟩,⟨Z2750,Z6830,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3816,Z7579,(R u65 Z434 65)⟩,⟨Z1313,(R Z5068 u78 78),Z1313,Z1313⟩,⟨(R u107 Z2238 107),Z5627,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2888 u128 128),Z6980,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4201,Z7772,(R Z748 u16 16)⟩,⟨Z1572,(R Z5177 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2361 109),(R (R Z5744 u29 29) u93 93),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7194,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3393,(R Z7346 u16 16),(R u12 Z146 12)⟩,⟨Z1034,(R (R Z4546 u29 29) u93 93),Z1034,Z1034⟩,⟨Z1887,(R (R Z5316 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2633,(R (R Z6597 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨Z328,Z3649,Z7463,Z328⟩,⟨(R u23 Z1158 23),Z4826,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2065,(R (R Z5458 u29 29) u93 93),Z2065,Z2065⟩,⟨Z2777,Z6897,Z2777,Z2777⟩⟩,⟨⟨Z478,Z3863,(R (R Z7611 u64 64) u128 128),Z478⟩,⟨(R u92 Z1345 92),(R Z5089 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2270 107),(R (R Z5654 u29 29) u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2947,(R (R Z7021 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4294,(R (R Z7796 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1659 96),(R (R Z5197 u29 29) u93 93),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R Z2483 u104 104),Z5813,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u45 Z3117 45),(R (R Z7237 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3201,(R (R Z7292 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z927,Z4368,Z927,Z927⟩,⟨Z1769,Z5240,Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z5850,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,(R (R Z7386 u16 16) u104 104),(R u1 Z200 1)⟩,⟨Z1104,Z4704,Z1104,Z1104⟩,⟨Z1964,(R (R Z5369 u29 29) u93 93),Z1964,Z1964⟩,⟨Z2668,(R Z6767 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z365,Z3715,Z7504,Z365⟩,⟨Z1217,Z4872,Z1217,Z1217⟩,⟨Z2197,Z5499,Z2197,Z2197⟩,⟨Z2819,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z558 107),Z3988,(R (R Z7659 u64 64) u128 128),(R u107 Z558 107)⟩,⟨(R u92 Z1391 92),(R Z5133 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2315 109),Z5705,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,Z7073,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3258 u128 128),(R Z7309 u16 16),(R u1 Z42 1)⟩,⟨Z993,(R (R Z4472 u29 29) u93 93),Z993,Z993⟩,⟨(R u107 Z1819 107),(R (R Z5262 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6160,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3517,Z7411,Z262⟩,⟨Z1126,(R Z4761 u78 78),Z1126,Z1126⟩,⟨(R Z1995 u104 104),Z5408,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2712 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z391,Z3767,(R (R Z7560 u64 64) u128 128),Z391⟩,⟨(R Z1275 u29 29),Z4900,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2224 43),(R (R Z5602 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2850,Z6962,Z2850,Z2850⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4142 u78 78),(R (R Z7687 u64 64) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨Z1519,(R Z5163 u78 78),Z1519,Z1519⟩,⟨(R u45 Z2332 45),(R (R Z5732 u29 29) u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3018 43),(R Z7176 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,(R Z7330 u16 16),(R u1 Z89 1)⟩,⟨Z1022,(R (R Z4530 u29 29) u93 93),Z1022,Z1022⟩,⟨Z1862,Z5298,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6318,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z296,Z3602,(R (R Z7433 u64 64) u128 128),Z296⟩,⟨Z1145,Z4794,Z1145,Z1145⟩,⟨Z2053,Z5438,Z2053,Z2053⟩,⟨Z2759,(R (R Z6855 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z449 65),Z3828,Z7584,(R u65 Z449 65)⟩,⟨Z1317,(R Z5072 u78 78),Z1317,Z1317⟩,⟨Z2242,Z5637,Z2242,Z2242⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z767,(R (R Z4212 u29 29) u93 93),(R (R Z7781 u64 64) u128 128),Z767⟩,⟨(R u23 Z1592 23),(R Z5182 u78 78),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5748 u29 29) u93 93),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7203,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3401,(R Z7350 u16 16),(R u12 Z159 12)⟩,⟨(R u23 Z1045 23),(R (R Z4550 u29 29) u93 93),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u45 Z1898 45),Z5346,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2645,(R (R Z6628 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z335,Z3656,(R (R Z7473 u64 64) u128 128),Z335⟩,⟨(R u23 Z1162 23),Z4836,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2069,(R (R Z5462 u29 29) u93 93),Z2069,Z2069⟩,⟨Z2781,Z6905,Z2781,Z2781⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3873,Z7624,(R (R Z506 u76 76) u78 78)⟩,⟨(R u92 Z1349 92),(R Z5095 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2276 107),(R (R Z5658 u29 29) u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2959,Z7031,Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4302,(R Z7821 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u92 Z1668 92) 96),Z5205,(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u49 Z2490 49),Z5819,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3139 109),(R (R Z7247 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3206 u128 128),(R Z7296 u16 16),(R u65 Z29 65)⟩,⟨Z933,(R (R Z4426 u29 29) u93 93),Z933,Z933⟩,⟨Z1775,Z5245,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z5860,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,(R Z7392 u16 16),(R u65 Z226 65)⟩,⟨Z1108,Z4715,Z1108,Z1108⟩,⟨Z1969,Z5382,Z1969,Z1969⟩,⟨Z2673,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z374 u16 16),Z3722,Z7514,(R Z374 u16 16)⟩,⟨Z1239,Z4878,Z1239,Z1239⟩,⟨Z2203,Z5507,Z2203,Z2203⟩,⟨Z2834,Z6937,Z2834,Z2834⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4007 u29 29) u93 93),(R (R Z7666 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1403,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R (R Z5719 u29 29) u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,(R Z7101 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3263,(R Z7316 u16 16),(R u65 Z62 65)⟩,⟨Z1001,Z4500,Z1001,Z1001⟩,⟨Z1837,(R (R Z5266 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6248 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z269,Z3550,(R Z7417 u104 104),Z269⟩,⟨Z1130,(R Z4767 u78 78),Z1130,Z1130⟩,⟨Z2020,Z5412,Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6813,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3793,Z7570,(R Z401 u104 104)⟩,⟨Z1296,(R Z5057 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2228 107),(R (R Z5606 u29 29) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2859,Z6969,Z2859,Z2859⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4147 u29 29) u78 78) u93 93),(R Z7706 u104 104),(R Z693 u16 16)⟩,⟨Z1539,(R Z5167 u78 78),Z1539,Z1539⟩,⟨(R u45 Z2336 45),(R (R Z5736 u29 29) u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3035 107),(R Z7183 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R Z7335 u16 16),(R u65 Z115 65)⟩,⟨(R u92 Z1026 92),(R (R Z4536 u29 29) u93 93),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1873,Z5304,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6416,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3620,Z7442,Z300⟩,⟨(R u23 Z1150 23),Z4800,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2057,Z5445,Z2057,Z2057⟩,⟨Z2769,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z463 12),Z3843,(R Z7599 u104 104),(R u12 Z463 12)⟩,⟨Z1327,(R Z5079 u78 78),Z1327,Z1327⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5643,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u113 Z2921 113),Z7005,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z775,Z4267,(R (R (R Z7786 u64 64) u104 104) u128 128),Z775⟩,⟨(R u96 Z1608 96),(R Z5187 u78 78),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5752 u29 29) u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u92 Z3093 92),Z7223,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨Z173,Z3432,(R Z7366 u16 16),Z173⟩,⟨(R Z1091 u87 87),Z4632,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),Z5351,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,Z6726,Z2650,Z2650⟩⟩,⟨⟨Z348,Z3677,Z7484,Z348⟩,⟨(R u23 Z1166 23),Z4848,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5476,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2785,(R (R Z6916 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3878,(R (R Z7631 u64 64) u128 128),(R (R Z511 u76 76) u78 78)⟩,⟨Z1353,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1353,Z1353⟩,⟨(R u45 Z2300 45),(R (R Z5662 u29 29) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2970,(R (R Z7036 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z894,Z4308,(R Z7833 u104 104),Z894⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5210,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),Z5827,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3165,Z7263,Z3165,Z3165⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3181 u64 64),Z7273,(R u1 Z18 1)⟩,⟨Z908,(R (R Z4327 u29 29) u93 93),(R (R (R Z7842 u64 64) u104 104) u128 128),Z908⟩,⟨Z1742,Z5219,Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z5835,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3439,(R Z7374 u16 16),(R Z189 u76 76)⟩,⟨Z1097,Z4666,Z1097,Z1097⟩,⟨Z1946,Z5361,Z1946,Z1946⟩,⟨Z2661,Z6745,Z2661,Z2661⟩⟩,⟨⟨Z353,Z3691,Z7492,Z353⟩,⟨(R u23 Z1204 23),(R (R Z4854 u29 29) u93 93),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5481,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2796 23),(R Z6923 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3883,(R (R Z7642 u64 64) u128 128),(R u43 (R u12 Z522 12) 43)⟩,⟨(R Z1383 u28 28),(R Z5125 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2307 45),Z5693,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2978,(R Z7056 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,Z3211,(R Z7302 u16 16),Z35⟩,⟨(R Z984 u87 87),Z4458,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1781,Z5253,Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z5868,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3493,Z7399,(R u65 Z237 65)⟩,⟨Z1113,(R Z4752 u78 78),Z1113,Z1113⟩,⟨Z1988,Z5393,Z1988,Z1988⟩,⟨Z2679,Z6789,Z2679,Z2679⟩⟩,⟨⟨Z380,Z3759,Z7535,Z380⟩,⟨(R u96 Z1244 96),Z4887,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u43 Z2212 43),Z5593,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2839 u87 87),Z6946,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u45 Z622 45),Z4044,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u45 Z622 45)⟩,⟨(R u96 (R u92 Z1446 92) 96),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨(R u109 Z2325 109),(R (R Z5724 u29 29) u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,Z7141,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3324,(R Z7323 u16 16),(R u65 Z67 65)⟩,⟨(R Z1014 u28 28),(R (R Z4518 u29 29) u93 93),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1849,Z5283,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z6288 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3570,Z7423,Z276⟩,⟨Z1137,Z4781,Z1137,Z1137⟩,⟨(R Z2044 u104 104),Z5417,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2742,Z6824,Z2742,Z2742⟩⟩,⟨⟨Z406,Z3810,Z7575,Z406⟩,⟨(R Z1306 u93 93),(R Z5065 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2234 107),Z5622,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2870,Z6975,Z2870,Z2870⟩⟩,⟨⟨Z724,(R Z4180 u78 78),(R (R Z7729 u64 64) u128 128),Z724⟩,⟨(R u96 Z1560 96),(R Z5174 u78 78),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u109 Z2357 109),(R (R Z5741 u29 29) u93 93),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3045 107),Z7190,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,(R Z7341 u16 16),(R u65 Z128 65)⟩,⟨Z1031,(R (R Z4542 u29 29) u93 93),Z1031,Z1031⟩,⟨(R Z1884 u104 104),Z5310,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2617 113),(R (R Z6489 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3639,Z7457,(R u23 Z314 23)⟩,⟨(R u23 Z1155 23),Z4810,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2062,(R (R Z5455 u29 29) u93 93),Z2062,Z2062⟩,⟨Z2774,(R Z6885 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z472 12),Z3860,(R (R Z7604 u64 64) u128 128),(R u12 Z472 12)⟩,⟨Z1338,(R Z5085 u78 78),Z1338,Z1338⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5650,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u113 Z2937 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u96 Z823 96),Z4278,Z7792,(R u96 Z823 96)⟩,⟨(R u96 Z1654 96),(R Z5192 u78 78),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5798,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3108 45),(R Z7232 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3189,(R (R Z7286 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z923,Z4356,(R (R Z7850 u64 64) u128 128),Z923⟩,⟨Z1755,(R (R Z5236 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z5847,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3455,(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z193 u76 76)⟩,⟨Z1101,Z4688,Z1101,Z1101⟩,⟨Z1956,(R (R Z5366 u29 29) u93 93),Z1956,Z1956⟩,⟨Z2665,(R Z6764 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z359,Z3710,(R (R Z7500 u64 64) u128 128),Z359⟩,⟨(R u23 Z1211 23),(R (R Z4858 u29 29) u93 93),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2177,Z5490,Z2177,Z2177⟩,⟨Z2815,(R Z6928 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z554 107),(R Z3980 u78 78),Z7656,(R u107 Z554 107)⟩,⟨(R u92 Z1388 92),(R Z5130 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2311 45),Z5697,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2984,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3236 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z989,(R (R Z4469 u29 29) u93 93),Z989,Z989⟩,⟨Z1807,(R (R Z5259 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z5872,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z249,Z3501,Z7406,Z249⟩,⟨Z1122,(R (R (R Z4757 u29 29) u78 78) u93 93),Z1122,Z1122⟩,⟨(R Z1992 u104 104),Z5401,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u49 Z2688 49),Z6795,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,Z3763,(R (R Z7545 u64 64) u128 128),Z385⟩,⟨(R Z1250 u87 87),Z4896,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2221 43),(R (R Z5599 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2844,Z6955,Z2844,Z2844⟩⟩,⟨⟨(R u45 Z633 45),(R Z4128 u78 78),Z7683,(R u45 Z633 45)⟩,⟨(R u92 Z1454 92),(R Z5157 u78 78),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨Z2329,(R (R Z5729 u29 29) u93 93),Z2329,Z2329⟩,⟨(R u43 Z3005 43),(R Z7173 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,(R Z7327 u16 16),(R u65 Z71 65)⟩,⟨Z1019,(R (R Z4526 u29 29) u93 93),Z1019,Z1019⟩,⟨Z1858,Z5291,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6300,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z3579,Z7429,Z289⟩,⟨Z1142,(R (R Z4788 u29 29) u93 93),Z1142,Z1142⟩,⟨Z2050,Z5435,Z2050,Z2050⟩,⟨Z2754,Z6834,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7580,(R u65 Z437 65)⟩,⟨Z1314,(R Z5069 u78 78),Z1314,Z1314⟩,⟨(R u107 Z2239 107),Z5631,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2889 u104 104),(R (R Z6981 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z749 u16 16),Z4203,Z7773,(R Z749 u16 16)⟩,⟨(R u23 Z1589 23),(R Z5178 u78 78),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2363 109),(R (R Z5745 u29 29) u93 93),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7198,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3394,(R (R Z7347 u16 16) u104 104),(R u12 Z150 12)⟩,⟨(R u92 Z1035 92),(R (R Z4547 u29 29) u93 93),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1888 u104 104),Z5324,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2636,(R (R Z6598 u64 64) u128 128),Z2636,Z2636⟩⟩,⟨⟨Z330,Z3652,Z7464,Z330⟩,⟨(R u23 Z1159 23),(R (R Z4827 u29 29) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2066,(R (R Z5459 u29 29) u93 93),Z2066,Z2066⟩,⟨Z2778,(R Z6901 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z484,Z3864,Z7614,Z484⟩,⟨(R u92 Z1346 92),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2271 107),(R (R Z5655 u29 29) u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2949,(R Z7023 u104 104),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4296,Z7798,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z5199,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R Z2484 u128 128),Z5814,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 Z3119 45),Z7239,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3202,(R Z7293 u16 16),(R u65 Z26 65)⟩,⟨Z930,Z4422,Z930,Z930⟩,⟨Z1771,Z5241,Z1771,Z1771⟩,⟨(R u113 Z2518 113),Z5852,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3462,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u1 Z206 1)⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨Z1965,(R (R Z5370 u29 29) u93 93),Z1965,Z1965⟩,⟨Z2669,(R Z6768 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z366,Z3716,Z7507,Z366⟩,⟨Z1220,Z4873,Z1220,Z1220⟩,⟨Z2200,Z5500,Z2200,Z2200⟩,⟨Z2821,Z6933,Z2821,Z2821⟩⟩,⟨⟨(R Z559 u76 76),Z3992,Z7662,(R Z559 u76 76)⟩,⟨(R u92 Z1394 92),(R Z5135 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2316 109),Z5706,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z7074,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3260 u128 128),(R Z7311 u16 16),(R u1 Z43 1)⟩,⟨Z995,Z4484,Z995,Z995⟩,⟨(R u107 Z1827 107),(R (R Z5263 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6234 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3531,Z7412,Z263⟩,⟨Z1127,(R Z4764 u78 78),Z1127,Z1127⟩,⟨Z2006,Z5409,Z2006,Z2006⟩,⟨(R u113 Z2713 113),Z6806,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z393,Z3771,(R (R Z7563 u64 64) u128 128),Z393⟩,⟨(R Z1276 u29 29),Z4901,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2225 43),(R (R Z5603 u29 29) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2852,Z6963,Z2852,Z2852⟩⟩,⟨⟨Z677,(R Z4144 u78 78),Z7697,Z677⟩,⟨Z1536,(R Z5164 u78 78),Z1536,Z1536⟩,⟨(R u45 Z2333 45),(R (R Z5733 u29 29) u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3028 107),(R Z7177 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u92 Z1023 92),(R (R Z4531 u29 29) u93 93),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1863,Z5300,Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3604,Z7435,(R Z297 u78 78)⟩,⟨Z1146,Z4795,Z1146,Z1146⟩,⟨Z2054,Z5440,Z2054,Z2054⟩,⟨Z2762,Z6860,Z2762,Z2762⟩⟩,⟨⟨Z455,Z3829,(R (R Z7587 u64 64) u128 128),Z455⟩,⟨Z1324,(R Z5075 u78 78),Z1324,Z1324⟩,⟨(R u43 Z2243 43),Z5638,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2893,Z7001,Z2893,Z2893⟩⟩,⟨⟨Z772,Z4236,(R Z7782 u104 104),Z772⟩,⟨(R (R Z1595 u29 29) u32 32),(R Z5184 u78 78),(R (R Z1595 u29 29) u32 32),(R (R Z1595 u29 29) u32 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5749 u29 29) u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3080,Z7206,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z160,Z3403,(R (R (R Z7352 u16 16) u64 64) u128 128),Z160⟩,⟨(R Z1067 u29 29),(R (R Z4551 u29 29) u93 93),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 Z1905 45),Z5347,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2646,(R Z6715 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z341,Z3671,Z7479,Z341⟩,⟨(R u23 Z1163 23),Z4837,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2072,(R (R Z5463 u29 29) u93 93),Z2072,Z2072⟩,⟨Z2782,Z6908,Z2782,Z2782⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3874,(R (R Z7626 u64 64) u128 128),(R (R Z507 u76 76) u78 78)⟩,⟨Z1350,(R Z5098 u78 78),Z1350,Z1350⟩,⟨(R Z2294 u76 76),(R (R Z5659 u29 29) u93 93),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2960,Z7032,Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4304,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u96 Z1675 96) u128 128),Z5206,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u49 Z2491 49),Z5821,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3143 109),Z7257,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3207 u128 128),(R Z7298 u16 16),(R u65 Z30 65)⟩,⟨Z934,(R (R Z4427 u29 29) u93 93),Z934,Z934⟩,⟨Z1777,Z5246,Z1777,Z1777⟩,⟨Z2522,Z5861,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3467,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1109,Z4716,Z1109,Z1109⟩,⟨Z1975,Z5385,Z1975,Z1975⟩,⟨Z2675,Z6779,Z2675,Z2675⟩⟩,⟨⟨(R Z375 u16 16),Z3733,(R Z7516 u104 104),(R Z375 u16 16)⟩,⟨Z1240,Z4879,Z1240,Z1240⟩,⟨Z2204,Z5508,Z2204,Z2204⟩,⟨(R Z2835 u87 87),Z6938,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z4008 u29 29) u93 93),(R Z7667 u104 104),(R (R u12 Z589 12) u28 28)⟩,⟨Z1412,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R (R Z5720 u29 29) u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,Z7109,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R Z7317 u16 16),(R u65 Z63 65)⟩,⟨Z1002,Z4504,Z1002,Z1002⟩,⟨Z1840,(R (R Z5267 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z6250 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z3553,Z7418,Z270⟩,⟨Z1131,Z4769,Z1131,Z1131⟩,⟨Z2021,Z5413,Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z6815,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3794,Z7571,(R Z402 u104 104)⟩,⟨(R Z1301 u93 93),(R Z5060 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2229 107),(R (R Z5607 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2864 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4148 u29 29) u78 78) u93 93),Z7707,(R Z694 u16 16)⟩,⟨(R (R Z1541 u29 29) u32 32),(R Z5168 u78 78),(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨(R u45 Z2337 45),(R (R Z5737 u29 29) u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3037 107),(R Z7184 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R Z7336 u16 16),(R u65 Z116 65)⟩,⟨Z1027,(R (R Z4537 u29 29) u93 93),Z1027,Z1027⟩,⟨Z1877,Z5305,Z1877,Z1877⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3632,(R (R Z7443 u64 64) u128 128),(R u23 Z303 23)⟩,⟨(R u23 Z1151 23),Z4801,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2058,Z5449,Z2058,Z2058⟩,⟨Z2770,Z6874,Z2770,Z2770⟩⟩,⟨⟨Z466,Z3847,Z7600,Z466⟩,⟨(R Z1333 u28 28),(R Z5080 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2247 43),Z5644,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2924 113),Z7007,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z776,Z4268,Z7787,Z776⟩,⟨Z1617,(R Z5188 u78 78),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5789,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u92 Z3094 92),(R (R Z7226 u64 64) u128 128),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨Z179,Z3433,(R Z7367 u16 16),Z179⟩,⟨(R Z1093 u93 93),Z4636,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1930 109),(R (R Z5352 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,(R (R Z6730 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R Z349 u87 87),Z3680,(R (R Z7485 u64 64) u128 128),(R Z349 u87 87)⟩,⟨(R u23 Z1167 23),(R (R Z4850 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5477,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2786,(R Z6917 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z512,Z3879,(R (R Z7632 u64 64) u128 128),Z512⟩,⟨Z1358,(R Z5118 u78 78),Z1358,Z1358⟩,⟨(R u45 Z2301 45),Z5672,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2971,Z7044,Z2971,Z2971⟩⟩,⟨⟨Z901,Z4310,(R (R (R Z7836 u64 64) u104 104) u128 128),Z901⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5211 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z5830,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3167,(R (R Z7264 u64 64) u128 128),Z3167,Z3167⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40610 ok40610)
