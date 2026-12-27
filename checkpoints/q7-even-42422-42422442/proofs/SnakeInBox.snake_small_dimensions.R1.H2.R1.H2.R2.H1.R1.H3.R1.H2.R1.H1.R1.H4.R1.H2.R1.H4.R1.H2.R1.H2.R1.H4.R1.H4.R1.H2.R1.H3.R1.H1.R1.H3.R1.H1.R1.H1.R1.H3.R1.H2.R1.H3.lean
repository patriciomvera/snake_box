import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29626 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3449251) (lf 1098981675117740082) (lf 155655)) (node (lf 8560118005452542083208) (lf 9297915704756752678942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436448841) (lf 950340894631034892) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 1062937482922655764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2885804043) (lf 107213658619944) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 1540179) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028053) (lf 828753601639153702) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981059645083369476) (lf 1135012667535654947) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564735) (lf 14227767354) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 129751499767816) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548160517701820) (lf 6494019616045590200356) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 303139) (lf 864790088797028380) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 1080980466318344250) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 9002803818478277361676) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506497) (lf 7231916403891613597738) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 1098981675520393272) (lf 7158066364012550996100)) (node (lf 11879669927) (lf 10603823134) (lf 11879669927) (lf 11879669927)) (node (lf 1080987069898670280) (lf 14161117196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129454063665) (lf 6567833605142233874452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 630797) (lf 1135014320561684532) (lf 630797) (lf 630797)) (node (lf 134702322573477) (lf 7379562412976084877352) (lf 134702322573477) (lf 134702322573477)) (node (lf 614427) (lf 6272523563778688778248) (lf 614427) (lf 614427)) (node (lf 8523817079) (lf 828759099197292592) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546515) (lf 131954482479180) (lf 10671546515) (lf 10671546515)) (node (lf 175926222979120) (lf 113263120072776) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925283) (lf 747685508469276684) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682161262724) (lf 105557411708956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262138234951729288) (lf 1008911876090331200) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052578913616040) (lf 936852085981970444) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 12617859114) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 116559171977244) (lf 1062953978281427006) (lf 10000375941)) (node (lf 16040583335) (lf 1134993975837933598) (lf 16040583335) (lf 16040583335)) (node (lf 8117540287063797563540) (lf 1099000915631702052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 8707691946493453205524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892706443) (lf 15033720928) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 8855446054063609479208) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 828750301493657608) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 855785095008075832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878684649324680) (lf 1135039060579942512) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 565315) (lf 136353267253326) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 846766899294666764) (lf 15638241445) (lf 15638241445)) (node (lf 3178773) (lf 1044938478649671716) (lf 3178773) (lf 3178773))) (node (node (lf 57728185999399) (lf 1135012667535654940) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 927851479636213832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 9003074034455920082956) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490139) (lf 8707691961886615994416) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 864777994370547742) (lf 107764890763326) (lf 11208417415)) (node (lf 62126769446953) (lf 1134993975838081054) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023641) (lf 116011094655026) (lf 2023641) (lf 2023641)) (node (lf 68727597867061) (lf 747687708834709540) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1225023082331226124) (lf 123158389325882) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711622825) (lf 7600923348458071916596) (lf 16711622825) (lf 16711622825)) (node (lf 1040479) (lf 846773496096096264) (lf 1040479) (lf 1040479)) (node (lf 17114816755) (lf 13154648132) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 1116979577059786780) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 139654620758136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 6789167508031340363788) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 8560081975002093977638) (lf 3162407) (lf 3162407))) (node (node (lf 101716705222823) (lf 1117005965339246620) (lf 101716705222823) (lf 101716705222823)) (node (lf 8781650092566125297806) (lf 1144046255204073548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 846773496498749454) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342697) (lf 8560226095687728234544) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8707908135768241799218) (lf 1204357)) (node (lf 15771984011) (lf 7084360459103108497438) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192777) (lf 950357387305697292) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 6493992585651732906004) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624254603) (lf 13087703092) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 8855247895680004816936) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 14966833214) (lf 16711885013) (lf 16711885013)) (node (lf 136905641074869) (lf 1098969579281874982) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283283) (lf 1144019866924638272) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705567) (lf 16912449594) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 720657313635139596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 7010528450110397169700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351843) (lf 1144013269854748700) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1080987063388209210) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 7010564465713276665868) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 846774597889441834) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 107214463729692) (lf 8707746009480191049784) (lf 2483101701)) (node (lf 12819243175) (lf 131951999451166) (lf 12819243175) (lf 12819243175)) (node (lf 679955) (lf 116009483894820) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 8560081965106489327636) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9463480452) (lf 1597498) (lf 9463480452) (lf 9463480452)) (node (lf 134702859493557) (lf 8855301938875533361192) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810643) (lf 8559919828922833928200) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 1044931881311469616) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416458903) (lf 1008919579315667022) (lf 12416458903) (lf 12416458903)) (node (lf 106115691389105) (lf 138551887888456) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 828750301762093068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 8707664933691781955620) (lf 3293443) (lf 3293443))) (node (node (lf 11342766215) (lf 116553870163996) (lf 11342766215) (lf 11342766215)) (node (lf 5302231115) (lf 1144019866924712000) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1098981672567603212) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 8707908131370195288106) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 131954482479132) (lf 13154877508) (lf 13221666949)) (node (lf 1071961176731369638) (lf 7600923336363444011038) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 729159) (lf 1004403883382341674) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 1044938477575929876) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 927828394254614662) (lf 16107044931) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023593) (lf 113261777895476) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321693) (lf 1062937482117349384) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521802424) (lf 1098979474886524984) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080612379) (lf 1144052856904466556) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 131955623329876) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 8707601870102859120652) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 8707718976887310499876) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128485) (lf 954873077803057180) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114897932) (lf 8265069196502723313736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 738678309348737038) (lf 7584194637) (lf 7584194637)) (node (lf 3408225) (lf 882808892869345328) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134925950983) (lf 1008895937332641822) (lf 8560226106682844512324) (lf 40134925950983)) (node (lf 16174686377) (lf 8265096195010743402526) (lf 16174686377) (lf 16174686377)) (node (lf 1728663) (lf 14161428530) (lf 1728663) (lf 1728663)) (node (lf 68727329169461) (lf 103365100175396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422724115) (lf 138549404860474) (lf 3422724115) (lf 3422724115)) (node (lf 11584834533905444192282) (lf 9150539922645040398388) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2089183) (lf 8707691939896383438856) (lf 2089183) (lf 2089183)) (node (lf 1711436586065756252) (lf 1062977066146562152) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613777367054) (lf 11274616860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 1080969471201902650) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 7674611223571009454092) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 8707691956389057855526) (lf 3162419) (lf 3162419))) (node (node (lf 101716705222821) (lf 1117009263874179100) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535523156041) (lf 9298276019115222040654) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 936852086116188174) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 8707908134668730171440) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 129754318340146) (lf 1204359)) (node (lf 7315267627) (lf 7822230222052832739358) (lf 7315267627) (lf 7315267627)) (node (lf 123709085573321) (lf 950363984375562252) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 7010501419716539875348) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624500363) (lf 927840490224205876) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 11274911784) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843417) (lf 1062965524495695952) (lf 1843417) (lf 1843417)) (node (lf 134705544077493) (lf 828755800662409258) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 954873085252239432) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325151) (lf 113262583201856) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 6567707499954620760076) (lf 1876163) (lf 1876163)) (node (lf 140204578889919) (lf 93469494558756) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3557105701) (lf 622620) (lf 3557105701) (lf 3557105701)) (node (lf 114912455598217) (lf 1144046255204073530) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 846777894411108364) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375433) (lf 846777896424374314) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630618117) (lf 13086703644) (lf 8781695115361749106744) (lf 4630618117)) (node (lf 16040583345) (lf 864777994169171998) (lf 16040583345) (lf 16040583345)) (node (lf 1728659) (lf 1004396186398179364) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 96766955749396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 7822320299542938452008) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 846754804398145544) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 828760198708920370) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416360585) (lf 1117009268907638868) (lf 12416360585) (lf 12416360585)) (node (lf 106115557105825) (lf 15033172044) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258181) (lf 1044923083876270092) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 7010591500505180471332) (lf 3211529) (lf 3211529))) (node (node (lf 26940786663461) (lf 138546787074076) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 9371873836529263165504) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 9002866868873060663308) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 6789203556619568693296) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617319431) (lf 810737553727979550) (lf 13960183888) (lf 2617319431)) (node (lf 1450033) (lf 9298023791147809767454) (lf 1450033) (lf 1450033)) (node (lf 974931) (lf 116011094638640) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 104463537258516) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288457225) (lf 16912769148) (lf 3288457225) (lf 3288457225)) (node (lf 12953526453) (lf 136351522422836) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 6493992579054663139336) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 114361827065936) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 86865311154204) (lf 10671579275) (lf 10671579275)) (node (lf 42336097181701) (lf 131956428636256) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 6494001588452941152268) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 9003074047650059616292) (lf 3490077) (lf 3490077))) (node (node (lf 31339370061833) (lf 113254932774940) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 8265096218100487585864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 828750301896310798) (lf 139104396091621) (lf 139104396091621)) (node (lf 3514795) (lf 1098981674983522352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004103) (lf 1116979577060089886) (lf 8707908152260916215888) (lf 13490004103)) (node (lf 1466419) (lf 9371900839435329765406) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 1098994319904112696) (lf 1630359) (lf 1630359)) (node (lf 112434676557187076642734132) (lf 1044925284241702948) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 105564055633984) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 9298167918430513791028) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348696) (lf 936852085713534984) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067245757) (lf 1099009161700474990) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627843104910) (lf 927833887449874460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 1144024264971190330) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820872) (lf 93467883945996) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 1044938478783889446) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160357) (lf 1144046255204073500) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412361) (lf 9371954912317672259668) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 738678309751390228) (lf 140203907735787) (lf 140203907735787)) (node (lf 3482023) (lf 9003074054247129382960) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 936852088934760504) (lf 1335435)) (node (lf 3288637453) (lf 9297969747952281223198) (lf 3288637453) (lf 3288637453)) (node (lf 1080987069898670280) (lf 1062926485121818636) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 90169885884436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5167489035) (lf 1080971125033140276) (lf 5167489035) (lf 5167489035)) (node (lf 101716973740197) (lf 136350717116456) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 16376291444) (lf 761931) (lf 761931)) (node (lf 9150688575524852891828) (lf 1062942981286101034) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 2080563207) (lf 1135017070347386952) (lf 2080563207) (lf 2080563207)) (node (lf 1441187619047669808) (lf 136352327729216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 8707529812508821061644) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 7010555471708161441828) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 810740302977712260) (lf 16107044892) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035209) (lf 8855337980866691924032) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 9002839847275296391180) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539273) (lf 101166478721066) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9463472261) (lf 5100560412) (lf 134152767569976) (lf 9463472261)) (node (lf 16040419495) (lf 954849988058759198) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 1004403882979688484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 8707664924895688933396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301723143) (lf 13825761358) (lf 5301723143) (lf 5301723143)) (node (lf 9002857885867424759972) (lf 8855364989270316662824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 738678308946083848) (lf 2056395) (lf 2056395)) (node (lf 113643491687329514818043960) (lf 1062947379332612146) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14564139145) (lf 1117015865977405536) (lf 14564139145) (lf 14564139145)) (node (lf 869299194305118368) (lf 17046683724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 9002839860469435924516) (lf 3408145) (lf 3408145))) (node (node (lf 31339370061863) (lf 927847081589604380) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388872717) (lf 9298239982621621616704) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 8707800028486463782924) (lf 15772246187) (lf 15772246187)) (node (lf 3539285) (lf 8781451916583824146480) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355786375) (lf 89620801339422) (lf 15839232108) (lf 13355786375)) (node (lf 532529) (lf 9150485867354883948574) (lf 532529) (lf 532529)) (node (lf 581655) (lf 11811840048) (lf 581655) (lf 581655)) (node (lf 68727597867123) (lf 8781713109969049321492) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5435924489) (lf 10939367482) (lf 5435924489) (lf 5435924489)) (node (lf 16711622837) (lf 1116991671687921716) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 846767998537875464) (lf 16980386013) (lf 16980386013)) (node (lf 8255332411) (lf 1540256) (lf 8255332411) (lf 8255332411))) (node (node (lf 1279072873654468628) (lf 927828389891653660) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377215173) (lf 136355548954736) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 8707610877302113878028) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 6789167522324991524902) (lf 3473695) (lf 3473695))) (node (node (lf 97318121824421) (lf 136347495530524) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967751) (lf 1117005965339246668) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554573168874) (lf 846766899428884494) (lf 138554573168874) (lf 138554573168874)) (node (lf 3309923) (lf 9002866888664269963312) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13490266249) (lf 1144003926154002462) (lf 129756331606096) (lf 13490266249)) (node (lf 133052988022946) (lf 9298239963929923944478) (lf 133052988022946) (lf 133052988022946)) (node (lf 6510288981) (lf 116011631607876) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 11007164452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801122323) (lf 1008913531800387648) (lf 46732801122323) (lf 46732801122323)) (node (lf 138551351550132) (lf 12885426234) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709622460577) (lf 104462731952136) (lf 123709622460577) (lf 123709622460577)) (node (lf 139104127525053) (lf 6789149506826970382372) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100813471) (lf 1134999473395925020) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 139646433067066) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 7010555458514021908492) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375425) (lf 6567833617236861780010) (lf 3375425) (lf 3375425))) (node (node (lf 128104984289417) (lf 92369580261406) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510223439) (lf 9372081013107238862932) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 801728704534691860) (lf 16175194343) (lf 16175194343)) (node (lf 3309941) (lf 7674674294856513683506) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 12617924658) (lf 77978150488493595035746308)) (node (lf 8560118009301034123400) (lf 9371702681051725103134) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62128917192781) (lf 87970326142988) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 1098966279941685268) (lf 17114718443) (lf 17114718443))) (node (node (lf 9597722763) (lf 1080971124227833896) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 810740297004122152) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901705) (lf 1728700) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028021) (lf 103365234393126) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 83418980840616371454885892) (lf 1135012667535679552) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738356244511) (lf 15033172026) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976446263456) (lf 720654015100207116) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139544861982818492) (lf 6567806592340562624548) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 319523) (lf 927840484519739420) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1117009263874179130) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 96766418878476) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 8707655929791062081578) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3506559) (lf 12617973816) (lf 1089541)) (node (lf 12819243179) (lf 113260301500446) (lf 12819243179) (lf 12819243179)) (node (lf 131956429430984) (lf 116011094409236) (lf 131956429430984) (lf 131956429430984)) (node (lf 13577312605488510992432) (lf 6789194534027151147028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5167620109) (lf 475171) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573461) (lf 864783492532666408) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007643) (lf 6493884492663606050824) (lf 1007643) (lf 1007643)) (node (lf 16712130803) (lf 103365905481776) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671546503) (lf 136352529055820) (lf 10671546503) (lf 10671546503)) (node (lf 106115691421881) (lf 123158724870216) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990851) (lf 765699906978791436) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 6789203550022498926628) (lf 3187075) (lf 3187075))) (node (node (lf 10847144904496058220550) (lf 109955995090972) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769480) (lf 1080969471202000960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1044938477039058956) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 104465013653546) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 12752224318) (lf 11074117765)) (node (lf 16040386703) (lf 1144001175226892318) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834406036) (lf 14161313828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 9002839851673342902292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671480967) (lf 15033983072) (lf 10671480967) (lf 10671480967)) (node (lf 35737953542185) (lf 12080070708) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 103364831543304) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 936849888300892216) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878685320429704) (lf 1144046259834699888) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 614467) (lf 138552290541646) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 7010501415318493364236) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 1062952877159186468) (lf 3195157) (lf 3195157))) (node (node (lf 57727112241161) (lf 1144019866924613660) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 1008916274136842312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501035) (lf 129751768203276) (lf 8389501035) (lf 8389501035)) (node (lf 3539291) (lf 8781478938181588418608) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 900827138461597726) (lf 114361960628286) (lf 13356032135)) (node (lf 7583703081) (lf 1144001175227039774) (lf 7583703081) (lf 7583703081)) (node (lf 1777815) (lf 1062965522482430002) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 765702107344224292) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1225023082331226120) (lf 131952334995514) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1116998273120764072) (lf 8855301945472603127860) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778271) (lf 96766150443016) (lf 778271) (lf 778271)) (node (lf 17114816747) (lf 1044949473497514064) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960965571011592206) (lf 1134993975837704220) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 139654889193596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 846770197829599244) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 96768163708966) (lf 3211559) (lf 3211559))) (node (node (lf 97318121824393) (lf 1135020364117164060) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125265038) (lf 1144050653250650188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574823) (lf 96766553096206) (lf 69826572574823) (lf 69826572574823)) (node (lf 3309933) (lf 8707800048277673082928) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 8781695112063214223410) (lf 1335429)) (node (lf 128654337392778) (lf 7379508364282998194206) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223433) (lf 950360685840629772) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017742) (lf 6567779561946705330196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403045515) (lf 864790088797028387) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 9297969753449839362088) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777877) (lf 950373883738456132) (lf 1777877) (lf 1777877)) (node (lf 139104664461525) (lf 11141382182) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925125) (lf 109956263641123) (lf 12147925125) (lf 12147925125)) (node (lf 12953575583) (lf 17046683706) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 6051198665889813790732) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 7674611236765148987428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368227) (lf 475164) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 1117015860944044090) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 8707664920497642422284) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 7010564482205951082538) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 1335324) (lf 9002947957855609290808) (lf 4630585349)) (node (lf 11879637135) (lf 136350046027806) (lf 11879637135) (lf 11879637135)) (node (lf 1745107) (lf 122606553661476) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 8707655917696434176020) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1155210) (lf 12885426211) (lf 1155210) (lf 1155210)) (node (lf 101716973625493) (lf 9150449844055423057960) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810635) (lf 8707493781512778776584) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 1062946279820984368) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416376969) (lf 1008922875703066708) (lf 12416376969) (lf 12416376969)) (node (lf 106115691389089) (lf 139651399532616) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 103364831576076) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9002812838871671652388) (lf 3318163) (lf 3318163))) (node (node (lf 15503532199) (lf 123151745237020) (lf 15503532199) (lf 15503532199)) (node (lf 5167996939) (lf 8855365002464456196160) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 12617613324) (lf 16846266603) (lf 16846266603)) (node (lf 3457359) (lf 9003074050948594499626) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 136352529055772) (lf 1062963873886077008) (lf 13221798021)) (node (lf 1071953479747289230) (lf 7822284265248361283614) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 974937) (lf 1004407181917274154) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 1062952876085444628) (lf 7852679219) (lf 7852679219))) (node (node (lf 1006739465) (lf 16107724912) (lf 1006739465) (lf 1006739465)) (node (lf 1405158271937314856) (lf 116560312827956) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6241820749) (lf 1098966279136378888) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 12349341752) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3959660571) (lf 756691601501437980) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 104464611000356) (lf 3391773) (lf 3391773))) (node (node (lf 31338833158153) (lf 1117002666804314140) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 8855365006862502707272) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 747685508603494414) (lf 8389501005) (lf 8389501005)) (node (lf 3440993) (lf 936852088397889584) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899282953) (lf 1008913529518686238) (lf 114362363281476) (lf 4899282953)) (node (lf 16174817457) (lf 8855392005370522796062) (lf 16174817457) (lf 16174817457)) (node (lf 2023647) (lf 14966734898) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 855774099891798052) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094675) (lf 139648916504634) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 9371900851529957670964) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826975) (lf 101164197019656) (lf 1826975) (lf 1826975)) (node (lf 1711436586065690716) (lf 15570567272) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 105014166282395) (lf 864783491727163420) (lf 105014166282395) (lf 105014166282395)) (node (lf 4899528711) (lf 109956263641146) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642313) (lf 8560054939110678544396) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 101166210285606) (lf 3309875) (lf 3309875))) (node (node (lf 97318121808009) (lf 1135023662652096540) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412365) (lf 8855446078252865290324) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834702) (lf 1062952875682791438) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3342703) (lf 8781695110963702595632) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 134152364916786) (lf 1335431)) (node (lf 2885984269) (lf 8264952079822667284510) (lf 2885984269) (lf 2885984269)) (node (lf 132505178595529) (lf 1004407179904008204) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 7231862348601457147924) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7453250302387237781643) (lf 954870335466537012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 116559507521576) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885001) (lf 13959323728) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513108) (lf 103365502828586) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087049461892) (lf 1008916280780783688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139650863194270) (lf 116561118134336) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876131) (lf 6789068428839538032652) (lf 1876131) (lf 1876131)) (node (lf 140204578824383) (lf 6567833613938326896676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274414891845003001860) (lf 13825064988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 1135043453861691450) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 7231952416195958210572) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408201) (lf 7231952432688632627242) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483200005) (lf 107215269134364) (lf 8781713129760258621496) (lf 2483200005)) (node (lf 16040468623) (lf 900806791725006878) (lf 16040468623) (lf 16040468623)) (node (lf 1744981) (lf 950357388916310052) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 6789203541226405904404) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080497675) (lf 13423370312) (lf 2080497675) (lf 2080497675)) (node (lf 134702859460757) (lf 9150485872852442087464) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 78074452492296) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 103366039699506) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139157) (lf 1135023667417153620) (lf 14564139157) (lf 14564139157)) (node (lf 106115288670369) (lf 16107044940) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258149) (lf 1062937482385784844) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 7674674287159932289060) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174565) (lf 139646432919580) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 9150539929242110165056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 104463000387596) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 7010564485504485965872) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 878300893987373086) (lf 1099005865044639848) (lf 2617368583)) (node (lf 4362477609) (lf 9371810767442782191646) (lf 4362477609) (lf 4362477609)) (node (lf 679959) (lf 950363986791481392) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 114359142055956) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435940873) (lf 16913031292) (lf 5435940873) (lf 5435940873)) (node (lf 136902151184565) (lf 138550545711156) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241755165) (lf 846766899026231304) (lf 6241755165) (lf 6241755165)) (node (lf 8523849851) (lf 127555966599272) (lf 8523849851) (lf 8523849851))) (node (node (lf 86871821664394) (lf 864777994168942620) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 136354475212896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 6789149493632830849036) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 129753378816036) (lf 3522845) (lf 3522845))) (node (node (lf 57728186064937) (lf 116553870311452) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 8855446071655795523656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416036) (lf 103364831592462) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539297) (lf 12617908272) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110512261111943) (lf 1116999920575774750) (lf 8781695128555888640080) (lf 110512261111943)) (node (lf 11289668610479358230546) (lf 8855446048566051340318) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 2023575) (lf 14161477688) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 1062939682751217700) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 107215269232704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 9150666023434607001652) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457348688) (lf 1044938476770623496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105067180221) (lf 15973220462) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627843072142) (lf 954855485616750620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 113254932774970) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 6567833600744187363340) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391803) (lf 1098981674312433702) (lf 3391803) (lf 3391803))) (node (node (lf 128104447385737) (lf 1144050653250650140) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434569) (lf 9298239993616737894484) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 747685509006147604) (lf 132507192090831) (lf 132507192090831)) (node (lf 3506545) (lf 129754184122416) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1044938479991849016) (lf 1597579)) (node (lf 7315267621) (lf 10603675678) (lf 7315267621) (lf 7315267621)) (node (lf 123159329751240) (lf 1062965519932293132) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722695761) (lf 846767999343181844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946263557) (lf 1116991674574110772) (lf 1946263557) (lf 1946263557)) (node (lf 103915996995749) (lf 138549740404776) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007709) (lf 16376389748) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 1098971778305130538) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237139) (lf 1144024269602144328) (lf 1237139) (lf 1237139)) (node (lf 175926223028280) (lf 138551351017536) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 9002677717688710758412) (lf 1892515) (lf 1892515)) (node (lf 1148555359906676926) (lf 8560081973902582349860) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026919682362613922) (lf 16643981340) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8560262142083443769540) (lf 9150485886046581620800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 101164465455116) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 855787294702420010) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 10939367452) (lf 882809993186279486) (lf 10000343173)) (node (lf 12819193999) (lf 1008893184392511518) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632852) (lf 950363985986175012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 9002812830075578630164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5301854223) (lf 13826023502) (lf 5301854223) (lf 5301854223)) (node (lf 9002857885867424759956) (lf 8265096200508301541416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 747685508200841224) (lf 1663131) (lf 1663131)) (node (lf 13872496543862660726840) (lf 1098976176351641650) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 828750302433935496) (lf 1144037463741677664) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 869299194305052832) (lf 116562057658446) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906709733) (lf 6493992581253686394892) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 101166076067876) (lf 3457297) (lf 3457297))) (node (node (lf 26940786663433) (lf 954868679756480540) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 9372026958916594040896) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 114358605185036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 9002812845468741419056) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134610055) (lf 107212987383838) (lf 15973449838) (lf 10134610055)) (node (lf 7583834161) (lf 9298059819944828796958) (lf 7583834161) (lf 7583834161)) (node (lf 974871) (lf 14161412144) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 9003074038853966594068) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5436219405) (lf 13086851130) (lf 5436219405) (lf 5436219405)) (node (lf 12953526441) (lf 1144013269854797876) (lf 12953526441) (lf 12953526441)) (node (lf 16980353237) (lf 91268592222216) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 1098982773421408318) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279072873654468620) (lf 954849988058529820) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111478853765) (lf 138554572243056) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 8707628905994274553894) (lf 3490079) (lf 3490079))) (node (node (lf 101716168335525) (lf 138546787221532) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967695) (lf 1144027563506122828) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554371817700) (lf 6789167509130851991566) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178857) (lf 104465416306736) (lf 3178857) (lf 3178857)))) (node (node (node (lf 900812293645844612) (lf 1144021518340046878) (lf 8781713156148537688168) (lf 900812293645844612)) (node (lf 1089970077883973778) (lf 9298275992726942973982) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385289) (lf 127557510332520) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 765703206855852070) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190509573) (lf 1080969474624847936) (lf 46731190509573) (lf 46731190509573)) (node (lf 16913006781) (lf 13422362682) (lf 16913006781) (lf 16913006781)) (node (lf 1013431976714764496) (lf 7674728314962298044424) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703836) (lf 846768000416923684) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123708011454623) (lf 1144006672784883740) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 1117005965339246650) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 7231916387398939181068) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408193) (lf 6789194546121779052586) (lf 3408193) (lf 3408193))) (node (node (lf 128105521160329) (lf 756691602709479454) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965263) (lf 9372081028500401651824) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 828750302298963988) (lf 140203907735759) (lf 140203907735759)) (node (lf 3375481) (lf 8707691962986127622194) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 1106053) (lf 3506553) (lf 8707718984583891894322) (lf 1106053)) (node (lf 8560118009301034107016) (lf 98966650126366) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6510223437) (lf 116009215295500) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452495) (lf 10738630676) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403029131) (lf 1144021519011135528) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 7822230227550390878248) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272277) (lf 1827004) (lf 15101272277) (lf 15101272277)) (node (lf 136905641205973) (lf 1044926383753330726) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12147925139) (lf 1135014321366990912) (lf 12147925139) (lf 12147925139)) (node (lf 69823350956091) (lf 16107044922) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 846754804666581004) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 6789167521225479897124) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 1116991671687872540) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 1135023662652096570) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 6789203536828359393292) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 9002803834970951778346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3539327) (lf 104465953177656) (lf 872488965)) (node (lf 11879669903) (lf 116558836432926) (lf 11879669903) (lf 11879669903)) (node (lf 696403) (lf 1062965520469164052) (lf 696403) (lf 696403)) (node (lf 111225344864161882050265136) (lf 846773496901402644) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9463480452) (lf 1335354) (lf 9463480452) (lf 9463480452)) (node (lf 103916265447589) (lf 7822284270745919422504) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608356753915930) (lf 6789032397843495747592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114800375) (lf 882802294725836848) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805764245) (lf 138551552344140) (lf 10805764245) (lf 10805764245)) (node (lf 106115691421873) (lf 131954818023496) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990819) (lf 792721504743063564) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 846774597486788644) (lf 3195139) (lf 3195139))) (node (node (lf 10847144904496058220550) (lf 5100748828) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 1116998268757835840) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1062952875548573708) (lf 7315742763) (lf 7315742763)) (node (lf 3490125) (lf 8707746001783609655338) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 123158389325852) (lf 1044942878306795588) (lf 13221601413)) (node (lf 16040583311) (lf 7379562407478526738462) (lf 16040583311) (lf 16040583311)) (node (lf 9002984002601856041108) (lf 14966620196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8892402629997261095088) (lf 101165002326036) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 113810124955783) (lf 16107044899) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023605) (lf 105565196386356) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321741) (lf 936836692550746120) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 1044936279357980728) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972878685320413320) (lf 1135043458626453624) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1614019) (lf 139651802185806) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 7231862344203410636812) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 1098981674178215972) (lf 3277077) (lf 3277077))) (node (node (lf 31339370061861) (lf 109956263641116) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947084) (lf 1080973869248512072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 134149814779916) (lf 68727060930637) (lf 68727060930637)) (node (lf 3318163) (lf 9002839867066505691184) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 954852741804097566) (lf 129755123646526) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 9150512888952648220702) (lf 7583834161) (lf 7583834161)) (node (lf 1728711) (lf 1098994319501459506) (lf 1728711) (lf 1728711)) (node (lf 66528305913909) (lf 792723705108496420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1225023082331209736) (lf 136350381572154) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 34638576115755) (lf 900818886621462580) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 846774595607740424) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 1071971071261786192) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 1144001175226662940) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 105558217064506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 7010528436916257636364) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 846777896155938854) (lf 3227943) (lf 3227943))) (node (node (lf 128105521160359) (lf 1144027563506122780) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 846777894545326094) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162479) (lf 8781587024572645507120) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 8781713126461723738162) (lf 1597573)) (node (lf 3288686629) (lf 810734799445983262) (lf 3288686629) (lf 3288686629)) (node (lf 7583965257) (lf 1004403881369075724) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 6789140490831622602772) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 864790088998453300) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 11274764328) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272265) (lf 1062965523690389572) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461493) (lf 792727003643379754) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 109964249628744) (lf 14295408773) (lf 14295408773)) (node (lf 17114341567) (lf 109964048269376) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 6272559594774731063308) (lf 1925349) (lf 1925349)) (node (lf 14093884494345342271550) (lf 8707628904894762926116) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1400995) (lf 12885426204) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 1117024657037197370) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 9002812825677532119052) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 8707664936990316838954) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 1597468) (lf 114361557975096) (lf 1409392645)) (node (lf 16040468647) (lf 138549069316126) (lf 16040468647) (lf 16040468647)) (node (lf 1728707) (lf 14161510560) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 8781442893991406600212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9463480452) (lf 12886237248) (lf 9463480452) (lf 9463480452)) (node (lf 134702591025317) (lf 9298023796645367906344) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 76974940848136) (lf 2056413) (lf 2056413)) (node (lf 1144050661371822310) (lf 1098975076840013872) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10805747849) (lf 1008922877850550356) (lf 10805747849) (lf 10805747849)) (node (lf 106115557171377) (lf 13825065036) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 882793497290637324) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 97867541135396) (lf 3326211) (lf 3326211))) (node (node (lf 1035920284480454790) (lf 131948912001052) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99740291179273090748661770) (lf 9150512907644345892928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 7231979437793722482700) (lf 15906726091) (lf 15906726091)) (node (lf 3539279) (lf 129753781469226) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7231862348606289805445) (lf 138551552344092) (lf 1071971073140834384) (lf 7231862348606289805445)) (node (lf 1071961176731336846) (lf 8855301933377975222302) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 729111) (lf 14161362986) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 1098981673104474132) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288457229) (lf 16644333688) (lf 3288457229) (lf 3288457229)) (node (lf 1405189058262892584) (lf 123157382692916) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8389369941) (lf 10738532360) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 104466222415934) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3959676955) (lf 810734797835190300) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 8707800041680603316260) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999397) (lf 1135017065582231580) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 9150512912042392404040) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 765699907113009166) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473761) (lf 1044938479454978096) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205152082650513412) (lf 1080971123556745246) (lf 127556503011396) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 9150539910550412492830) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826967) (lf 116011094704184) (lf 1826967) (lf 1826967)) (node (lf 112434528969722038816768052) (lf 882795697656070180) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 139651063988282) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8855446060660679245876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 855787292420718600) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 1099008062188847212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191075032088930599054) (lf 900812289282998300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 954873077803057210) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 8707628891700623392780) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506485) (lf 855787294433984550) (lf 3506485) (lf 3506485))) (node (node (lf 128104984289445) (lf 1144030862041055260) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843434573) (lf 9150593983432754987092) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573222) (lf 12617629710) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3375473) (lf 127555160834096) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 855787295641944120) (lf 1597575)) (node (lf 7315218469) (lf 8855247890182446678046) (lf 7315218469) (lf 7315218469)) (node (lf 132506252353743) (lf 950367282910494732) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 8707601874500905631764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 1008913530995081268) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 123156577386536) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777865) (lf 1099008065611399276) (lf 1777865) (lf 1777865)) (node (lf 9298276040563618513076) (lf 882798996190953514) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 846758103201513484) (lf 1925351) (lf 1925351)) (node (lf 140204310388927) (lf 6789194542823244169252) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125906229469349) (lf 14227767324) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595131529) (lf 1144050653250650170) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 8560117989505461846028) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424585) (lf 8560118005998136262698) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 109962102112284) (lf 9003074058645175894072) (lf 4630683653)) (node (lf 12819194023) (lf 86866519343134) (lf 12819194023) (lf 12819194023)) (node (lf 64327135043605) (lf 1004400584444756004) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 846774596413046804) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5301723147) (lf 1335372) (lf 5301723147) (lf 5301723147)) (node (lf 134702322458773) (lf 1080956277062467624) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 720657313366704136) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 855781796473192498) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458889) (lf 1144030866671910996) (lf 12416458889) (lf 12416458889)) (node (lf 7121298999747529801888) (lf 16643981388) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852630117) (lf 1098966279404814348) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 8560118002699601379364) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 900825483422728220) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 9298113881832055013440) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 8707745985290935238668) (lf 16040943787) (lf 16040943787)) (node (lf 3473749) (lf 8560090987698906873904) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 15570796648) (lf 9597689991)) (node (lf 401449) (lf 900806791993557022) (lf 401449) (lf 401449)) (node (lf 778263) (lf 1004407182319927344) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 8707908119275567382548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5436219407) (lf 17046986878) (lf 5436219407) (lf 5436219407)) (node (lf 12416622761) (lf 139650057355316) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885)) (node (lf 8389615675) (lf 129754989854828) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279038238836817932) (lf 900806791724777500) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 138553498501216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 846767998806310924) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 134151425392676) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128457) (lf 123151745384476) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 1008919572671742028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 1098966279539032078) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195235) (lf 7231979457584931782704) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11342520453) (lf 1134996726899245086) (lf 127557308317776) (lf 11342520453)) (node (lf 11289920812058490978322) (lf 9150593953745941037086) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798002143725928598) (lf 14966784056) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320661) (lf 1071946882005975076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 927847087293972544) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 9298239976024551850036) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457315920) (lf 1098981672299167752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527037) (lf 16375873652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140077751713934) (lf 1080956277062172700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 123151745384506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 6789194529629104635916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506491) (lf 12617826342) (lf 3506491) (lf 3506491))) (node (node (lf 101716705222793) (lf 1144052852273938460) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465225) (lf 9372026969911710318676) (lf 5436465225) (lf 5436465225)) (node (lf 16175194347) (lf 765699907515662356) (lf 16175194347) (lf 16175194347)) (node (lf 3195253) (lf 134152230699056) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1062952878501363768) (lf 1335443)) (node (lf 7315267597) (lf 105563719991326) (lf 7315267597) (lf 7315267597)) (node (lf 131955422773448) (lf 1098994316951322636) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695729) (lf 6494019607249497178132) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 237581) (lf 1116999922052169780) (lf 237581) (lf 237581)) (node (lf 134702859460787) (lf 139649252048936) (lf 134702859460787) (lf 134702859460787)) (node (lf 761883) (lf 720652915320127496) (lf 761883) (lf 761883)) (node (lf 9298276040562678857908) (lf 11409817642) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302679) (lf 113262784528460) (lf 1302679) (lf 1302679)) (node (lf 175926223028272) (lf 139650862661696) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891)) (node (lf 1148553160883421374) (lf 8707655926492527198244) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1026913085091496068) (lf 16912449564) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7969930299079227113608) (lf 9298059838636526469184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 855787292689154060) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293515) (lf 936852087995236394) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074084997) (lf 13086851100) (lf 936853188714823742) (lf 11074084997)) (node (lf 16040583339) (lf 1080950779504181278) (lf 16040583339) (lf 16040583339)) (node (lf 134704470204565) (lf 1004407181514620964) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 97866467393556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671480971) (lf 14228414548) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 8855392010868080934952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056347) (lf 765699906710355976) (lf 2056347) (lf 2056347)) (node (lf 13872496542763149099064) (lf 11946688562) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 972865490509791368) (lf 1117024659922944112) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869299194036617376) (lf 123159127523406) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443580645) (lf 6567779557548658819084) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 855787294299766820) (lf 3490065) (lf 3490065))) (node (node (lf 57727649128487) (lf 1080969471201902620) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 9372062987713613070400) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 97868346441776) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 864777994168983582) (lf 16376103028) (lf 11208351879)) (node (lf 925745) (lf 9371846796239801221150) (lf 925745) (lf 925745)) (node (lf 1777875) (lf 14966718512) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 129752305074196) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5436219401) (lf 116559171977274) (lf 5436219401) (lf 5436219401)) (node (lf 136902151184553) (lf 7379562419573154644020) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 6789167505832317108232) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 12751994942) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164980977407000588) (lf 1008893184392282140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404162) (lf 139654083887216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 6494019602851450667020) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 6789194543922755797030) (lf 3522847) (lf 3522847))) (node (node (lf 92919941079177) (lf 139646433067036) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 1080987063388209228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554573168868) (lf 846770197963816974) (lf 138554573168868) (lf 138554573168868)) (node (lf 3211625) (lf 8707746005082144538672) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1006739467) (lf 810740302842593320) (lf 134155988795496) (lf 1006739467)) (node (lf 1089970077883973778) (lf 9372062969021915398174) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120901717) (lf 129756533588076) (lf 8120901717) (lf 8120901717)) (node (lf 134706483601589) (lf 792724804620124198) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801187861) (lf 1080971125838446656) (lf 46732801187861) (lf 46732801187861)) (node (lf 16912982196) (lf 622650) (lf 16912982196) (lf 16912982196)) (node (lf 8302034753247350751392) (lf 107761266884616) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548161054703804) (lf 8560036937906308562980) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15101075617) (lf 12080021532) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 1144027563506122810) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 8560081960708442816524) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 846773498377797674) (lf 3440961) (lf 3440961))) (node (node (lf 6789194545579406164104) (lf 7084306415907579953182) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750395977) (lf 950360685572194312) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 103364831641620) (lf 17114734831) (lf 17114734831)) (node (lf 3408249) (lf 9002839868166017318962) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 104465550524466) (lf 1138821)) (node (lf 1400875) (lf 810734798238023710) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 122606285062156) (lf 7583965261) (lf 7583965261)) (node (lf 17114718439) (lf 6272631656766815633428) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 12080930868) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 8264952085320225423400) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368585) (lf 14161526846) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205941) (lf 1062940782262845478) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295408787) (lf 1144019866924613667) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956063) (lf 16643981370) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 78074720927756) (lf 942183) (lf 942183)) (node (lf 14093884496544902529118) (lf 846770199440212004) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 417827) (lf 1135006070465789980) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 1144030862041055290) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 846774595876175884) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 96768432144426) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 107212987154460) (lf 7674728341350577111096) (lf 1409359877)) (node (lf 16040468651) (lf 123155906297886) (lf 16040468651) (lf 16040468651)) (node (lf 942163) (lf 14161182740) (lf 942163) (lf 942163)) (node (lf 13577312605488510795824) (lf 7010555462912068419604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9463480452) (lf 548922) (lf 9463480452) (lf 9463480452)) (node (lf 103916265447573) (lf 8265006128515753967656) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827037) (lf 846753704886501384) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 936845490254381104) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 139651063988300) (lf 12416376981) (lf 12416376981)) (node (lf 106115691421857) (lf 136352864600136) (lf 106115691421857) (lf 106115691421857)) (node (lf 1597603) (lf 801728703997820940) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 7010564478907416199204) (lf 3252619) (lf 3252619))) (node (node (lf 1324114368157466630) (lf 113254932627484) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663051) (lf 1135012667535753280) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1071960074803331084) (lf 7449960491) (lf 7449960491)) (node (lf 3359055) (lf 8707800044979138199594) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074183301) (lf 131952334995484) (lf 1062957276816310340) (lf 11074183301)) (node (lf 855780697633505422) (lf 864777994974527518) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9003002017000365523092) (lf 116011094556710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 936852086518841364) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13892837519) (lf 16107462768) (lf 13892837519) (lf 13892837519)) (node (lf 66524279119913) (lf 12080218164) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389402717) (lf 1044923083607834632) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 1062950677867495480) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 1144050657881211000) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 7674584201973245181964) (lf 15906676901) (lf 15906676901)) (node (lf 3293461) (lf 12617809956) (lf 3293461) (lf 3293461))) (node (node (lf 26940786647049) (lf 927851479636181020) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 1144024264971223112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 720657313769357326) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 101166881374256) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 134153170223166) (lf 1122313)) (node (lf 12953460905) (lf 9371873817837565493278) (lf 12953460905) (lf 12953460905)) (node (lf 2023635) (lf 1099000916571226162) (lf 2023635) (lf 2023635)) (node (lf 68727329300565) (lf 828752502127525924) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1543675923) (lf 136352529055802) (lf 1543675923) (lf 1543675923)) (node (lf 67624193450035) (lf 8855337974269622157364) (lf 67624193450035) (lf 67624193450035)) (node (lf 1827023) (lf 846777894142672904) (lf 1827023) (lf 1827023)) (node (lf 1711436586065756268) (lf 13959954512) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960982613777399822) (lf 810740295393411100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 927847081589604410) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 7231889365801174908940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 8560118003799113007142) (lf 3326247) (lf 3326247))) (node (node (lf 128104447402121) (lf 1008922871206674460) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 9298239990318203011150) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 855787292823371790) (lf 69826438324303) (lf 69826438324303)) (node (lf 3244399) (lf 114361021104176) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 9003074055346641010738) (lf 1138823)) (node (lf 3288686605) (lf 7600869293167915466782) (lf 3288686605) (lf 3288686605)) (node (lf 7584096337) (lf 116011094343692) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 846766899831537684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 98966985867316) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950553) (lf 14161576004) (lf 16711950553) (lf 16711950553)) (node (lf 139104664330421) (lf 801734202898137130) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 927851487487967304) (lf 14295670933) (lf 14295670933)) (node (lf 140200686117023) (lf 12885524544) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 6493920523659648335884) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 9002776810074652622884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1466531) (lf 13422362652) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 1135039055815114810) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 97865930522636) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342661) (lf 97867943788586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 10939219996) (lf 8707908139066776682552) (lf 2483134469)) (node (lf 12819243151) (lf 139648580960286) (lf 12819243151) (lf 12819243151)) (node (lf 1990867) (lf 1310803) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 9002803822876323872788) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155204) (lf 12885450816) (lf 1155204) (lf 1155204)) (node (lf 103915996881045) (lf 7600959370658021179432) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 720654014831771656) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 11812470832) (lf 2039929) (lf 2039929))) (node (node (lf 12416458901) (lf 1080980471888609364) (lf 12416458901) (lf 12416458901)) (node (lf 106115557171361) (lf 14227767372) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852597349) (lf 936836692819181580) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 846777896021721124) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 136347495383068) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 9298086860234290741312) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 8707718963693170966540) (lf 15906726059) (lf 15906726059)) (node (lf 3375445) (lf 134151828045866) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006706695) (lf 139651063988252) (lf 1098992670905106512) (lf 1006706695)) (node (lf 1071961176328683662) (lf 9150449838557864919070) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 680007) (lf 950360688256548912) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 12617678868) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435940877) (lf 16644595832) (lf 5435940877) (lf 5435940877)) (node (lf 106115288703145) (lf 131953475846196) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (node (lf 1121530463204868280) (lf 107764757299268) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10671579283) (lf 10603446300) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 139652204838996) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041038983332) (lf 6272640659568023879692) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473693) (lf 114360215797796) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 1144024264971190300) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 9371873840927309676616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 792721504877281294) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490145) (lf 1062952877964492848) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11342520455) (lf 1116979577059827742) (lf 134153572876356) (lf 11342520455)) (node (lf 131954281685160) (lf 9298113863140357341214) (lf 131954281685160) (lf 131954281685160)) (node (lf 2023623) (lf 1062965522885083192) (lf 2023623) (lf 2023623)) (node (lf 112434676543674628493180980) (lf 936838893184614436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 9150593965840568942644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517712) (lf 882808890184990728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436585663037532) (lf 15839002732) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8191210140627843104918) (lf 92364077334556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 1008916274136809530) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 9002776796880513089548) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178809) (lf 936852087726800934) (lf 3178809) (lf 3178809))) (node (node (lf 101716168319113) (lf 1135039055815114780) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465229) (lf 9298167936022699835476) (lf 5436465229) (lf 5436465229)) (node (lf 13503521126143666995278) (lf 104463134605326) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3457393) (lf 8781713125362212110384) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 882808893406216248) (lf 1204363)) (node (lf 7315218445) (lf 9150395795362336374814) (lf 7315218445) (lf 7315218445)) (node (lf 132506252353737) (lf 950373879980359692) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 9002749779680795328532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946263563) (lf 1080962877555081268) (lf 1946263563) (lf 1946263563)) (node (lf 11363716797751741415444) (lf 131952670539816) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2040025) (lf 15839420524) (lf 2040025) (lf 2040025)) (node (lf 9298276040563618382004) (lf 1044928582776586282) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 2080563219) (lf 1117002671837872200) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047669808) (lf 131954281152576) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 7231790286609372577804) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 846773497975144484) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229436549) (lf 15033171996) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668971721) (lf 900825483691229248) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835670185) (lf 8707691942095406694412) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490121) (lf 8707691958588081111082) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630814725) (lf 109964249595932) (lf 129754720993336) (lf 4630814725)) (node (lf 11476983951) (lf 927828389891883038) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 950360687451242532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 7010564470111323176980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080497671) (lf 1597516) (lf 2080497671) (lf 2080497671)) (node (lf 6936804533563976614036) (lf 1116985074618302504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 846758102933078024) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 936846589766008882) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139169) (lf 1080987068958376032) (lf 14564139169) (lf 14564139169)) (node (lf 869299194305118384) (lf 16912449612) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 10738565132) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 8707691955289546227748) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241189) (lf 105558217064476) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 107761535320076) (lf 16846250155) (lf 16846250155)) (node (lf 3490133) (lf 8707664940288851722288) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 1099008064067895404) (lf 11208302727)) (node (lf 7583703081) (lf 7600959365160463040542) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 1098994319367241776) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 8781695095570539806740) (lf 2007157) (lf 2007157))) (node (node (lf 3288440841) (lf 17047249022) (lf 3288440841) (lf 3288440841)) (node (lf 136901614280873) (lf 1008905279020417076) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 134153036365940) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164980977407000588) (lf 86866519113756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 139653010145376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 8560036924712169029644) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 6494019617145101828134) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999369) (lf 131948912148508) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 1080977167783411788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957302051044) (lf 6493992582353198022670) (lf 131957302051044) (lf 131957302051044)) (node (lf 3228003) (lf 8707718983484380266544) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13490004101) (lf 1135014319085289502) (lf 8781713142954398154832) (lf 13490004101)) (node (lf 98968060313746) (lf 9298167906335885885470) (lf 98968060313746) (lf 98968060313746)) (node (lf 1777753) (lf 116011228954686) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 1098968479770247204) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46731190509587) (lf 954870336271843392) (lf 46731190509587) (lf 46731190509587)) (node (lf 12886450356) (lf 9298276004821570879540) (lf 12886450356) (lf 12886450356)) (node (lf 123709890896033) (lf 12617580552) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664395965) (lf 6494001601647080685604) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953329823) (lf 1116985074618007580) (lf 12953329823) (lf 12953329823)) (node (lf 1646665) (lf 136347495530554) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 846773496364531724) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 104464745218086) (lf 3350935) (lf 3350935))) (node (node (lf 128105521225897) (lf 6641584558137745408030) (lf 128105521225897) (lf 128105521225897)) (node (lf 62128917192783) (lf 9372062998708729348180) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 792721505279934484) (lf 140203907735783) (lf 140203907735783)) (node (lf 3277173) (lf 846777896961245234) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1071960077756121144) (lf 1597587)) (node (lf 7315169293) (lf 109961766567966) (lf 7315169293) (lf 7315169293)) (node (lf 131956429430990) (lf 9395920908) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722499121) (lf 8707628896098669903892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5167620109) (lf 1135006073083625524) (lf 5167620109) (lf 5167620109)) (node (lf 99517816152213) (lf 1116985074618155048) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007691) (lf 6124949611188743929864) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 801737501433020464) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 116561319460940) (lf 1237127) (lf 1237127)) (node (lf 1441187619047669808) (lf 13422395464) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 738678309214519308) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 9002803831672416895012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 17046683676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579047833768) (lf 882808890453426188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375437) (lf 1062952877561839658) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 113260637044764) (lf 1044939579771912254) (lf 13221568645)) (node (lf 16040419471) (lf 1116979577060016158) (lf 16040419471) (lf 16040419471)) (node (lf 9003002018649834406084) (lf 1098994318561935396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 846777894947979284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424645268) (lf 9371900844932887904296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 792721504474628104) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 103366442352696) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972878685320429716) (lf 1117024662070427760) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 869298094524989600) (lf 131955220676686) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638241477) (lf 6789140486433576091660) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 936852087592583204) (lf 3522833) (lf 3522833))) (node (node (lf 31338833174537) (lf 1116998268757737500) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 9372081002112122585152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 127552744914956) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473755) (lf 8560118009296671146032) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 864780749256523806) (lf 7674728344649111994430) (lf 13355835527)) (node (lf 4362477609) (lf 1116979577060163614) (lf 4362477609) (lf 4362477609)) (node (lf 1777863) (lf 950360688390766642) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 134150351650836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225005487863463944) (lf 123156241842234) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711688377) (lf 864790089602433076) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 8707628889501600137224) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 1062957274937262148) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072873654419468) (lf 1080950779503951900) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 954873085387358340) (lf 138555109113976) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 6567806579146423091212) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 846773498109362214) (lf 3178789) (lf 3178789))) (node (node (lf 128104447402149) (lf 1080977167783411740) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 1117024657037197388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 6567833601843698991118) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 107763951239216) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2885787659) (lf 11275624488) (lf 134156257230956) (lf 2885787659)) (node (lf 133052920774802) (lf 98967321215016) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 134154580099188) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 801732003874881574) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046450943836164) (lf 1116999922857476160) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138551351550132) (lf 13825065018) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714764448) (lf 114358336749576) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054572732) (lf 91270471270436) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 123158188531870) (lf 98959939239964) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729796874249) (lf 1008922871206674490) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 8707655913298387664908) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 7010555475006696325162) (lf 3473729) (lf 3473729))) (node (node (lf 8560118009301034123428) (lf 7379454321087469649950) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418185) (lf 116011094310920) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 936836693356052500) (lf 16175194319) (lf 16175194319)) (node (lf 3424633) (lf 101167015591986) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p29626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e621591a4a3c7442435b91e3101947de1378fd2a3eb450c3bd51f38612425e2709096a3e3473435b514989c245228f7c6d323db19848e451eb813e055a8f4c26b066d479e33c8528a34f137426386d3234d479607e84cf0cca44a28f1c80f0ff947863a887d11029477e36a91dd8cc21ba284bd09702c9476e245813ea36313a48d851d9884a197c21d51d78d420c148a451d582ca4436886831ea217442c18e51d381ea05628e8c09f02b5473e26e9117235147362bc87fca3971a8489851c989ba120426391228ee7203c3b951c7884a0d3421b51c5807202a28e1c603237d47068a787faa37f1aa43558528a37b1bfc38085a92377150c2eb44438916110a8dcc4e5082e123427d47838f0a1e0a8dbc8210f571fc43d551b5a10a46ce250815aa3631b6c38c51af8d1e136c37f51ad84ca0c828d5c09f1a6546a624084c909e1469e384915109e146960878442a347120c8d0c56b0d75467e0448020a33b161c294919b8b9e1b7c37d51998a82066a896c1490da60c24881c159220644b28cbd1031031465623f840b09dd464e26d8442a2df1de43c0881b0fa21d543e7916f02c943ce21590f28ebb1e143ae5191897a1bfa8c7c5c520fd463635386a30a51443e8878164a217442c40c518b89d20c3c0b784bd0e3145768ae8754a3131b8c3708528a30f10bc3708654a30b10ac2215183885610fa8c0c7d10f9d43f62d4862d21f945fe0768276a2fb052c0ac517b89d20c448bcc5fd0e3945de27483110e3145d626c86fea243161c89051738eaa206c8b8c779063942ce2ab853b216545be22684f0a2db400c7a38e4f050645ae0979022a2d319d434291678c06181c29451658cee1a1c29451638bfa1c5a894c4252251458629e869a8bef1b5437445f18be217dc294515f892e04fa8adc4e122b5457640d87c6a25b1384896515b89e21f1c40d912d8eaa2064896514789c2451a897c4d5225d452e272914aa2b3421c8abc31b22ab1f3c3e88780a2a7124c2c886cca2a31f1c8a7c81b103145362c88648a25f0c1c897514b8912135c27f51498e12206440d87790635451e263910922622034225880f0f9213c2895c4e5225545161b683a2a287203c406514189c60c0c0a68164a27f20443d9843aa27b1f248434387870e1ec63d8913b901e1e4a89cc6e9226f428c8435127892e0b7c89347b390021eca89ac4cf2267109423c843b0af6421a898c4e10da64424384880d101e2072897c4e10da64424406880f0eae2074896c16508b61c22895c48f222544a621d87b310021d340ac512782ee047409f51258aae1c5a891c6e909e2428e851880ca2431a94274857d0a521b8c2f88716a23f10ac34285b30a51447625186e8a237195c37451198ce619fc294475b8fa21d6a88bd0a502b14456407874aa227136427f51118f9e1f44402510f863644363aa910b90361de2884c6d30dd1441e0ac91058eaa440e40d87488bbb13942ee510189121b222b2c15102dd158e2b2856308e9018e0c5856500c543fe29d859aa1fb14ec2eb50f9831a43e287dc5af21f3021c10540af8dea150c2ed40ab8156001c05750f788e60502151c18f054543d62a486948b43117c23085a0854703b4151827ca1e7135c22150f186820ef41ab478d8f8a1e323afc7610ebd43be0f081aca1db0dc401050eb868210d41aa50e986062812841c18f210542ce316859c80c7018c0d646cf809242ca363c6c708c21b3a873c5a90ba91c8639080028e4b1c9400150e58b6e12fa3fac7f510121f72871c3410a7210d41ab50e18312011c15781a08ed3201c3b447038e561fe237ec6fd095a1c0a86fc05f08e90d961a28364a1bb155c2ce50db8f161fde3f487f68e4703a432581870f0e1c8c3b48274a1b306240218198a19306248644761900e1d823b2c189009615340cf47278e4e1d9286bc5ab0b5a12fa865c189219509ce0748272a1ab1da4403876ea1a70d14025854d06c143461a2804b0a9a0d8a3a3c1010e571cac3a343a58b5e175a000c18703820e94000827484fb193c13e50cf8312012c2a6819ca19b16e4048820aa197152c327827d001206823ebc7270fae1422864c27704f2002428781a08bbb135c24284fc8bb3176428685dc8347061402981a2a18f206c3aa50c58a8a1bea861d0c3218a2f141f78bcaa18b101c1fd8bc0a187103420083f517ad430602883a4a17f0c7c3ff88010ef9168627284f90e2e12e41ee459f8b42142c2cf50bd89ca10ac2428474a177139424784fea173139c1f14393810e02921c4c393071211d285bd09302ea42d60a88020874b154c0d2439f874a117c1cf50b3868a10f42a483648b6716cc2d884bea16312540a050af892a050a2bdc7c90af3203c3d845058af614142bc50ad899e10e4855c15721531ecc400874ca14f13240ab84ef214b1d2c851c80f0f913a961d483c087630ec41f24e6d9cda07a475250a19a3e07a4692471189d211d438884bea13f05f44a9509d85aa043c0a0445588b6115438443e386da0f8a84dc36d09ca10441ef509989c6053436b8167212f1c243ad87d1104505160a582ec82770514231813aa12b023c10550938242053c0ba50918a7a1662847c2c5063542362378461211701e41d0508985aa0502843c4dd08f2130c2785085898a10141e04089810a022425f508381da09ea840c041014d) (ReplayFast.packedGroup 6 0x130c3329284a5431f242775297a52e1c7a94fc6a1253b1b4c384529b89760f9294cc31125154a5e2ef83d2a52b15a4365469d8a920d8234bc69d0a1e1a5a949c4a107a14a16277857b087549a61808174a44f1b6c38d51a98e5214228cac53f06c145be26a85f6a25b44b435947418e421d0289cc04b0a9a0682899d11109e944b622b8380a2431b6c38b511fa50a1c5a878c3a9079d43be0248360a18314fc1ae50b7807600fc220405980b211d2856c4d709f5429e33a911e887f10ac21f509f892e448284ec4c724d1426626792269037131c89c480f89aa44b2404c4dd22dd1c8e1438722900f13ac85b4801884a42b23ffc4dd214d1fc626191328fd70c2484c47e989ba46523f2c4dd23511f8629b90f08fb3062c8774273830e09ca3eac1c321811f46245909c8e1f05e484f416789c6059a27ac4dd09e909d60c38274834f060c0d3435386820d4a1aac34106a90d5e1a0835687a3137c1e8443b884a10ea21bc425086d13ce26e84f28e131384384416389c6058a0b4c4e302d11c2e270870a8e0f138438343d789c21c3a1eac4df07ad0f4e26f83d4879f137c1e7419389be0f4a0c0c18103251eee3e887ba8e7b1f4439e47518fa21d423cbc7d10f2d1efe40487be8e4b2024392478990121e223a1c8090e851e8e3f887a28e771fc439d47c590021ffa3cdc80f0f351e8640787a08f3b206c3ce477190361dc23bbc7770fd51f0e3bb87e08f1f1ddc3c743ad8f8a0eb2399c7c50e651d163f487448e43201c39047c1900e1f92284c7d90a111efe3ea8508894b1f0c25247bd8f7e12923ddc7c109491e763dd84a48f371ef425243ad8f3a0eb2396c79b0759000e3968002a5231a848f9c6d7029a47ca0d2c18303490596271816489df1374277528f802e09ea946c11d02dd1c36270870ca40b136c902512589d244921f1c41307c545fe36d920c8acb13ac2b25113831e45fa871c4e92225432e01a90e284fb063c13e42a18542432a1d8c4e7076106860c481a0833f06240cf435d868a0d721b1c34506c519562178654a12b063484a40f3886203ca0cdc189033506760c4819c833306240cc41ad831606b2280c4e50a0113fe27284fe89fb139427e44fb89ca13ea223c42b088d11062158440888b10ac22243b386920eca1afc34506bd0d861a2836087bf139c1ef450389ca140a1bac34706e9082e0c6820a87c3139c1f043dd89ce0f721f2c4e707c91c7e274871e8e2f13a438b471b89d21c6a13fc18f04fd09ee0c7827a84ef063c13b4279831e09e20b9c4eb02e505b6275816c82df13ac0b7417189d605c238cc4e90e311c76274871ca5171b6c90051878d52461a87dc18d21f543360c690cca12713ac8495289823604f28cec6c90d8e481c351919c82eb13ac0ba517989d20c048bc52878926164436251c1a3821ada28bc5170b354816215868b240944963559124a50b1a2c33c85f0a507173c8df528185260a54797527f8ee61d5a89fc669227d49f626a917ca4e319a4938527b902a1e963e887a4a27f109426a913ea4f31edc40a513b86ce3a941c1913b0f4149de0a48158a4eb15042ce52738da61354374512389ba448a89fc6e901fa44fa890c6a505b21b243668677224149c626a922689e313742785269890249a2937c6d5239149b60bc813ea4d71a8436984d508fa197c934c6b70ffa2036407880d0dd1499e3fe86b28c4b1b1437d85690b7a18928ccc1892331499634186c8a4c703d48c2526181ea04fa18fc303221e113418f525f8dbe1b74294479590021e52911d2230d8d496e2e8925aa4bb48dc18b47858fa645f43a9c7850ea5496e2e7852887c717fc1f1525989b246e290fc6db243d495e36d9162a47f1b6c91f525585520acc09f51d789c21b5c8eb52538d761fec40cc81b09c22064384525189ca444a91fc4e90bfa48fa8b1c4e922c5493e88886baa49b13a43529162a253133c23d9128a497132436b924982960c248add15b248f11342259096a48b1a0c921c2d90d8d490604f8d2e8e97203c3a591d08d7315a435c51a58916469291fc3110e3548f627584af062205ba91dc7a70f210f8e27580c707c510e62128438a47313ac26c849102f213fa21fc43f06b2175a8eac06b01c91d5627191d4863f138c18f87790efa206c40087550ffe059422d86baa46f44543bd52358b5246fa836c34d20d90e161b38384a3d7134c8f551938912464a919c4cf225148c60c482b8a45f1b342ad8474a45b1a94364522b869a0e02914c0fd02b1487615c921d0575489e07e91288e53000c3e28728a34b1a3c8d252258a7614a2221c42b09b6110a911c62d0df948863e4880f0e96056a90fc30124194876023819ca437445439c520b89a6482a3dbc7d10f6d1cfe3c2873e8f4f206c3d3521981124712906c4e92419485e251849b02b148561468158a32710ac8c9521187f2132426e83a924221cdc39d881b0fe21e9c3e683d1089213ba909c42508fa03f433284cf0875484604f83ef01c1483e2b7848300d60d9c1fa8384a2ab13748d49155211d48362fe871a8fdf1fc43f7520b813e057a904c46308e61b22903c6a70afa1b12902c359087d480e3be8320a40313a43528718a3ff1bf48ff86c8a3271a048c951a58856136c8d251ff8ba2173c8c647cf8f9e1f443c08320a3fb097c19051fb882642e2887c4e3221d)) (q (ReplayFast.packedGroup 6 0x50848d886db0e36509ca15c5fd16b1509e2398461284e0cb40a1813f00762b44583942928560b941138267045a39ec7318e9103662a62a15cec1050639aaa14c1eb0331509e19e82db1e562b4454c825703223992a12cfbd1e5a086c8084f039e06509410a82131b15509679482171a793c0e7c68f03043e357a7fecffd284a3edc1068f28a84b084410a8f12a847005c0894ffd9f1a3de410d8f029e5711cc2308199007a011c09e4e3b8112447c0524e33a306044a705ce331c763cac1498e0a9c770a441478e3a9c673ff471982951e45508617a94051d79507e2a3819aa83b0104089415f801600348df415582aa12740af45598ab21ab2a0dc48109e1506626d85d10d161beaa0bc71b0e3a1aac8c45415898a13baa09c4c5080613ba8dac7c90f42445426491b4a82302ac6d5540f808e012c220540d8e02439437f51338902102489991a0a817131c2775409890a135c27f540784ba3492195d17f0655501613c86530ca21c62a01c5fd0e3a1c6c23086ab095a11048c285492311447e02080450881439636d9283223d42d610590cd21c9048e090817302e2048c85a5401a37e1c729ffc7192387470c38d4fe79fce035c6dd4003800615d29fec34d09863a943d092a088c7118c23883a0a7f7147434c53f99d6637f41448e68a4ff49fc1764121829e04840b753f78cd21fc29fac4cf17dd47c633291f0a7e71ccc3ef43db87b6107a9f8c3a9032546ce8d983c4a58b11f496251f181fa47c29f7c47d23c94fb62f2870ca6c346c436d86a90dfe4d8438053eb869a027c9a453e9a7d213fc230846323154fa625784ad061e4b7c1878718a7cf0c2c0b953e58bfa190a9f0c5c527c14f8e04f84d302b54f8636a86eaa7bf123420b8502a0df0d3432f906ea7bb0d3477053db8a3a175a1d9c3b3097d4f66186871c8f6b132c1a687b4a7af198493753d58f7620529e4d3c91b02084c7c253d38b961baa9e8c46309fd4f2e9e593d327a23df29e9c20d0432358a9e8c2131aed4f2e78b93cb1e0d4f3e106821b1f3d4f3610a8fcea797083c6a053c9841a08646b753c7808e4f162a581a0a78701241b253c1872e0e2c23a53bf8ab6156423a53bd898610ea9c6c53d27194ebe9d78ed6a7774e7427753b98a8e068221cc34d08714ede93c9108a3831b4c8e08708a76b1adc888d11109dd4ece1a69348a75f4ebc75953b1882a14029d7c28b1cd14eb624684fea7572b4432f8ad2a753052c26a815aa74f103c27953a589024cf293bc4c924ed4e1e26493870fc94e8e34686fca743052c0ad539f813e0d346db539d90321f1a9cdc57d0d8d4e663a88774a72f445489e5395892616441cd5393899e4e1c84353918cbe1ba23ebc04301491cb63eb872ca71f1a0c363538d8a761bf29c5c0c707c94e26369913e8f7f1efc2bb53878f92445493b5385895613ea9c1d37f0df94e0614282eca6ff18ec363537d807e0d929bdc349097d4de62a58692a6ef17f438e40038f86000a9bac4c309dd46f62fd83dc86571b6c195832f237a1c6a9b9c5690c514dc618686090e394dbe2ab9188a6db1c6438e922d0d9a1b8c37085570a7a14a29b5c14d06121b5c8ad53698a8e4d9e02181a0a6cb1a8435b45858b0a163c2945363835207f29b0c5430d314d7e1868718a6bb14243c68352a6b7165c36653598176058a9abc267066d4d560e38fc6a6a73f7c21a8e308c0b164c36346018c0a18042945351a30a460c37d810d269f15141b040bf82a202fc0b6534d829205929a5c0bb256d1ed621b87b507914d262658ea50f6a10da9a3c6d50f394d163a490c70f4e4bd697a8162a68301e420b859509224d041cf86cf26054d0e2a4835ca683165420b83a2a67f49dc99ed0a509e14cee8c084f0a673047c03d53378e7e205a99ac36d07b94b2696487c8a667127c1e2512d8f8a1e548965331902a4604279532f80de047c97f52838ba24a0a996c3a90f394cae230847302794ca6022835ea64f125c170931d264b11cc09f53238b264912990c0bb02cd4c7e1b390f0a63b125c2c9931b85c21b3298cc59305c21b1a98bc175262b02f40618020a6271ac476353118d4a1b32987c1a900c94c3636d930b8d4a1c5a984c5bd0df54c16275846f08ca4c12983c3d301a218a2982c71f02d612fa981c45f08e20502980c58d0a514bfe24b82e102814bf62a68364a5f711cc0a152f98f561f3297bc11d02854bd622c83d0a5e70f4c0c984590942058a978c36d083d4bbe8a787a70da61794383845707a54bb6303860322314bae2d485d6a5d30d2c32b9182a593027c9644387869a132c1c38438a5cf02ec3f551f1a3e210ea972c04506c14b8e2ff83dca5c342dc10252df88e605ba96ec34b01ea110296dc4870d0a0d648c152d9878a4b5e3d1874ea2ef1b6c8bb52d58b2e16341b052cd8d424b32969c5c5013e370a968c7ab0eb14b3e22d86b6a59b179438352cb88de1b32964c4d3222a1e840ab92c789420f02962d2130cca47c2961c49f0e0d4b062518708a15b121485652bf875e17cc1ee47b18f6210da95ec6d725771a8438452638cae498a95cd20724be1bfa955c34d25554ade1b383d08f7f1efc3ee52b5807e0d7a959c08301594ac62478502a55f123c27d52ad8bfe0f82955c4c30cbe421c2bdc57b086d4aa637984bea54f454427852a5877e1ed63d187b4a547) (ReplayFast.packedGroup 6 0x20c0644ab987f2103c55c540b8f8e4dd29fec6cd0d9215f48b2537588f24dd29e5d22109e54d5e3e18766a5f3124427f52a1892e1b3291ac28f1e8947c68698361007e08128e1c39121a5455e248817d027d44ce01c92b297972f2c5e283f117ad40b614782851e252f065e0828f050a3ca25e0cf3705123fea1f9c40317810fb61f683f317852f061fb840917812f2e1f583fd1795394e7298f4f051e40b27e6c48909b61a048c14f89a15247aa3dac47b0f693d7e29d85430d893c0e075808b0041208623f940a889311fc27a43cf87ee179422487070896115c27792f9079d112641088230f5646041e7844909dd379e264915709e1335e6bb8f17043e3f3a668c6cb02820e5601f853f072a0d82667c5af05cf151c2eb4271909215ac41b415fa3621aa494582e719a21bf4667815f0a221b6c38084db0d3209c438d8cd705a20cdc006801f00361444056819d044e09fc7814cd785ce0b6c9ab4cd1a2fe333c0af88cb199e057c28f85110c1a175a667c18d05ce063c0c482711f120cae00580190149057e36d82e723861c6c9e5833723624a2c35486ab246a0b6c9508ab10656057c0558fcc956315142a486fc86570b9c9e5833706760cac26c86db0e3618242fe928b23621aa435582db254211bc2308ab1083e0e6a558cab119a12af61fe93fc95631b6c173871b0bfa4f2c19b833b06561364260928b236248d416d815f1bce1a7c16d82c105a204d46678a811562335c4b44ab195762ac48998abc99af11f48f84a81951215ac5404cd18db60b9c38d93cb066e4a2c8d8923505b6057c6f38a9919a23c840db8f5e99a307240de8efa999f33440e481bd03aa333a668ccd1039e06dc66b538da71a3f4a668d43119a14e367a382191b554a869c685f12541057e354945b0dfa16a40af545b8a960ab434c544f8012029a7e6cf411b4608647e6523585ce1b6c26d91af246919262fd841b0c914f2e8e180ab27953e267928f890426361a9e5c2e72796151ca279443a8863d1aa2bcf3f04263682a02c2bf01da09fa9e5c27105ce1b6c38d86fd0d1a152c0558227280a3c0a8e1d1b10db6470a9b0d3cb26c2358c10a8d40a6c3085c9b053cb9b4a3d0c1098f9e9bcf1b6c38d8603236246fc36d871b045a1b6c8d882e70d561c6c19b82db047206b4002800f015a4f2c0cc82ad0a8e1bf2138c6db05ce379c8d8871b28ae09c437e868d28ba180ca2a88a5115246fa138c6db0e3616a41738de704e25194167945b28be175aa32c6db0e3616a46f3827105ce46c40af9465066e0ae4318868d0bad51961688de6a8c7006c00680aca8bb06342da945d041551868208f9b042e3672a2fc1950d1a0ae2489c9390ad6244a0afc54702be067268bc03d006f151c0ce4033806600dc0178d16925324a4a2f891508062432a2fc40907fa2482494c93712260fcc494545d803646fa942c4792509516e173945984da0b6c19b545785ce410aa2ac2e51f41514e39f87d2a8a305dc0b7544f8db6089c38d544d95a229fc2b68acea07b027c0724de7a3621b6c38d82e7289a379c055903d1f421b6c38d82e70e0216a40c6820b003648d2a26cde71152229491a54439b56084c7d0543982fa4942a19c54b0335379e0558de705ce36aca15c09d13154a869c6859a9bcf0b9c8d88de706760cdc16d81350156136423784610db61c6c81e92a1031a16d41058007003617f43048199237e107c9c683a321863cfc6d082191f954a869e58f7d1ac64a8410e8f9e9bcf136417386db0e36089c05585fd0c1208cc20f8de6a07b0b946ce8217042641049508f3c9bcf50ac1728d9d1bce033c81e542b9ac637740678f9ca6c3087c783523585ce46c423086db0e364a2c9b08701218a48d2a13c09d135d4a862d4854702be0682401c08921010b9e17a940510060cbc19882e725423ef67de8fc7050e0a141418ff51c624f1c79050c589b61a2c8629182a543097440192a122fe05f45a8542182964262950d4210902097436d871b284e132404e85fd160a052c304815b167e44541fc92a0a84f17f44cc542184ba1b6c38d928b28553d4688a92a09e5706240c68f1085cf0bd48bf8acf04ba0b9a62cd11709e10b9e17a880306624a2c56886db0e361824564897d280a0b9c0be8acc85cf137c561814b090213247de84f11fb631643e382e70f3a0ea45634f0f9e1e3d441088f1e9a97352c7a8821d1e3d200ea199427284246c4230925105ea1b6c38d85df0d3e119c2749443067a0b0479594390b6a082c87c943d000e005c2fe860909b61be437b81131006511c144828b1cbd511e7908d4d043a3d4a401ca7f159a2b3c4018ac8a87346c417a943328863caca1094470db61c6ca1c8a8d03223c8412b85fd1609510ea19942728420bd436d871b065a089ca23944321b2507ca25cd3728933bbc10b8e9ca887510c5468191058e3ceaa21d44105ca510aa23cac31dba51161728e9ca88740941418f4aa8833e641418f10a87f0b6c19e543da19a16d4a1dd095097d50e67d182e51f0e3c44145821b1f5e1bd47d64fa39f4650de7ed820d0422083c7a5906526d236caa19c2db2865200e2b683f709021aec40188050fde460431484ef04ae13244b35111a2221aeaa1ac07500de0082a19c267067950c60e18ef6a49f12042b6924f09e150be0ad942da4360382a13d28b05ea))) (q (q (ReplayFast.packedGroup 6 0xf1e93d83c6aae70fbc1e8534b88020ea49a550f3890a43ca876c34721d94ba62a2853b0735195633c86548d7b1f143ca86bd25d20e02ab8c7b3086d540639d80e2a763101c05085c9078916862fd84152762168427d444f89c60ea405d83ef2a02058c227879b0ead55be1068f46aadb14ec2cc556b875253aaab4c30716ad559e1818b02a9870afc2a194c2aacb1a3433d91668d171a2c8c2556387521e9c3ce844f21e1558628985250d29557e021952eaabb3cbc7fb82891c7d158e2b181acaa7b142ca9e555b8a32148c35694f2aab3144428c8598aaaf07aca9b555587220e3c10292fd80964bf201fc35f06ba434c01f853f0409554e3178716a4a71a8436b830924a55546023819e85e717243154187830a061c179554f808e4ee2a02d4050571553628985210bad552e24290f30d3a0d8a1b0c391216e0d82aa4c5c904ba02846bf53db8a1e4f6aaa3d0cd097d0f262d7820a87870f0c24c83c8aa8b453c95d554396060c245ab554184c615b4315553f8c1a15b45405195871e46528ecc47d23b154f628a85d2aa77143428e8694aa73143428e8692aa6f152ca4150339f8240bc30b9032aa6b150c2a28446aa6709ac19f534789c64d1a5e8c47d09062f42a98c3eb282954be2a5819eaa5b150c349552b811a0932a94c481098a19942bd5527a14617daa92c1911e8d548e2f89376aa43197c3308aca8c931924321551f861a4ddaa8ec3092579546e2e580a10789539e20994e6aa33231c4658020a5e30e84978839eaa2f058c05883e4a78715149e1551580ae01ea2bdc3fd069a15ec27755138a961a521b6c3e107ca0db421155118b961b9a9ddc3fd27754fee28693faaa1f062415b443f890e10faa86d0b70279542e3f7877eaa130c0c5855507a8ce535452155058636443c3bd84a322864772a81d1f506390c7e0a6831eaa030ea405d816325a20f42a7fc259064153f6183910f094645223aac14d06061d52a7dc6eb2667126c99954f98cc2171437354f7829a0c0ca6347f38f4a1fcaa7ac20b0a1a0682a79c347085a11d2a78c5c90c4d4a262458107251143fe87f853b28f953be0f8838f00993c3e78794ef043608347d554ef9fe208547c24fdd9b0210d46874f819f0208741078fa49f033f7410b8f8081e7046c079532588c24c92987c11f00c90dc61b8930e9fa3507c0cd854b0df53f2668c8d0b0436343a712cfc91fa210d471254ed886a3f52a6ac30329a953ae21284cb0f3521064208843004153a6416882b00411ec63d883808d6b1ad422586bca9cf17fc99a5347829a4d1a1d8c2bf056e193c13f40c181820ec2a72c85510ae008243ac87510ee0082038c11f00e204f2a71c07905aa04ea8bbd25108c245daa6ec30529b94f460b88173095e4f42a70c6a1060e44c2a6fc6db0e324ffc23090c4a9bb1a84265865f2261536e246841109f95366182899ea9af134432f834d0bee49e421b4439899610e228dc51b03160634290860b049153561828a2ea7c313449f052ab88fe4aaa8d0c47f23414a8e24092a2870f11ec1c3481b8cd2206a5e5c3f317950fb61fb83eca50b130c9425235852648d29e6c20d27990eb61a183aca25f052489754bf89d252faa5cc2f529710bae2a482eaa8a30474a2854d3810e1f5aa14c03d28515346247922c8fc300c43f04363890a0d8aa1cc49128714fa60bd93e8a78f0ad49e354cf89b24aba902c4872409533636b83052575530623e94c0a99703f49c954c98da60c1c8ad54a785da1dd43b9875b103a529aa63d17302cd53160be94088be31aac35491890be21c6a8f1c6a123c5530e15f82b70c9e1a4aa60d271094644faa5fc42d068e125c3528474a97b40746c883bd202d52ee186815ea9731a0c37e54b7a96624942e48940a96b52d4449865f114152d63328661126552ce2e585c7124152c624284d7230541f632f907ca95f0d342e58db4a95b0b7c35292a0a9570c3419e5073868a148c288848b0882460c0878694a0e30b7c24b922c9c8741c47f0861320e5385e7058e430506385aa54c1eb0339244e4898936a8af118c8574f9da8ae3e72a53c14d294b0c2438494a388b605929cad3211f2e086c7bd5321841a08547e0508b892a0d141a38595211524761849320921f0f9c9ca891d07d60ff4487491d923a0fc448654a19aea365c1088d60a37b0d241a391bca72b0d141a39394a93f130c9109374a93b07b490e549b83da5212a4cc4890881525e08e82df22bd5256341849705b248b2a49c92712360d3449a50e7842a087c7c890f91b2110f687385d30b561c5a1b1c4d708810bae21e836285d30bac25182e8a603160c98045b18aae16c42945491891e523e352936c8ddf0974a4746e78dce126c377548f8b8e189a871c49121c5523611c81fea2bb13cc8ae8166a917001400780a8a91301142a283648bf317e42fa85288fab2aac552865f1559060e0c187d4a90f0634105851f004100de0218036a90b1504a41c0430339520615986c8957b120c55e547f8a8207cca36c03d0339079e0f3946ca8fb14542eb547b8c7609baa3cc55d035951de02b8055049551d6525834d148951ce50e9471963a51be1848af8a8db1574a35c057035951a601d807a8ebf1d7ca2d5467860e0c1450d546586062a32924c4d50daa4922a2fc051034951762a88574a8b7014c2aa81a4a863) (ReplayFast.packedGroup 6 0x58a62c986cc903320643bc5627843a3502b12c6a70d99588e02381a0ac431604366561f8a861a6ab0ec6d30dd5586e10d8f46ac3310c4217827a8a1319743338508ac2f161c36356158f4e431c05d929382d2059c22c9292ac2701e4231560185aa5802b08c2d500f21654231c49508c60502b07c4c723bd4dee216937aac1b04b41015379a6f20adab05c40f09e9543e0c7950eac13428c3755607aa422d343328ad28e8b1d143c556058daa580e2e386eaa61f103c1fc8b3e835306a4987560180f242c28d4c06702810eae1d591a8abff1e243ee55fd81764bcaa78c25d29e118ae12e862aabf70ea497ac0bb25e915b654d856d16b547363329213239a1ad28cfc469023e467aafcd3bf0b354cfe07a933e8767054c1d952fb88c24bea12bc56d04ad57de2f289b8abeb1b6ca0c82f2abe7195c9b245f1a30a111c24390d285e717c438c425784ae0bcaaf8ce7903623a2aaf2d1492bca0c6aab6c04702254246892956d21221bea175c04905d5102620484f48eef1ddc3b3469d88821a748c2533ba6761e02af7c047033157b66668e79036a3a2aaf5c307133d013624a810d009957a68e99184abcf096c7e955e58ef6445490b55e3a10e2652af0c2c5159954261839508abbf052488755dd8d1e43caaedc65721e555d63049334a9f312b438c47fdaaea1ff48a194f8a6670d9c1f483828f5b15142a1918282c71eb43ae816286a30d448d4531f8bbe4c7a96bd5d927c64b5c99955d989aa172caebd3e323c21baaaeac6570889574e2d79094aba320548c095aaab9f16f4a508217043a3dea311c7ef0c45573604f9237863a48dc0ad55c9813e0d3440055bb819a056a9eed10b299947460a49232863f27ac4e6834d13b509ceae491d104e6565c24893dd063e0b54181814d063a1de43bd90c7222a450408a813f133a03d40878159099e2d3218fc273063e567e1648a9a863f4f74ae491d104e60c7c54d856d0ade2d6c9ef8b28a7bb474413995972b9a0b041648a9b2b764f74acf55cdab2e573416a8ecaab9b09cc12f8a9aab9704548b955c984e62c229eed3df28122cdc5948b4d06be4f72ae3c49902b556ee03a810b0275567e12d8b5aa13712ac84d51d1a3a256761398b54a3a309ccace814909921f943e4911523a22cdaacec27313391b6636c8274ab0f0534a5345dd899a197c2fb4273ab0e177413984d502922c0cacf815b2b17027c59855878bba09cc4cb52038f8a195c9015503829256d23a3c0e90e8d17762ee898b098e0524a6bc4812a0a49feadb87c8a3b314440104ea58fa61e0ca7f45dd890254143e987830f92450c3e38771098e0534a8140e781ce03a493f427384e612442ee898b0cbe13342fb8ea51016205416090c70f6e4504ace91d8a7d7264ca6389988bbb09cc2ee959704e64fac0a68303132a124426b810f06c646142a48361027a04ec08a9586a7d709cc4c545dd8bba2652944c4d1165d09ce248928904e611f432f94d727be140c1f3841527d5535e26a94d6a7d72bf457d93eb15fd09ce24885032512565c20a82732b162cbaacfc753102e44543bd87490ee213540a4950386061b54177831d29c7084437554d7860617dc752880b102a0b0486387512b3d4a2626a81492b2e4a2432f94d72b62540aa6bc47d0cbe052491980f529ae538c26a8b052b762a5aa81cafd060617dc1329502ab8b1e0c18e55bb85923a92a6bc47d164a2c14a6b8b32a5130524acb95bb0bba09ce26a84910502135c0878363230a152432b867d06c24a2409d827f05820aa47528272ab87099418e55c1815656fe04e8d36ab7b172c2e38b32ab772cbcad88b4884e73acc6618dfd04e603a401387478e8e1daa48ec14d123956e612c831cab6f4454adac09d02b50d6e18195a2809b0d6c85b911f281e01328b9d17302c956ce2d085fb082a12ac25683dd08de1c5aad8c5c509aa027c203815b29f71d3c3a987a3102e53ea98fc3e9263d49fe93f9140ab5f0ea496b83c0ab5b1da413955ab89025412ad4c4cd23b1569e40887c52ae9569626685f6ab471b54ad0d5030dd1531e13280bb298d567e0a4816502b2567608a9260ab371b448e45505898e13c29dac481276953de05d94f6a59f1984162831b0efa1f149019505093a443a901c44d259d1af635e82652405566635e877cab2f0c54ac9559586062c2287ac44121ea4612ac9c2f91db156468f0815aaa233abc66681c71cf14d163a988172a21468e05d83a9268a056a35ec56b09061f1435e84572345563e3308ed684c30984190558d88fa1994ac64987930e199477a52d9813e4b649f1558d82924262abac2c72ae9562e5a68b3b089e2c02ac4c3031585561e160910eab0b0d34ac1c47d217f132c21b4755a17e11343aa50bf860642fa6f1cd8319c6032c6f150bf8eaa116c85f52d181760ea4968558181762cf2abfc2c9152955f6130856d05920c7aabdc54506b90c661298318aa17542c18c525389a24f4a33dc68d0cf614a21c0c48309960d3421b86b10701207e20a90ac8d671a840a683090dae494c95d881d103e1dcc3e286b3050e0bb2abcc2c523ad48ae1ff922aaaef0534181910da21a059aab9c48d082213ea968c16925a255caabac56d0d6942fe85f86b69d4b0c0c2fb91f50635138e1f78ea4889f02ec1d484d109c6053418186d502ce113c3ab84530f35)) (q (ReplayFast.packedGroup 6 0x59ee0f69198a74717449d145f38be64cd20cac58f032a0802b3cd6430a7a41c2914c4cf245157f61fd95fca8f305e486d535b892e0b849ad41e583ca51e286ac2cd21aa09d2297c0270a5e0df421a83552bff57fc2bb5677826e04a423a55af83d256ba8d9c4d5013e587440a87510f4a46ca878c7a7229e43c422b8706ac071354b015415a4f61bb2851d0a328295976b2e8172aceb053418494a6ace71b540a24fdb9fb60c941918fc69fb740941968fdaa6774cec18e56718cae49cab37c179247b047491e92f8acdb05e4248872523b205ba130c2c304c159ae16c915ea54f120495394ccacd341647a382151f41491e92394a50f8d599e88a93e2a11311a422e9088a16f42dc34e566589ae42dcaa555358a761b1a9aec34126b94b96352871c890f54d42239185090e4b92338c5390ce1436e24885028ce310d487590db0ce1598e21a90eb21b619b2b30ce791d3a084c69b55af854a066aa29cd2b288b3b543afc2171d25018603181ad00c211d20c0c75f03014ce610a8e9ca6573a7410a8e789a173abc69b82191a15493e684866f1a4d48461f2841ca0030294042c08502d93d16007800700f538d671a8e0f1e8a0a347924e35a00238d41458e4ca0030a541449000a31700d43a2410181d2040213ac64b04e93b7676c8edd064a3aba8aec4bd02e9446e07a93bca2230c3c0af509d82fa4be2760c7a7218e0524afd4af589a643cca5880f5069656bc0aa4af3827e4ce409d47039dba511475e466f81d210d432581010e0619ba3a2c1010e8a0d5a578caf1051e0a247ff4af19c8a0a0c71e4aef836a071c7b14ae99c0a0a2475e4a8b9e8e393c144900295030ebc1f248a181d6054a44fc6692841226e2409110912f44543e484f28ffb19843fe48938292457243ed45301c11aee88d90f28c931d843b4945f0a0e09d2179c6a115a901c60bb811d27d20c3c0af816f097a261444d8ae908c21a7c4be807115e2228444f84c923b20b0416d8a8b241a493c57a4071a7d22b344be84d515d21a7c4c2889b05e601c444b864905820b6c927887c8c93120426a8177264a03d427890a524f90d667608e9105ca3ac2038cae908c226140bb811d061e05bc257812102be01c48ec9325001a41cc08940718daa2ba434f8985113605dc08e830f02de12bc0af82c1213a197c0389073112501c64c2889b12fa2ba416082db061e0bcc26a8177023a05bc0a385650242120434f84f10f921f2c88a87c502b21aec07a8a81265601c403b802085e725f436a8ae90d3e11844c2889b02ee0474187816f097a12bc0af93e901621c6c2fd8889110e2b248ec82f30582427432b9607230615141ac853f0c922b1c128921095d305dc08e918a930b05dc08e86a52315226e08e898502ee0c3c0b784af11364fa457784bd028e48345798ae92cbf103c04e949eacbb125c16f91d9828604fc02a803b1e05067e0c491d9033d596e01e96598a82067aa9fc4310856044a954c30b06792b9e37c92a8950354fc540856f15cd595e7f686b11fe92af60508abc9137226c44e811d02ee54349f3830b0aca5964b2b53e7823a05dc9f3565980224c52a86c48b021a5432b2bc48b0042053c08380f3230a506632782789ea3134404f8f512751479e26d941923ce1beaaa8c2b52aa15956298818306a61e243b152f587f258d23dcd21301fa1ee43a9815499af335c97a565380d6100467f552baa56082a8fcc48b23f116de2db820aaca340047a282832041593eb279151299920663698307029245cc18e845b1031593e24084f4abb7135488a914324fa576c2fb564d8e92202c93e916f2bb703d4aed5627a10e428c8b756178d4e1a8c29491192c2d54be24b86c8a5871a6ca4c86949c270a6cb25827b002e53d26a2c2ad2a5d342e73292c31ce500ce0198e131a1600d46a24e13805a00c47094f359e2a3cd40de8ef89c1b38341468f3899af589c66b82191b49589e10f821b1aed4bd67a1962719ad4b0e10e8d1ea2eb1b6c8ba47418bf2190a07fc74101fd46de3d390c725e9397e262840509e5127626f84c526590f5e26d86db0df50f5672f9039051e3d521e9c42b085e1a6a0c9c3d30326115c961416387f257f43e3849d02c505a60b4816708b2116c25084a307aa46dc1eb4725823a05e40b9409986821d8c3c4872501320d4ab25c009000e082c28e827aac93009429683bd2c8f0df41a9564581fa3452b21c2df254159060a49172ac7f1a9498e563d84ca1f3c9d35379889644c215dd379057558ee26484f0a35702ac8d55639829a0c0c0b3562f860e58baa8bc11508e2545ab1bc58b0b024622923c14d0dae491c27a562fa29e431cb1755fd8f4e431cafe416389e613d424c8162ac6b131c27952f38176431c3d3961506021c742ef92f2ac0b1f248a18371898e5812039c07306e1541ea849506a41b0c3490653bd88f24ef25e8c48117a110e623d843880e31254038530787f64c1a71dc42b1c754d4626d9350a993131ca644fbd85023ef2896c483225944ee1f4913aaa3f1a94a8f5527898e549ca825631898e5822965c45f259552960a6914f218e1b5ca52540b87f258c4a055633860e2d3a0b1c44d02c5127624e84f282c702ec0b18192ab8b57143e9563187f25852b17c16702d2128c22a444988161122b16c3f909e658543e3562bac2a1de2406c80d0ef5) (ReplayFast.packedGroup 6 0x1dec0a882ef0e160c74a8c82070bbe0944a3b4b3fa53e453c8d14b25822e23261c68b0500fa2d7418282cd16a244acae88b58822f0b345a881791452039c08b8b5a81cf0e344cc8b0500fa2d7436b830502960b345a888191e8644bc40794a5294e097c07391a321a9045e1c6831500fa0b345a88179062628a48318999160a2d7436b830502960f9c8d28b49099e58b45ac868304b2232404e80bb02b62cfc3a4874f222a104486387710e761dec0558b2502ca0bb462783171b62045c86a562d860a574612c93dcab4b0274070542f892e0b640a05063a85e2d44174838d285e2d444cc84c909e61f4c3c19063060256e2831c07d16ba0e34582830520c555d612c936ca85f50bc59954df8ef256e2a17d0db02f228a44cc807d16ba0e34269809f02920c1ca16c259246d4ece0a4830702b61d24863914f269a116c94e51d587de57ea89bc13b264a0e6495047b58b961ed21c3c6c72a5e15a41c3474b8906197c9d9438d859a2d44599807d16ba2c5ca1c8b5b0da60e34aec8998859b1d2c88a838d0599313e12a91d4952f01d40a047bb8d1247e23a5c99909921f2417484f2871b26640a58b0485d31014599407d80fa04741c68b1702ee0c3c88893e9130a05bc5828b5b16a22d6425795d105d10e36582838d0e9626643dd8b5109921f943f48b59164a1a949ad474b9332052c3dd8b51099249fa1c6c9990f762d4454b825f0e961f3c5ac8497245a195c1c682c3159e52543448b5b169244dcad2438d93321eec5a88a9704be1f3c5ac86a5092e1d2c36684c900fa047427488c711960c843bd8781222a46048be87e901ea2c940a09637071a4c2c38c84750462313a3e7c7e505921f3a3a5c2c104be26640a587bb16a21324190874b0ef54db643e84f29d830c8407182c123510ba64cc84d522de477c32b865f05d22b3a3ddd66f00f91ca6a1693a887c31b54212865f0f762054ad2407d80fa2d4424883e107ce13ec2558b3307de100459f957516490f864cc8729162e28a4b3e807d16a212440a48ec11666134c04f815b118a1d2459f90c70c12059c058938507c1468e4cc880b2c9a45bc32f8b489d83266404e89990e522c5c514967d029209647608b5b09aa48da760c729162e09645828a292cfa01f45a8849109d2231c46586db09b23b048d18b49234a431471d82f70e0235dc118822f0e2e341423791bf017616b41f28b3ea3471b6c12c89990292133c0ad88c90e921d3488a80bb218e1e543d9877b167e450418b860908221164599930b164a0e045ac4ec18db626640a488c711961c6ca6f860916922cfc26780bb1193266412c809d285d23160a4809f07de468a3b5cec10e911ca603e8b5102fa4be459990db07ce12b4a1c8b5b14522c144cc809f27521d24760830d167e0466304871a80fb28a4b4c811900f91b6608a93be8233231c465830d02be2d6c0608b592b561f248a18119159e1984b4786e682332664186815f16b6232c46380c116b256ac3e491430992046438f84ad0da21ba432b865f05d347e45a441198bbe18240b18b3e81830c3416f849726d901f65148b17018259f407a8999099205240ac8749222a431c3e4934d089a54142778b5b00fa182498740c1962e5a6451480c116b658b44cc81492d225a545ac8497292a464c9168acf16920b041708a97245244543bd831880fb1b6c4cc84c902922324462930b16b21f948aa8809160a1f1c3e48acf218e1dc488a91a5270e0c740ad934d02ce2d2407d80f700fa0464394876b041e0bbc36c82e8ad2358b44cc88c711964bb45ac9155159e559489052eda5da4c32b16c99902920c04945969316b10b36b48899881832c5c51480c12cfa0b328acc4350dd10b36462899909922c5c0a490870f9244540ac80fb02b61f1c863816700fa232407b934d02321c843b787d30f060c748ac847924e20b345ac865f2c4e2c12166c6af04a60b32060cb1713325a6451484c909da05242748b490856122cb4b817f2cfa2024b16831b063a2cfc160825f0c1204ec8af8a9700b211c408d807501825462b33d6670f915a5eb4b8a28ad371324ada474b8e962ccab4cca290d4a5a5e5ac969593320524b49c7e50f924454b48d3e316651cf639e8780ad1f172c599534787524d1c3d7568d8a7e1b121d1c493074559b608e966cabf31504afc55518a965542b23c475071a050aa7cc6a529f242ea2b9c5312c8d06960d293570ae55a2e237845f05b21b32b44c311018e1c7c25c84bd07ca11c40ba50d5850e43528e5c4cd0cbe472ab43c6d322164aea1fec3fd26e95a16a04812f21e5194eb0c90830ca612fab41c2d52d0301e4857567f82360414b354387a64a4bec07a8067070d50ee86685af287556a616b8604a96b0c0c5834a6d8506403a50cca6d14312aa6505834d142107e60fc813a94f7096412a825d15512866ad48a18913b52d444e4a6dacfe29ec3348a6cacff19843328a6eacfb0c0c58255a98cbe284202cc11f00b14f3e0db8180a79b4f347324f01842e3c029e6ce8d0426349244ec931113a19a44a2519f8316063412551498236467a7a1c30702921b4c8a48f1788b6443a783cf07279e4f347be4f079e2e3d0c1088f06a4f3197c8b792792b514a068118f4703663dd27fbd05d0d62415271fd2811c7d3c967fb828705223c927fbcf2f05163fda940d2812041)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1e8678e950a6e010ca9b81991d3643ac7498cc985360a9474787231d2114d63f093391cc616f48e0909700863a4c29a8199055e0a9409d4535a672398c2de91c1212e010c7468e9324f63a6c29a87e1197a06bc66490e1055e15042a68e971d2a0df430e8e010f1a1f7c6e694c90a093806015837d06aa10cc08980172101332699c8e630fc232f46fa87350f1f434c74a4735804e06bc99c8e630b7a470484b80431d1a3a4c93d8e9b0a6a33243c6878f0fbe1cd46e68e910e461f64747837d05363a5c2a093669b9b06bc0ed81f11cf63a5c2a9837d0c3a15d2664c0272672398c2de91c1212e010c749927b1d3614d487590cb06fa172c74b854103420a0414d866f1d1d1f862de92932672398c01e85bd28523a740f5854b0a9a3a6c74a87f928a6348c14d82af054a1f823fccf4501491f66036804f25663732395d433278e152c9e29367035e008c025803d0fb24704395967b03b21fe474c8e011dbe55d4743818500fe0d04028806d0e5e1c8407482a11d711fe610b8e951d2e39ec1be964900a21e3c39a806c8fb306bc84b8d331a5a3274b3d81d90a6e34c4690837d0aa61cc6028806d0e621cd43afc7890f860d4c2e485748cdb10d477041a58aa60692081c7d90ebe4f2c33694450e5600f4a3f81eb28523a7493d90cf05020abc14d82a50a56040c10b8e9b1d2a1f866fa8e8f1d2210d439187e082073b7c7768e011d723b1c989803102051cae6648217197919b63af93cb0a8e3a746664103886a192c07487230cda0d5c3fc80a30e56040a74ec03d29511d7e3af87d99d3a084c73c475fa7964b5497e875f0d5e1f64a228ecf0a8e3ba402393c7033a3b5c0d781d903da14e474194491da53ba696a92fd0fb23b3ca228067279637f4b26964f02751f663ec875f25aa4bf49e594df1dd2151cad7929f0d8e18ecb3d81ed28f60bd42ec529f8a8e1bd415885db0a3a1a6a774c2170d5e4bf40128edf253e0ac4b3d94331dd255d40d781d90a623a1c2a980510aee4fcc036529f842e380497e8edf253e3bb23ecd2d525fa4f2c74987d929bf4f1c87082af0a56151ca9d47d98fb2019c09d47d99d264b5497e8e95004a4f2c0f495af054a066428585410a8e001474b8e9906fa0ef4b2a87d91cf551262a9837d2cfd1d7e9e594490a8e4b5497e806729be1d7c76790e12bfd593e15681e9283d1d7e9e594492c9e151c96a967d008e1d7c870819d1dae3b4c0d781d90a720df474185532cff517c9abd3570aed59f6b268e04ac9f18ec0f690feac9b151c033929f1dae57fead7813aaba31d840c1553bacf60094023875f033206bc0ec9519042e3ba476f95751d0e154c2bb87dd0f1202841a955199d323a5c74a8e7b2c920df42a995fea5ab4b54a8c944929bf152c76c82b129bd54662a593cb0d121a040cd82fd288a09a42ec54df8dea54ec2ed52d5a7965464a6f944525aa571e04e80a113b14b5624495c7088a433c02592d503d21b1aae3c547008e553c0ce82ab03da1b1aa6fd4df279555d6774837d1dbd537e06c94df09b617c4870854d0916460aa8cd3cb0ebe17c426d80d929bf51242ec863d1dcd1d7e023875f29be51142a3954f033a0aac0f68ebf1da61ac476b54df808e438415785410a8e06640f493128ebf011c10b875f1d364384157854103323a5c0f494c98d623a42989ceed26263ba2a53cef51dd651de3588ecaa7a74f4c691820d1a3d4f4e10c820f1cc54f2e05593359a6e3abc1078e9ca59314742ed529f886a02744e9c0a113a54a4e8e080ab212d49ee15893c4a383470410e82171d19470674c820f1d55425e6928d330422348a3d5c0bb0292027412c80e10e6e1ce48db91152b8d1d7698a88068eb3043c87944538992052c04e93ca88a3114c228909683271d7441287590f5602ec2f28192a347123420893852669115640e87570dae11548a051718f521d5c9494de7860a379a8a3c3072d0d44fe18394a522e1441e0a691729d4b125c75250638752546a752c2e102852d761fc964e96b7130c9534b5988fa197c35091c096a305248b9831d08b61de43bd914f222a485c3844b4989aa4f4a582c4c9013a55d2567d27b0dd528a69f184a324a50446244868905a648b2084c111021126660a595b4919305249f144e381ea0552084c10926290e36269809f09c50ba63e4911501cf052c9f1407d933201f45ae838d01ce2b3c4648b5b09aa28a45a88b0502960c148a382e909e61f1c3e48771222a4854b394b3382925322514cb59169250244648b5b01ce2b3c1c6807d16ba26640bc8b3314512d6603e8b5d11922d6c369838d133213540738acf227e19a42259131060a2c1259fd1e124e52cce26a8307029220647a1912f27660334149910702cd2326464838d1332039c5678b3f02f22d445998b59058a3a943f24b33967e05e45a89063169226647e69193069603d45998e5f080a4b22831c99901ce2b3c84380fd0f9244546d8c09d02a92cfe59f8a28989f124426c84fb0d023f348c9810d2d0a46543634b3f871a01f4592cb5d060e537c03e8b5d294a2c12465d0c72699231e3a49115229e1f24384844b09e1045e36b814b2bb1039e4cc838d160a01f45ae86d7060a052c1668b510922231c4658117164a2d6c26a80e71452047459f8b5905b259fc8af814301ea042c8be93150e9244540b68771229e) (ReplayFast.packedGroup 6 0x85c1089339009e39a47678ea303d2433a027ce79009e34b485090ce809f0a949b390d90a9a39b2013c1390ac5000e99c8e790006000410b804f004d068e21a853703e9013e027802b1db214dc0008217042216f42a090e1045a425c684967b05020ac414d8d351a4e10d492780e9034508b62a090e1005614dc021948526ce49ec0f68281053637dc7568e9f086a07d6074866f0347172c3a2404f8006000410b82112656013c65f8c9d2936331a027d47f004f02ac69840039db2000410b82112672000c1bb837d009e009c0d182a503ea43640cc803d193907d60f481ef197d068e7328d1f197207d401c87f8809f1fd402780ab1a49013e157804e804f000c1be83770002085c1089339004e37c465a8dfb1a1237dc0f5803d2aae01ec5798e0300ae125c3588df303822a62013d339004e39e2040d3252541009e001837d0002085c2de80272526013ea1480ab1939009e001837d06ee3b64000821704220ac40138ead1996013c69a402780060df41bb8001042e08440138cc11d4234a4027c1eb007a1fe2013c4351db20a6c14080350a6e000410b80ab1a4e1c8c1ab85cb249d000e76c8001042e084499c81a300063994692804321b249ec14082af054a3ab46fb85071d41000e0d18ed9000216940c2932b0cd6010c86c9537033a0a04157829b054a142c00191330a5e0204a3585350aa6014c0138e031d9200d40e0875f034d009e29b8341004e00d432485050f0e1ac439080e91d61009e6fc8dfb0c961ac42a981c10f7d000e9958ed9034619ac86c82a505360abc1409537000633040138cca80074cac76c81a30cd6436415282af050254dc00181dd0a69000e0d1932b0cd654dc76c90d905020abc14d82a50006380c0138dfa8007068c995866b2a6e3b6486c8281055e0a94115852f009e0004040822d045200ac14d8537068206141ac8ebb1d923bc407481d70c1e15440014359a6563b640d1866b21b20a9414d82af050214dc013864906b23ac4ad687868cd7000476c81a3265614dc10b85bd0cd61cac0cc9429033634d40028047193a142c68486490f0e1d840c181ad1a4119ae14082af05620a946848d350a0e34a2013c6b10a0a32d46fc864b004d14d67408df30a0e3a22297cdd51b8e3744283c6b10a0907760e1853483473b6400082172672141c011802b0fea07743c58553035e14dc10b81e903d649ec66087311996068c358935683bb06bc29b82170422399465f927b03ba1cd40f78ead1cfa3a84358855326ae068a283ced90002085c10893390a5e141c2a9866b1cca349473e804303b6077493d8ea1197e3ab4013828105260a1c9b38df70e663a7a335c52f0aa6141c76c8001042e4ce43c5866b03d207647408d21008649ec744802705020a4c14393671be639fc399c50f210519ae99c852f0aa615443c7452f835e3b6429b8001042e084499c87330ed219ac7328d250e6a39f4021873103b649ec7508ead0d6214bc2bb8df70fba0abc700466b8e661da400082170fb20764690866b1b951f6699c87330ed237241158e608e6706bc3af8001042e4ce40d187330fb207643fac0ab1a3d1f660558d208f1f39841168e748f171e2c65d81d919711e2e0f181eb1cc11d7e29b87630ebe1d9a3b4c1af0a6a000410b821126721cc439a81eb1a3e44cc6e447359cca34946e7803d25651cc665c8c9d195e19ae02192b28a6b154c1be802b0a6e1cc2282c0350a6e192433896630f1a171c28387df0ae1009e35885370056075c01383530b96172433587f50a09009e3c5878d0fee1f7c33585c70a09000674980271d22000474a85372672398c2de82a50e5614d40f781e903e232f48e08e8d1d2e1cd484b87691b9914d674d82a5033243640cd80050012011c01e8d230a16143c2a08df5197a0ef474b8ec71506070c0d68e7a804f000474a85370a6a0ddc99c8e6305821e3c74980270332066c01e854128ad1e3e74981af00023a5429b853506ee4ce473185bd004e1ccc395967b2852076474d8e97197a39ec35885532a3215dc2978d230ed31f746fa80431c011cce2de92928c9300d4875402799920abc01a8df4800314d41bb93391cc6153402590cf034206bc14086491d22009c65e947f1d3a077474b8e8d1cf614b430e85530aea3a4c3ed927b05361d843b48e9b1d1e192c00040278c923a4499c8e630096009c74d927b1d25192699c8e63009615340d082a51d25009e99c8e630096153486781af0a6a0ddc2de86491cf607640ef91c11d1a3a5c84b861d0d623a4c28290e10fbe37d439980270fb1192699c8e63009615340d08281219e06bc29a837700a21e3c6fa802700da1cbc3248e8f05363a4a324c0e90c911e3e99c8e630a9a2b9229ad3391cc614d43c74ae5a1c23a4a3f0c0e921a914d629a93391cc62b940f68e9703b239ec2a987e10a5a07a40d785bd1d2632f41be802b06963a44664872b1d3604ec358804729be15dc69187dd1c031e247004cc9855e0ac46fa8e9b199243aa572c5352672398c2de90cf1d2a2b9474b85412cf652140ce94531a46011c15883bd1bea3a6c66490ca95cb4ce47318ae5008e06641578e9295cb1f8465e93391cc6433c74a837d005616f46fa8e8728a6348c1de96491d720024664943303363a6c2878ae51d8f0a3413d8e8e99930ac46644eb9833249ec664ccc91d35)) (q (ReplayFast.packedGroup 6 0x55643ad807d0a4614441a78e950d2621b4467491b8daa137c1d48cb890db22cc2b5886d20fa22fa436c34f11a51d6e2288873116222ec48d893f12865334411875b183e2474436491b88a2246c4674c1f89ca3ba248dc8b11176246c60f84a5894a21ec18194c6923722c443984512ab248e460f891b0ad60bec82a4ee1823a556a60fc30504ca4f72439c8b108a222ec78488b310e63a821f0c4cb07520f824a3c84d10960d14291851110861a4c83749278db6141a439c873001a006c05388b7124e3a5426983a90296137c04f93e30e921d3c60f87a312660d341c6492789ca3b82439c873128e58b4493494789a6052c9f188c50e921d3c8a787a3299a0e3443d9493090a3a540bc925090e7003400d814b1246251c26988c50dae21cc0bc8c02983f1b5460f879c9e1322cc45d88c3116e3a8423f82e92a613bc67d08fd304224162776c48b09b61102774c11d0922556a1c2c363278e52c21a8c6e92286499a1a7c4e909b21b6c91c850681730fec241856b06ce0e1205ac0b501720d3c1a84ee18db6136491f85069dbf0fe4229445188a23b3e45d8e1787f2003400f801b002a114ca744e0d88f215ea705ce171c160a1c1458e0c9d8f1a949ec4d659aca3c64784820f1a853aee7929650849f06b41274def82ee1cd2228c45111851ef61188718894b05340a5882688a3114445888b711760b7c0be90db213a12bc4878def084a0ea41f384c12872137c006801f0036005405380c91d76209c43a814b0daa027c25287bd0ea61e8c0ae838d01ea0d3489b88629d773aec4268a8381762a0a75dc14d0752137c36a94eb0f521d5c0a695fa9bdf531445f490f8616514222ac6570bed1146228845509ca243c7708303062a22ec00d801511a6136428380c90db637ba228c455121e3b8445d814d0606003400f801b002a53a426a8451297e04549a6910f0eae0b048a194d10cae45ba228c6d5029a137c46b8ecf08a1115622a88c2921f115445d88c3001a007c00d801529d21e6c0bc912b121e052c006801b116e300e26f83a909a64f8c04f80a70e92300c3ce490f8dae1b544a4449d8e9e1e8c1c64455893a003400f801b002a539424e8ec708aa235ca5f81152282431c3e390871dbe132475d4455860622ec24e8ec7248e4dac1fb890f09861152763c6d5098e3b1c7708303029a456c46b4ee1801a007c00d801529c93b1ea5f8115001a007c00d801529ca131c36a8303029a450488387570ee6450c4a0d4e305dd12763cd894087d70fac24e87c72c69250645d89410daa13ac24b811d29e64bd43e3914f1d8d25064a088d29dbf22ec1fc84f29283125c275811d29e61a7c1a28fcd11ae22fc36b8305273a421a3cdc11d297d11561a2892f1f9a2502228c30508aa11443cd4def81760c4c6f74ecf875222da763c69f11ae0c143844ebb868a003400f801b002a21047e6884c9d73108467f4eb18d4a45ea750c00d003e006c00a94e89d371a246644e978916110274ac4d720e533262458cc89d2703d40a584c9239d385e7058e17050a0a2479c4e9183e6596a747c47b24e13a3625a84b108e935966b2821904263dfa6b2cd79041a3592744cd3f1ac208546cb487d90fa13ba743d40f2cb13a1626d918282a7001c00481529cff02842689375293e1f2425087a12a3539ee26c84fa9ceb486c81e4e6d808e0abc0cc4e63891e1b12730c29b29e90cde11d83369a8b07bc6a24e01881e114a6fcc74927c50e1698383849beb35143624df39aea34fc1068d6087a30d9c1a683a9266648ec1e84dd585a2374608791da9b9b1b5c95d9151283516962d283451f99372ea82844b2539169624485a49b9348c490e4dc7838a3d8a69ac5e521e134c6063841c9a531b6c8484d2783663efa692c6d72b0d348e9f191972999348635082c52bc90e06a5291d725221e443d784590701347e36b870a9a130d2c1c64d03acce397a665c09f1cbe42940aa4cc9821e1112663c4f1089a4502660c48f2c5132ee1fd8cba997b0bec6954cbb860e05a265cd3d527c1064e18293dc82d317940c980bb02d132d62e2840723651c2e885870a995f10542814c9d815634b2572c7bf0d8d1dae0a4876b23d5152624791b9082e16448a984d70d8e11bc2a4474b813e1d2a558c35f256a04ea541c09f1a051fe6a0793c48fef1a6437d47f5831606240ff47e180260064064919e8a930e6c1d1854926f91ec623d834d07d20d9c3d847d982fa0c34a7c47bfa15a43cca58804923291e3e0a49277220a05922e7d31d0b2609a4b0b85cf0bea190a3c5c05900f516ee25685ba8ed33a140e68e608afb1a9c2be86cc8ebf0ac4a19474588e6423403c86cf21611cd613592a88e67527415c47318d064e0a395c4db09121a048ce472384d652aa2b9c02b0ae519be34783d683933d9c0e48f5c8cd71a94972936f0e31030635280c08c97429c3624649869a44ea1afc04906bd16967e6868109b62ac495c4535861e48348bd84bd25bd14be24584eb023a4f9ca86955b2629141e00d801f02a64dea282c4d311890d6638082a90df50d5e26d86db281908b620b90ac83eb16842fd804f895a4c2a001c3e70c8d000699c8e7900063b840fa804f00020844757804b0a9a068414d90cf035e49ec870821703da02ac6948d311a6a342469386b10fc107d62de81398156514a027c0030002) (ReplayFast.packedGroup 6 0x43d4439464b8db62c222b0c4890d4a12f425684e90ac2192a6c4c6db2b2d352636d899c9a2f073c77d4c9184b601f2645c30729464a721dcc3b919163242649c3bd18f12ff668b8bfc885b0634217842d192535160c6842f085a16bc2a38528992716bc9124c8d8a8214a21dcc3b919192ff65fe82a517fd29d621584312ad9060614a81808fcf0df453a4777808254fa393c6f51925069e3f38727034d17be2aa945b0eee17ba69cc2111ac643846864d279f9e35dc10b8f7c9a37573ca50820f1f2d3446ae78fc099f733ec10c821d041e3c3267dccc91a9208346b64cc98422086c69c4a6d852229b2645c3bd191532e616489f89927150c1e94c8d877632325e2c40b081e2f12617c47b238d307e17092a09787101c2078bc29833100467d4c039c7e48d470782911c992ed65ce834d17692f467ee8d7a89eb58c427a4b5d9be62d7478a820f1e092d7610c82131ef52b069e993cc956b0d749a1968c9507197cac24a7784ba56921aac37d06a90f6e31b83da8ce300d43384a75805659524bac4051ea11fde26887f692931354b0e47b189961ec20d4c06f0351251e2429664928b1a94b3c44c5898a38324a1c29b1cc124fe3528e628be70ebc2f9429b8536592a139c6e504e524ee01e8d44927346f41a7493789be558a0fdc1fb29dd24d624593509267101ca78403faaaa00fa497c30728dd24a6353855d2541249e8be80f51d81249626989250942127caeb492589a6027c1e292d90f46128c40986ea923f46049d3491b85ea2b5248cc04705560662489c29d01e209f244ccfb31e4e08646c441d3a6a63fd20b8c17103a606bc48880ab1131244615288929133074c1918899041616bc0b88e8b065a39e40d88eab118b087c6c141d383a64aa2440cf37043a34fa0e9d0cd064a089c44c820b04d608942d793d106da22020e4c1c9118a3cd40dc81c11e3507260e981c9038a07347b041d39df23bdc0e98efc918b06c40db8d26917706340908899290e00540618122916f16bc0574881883e220403e4899831a001c00d808d0245224e0cd81990a1a2226003820a910b344c68d82871a2105c6a4b81708fef0fbc831417182e2023410585af0a3a143418581210186521c2db8225023a5144257950d067a0b443fb82fc88e3125403b813c82e30c2c275817102e612bc25b84bd2ba650f4126826704d64f4405590cd08e20f9420f888112ea2b0455a8ab92481220e6dd9079043e3d3a440cef31dce1844777487794d229dc32f8a748a2f143c28b48758992224a439c995108713240a58873144a0c0c9b58809169e210c18e87c70f92431c88a95bb2c7121ce0a584c910e62d3c36b8305118e56d2439cedf10c62cea436c6092d11210e26487e509e62d2c436884300f921b62018b2e90c7182408e8311018e5a240ba846f2535213e3e49115013a4ea2421c8bd117e1a94b1f909f15262b2c1619179063520de5a591ed159520a616f849702ee4bda0abc7492451026e267809b01f6055a410c3450cae198432f88291992210a402c259228d1f3e2488e7a8e971184890470b8582498229ac1770a690e6e1cd891082d30fec0b441678292059a35ac7a31026494a1f8c0f523510d3e1a788a887d70c049a6434f87e23a8445d834f07d60fdc229445189d21ad21f5c3eb00f90d3e46183eb00fa0d3c22888bb0e161d2a3adc75124f91d2ea1c8e95108624cc0a584d5287224cc0be8c2f1236247a138c83704e241b2385c34f0e1650e4469470b8866148c2288511069e50e4349865f02fa3bd21f5cecf07d51ad6888892687d70fac46144a5861e51421f5c34f1176003400d817d287253149ef80a7116e0fac421893302961b5460143eb869e05f486d83e7298a50e424884e508a222ec25283eb27d23b82252c8bb08a2006c00a816101922a0c4a3883687d7209c431874b10ed0f8670588888737197c48c434f87e20fac458845111760d3c70b800d003e006c00a94e9118612942678495068a003400f83470036005420b9259073615a41f091b9095a51e48b1869f0d6a249446288748d6b11f436a865f06a1129646192591d2a22fa1f0d08b02960f84a66881d222a052c8eb82c927c622021f0d08b094a137c49d92591d2a252459c83e11269129625284c9254e22142bdc25f0f9d12965ae884e869f0fc41f588b108a222ec76788c300fa3a84006851f003614441a788b70af6234a1a7c48d04ca064c272834f1dc212922bdc4d50dca052c04f85c51236029c2e98c188adf135493e8753102e17da204c6d7060a179438543eb88a221cc3ad83eb0ade136c2bd86b51272245c23f83450916212c22084c901ea1e1420446b588a222c4439875b07d615bc2bd84db068a122c8d291830cae208440286b50ad622ca35ac6b5058a2222402c00d003e006c00a880523021f94a7448218eb6230a2bdc4db127e24dc1a2848b10923a4c220456f8eb621cc494841907e22f442289559068a208448a8937125e2484261834d0af654a483486b1113215bc81382d5110520863ad8873125210641f884512ab222cc1a2856b20d222dc1a688be87e3114446743eb90e61d6c03e845111760fac49c8917128a0fdcb02882087d70fc40a584512ab222ec20c8929192641d4489856b1232243436a83ea87e31144aac88bb108a20dc13883f1083241d23adc45110e6))) (q (q (ReplayFast.packedGroup 6 0xbf419c4d17801201ea60fc4c90fd109d636d8ad280c71b6c031827515a52a2e0a584c72b6d279e0868107262d09d60318275023a1b8413c86db062a0be425e900313ce0c44821817515860b947d0807d044a579a4f3c06304ea12b43a38acd1d622b0c4be8ad1109f213c3f2474782f24be2325d301183d09d603182750db60c5417c864b0e8e20de0bf8ed88e8f018c4be8747158601f4ad98ac9089e2b1a3a3c14909aa099491b809f158d192e0318a0481e703cc3e44275a1d25624503402d81d200b43a3827481e7122c6a440638db60c5417c8d8901e6018a176c6a5091e534429e86cc81e71a9437084b509d2125c13c80f301ea04bc092952f254252fc9df853d231206248b640f38dc209e435286e30db612b407982ed254214f496183451516062474142ed8dc209e407986db095a0b847078a8a81e7125c35286e10dc612d427486c90d8a04a4a5f8c8c80c7018c36d831505f203cc21986691a2d03ce3258d8901e6018c36d831505f21b8436884ad05da266c81186db0da2135441b86e9102a1d444f38d178d2e41724f3c6e10db612b41d180f524fa2c1a41bc293050e2c1c93e93992ce50bb6160812f06360e8c3bc877b170627a43b891152286052c17684d5103748548b7464b9b1203cc03186db062a0be437086d1095a0b14967866106361dec8a191dd099a1354811812f026e43d4325480d9a2e3dc2325c95b13d205e48e489e68747122c87a40f38602018c36d86e1097a1b4425683a30c9603cc406928d129e28ac33091c9298215bc5138a2501ea124487a480d81e6018c180864b07461b44406881b1d66383441b80fd0add20de41b8b469c1b19843348b4a90371b6c18a82f900c61b8437184bd095a122c8398e6321ea041c086812f024a383416286611035383698b8a2a9037408434a95130a863cbc873901c901b03cc03183010c960e8c3688179129e215c42a8a2b09aa0b14330880d298215bc03e8a2501ea500a079ce3f00c60c041d184bd0da212b407990bb1d2503ce71f80630c960e8c3688e0d1d66392432586d100c61b6c18a82f90dc209e41808e3f07463834759814b1d0e047425e81750f36398407986a50cd2206c07e8e8f1182393459193150d3614f4972935b00ee090c70d4eb3932e206c4ca4e1b9c3639264218b469c37206c07e8a951c3632dc0e18e489c1b1a9418086d11c1a05e42888513129e28948bc949109aa19a403e82c11019398624b86a5074612b473090bb1c1a04bc366853d0d91398671f806306020e8c25e86d11cc23a4e9468e87944a206c5134e61892e1a9437086db025e1b348b086c89c7f1b6c18a82f900c61b8413c864b074639846f98e3e9d074c043b24e3f8912398c2569183068a461471f854d275e04bc75d4e6180c6192c1d18685091238347318e610f36215a731c82b10aa2304431814b117235243e492f49cc31a1471fc3010dc2459c9724e0d86021b8425690bb02f24b9442b885522cd37ceb4294d082df04740bc816e901b20348d6464b87460c0403186db062a0be44c58a1b09aa229445486e104f21b8c25e86d1095a04740b781791606206c8f68b01160e122c3528e8d0c964614086812f0d963aec98096588c97229445486570d0a1ba4294881506de46043f48afa87470c0403186e10dc61b4418188a91316229426a864b05820b0c1629465296a4c04352849729221b2c581865710361ba458088151be61a148c08afb0a5213cc03c836f07ce0e8a325c3031316052445288a90602018c37086db095a192c57d8e8f1602122c6f98b031c1a43d48c2916925c938360a484d50606229445483010da212b407a81590ea6205c8ee94b5217604bca484d4989aa1b442569115228635240ac4df389aa1b44256847f2a0a1f2488a914324ee352693186e88c970c0c45288a906021b8436884ad0c962c0c40d91ed160252d435292db0e23459c38e464b892a052426a83030da212b48dc807d235a1dec88a91432452056437492631601018e36d864b00c656546f9464b8dc209e2031c64b092e1a9436d80631a921b344688711153535261708a9a8e231b8437186db11a64c02031c64b092e1a9436d831505f21b8425e84b9096a12b40d782c31a923afc80a92a12a5e14f434d8e872aba3cbc096812519ce1c440da80631ec935260d7864b092e1a9436d831505f21b8437184b5095a13a4706812f025204d4b3b94f300c632346a48f7119b2073c3628e0f1df535260d78d490c961b6c18a82f9095a38fc0e181b7196e334c07e876529322d3271fc1af0d4a1b8436d84ad19e606d43628f411c1f1d942a592c2991b1b0c9df8e3503123232706c1af0d4a3b341298ea304523a0c7068ed30d86249c9d780472cb138362b481c3036e1b14661893b1cd1192e32586db1c1a28b436d95949c1b1b6c5af8d490db60c5417c864b1c1a455436d8b552b1a1b6c5a68e0f09220b1437086db095a45ac87a4e178a0a2d0a707c4ad25f1383636d8a2c9bfb04bc87a4df38db6192c51649279d6637f41468ed690e71dec18e464b862236246a486db062a0be432586db097a04740bc817501622d5443984c9023a218c5a183f91be62d7c758849700fa4e9c13287c90fa644543c1873f124d37ce162902290e705e436d86e116aa13240a584ad058204dc097963d00fa3ac45af848123ca) (ReplayFast.packedGroup 6 0xa4c79082a11fe92576a1c817712b93c7604e87b89d8b02ac7404daf9b5e086c6a14e8184a2511c10d82191b8539c677783311fe51da673887691d0139c678e8ec5036639c278ec1b70382399a3a5c74b24a13c6e00b944e9d8739bc76182831d6d3c3609082770e053c26a288efd895e1d1a645c6a501821c623abc4d51032322c9d98757228608744a44c8b8292322a77cd12701ea4e5c93e4ef79dee0c04463927c9def05dc08e965d25192a4654889f89de7131c9f0840326612a464b48a8d0daa0524aec8a909dd31a94060935e8ca309e4a0c86512a5d1c4e20385c50e253b8616d943502753b7e26495b52b722c140a380b124d13b4e202937501fa1f2488a920a9d9f04740bf4d7f99f63c747c182131afd1e9604f87510f4a4b1c9f14ebf89aa101c04f85c50e264f8a749d25d2b693a3e6c78f2d04263e3a724d4b514551e162648785210d38fe14182871ea9057e192815e9c370c9c0af4e0fa12a551a706d1c1212d163e2c7908c9b1325a4164899a9a933a2410b821f1e0934be6978d491f760a0c78f4d4985220a1c7894d2f9f8a3c541458fb08d17136c3454a9785aa2a5a22bc69f08ae4a5a66cc4670b664632662d4b121de43ca646c41525612b3e0bc811d2cd524a607e9229124f42a421c491f892e0b649324537865e3aba1a9c53700620d4a46ecea7198a035c69748cb8a1651f22cec54103da16722cdc54103da166a40dcfa71b72084c7a6476d8a8e43823adc4c9112e0552389c4a109462b3c1e24711829656c234dc691230913d62e384f48c971b8437191bf0e210b9617294408ac33f6c7a58283200d0a5e0a584d52b2245ba13ad04328aa400a0b2c18b031a0922079c749089a232a060c71304ea03040318165052e03cc0a586d123da38fc2b0951f119a192c5a54561aa3e233a079c2750e2603040318165052e547c0a58ad124de56ac0799520852f12b4031909d159a018c0b284ad213a1c4c37086db052e03d407e951f0ac1192e245826b11b90a5e03181652a3e12b484e871304ea030446188c116a6198434d864b168e122c3b68297058e1d6a3b6c4ad213a2304461848b03221d6e54a826d11b91a6e3ad876c8c97052c9f745b19e760a14796436f8806428c9f0416584ea1c4c060806302ca1b6c17e8ed882cb0c341b7816506e7103c03e416582ca12b484e88c10dc21b6c2569071128a16c4731869a86df12b484e86e10db60dcc8388497128a1a6c73185b102960dba1b9c37302cb12b484e8b530dc21b6c2568acd02ca53042b0c3a3168d0dce256814b09aa1b8436d84f30f9244548a181590bee03d41d195210db612b437080f507463834568416589aa03d493e8753102e05921b7c8c109aa13cc6a487c882cb477c5a9406382ca247c70d84970d4a1b6c17c871304ea03040a580630dc21b8c25a84ad09d222b413c8b15116238fc5898d890a520dbc746864b151e1584904892906e64a022b0d677024e249c1b993f886df1a942ad836f0d8a2c3432b847f2a4d0dceaa88e0e82cb247c70d871304ea0304031816500c6030470d891f092e12b427d83e721761d1c35286db05f21c4c0a586e10dc612d4274830125ca09e44568a1d11625244b3b812f025232341ec856116222c4c979815682cb206c3ab8497095a13ec1f38747029622b466c87490d4a12d425684e9116228740b29615022a1134588847524e20dcc5898d89231133660a593e3161d206e0a584d50da244543b9914310360512406c80d19b138fe23c92709c371c4c13a80c100c62b1426a86e10db612b458c91df298220543a8927d01ea0e8c589491f80c62b1242cc4d527c6171404f94fa8183247c42c80c100f936262448e1a90b32164256909d1605237637184ad061a17f43d6940090b32b0c13a86d123da547c58340c19586247c256909d1b121c4c42c814904ea135406088df299623742448d490f924e9a060cd890d4a03049b8834e818303046c44e1b8a7e1a14362485980c6216457c491f80c62be242ccd89130a216242dc91f102921666c4885b10b203026c4c06315f22b0c13a871309aa1b8436d84bd0da212b46c484a5213a2e2c51d866102921ba440a87510f6e484c5bf91d30745362671f8b06908f28fca658b828e27262c70d8e4904ea25f4389882d1d260304a8f88468e2739244be8e1b04ea1c4c7638e928e27392413a897d1d1e386c36d87131b12265c17e833905b6266c4b486612b4e583a6c4c7131c923a3c36d82df1b113aceb0484ee9d1f25f470d82751d1e3a4e4cd93d7132d3a3e72486e10db612b483894ad0a7a1a6c7318e8f105616c2747c30d1c91386e70d8e489d0f18248d14e61a04a0cbc8214e4980c6263271fc6612b351eb63d6853f0c8516c637092e5295a25142d842758db6267425e8275094a392213ac6db04ea018c58d86db095a42745aa42758db609d4516453f8a7e14f48c142759c7e09d4724830d25ca1b6c73091150f9258ec2408b5e9cc34b9437086db095a052493b922901ea0e8c5a64e3f9c921b8436d84bd095a13a471f9071295a25142ab869b1cc2398c46890a69d070a3c7934e63868a52fc09294989cc30b7c38986db1b1138fe3898e49097a514471f82750dc21b6c2568b55099228b45af8149090247945a6933f0745392603186db163538fe03186db1636386e256909c9b13)) (q (ReplayFast.packedGroup 6 0x16c470c4003840e50e470d8b5705e2005c0a58003245244543e48e1b1e3a081c0c68095065e4dd446b8b61081e173c1664003840e386c15191150f9214745a784db040e43340c680950662386c19782f50856122c001812d020e04340fe820526c606ac29f948711ae12c4047820924be12fc294846b0ca9000e24580170992081c0c683311c360cbc17a919308821a2c8c283450dea19e4a0c89f716c2097424082cd09de17e4001451da872386c5ab42a3840e50e400b82f10662386c19782f50a3a2fc404e84db0916055407a91850de21bd442382a28a3b052cb4d420782ee50e410382f1002e052c04a8331065e0c9c17a86d70ffe0c2417787750ea212c428e809d02aa0a141448f308fff052c51384c9013a056c88a87c9183e506c50f8a2b00f2165c10242f1802e0254198832f05ea0bc43ff8a851b6244543e484c928362c1c8c9868122261814697825d00f92a1617880f509b60cc419782f50916461437886f5108e38f2151c331065e0a8ca0c8bc1043634fc1428d3c908f03d48c28f1b1c76447c13e80a513ee2f040438211043630c23ffd439160511fe2b4912c85e30bc407e8b0085e350e40bb82f108fe2e0c5bf9387147111fe78e884717150bc61978331012a0bc4096820502ee50e42c9859708fe2a143ff8b89013a09740558d3a8fff532c51e825d1e4111fe5bf8a3916da052404e840b08fe1ffa542cc0b16de28ec542847b23a1302e3f88a85852231d2178c32f06622a1204ac09505e22a32542ce3107aa386437a821b1cb90bc604a82f1090f0bd456142f184aa0cc40c88f20812b025470d8a9d04aa02547928331065e121c17849f793ee2a1471182891f612a1614782831c4127de78a902d1c11121e055809d054734ec6ba828305220a3c6b98d810546343a178c2f5012a386c56a40958662025479082f105ea09546438095061202ac0e3c327187a30ec1988d431aca36cc793409585e21b5c198832705ea310c37c86f51816071c0bb89f7061202541068c531fb2315474184871c4e2a14a4494ec812b0bd44b3814b21f6025437a86f9064e0bbc6268c4b0eea3a0c3a8848702b6133c54241c79886302c87d86f30df20cbc62b81c5041a071c6248c4d2432337262bcc4318160bc41988c5d0dea1be419882f503a61be417a87771d05074e243948903a62b2a605cc430de61be4198832f18ae302c5ae81c519373e1c1098d829817302c606cc5b18ba50ea605c1c504323034605943a98af0bc417a8a7e98870bc4198832f05ea310c1848e0f0156315c643c17713ed315e0e28c45918a3fca621c331064e310c055880298873c9c10f8fd6913352943a448039b5e35e236ed3a502b5147644c8fb285e31b5c198891301ea147437a82a3190e1b7470882831ffa081c0a582f10eea1d440aa8219043e3eda36ec9130a3a1bd437886f70662511c6218c4510051476198851d1e421b7437c8ec48dbf001ca1146dd8a3a244c63a833105ea3c7c37d86dd0dbe420c62b82871e523ff410e90f91a79315e78790f91a9514764898c7506620bd41488c9b1c8a147410d821918ae3d243bb8c1c98af1be47878dc11113021c840451d9c8a0cc419782f51a5e315c84180ed0a3a3d2437c84db1e1e22240894f499e921bea722c331065e0bd436e8e452106086c6974f4986621bcca1d8e8327913c7e63a82f51e92311478f4f49987e5864619c28718653c7e3798913066250ec7418f119a9a3c841078f109d071bcc4014e4585ea1b7437990831eb931d6198832f18e63cec7e38c75041a3a0c7cc8db38df21bcca1d4913865e0cc46d986f5122638f671e809d002d38f67e49447051e3a0c6ba491385ea36cc37a8e1106620cbc4898283051e39147038087014a002413e8e3c9c8b081c1068f50922736cc37b86f10dea3844198832f18863c7c70c8f53188a0a1410894251e22244caa34e1186620cbc707ce831f8d36ce19783d49913087479b43d587aa322414882931c31322672282951e7502b6286850f251e082a00bc2f5190e09dc0048017096243247928331064e262c0568f7d1ac9321e792898b1efa3dfc37a86f10dee0cc419382f51cc2321c4be8c531c224f1c7a64c879efe1bd437886f706620c9c17a8c871f4632248328e0f043a086c2868db326ce3d2a793c219043a3d2244ccf271132086c106900521f63e2a7c1c54121c13dfe17a8f2513163df4193897d20ce398414390069efb0c240bb894e8e8302ac6cd46738ce619fc2c987409e9b389c1428fb29e330cc47904e119c223df478c8c3d1e9208747a64f7d85063ecc10d90049d0740dc10d8f3a9c6f152c9b34e119c223a0c71b4e1185060a147084f7b9f7a3e641068211041e3cec81b93691b353d9e01e81989ec33f9c67f44b184f209dc28e80170415129e25384b10df53d765368ffb051640d27a8cf35051e387479cc2151c553cd69908f7a9e4b386c4cf4e079c3e387410d8e0692bb50e40bb895d01fa133c8be8749222a52943e49087144d25760bb8331065e0c9c17a8f251e6a25744a786d706123944ac382851cc13cd632b86651e723cd41848e6092bb04b407a83270fe225741848c89190e419c67c86f70de21bd49e380d71e9b200c6d74f398dae195c33282872cea3cd64b0825d04aa1b1c4af859312953c967e38fbd22263c7e7188fbd051e) (q (ReplayFast.packedGroup 6 0x21645c08a6b16fe50e45f54b7f9702027c5f9889991324ea242ccb2f1c1e389c42c94391a062dfa42cc40710b22e12713cb2f1c1e388c3888a6f2872340c5344e239c22383c6fc8b2e97d7492c5f54e119c2231a208cc30d023131a65a68e0f18d22cba70dc4110a0538565a6807d124a2cba6fcd4a51bf13846a5d8b4e926f0fbc49b443d8d4a3d7c21e4e0f8292052c51c4e098b96370a20fc36d083d1d6e051875a9b9b28a43e449258b8a101c4924a29a286445451446ff895612e437f4453880a114a634cc691601371e6b7807c9b5f0b443914d7f82aa486c0724d7d8daa35be26a960323c256d26b2c2d31915358e22d87ea9abb131c36a8eb29aaf05dc16f87349aa30c1491b4d4b82424c540b94d4989924e9a663c09d285921d60a584c90606202418e8cc702b6036c0668874998f1d2488a90c70f92331a6a1c0c1241934f60bb811d0dae13245a58dcd0fca01f418087c702e6453c06392cd167534ee2648b4b1a371f94688c7c917eb44544cc48979a22132468d8a25224e03d469d8bf517f2103c44b927c9a77449c07a84c9117a22fc77b8b4c9a4f1a2cadf4d1ba4962d3a68cc7c70f921dc488a802da28600b2688c6d70daa2fe2421c8431625343e13295c5274d33ee001833c99d7030498541c9838a0722674c25d26d92c161f38b0490cf0b14190486590ca219c84f4ca9ab8601f2651c3e5069d327e88a950299371f24b1d4c87ab6a128cb014c7584d64f92635c2e10b9d00b60a5967309aa45bc93e93a9242a00b2385c31b0e1649f235ac6b50fed31a636a95d88a0313642804c5da81e4b8209ec49102f2047409e4c5b8506221a62bc27b1c693156021965898a736ac82c82171f41312e88c86fc9893085c6744c43a232467261ece231f8a0a347d84c3b9a923e5c74482131e6d1c5678d941c8c9b1c5432686ac986308f47834a6d9862307c10d8a6c98630a0c1438d4a9827304c7ff8f2d0522404a60fcd3d1e2608747944c139c7e3cec1459038809317447e6918d00924a1c9a74c119b820a346c54c0da7724f1437e4c0bacae3f1a5e0cfd31227244c7d041c5978207140f38c0b1f8e06c47b54c0b8366371a5e0cf3b1e4207440dc8cd503ce3bfa0e5c1c51e763c840e88cd4838b072c67581c519c5072e0e5935497073e84ab78fd296db0d1c1a483dd069d2bc6169938e95db26444c789930f622652565d48d0c852a162658c2e8bf317fc1a785f89423137cab54a0b8d064e6a0deca0b037a06ec6544a0b993e07546ab491b994635440e18d7c9227083c6d548539a4e214c489820f1b49244e7cf8853843a08446b1410d821a3822428c2931ced211eaf88eae8dbb002c00e81128cab03f47c49212835706ac4894487892e15f488c96172a5d071e42384870dba246c32a800305ea50e40a5809d038e21444298a130992056c3a691150f661f2460f941b1416285c2c882df2c861b1c39593250cae446c50841c7813a052c36b8309038e2b32423d43905ea195436e848712362a144238aec950b0bd432a86dd1236121c42382f50caa121c48d800314260c2412e8edc923752ec48d4a1581fa133c855921292bb3ec4791821b1ff5048e98a812292273cd478a48d78916005a423d24b1c022852401c4bf0fff1b7c45043c387fe0d341e1477580021ffc3ba8eaa8fff000474c4775841a39ca36ec2f512f91a2e01c9133200107f667d81fc8cab0c2c32a4679818e0d3a32ad43905ea2b3424382f500061954229897c8cab04740b980c707f22b222d8d39702b505ee01e947f278a1b1a00bc4db22721fe4742400382f60bd400191391c360cbc00b8f251616052c2d893c71f061b1c5b093ef169e122c74245b1829619542d88b4f27de48a45b0874d0f6619e432b93bd28722d5a33cc6c72332165c5958439167116c689c85b08cab44e407e8b4f0b63136c24587f9088f136c223453f843a3de228ecf851ade08747d542cd859a083c10b8e2a859b343c1088d18815b02b414d81a083a7346c688401783a6005c0bd82f5000644e404e851d0a7e50e40bb8b03143613240a4815b222a1f241668fcd29962c0229fc30902f60bd4001913902ee25747768a248a3b005c04e81d300060cbc07a93c71f06055436391150f920b34184943902ee289c3f28a2a859b2c1ca1c87e51605074e00b809d2872005c0bd81d302961b5c17a8003227225740e38b4709b6122c3fc918283a750e40bb8b03143613240a4815b0e92445486387c9269a1134277840515f905ee00b809d064e0bd470d8003002e2b541988ac302f62b4489c8fcd059a1b5c0a58acb099e056c3a48771286e0bba0bdc14b15aa074c1848a0502f62b34178c09d09921b720e9c6d7029602740e394391599071e26488c702b5000e0e980030156071c10c800306620c9c6b28c111006304c6d940038006386c17a8ad5059b2b0c184817714090a8e10682111ea5082610682191ae1081e64d8f2083a70cc462d8209040e1bd437c800306620bd462e8f211f0e084c6c18e8303a5082610386f30df20cc4606420786623fcc19880ab118a3c620fecd7f03fa087c78041fd9a7608546ae41aba72a06aa001c00305ea444c48941ab9e0a084479b410d9c0e084470a400380060bc4198832f064e02540868ffd18d231ac74786f91d0504361728f4b05ca0a0c730409595e2) (ReplayFast.packedGroup 6 0x289a1a1c14b06851cb6585814b24522b5238ec77b222a2aea385caa91419199e1838b508bc30c142f0465d903a209488a87830e15061e0c3807c8bc344bc7a1871d101d061e0c38013099e2c240a58b6306870c1466341879422061c65a8afc830f32d413286d309c2133c212814b060a347cad19237063a17842f185e50cba199c04b87790ee21e740c383430e5928460098b0b029635f2125c083049524e60a48307198d234e84d957291230c1456144f588f2103c27a488f85f63b3243acb0910db28b49258b548eff284440e471dab0e03dc86a46d9899e19a49bc938888774edc21d4635860e05245a8917301ea04548af462da10e1f248a187a1099e11d4665838d094645622b7cb7b0a0a2dda22ad0c72c71004e00984550ade438c0bc8b0714562cd42828b410c5a56cc03e462d813e133c13289328c0f02ac65e460388f657222fdd5010efd15be22a8013099e2d7cb378a2b0ade01f4ad98b410a0a2cd22b7d66f14560524ada8d6f0e9e127c3d193b11669115622a8013099e2d4c23c84f10f924454515814927c62cd223ac405013e527a22ac01310c6047422a41a98352201a22ac4cf16a611e427887c90fa644543c1899916f60fe476f43f782162a5a122c31103ea04841a7812283eb0c4443680c708e605ca031c71d0e3611cc8ae405f8cae55c43a6401380be0c54122966f0026018a0b7ce7d1d52070c65f404f958e1414564401383ea0d3c35282d9213e4a840098019001606240c6804f019205bc98584ad233e18fc957416f8c6a05ba122c05f062a09140314375831a062419581fc85db04d476c4245848a525435282d92a5e195c18a84972c7e4a848a9816122c612e4176909f11822294b1388d085db0d1c006834f127217ec0bf86390c7e4ddc1f28af304760acc15a8f06848b3ac442b8855213d05be05381fc809f18e4316804f255d018e031924c80bf01f402f816f05da59bc274831500c613642838c8b0d4a1c5c12282310c120af442a81490312063c1328c8b06020fdc32b80f3112202ec8868ddf18b6375a176c16f062a0be41328c8b0d4a018c38b82311fa503ce0a480f2857b1a9424b82bd09b2533c895871709d24bb48b394d1127e1bec21782e102524f0485942bd9ebe0af2079d22901e6426215ec4d90cfe1bea0b7c26505b2534433b86570d4a125c36682ed292a59bc267816f0d4a0af446881630e3a4c2c18088d3096a052427491892b964efa15ec4e906b6229445481630cd64c2c18084b523121b64b20416f84ca534432b82ed145a1a9442a81630e3a4c2c18086d12b41058e304834f22cd017e02f807c82a34624985405f8ade0c5402f817f02a20c5403186a5099e058c38f83011a1d058e207826508f2133c27887cd0fde125c35285df0c1218a42b481630fe2195c36582c12c79058e07e8ac902c628120a8c4cf1a1e0c0424b847909e21f1c86387c9222a1f343f782d904ca1a940a8814924ee21d407a816f2cd61c7c08a84b926b2545c57f4151899e11e427887c9222a52545168ebf1441017e2b7805f062a018c08e8479099e13c43e687ef0fa61cfc3c184970d4a13a443183110e3e177c3038265081e58f431482c10ad21b2c32b87f101ea03f476081410162019c8498175207a12dc0a8847500b20dd4447807721d9017e2b7949505b21e6c08e8479099e13c43e687ef0fa61cfc3e49143222a125c352831104b6103c15e871f097a3a340ba805f016202f40718067285e03d4082810b22fa229401042bd82de180c8be818f0312234407a8455057915be03e8aeb16fe0c540bf82650ade4a2c9868609048a08c46e79581144d2dfe94c856f96aa2c0c56680fd0cd215ba575d49516062d543888b308c071a942ef86070c0618a48b29294957f12bc0b64abba4522b320b7c8a9114a1a942ef86090c0e180c57f916502dd29ae8f086e694d3289c5028a2d0c4b03f49fb43f7a99e0f9c98685df25160c0426c86db091e1a94a6886250582542a0b7c6cb07ee4dca062c747095e05ba05fc0bf018a0082073c0e7080239d2496c07d09fb13f45a5492b829224aa42cc4d52a0513f64968859160209945348193144a2d3c0bc831122ee218c1a784fd06420b0445e966c89fb05e4248816f095e13f41f3872501621dec3bf91150e76038c033813d01ea49f45a64a6982920994580830312570c743bd9115125524ce0a48303246d24b60ae884292574f8c59747f392661fcc9d848439602210c5a3485982ba2c4a016c773005905760ae89948ffb0b7c24b868329724914a87922323fe18e45b647438bb2172c8d544f38bb246aa0aecb0109e605746ab8d3b09e605dc48784af25f22d1a279c4f3160104063a1810089e731a4a1c8e0f165e134c7118a69080a599c279415d80fa2c0442c8b2f02ba50e40a587fd224e03d45a38d49214a47aa3fec7fd287224aa3fed1112872027c0a584d317e248846a4415d965e21643fe815d112f0c2c784415d8e0a2cbc203809f1256449c07a815d112e2fba0aec14b09a61714a7d815c925734f45a347fd880e027c0a5811d09a624ac9f48bf90b8a53ec0ae80f5224e455c5fb82db05a22afc3fe8aea9257052c49596671a9124ae203809f029605dc2698bf117de24ac4968985094a17149f08bed029e0544a7d881302ba1fbc07a8ee12a822aea42ccb2f1c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431c3d3816701620c6492c94cf082a0d7449491d516410d7657e891d16590c660a492290e921e9c8638b3723aa24a45a188d31651094e0dc8253299e105402742538372133c5698ac7013e4eca0dcca050372496407e809d14420f3c50f41b9940a03f4516871d144103ce1d3818705de017c0dc80f3074e0c1c84387c72c5e421c3e49115029211e426795bb267503ce0dc830702922b3407e80f32452195c3a49115218e1dec598934d014624a4226880116460d2c2c89287211a209418c8a94837306e451390870fa61e0c1298321058628120dcc1b9145a27e4219831505c24c74302865702fe4c9407a86dd226a21ac2e741d1a78e05020dcc6e514d1017e009818705de0e9c16c83fd062a18e402f81490a92133c18985e103722cdc0e886c70cae1d5a0e8c3070866161c1ae8b2904be10041a68fd50c7e417a0dcc307225e20647a1865703a206e43638cf903ce3dda2f0c013030e0bbc1d382d907fa18e402f85e11536052431c82d90a92133c3028657166e1d5e59493e3215230ba2f0c3a70026061c17782d907fa18e402f8307099e1b4c3ab85e1151918e616c84970afa1a0c31c924480bf133ca83805f143628840a5825f2b99017e2a484cf101229045008a6114b6052c30293e308f60d3402f480993f21d5e66086050d3e195c89843fd874e0bbc0c38013099e10cc18a83132a0e1d5c40483fd10ea1a0c92285910b0e0d74436825320ce418421a8b5090db2a349b58a9487fb0ff41d348098eae0bbc1d38187035e4c8c43a83a716661b4c2f08b028eaf0bbc0099507074e061c26787571012247c922869f0b22286c5138a1f14421b5c23c93ba901321b45204757862a1b9417780130626541c0bf888e8c8b096440c43fd899e20649d98757103a450c10e961c874f0bbc0c3801307fa133ca83864505820b845858ad5153a03f412f83a68c8b19142a48a2f029221e2322cb5708f228bc0a48b0b15aa508459c865712521b1c2c88b2a87fb004c0c382ef092e0b643228683248a282c2c883fd0c73533c26c84150c7218fc8cd834f06ea310a1feca2f02922ce49f191150f922d5c1fe8b2a8c8b0b64009818705de20243228b0b16c615243fa8549099e181432b8b39013a4ea43a687b3185e2caa322c2d90a92290c5318a5d0296027c9f186450e9e280c39d8a109013004c177887b2a0e2d5c0a484cf210e202418e87c70f922c2c5b1877122861b544a0487b85de004c517487996722cac4948ad48feb052454e8b391656249c9f1472da31a4ff2322ca630a9229741a6847b0802125c2be887b10f2164c302968b0cae45949a48a67082a4afa177c01305de191416082d905c21fd423c872d210e379c3e987830642097c54647f585c20b64160923916ae203c26789488c8b004c0c3864505dd1fa604f83ce8c8b1fd491c84cf0c8a1fa45118479210e1f2488a889101fa3b4c8be8afc9123224453f825f2675288e3f484cf101e20944a4c94901fa2a5412f83a7062e1dec88a8155013e2dd24a4ca8715ae097c0a58e928fd3133c5ab847915aa03f47698b79284245f432b91150d8e1f242c887e9178d209654a82c315991fd6922859104b248e408e84cf0fea209423c908726761f243e98305222a1e0c57d840b1dbd20969228591264609645818a95164601ac0738b30901f0c1458147f5813a49142c8923916ae2c2c595814b0816527a322c593263a181413487f508de1a8c33f85cf07c717e41a4938b069d0d0e10f8d2a85df061c17781792b2e04740bc8747095e05b49ef849705b22b3c97b805528d218141598ed885df004c1a183e305de421c3e491151612052c9148ad285df11e4a8287c9228644543e387710c4a133c56a86d312922b0c0a5830505dd0f8e5aa8b5716060c1436c8acc8687203c0c384cf0686421c3e4911507c62664584462d813e42121f1c343210e1f2454590870fa61cfc3228a8d04be2bf4316874515fe0f8c57d4645a10e1f1c8a788a511521f248a189490b7a49cc32b86d3222a11e416c811d092e133c2c983f704d21b2c34f91a70e0e0c042ef88250c8a02c458242efa742085c1774343899e0d0c5814a1184be1d12493c25f24361d12407c013101e2d8c23c95050f92445400984cf0c69209608e8175100e051c8e9932e901f004c5ab4745880201ac81e471d8cd2027c59f8154879f249c0aa43a7a4ba45f20c3c18700f909862cb935b05c21d120c3c18700260f3c26782650e3a203ca67923907ce09942678939140a03f46d887490e9e44548a7873b0f461dec53b832104c202c416089f9104a128424f83a7142211bc34f87070bbe17941f28a22942354bc9ad86572252287a412d3b11441203e26782650e3a533c91c8ad501fa0f9c6d8874f0e7629dc0588a2f02921eac5a288d3167224a4595471da472247ca83869f0e3a0c743bc914f2582331a38ed507063a1dec88a863593322c2a1e7c0130c6a1c7440784cf1a1e541c2678d0f060a0c0484387c9222a04742678ac301fa48a490b8147094205d41e780c715fd1c7640782651606052c182871d0639203e5ab872da10e1f2488a872c8c6b004c267880f1422209416c86349423133c5ab8825aa0e343a407c013104a047413284cf101e2c0c04e814b1aa1209608e8b57101f421c20787c90fa644543c18ede8c6b0c540bf82650c6a) (ReplayFast.packedGroup 6 0xc5a05ac02d022e0f8c3298485166a2d84583835d029637e49289259103e05e405a435d805a2cd45b08b0700fa134c04f835d0296099491b43e3822e194c26b848509ca00b436d90c52cde06e472484a10a0e4f8c269809f0e9248dc863826500fa207c92b85fd094e15ba08bc02d16be0f8c0168b3516c2045c58343e3805a194c26b8b3509c22c1c04f85a1052e0f8c5a044e189aa178459a442989ae1d1a213c2a7055243ca1f1c3ef0c710e36271877a816b297c437887114fa296453284d327c6138436b83a90e921d3c49b879d0f4e1e8c2f485e7084e10a41f180b507191d1604f840709a646b4374c77b0f024454374472b89aa0524183912f0da6195c87980f522051ba63d292dd02a91b1607a95dc8d770c0caed887289c7135488a914309c61aea2b7c56f147d194e0168b53005a2c1c0a58d030941192e24e93e2894f28ac2379639119a02c405d91bf15022d02250c02d16690f8e1d484a0802700b40098b4a87b3144429183e28713099489f4127868e0d2465140498c964ffa016c013005a0124093838907b21a0432b90ad082a129c329912f0ccf385c59b4653894e0f643408657215a0f9c26b91b914420f5c2698a1f145a27e4035910904be4cdc81e44a7894e0f5c26b91b9072a1e3c3fa44a7a15a10541f384d723720e541eb878f14c629745338a03013e01ac12f87451afe1ce407a87a11a120d8a1ecc7bf2d0a1b1a1ebc4d723720e54a04848f0b260b8498c826918ba552c09687f904090e261c48a2507b2195c89783d7117e22f46358b4c87b34c641ebcb2f0a0a2a4c59d825f082a2064a678b4c87132cbc0a28a7110121e3a0a2c505169e56cc59d412780920514016838900fa0f5c093826507b20c1c0a48667063a03d43bd9193222a4f8c59b43d9989e2d8a093c4d70f761a9409380c12176398c6f9871711a245a21ebc4d507ae0994316881916710f5e26a814909ae1eec3528c8b018237cc38b90ad0602195c13294c72c820d6c08a90bd07b22bfa1c4c07d0712313c516438989aa18b45104145809205140168013144a01f41c4963304ca24aa1c4c4d909ca1b6c28388bd057905160098e14817b134c5974049805a1ba41eb8145232603d41c484a7234a049c05e865311aa0122329c12715a9129e8d28127140a2154024d1a51f9a1a0498c8765068a122490384db2336464c18a872b009204bc8f384a7097212f432983132a0e1b121c4d19301ea1a048d29319024e2094513956907122d5a362cedb1cd60a2c75a43d7805a1ba4009880107ae1d6c36240bd860e02f23add19301ea01f493b91150f923522362c07d232603d451084030eb50f5e093880e8713052478b95e4824f3f348c98681091210ac27486a5261a0f5c91686c505c2049c1c490b2901f289cab4919301ea01f45ab825b16a11ba6374802d062a05fcac9480190022892404c86514e120060a48b470f37340c597466985b2125c344810f1d3604ec992866889430fa495b43c78b96028caec8b4909420f1a3c7c5fd19d51dc6189950720851ba60a283958d120b649048394817b49dc3c79115089a326a016c02d247200b400980bd02f2452a05ec179023a42ec59784af013e05b405e95971a6e420456746398cae2bd22fbc415018e4e1495645e18c5a01f22d2c09d1b550f7e88a9143223a4f8a079c62d167100b600983df005a1694079919301ea332c2f08afc8b4b17dc07988c11606203c18a863900fa0bdc2d246398296099418e86298ef644549f18b308bef0c548d28842805b0f7c00985f70c5203cc2448453005a2bf2314cb090296340c59b45f787be203c5818b550296135466344539cbe18e466587c9069603d48a1967108890f7e00985f708a60f7c3148fcd069618e459c462988a60f7c5ab4453a5322cbc5f88453170d17de0a285f70c521ba40a587579a062ce2374c1450bee2c2a36cce5f1996340c31c87c901ea128c1a591432baa1ba231cc09f236a397a1cac689021e3a6c16c942f072a1b1a314c14516ae17de31c84c90d4a047436c80c10f361224758886306221c7c2ef807d261e58f413293a705821f243e691430fde18a42b486cb0cae45a446885f711491c763168afc8e27461c0b146399d6218e459846d989121a240878e9b05b23342334c3950d9518e6269807d16aa18b604f87132b61178618284c90dae231c8be402d8da613241828d19118e372c016881c8b9f12bc0a395e887bf1b6c35284eb0856122434091931f9a431436290ef023a0e221e8c3df069d0e9e0c5818d048d051600980f3862a210a02fc47b07d20f42009c4cf002624e407985e12472178402f83a70026173c57b81451725178602f83a70026285c0a28a3e8b9f03cc18a83a705f210cc02f869702f23b5c33493aa81bf0fc406f45878626410a1d3c013074e137e18383fd82920f3e2678cc6874f017c515801300be133c1ae8b0702960e9c91b809f16690e9e0798179023a124402f825f15320b54b418b35027e2c9c04f80f5079d0d761828b068633137c99641458dae0c1407e84cf22fa1d243b88145222a1dec8a787090636112c143942085df0d343164253895e46420dcc149029628fa079c0f3210e1f2488a805f099e26645834187869a35ea079c05f16a5004e0098b6100bf061c17783a700be03cc0dc8149060e094c91486d90e92)) (q (ReplayFast.packedGroup 6 0xdd605a9239009a28121aec0b509b20074026923924b256cc248835104b202740558e7b0db6004c8bf8d831b5618f413482230df60d6465c875f18750d46507870b0c9628321a5c0b52472286a079c01d016a03cc2678b0b0296331c12c8999060244543bd832105822354a6a87250cf259b20b5c49d274103ce91c8a70816b02d407983070292191400e83cf169903ce0798a2d02f2047424880f3003a004c5a6816b0582567c09f8b372d0203d43f48b2882d702d407985e7161103ce05a80f30da6135400986a1003a05ac1608cb9144a11f432f814524e60d4407a88150ad21edc21b834b2c26287c5418a2082d717bc51240f3892202d400e811d02f2135400980f3058204fc07a814516025334182865c828b11f432f843a81e717bc2f38b00816b051407980b502d609940b0807d2b66129a05ac0f3028a02d42678b0912660d6e04f8b3682d72d8c079c145016a03cc0b580130cbe05841ad95b309c50d6e03e83578b8e29ac42c40f384b202d40a284cf06ae03cc03e4357809a2b540a48b39002611f432f923301ea133c1ef93e30ef61d3419087b305922a0c21b8a9d16560d2cb08416b8026197c26785dd06b60a5c40580cd08a905160b581452cde28b20a2c0b5028a004c32f8a1b1442027c14b41458026197c00e802d028905ae5b180b5003a004c016865f145e0516248811d02f23bd476c92550d2d02d60a2801d005a02d20a2c01d165e027c512831502f2181a08bc01d169d013600e802d009a16844968491022e136427d8b2f082a141459d4117803a01342d081170c8a2d3208bc01d005a01342d080b5925a0514597404f957e1d1a026c013058a007402686a1258a013c00e8013058a013435092c5005a55e414083150d2e02d40bc82f92b1e2e1205ac013058a1a849628a24809b004c02680b508fa19943dc9421013e48e451a40b5809a0074027d2391449013600982c50502007401683150d2e0be402680fd0cca393476b812f2041013618a828105f200740098b2f013e013451c835d052e29ba026c01d005a0a0434b801302f23b5c330966f17f100760278265009a052400e80b5234a045c181831d0ef644549f18ac6822f02d400e91a51585013e026807d003a02d48d2881f009d013600e80b5234a48e4502401d803a1284009801d0d420b1405a848509ae55e408b804d02d646b43a28779229e28d446d88d9023a05e46a594db06024fb45b9416ba4b2135c3a38a3c822f004c00e9579058a121426b81170e8a05ac5b5411780260074abc80b500fa207c91c84e2803b0d5c26b9573090a004c08b801d058a09943a2816100260b142718b2d017655da1abc4d7090a004c08b82c50e8a05ac58f4117816a193400e83b300fa02d436d89350cae121426b84fb07ce0584272850700260524162802d103e495c34f83750602157c1ab8b21165a22e424193e3022e43943a682510ca6190a1abc0b502c20c5426b84e50db6141c8d28505116a0d5a1bac6db2bea1c6c317863706e90ece00e807d103e2ce42828b44803b004c162848509ae00743a284291441007605a864d003a207c03e401d816a00741d946538f8a1ae21d9c41d0f9d007605a8429069e469426b842b09ca0c5451786db06ae006400e852107650d5e17b83568c9b496403e463980e61d720b5c40d02d5157e2af864c8a6f0cb429b45f3843a33221aac53106a917be93580128bd3064c00945e7a3ae004a1ecc34707b10d4e1de83528b435634009452fa2aa004a23fc15d1375104e20985f288b31f94009402d8d5e00b21f1c1770a5d02660128098878f101473f438d892a591a1c1c46d22910d763578a18845b47e41548dd0816b50241c6810f06c60d2c1168013016a0d741e382c900261a845848a9b032647cca5287eb022a113422c879101a20354b00838316510f1e1ae85a101690e3605a835d094208b4569435d86ba08b605a822d0da61cac0bc84d5021e0d8c1a583c7144108b605a80130e5605e41f1838d016b08b45b1801302f202d411684d70bce47e4087869106c617a416082c9145e2a740a482690696195c0098b3926824f8c59591f10e9a100423f45e9945e17a43bd94fe8bd3135464f45e784b208b400984d515aa219c3bd9115228613848ee45a1860e004c35094fd2bca0c6c07a877d240643ca1c6c6d329fe02741c644e1894656d21e6c3cd0bdd08b605a95b3045a05e4253c667145908b605a95b3045a121426b84a702f247e40878657216e1a742708005000e0c0406484e309aa0a5cad180d70adf033465944e394362bfc2828afc89c356cc1a7822d090a135c34d869d0016548a253c013016a42b41f395b3090a135c35780c1094e17f48b1871b0d520c0487a92cf01ea2b1c3b58ac8894f004c05a81790182135c24286af062a0f8c17c916320461aa46fe44a1860e004c1628d21211e577c07a877d089a43cc3e295f2816b02d403e43e3858a28120b5c01309ae121435e40b5802605e426b848502d602d48fc810f0cae099451681492b2a2c243aa957d22e60b0454d8115028258044a340b58026135c2428ad3058a02d21aec179145905ae0bc84d502d6099431686bb144105ae26a871c816b1d1459b4013816a004a084c4d7090a10ac27286db0cde43142eb92eb21ae05ac38d4063862217f4a01810900c5045e04f84d30dd2) (ReplayFast.packedGroup 6 0x107482844bb89a25872253cb39094e28d41828a46894f0c1c1848b648947128c4eb85cb13dd128e2e385c913b512862e385cb17c1127600984d309aa2e9a086c10d1c0e083479c4499a8ea291a22cc49108ab047493644539d4634ac10c8e688877364479782131f210d0e76a83431cd110de6c88f2f043e40721fbc1bb1dfd068e10c8c8882af004c5474101838e0bf2070cf670332011c09d40638a1e4b2200bc3f7159a0fdc0708101086e005c0ae81a300c6055c581443787ee2b340d1814907ee018cac58b532a861a8458186d72a3a52949488d25103a1fec3a4844d0ee6055414693810d6d068e07081a307ee10ec51382df023a05dc41486510d1605ec04e8d8f1b360a0c6a643e3891605720d1c3f7144e0fdc56683f701c22d4cac581a302ba2cc4581814b0ca9068e1fb80e111822d4c0bb810109b62c0c0a5830b02420f8c50a815c82030fdc03184370346040221dc0e107ee10ea0d1c3f7144e03841fb81a28877068c509425583220954732410187ee040221bcb5502921b4c02640e181c20fde1fa83f688672ac46db442997320d345d143fd9412293c78e8a4a87ef027417b941080c7018c5ab401785be125c34080170ca2304a031c06307eb05f4ae043f1829202ec53b87370e7246dc88a84992b690f7e001912a835354340d44157829252940ab43cf9bf22be21bac01316310d462828b10862b2c34ab98b1086230ccc76c42c98da61b545ca429780262c4a0f0c013161d06a61858d4a8347449c48793e71052031c06188c100760d3c781410181c2289c48784af029e23041f1815d16ae2d5456684d501fa05145a940e180262c5206fc56d239902e60098b1a80e7004c50e406f891641cc8ec406380262c72026d5d9166100b6321807c80533bcc03e4013802611643e491150992266400984590f92445426495030052286a00ec6570cbe47e44964013805a0134009801d2ace0c5400e91a507fa210a009c01d009a2b345818303029200740098629211d013600e8029144d00b6009801d00520c540bf959d144d00a6014802d0346013422c80130f961f143e4911509924a9c24086a1023a007418a8ac311522294162852f258a4d9418088430cae122c26d83ce809b116400987c922861324953801d062a2c2436993911086122c2298afc805b00a400e82590bd22c0a014c029005a0c4443184590fa61cfc3c187c9222a132408e8edf04b256d41fc840b0642051c16081750162037c24a8b20805b11643e9873f0f061f2488a84c9023a3b7c12c95b52b720fe42058321028e0c0416081750162031c06f8495179d00a6164802904b202744318311023a0074009802d009a469491f86db125a133c0318b3d160601f44cc83fb0e921d343a787a70f2a1cec3f780e1016201bc08583f72c02118459180b90e3d01be08e831102ea12ec25781732126218c59e88c1069e1d740378073260a2c8c05cc5df017101be431834f062204740d44063803a004c5818999222a1dec1ba404d84b2027400e8013062a01340318b5510862c0c32f829680c70c5400e82fb05aa218c1a78311023a122c08787d107ee5804a87806f1646201c5aa8b3d16060fd40588728809b096400e8013062a55fc17d8063009a47da031c259013a0074190877b06a244544cc93a927e9013600e8863069e230403140298592096404e801d002600b418a95e107be48fc1f882f7005224b40268acc805310cc24584db002e02ac6958d911aee350409a812f03ee078465391851a2a368c6aa80292832060c6c38763051204021f8d5e1062a0b8c13780ab1ae90f7e18a82ff28210f3e2e789e723090ece257950c86eb55fc8fe8a9486a3007458142c9803a2d5a0d1c4590fa61e0c3e49115002615ec264811d013a3b7c4cc8155081603d4546960115f5037e04e80df02a9045e0558b5c806b00d40d140e7825e583205ace7905163af2026c7b900250076073804d016a00b400e84df09f902f626780bc81e710543e740b5809a004c07383070d4205240b080b5003a01f43e7841509c6331c97384cf1675039e073802d003a13f4267826501e6013405a86db0292045c1648303198d0b260a48afd013e182491b83010e35045e132814902c2138c1818933298e027c59640e7809a05240b080b509b2007427280f30db61f3c28383e704b21eac08b807d24b2495c20a849108e61aac3548aff165a2cec59088b924b6039c301835907e1045e05a86db09b20074016831505ee45d438085430d321aa4aa9807c81e70134a848149079e045a026c04d01e60f7c016801d09fa133c382950706e9013607983df009a28f4182801d005a24b42678374809b124407983df016a007400992591cf610541a8804d146629541d98a56809b03cc1ef8491016a39ec20a801d06a2133c92c804d002610a416480ab01e60f7c1ba809d04b20c146c1826913f510a60098483099e179c51a8a37013e0d3489d806b13f60b543a04351802628e47078d23165d01361ef804d003a281c0a5835087bf48e405a43b382961b5c3bf94cc86eb004c66395b9094655143bc435d815616921a5d06b265236ea079c0f30696052c1ae80b50db6136427292390a0e0dd400e802d125a133c0a580b5092239ec1f392390db6136403e88551442099404f93e3246e1d3c18087ef0e36177cab293090c4d))) (q (q (ReplayFast.packedGroup 6 0x431466247379976267a395c9ad13be0964a7b472993c6004c5d747259772004c4f7471d94a2004c4b142a98d4a123c49f82a90d991c2ea8394728e0b09742e385d91ce1123624689bc8dd329245258a4d09961ba237ecba9174a4af45b244cd899a4a22374c3a90bca1fca2fdc2650bf60c72362c2650a5d1b0612d840701420c7439e80e48d7b004c0bc895112ca55e44a6452f802614bc4d34659802619644c44409802625944a8840912b11aee5fa881c8d73135c3dd468b8da6494c34546a98026262a34ec01310791a66478801310751a46522801312a91a2eb0e84cd165d19d60ad8155099e19d200ec6af003919e64978a1c8247048409146758d8a24b2311c56b0c4519c6009897c8cdf27643fb89e08ccf004c40b8783129e0c1c18e44bb8b8a12ea24dc25b002644fc18e87790ef6453c3d092bb0936197624f93b113491966009838912fd0a9e0bc82a68c93132c3244655a4a6194e8fa95b88c9b004c402894e8c97004c4cf462f936e2a0c4da45ed8bda3292313c01313350a9e248813d054e4bda2f7c013133917b66248cdc8bd713349c845e9973610045d245e7802625a22e6c4cd0cbe11f48f145c39fa602ac48945aba63a11cc97f43558a160d522d3c4610f590fce095918d22a50d5628a85da842737741098dd8805700ac1aa438f8c120d3c0c6838e87d32f2c5e98bdd07d22f92077c0ef04ed07461f981d087a30d1c1a483d08b370c34a9545719a2a367c21a8da885bb164c16e81fe8aa311a40a0438ba5064482095c5432a69015e79e8f9b04263672013c0570256009a025c04b071633822a6c54d19850e2e1c58fca8a9b34ac0658dd28a5b01ac5ce4025815636ac04e802489fb0ccc137440d9d3a51fc2a586c6837f35546c881bf194d0f6e35287bd261505d608e81748777106c320437f8a82437201cc0392a2907362068bc2836f07340db901b03663d021bcc379208a0dfc677437986f20dec67941b7839a07040db8f2e836b06d440643a59bd6341410f8dd8872f3cf4820821f1b3906d60da81b70386334a0dacf4119e606d47b841cd9ee23bec0e68f648723412c79f821f1b410d4e2a08352871f08f4024438b81a637821a9c609069e063411e866a866f19d488040d589fa2702064cdf50d99012e0258cf101aa32c202dc0c900b6437a176c467096a1c5a094c25911f9013e0bc804e81bb168c1e6405b80b6032206ccc7f18f210d4611404b81ba03446f4403187320362012c025009600c41e58031015636ac7a3812920a2084c7d08225034f033c6f641298062009431e8f470bb2012c0d384ed08460e4482480ab1b56084c0508fa1074a150c902905d165e3b6421a812d1c9d00c60258031007a00942a3819d03de02ac6d58fd3019a37b448980a104b20cdc4db404b99ee02ac6d585e7004a17a409485470c7a17642eb85ab00964bf48d79138809717a4012863d0252151c0d384ed0096176446582ed092a4bc2176c6e503da1674b3d859b033a433c1bb82810d5e1a0c023904920ba19c472741298bd202ac2f58daa809717a4012863d034e13b4211403181564e32012c02520a202ac6d5905907762642012c62f015636ac82c81a709da009431390550a5a012c7a381eb007a470c8248031077a20e44b7812906ee0d4c3c682170fbe3a747d0854b0442417437e8f7513b6154c2e385c30ae219649ae412980f6015c7ba81c105d9012e0558dab043e4162012c0ab1b5633dc2e68cf70c5e04a482a80250386169a012c62f034e13b41ed905b025241542a890590a5a00941bb864519ee02ac6d585ef0fb61f743b0878906a641242a6804b033a0764a2f8f74804b18bc0558dab20b2069c2768025084504a63228cf70c5e02ac6d59059034e320c64281ed0c7e08ac2f68f75071e0e2c1cb9049077a25bc0df8ed9204659dc09486c12bf1191605585dd9b56177482c462f815636ac82c821d1fa5036631980d88c533f4cb0d905885db0bb481146278c7e0e642114607880a2f122f7c60f28b917ae7a38cf704263e8411285cd819637b21e5c5471d3903662ab81f324e900963068cf7034e13b406c90510c7e18dc82d80250796106a012d05519ee069c2f785a30aa214b401283bd06fa592448587870f1a4d743e087e30fbe17ac2e685750ae21a8426381d70cb24ed22f7d04921a617722f6c4ed0846179a2f4cfd319ee02ac06b8daa8bcf036482845dd843e3d1a2d3c22b1ee90b5e16b86cc834f069c4cb81791db1155606c8cf6891b57dc4e143ff931a53644c543ed891a386a027c11d009d07461f68bc907fe2f520d3c1d10bba069c4a7452fa27e27920d3c52f131a262c2fe905b0e0a18341819043034e09647e9452f8ee214bc50e41a7845e088c1148ded1f423dd402985a70aaa069c2f645dd9db205f44cb45a192ee2d644bc458793b62d644ec455f92ae25541a6895a8a5f0c4ca38904289c727741a689ce83a3157c0e8852f0b0e57ac4d083091385137e05089dc83a3157c2718c850db6265c8ba84d90a0e1c042a185a122ea1b6c26c87010a8612446418c8528764bac2eb80ab17823e8489085ad1b5609bc117847308de0f9410984df1e8e01e40f481d08b4301240c7818d04ea20ba2bdc0bb1371157e2719439132d14be4a9896512a20c142c344fd937e197c23f44e38bb2128c82c44dfa186) (ReplayFast.packedGroup 6 0x56c03980af009e097c14b92b1217644ac1f683e70982258c4f789e3075202ec2f293f10f521e849d8429782fa013a12fd43913b506e603e815b809e02bc9ef832f0a9102f636a814b0f3901ce44b804e80bf4d0c86086c6809f017c0098b1d015e013c62781b900be01cc0ad81e100260a5c05e80fd158906e6057805f009e01cc0ad81e100260f0492283130cf20a5c05590c1013a097c6d6415b80be13b40ad80168327004c57085051411056e02f8073009e496400980af248a0c4c33c80ab0b2e027453d826f1af101ce91c804f80be004c58e805f09da005c057805f009e01cc24e81e1013e064c05c814902b61d4c40b82a68327004c528862d149901ce16c86b90a920a5c0f0807300262c3404f8505069a100458884150695013e0579479009e064c0dc8d30817b004c50e80bd16190a9e25d807c84bf0d3458641cf8bb2128c777405f933e263402f81cf2472262c4a7838900f903366478c97077a308202fc99f131a02bc0e78991189e48e417f94cf082a0d3c92c84d9091e017c41f89590a5e097c635897080bf0a9c1b3805f12b626a418380bb1ac64b4202fc34d00be019c0359467062641841af934325fa16ac72890671e960a544b3405f80be02ec4a68951060a0332153c34f248a0a9c31f86330fc1033623d834d0c92017c99980cd0f261e642bc8783150a10e41498316863711ec035864885ff533c20a834f24b20f9c4e3923912aa0c1cb0a8779106a0c7412f8c6b12d90a9e34182d9233909963d3931f0c85073e0e7899104ca27d405585d90631099615381cf1322267417f898d00fa099433384ba85ff031c02742a7839e02bc17f89c313e22794153873712c90bfe0e78991133a0bfc18d89bd091a26e44a984bb2bfa202a18dc2ff13220f3c4ce42ff815e073c153d479083a0be40c9d479054e064c56741cf931a2644057831f082a42b417f89ed07ea273c271840120d64d0c97e90c1256a4c647a7907519fe073c4bd42ff815e0c7c4c8831b07ae0f7417f43f5882a323424785490b2204d48a243dd815e105485682d90a920f7418385cb0ca61a2a1eed0ad12aa157c20080a106950f5e24785f6863f267c18d831f13220f3e36983cf060e19521e7c6b512b10c7e1e780ae86372644057848f13ea0c6c20a90ad09f612aca7385ff139a0c7c1ee840108de2ad4835431b93c60fbc1e78963060e02ec8b896150af21de418e831b04be0b044bc854907ae4c644e689eb063e195c23d90be879f51e420b81b905f10efe2689415077d0f0621383ab8d122b921c0c56f19590dae67e8cad077a340218cc0a11c110b2631f86c683730b640278459054e0154159860528d1064e15983992485031605187b4817b052430140af817a531427680c5002e02f4168817d07022ac406280ab032602bc164836b0922057426686e50b96225c0dc8319195e13ca18cc09f084a4f8c6968749069a0c645e64381818a02f41b5817d03261b949ef874286d702f40628193015e2f8c5bb95c7112e226452f40c58326133405780bd02ba27cc21286d302fa124428189d9135e02acae3889712c20534062841513c219bc18c879e818b1b9406243699c0a19b477a4193815e02f4a1c8b5e828b4f7c20a8a5d0a0a2f3a057c0bd07ea02f40ae8145132202ac32f9439015d051605e83f5017a05f40ae9439028a1a5c4c34145a872276c16880ab014205f4a1c80c527be0c7c21940af814202ba062c5d90946370a05ec0bd1632189c05ec49109da031405e8ba91386241c4848145247239ec52983e70a0a05245d893e301e610443a6874f17762e7c3ca87b30f4603ec5db91a5002d03ee2b58483013e134c1a687e924562a141e183c101f603dc1b4836b0cc6196c2e083aa828b270c5d48bbf028a2edc856940902f2294c2828bb1082a24945dd4145977e197c4e18ba9013e13b44e18017177e2ea40a28a5302924d149f140bd818a0bec05e91a50922494426c86a109da005c4c0870f134247cc3f5844d0af61accab980f3136a15ac4de4169965e2b7cac68a46817b0bec06284911cf60f9c91c898d017a05a40c9838102920f3a1c0c0bd093228c43d2882328e64af20c9d25908221ba428281491bf22d9a0b4cb65094e1aec37e4145809e05e415391331a6d02be2e58dc51b8654e405740c58026267c0629409215a0f9c26b8013092205148d281690d7a0c1c0c980f30b9a09941c48659063a268c162959883270c1c350801308aa0b14abc831b2c56269a0b4d0ad082e10440b44145818a17bca0481790c9903163258145002603140c9962d1351064e91c8013070203cc2e6826503262544183849a870348e424883811cf60f9c204445592fe4b9c4c144098996004c12c80a1032625444d389a3060e0ea4b0a834d0f3e0f021c0c0132c5a2692062c14500261cec0628995002611544e6871d136210041c040c585f21cec0a28013018a013c1538301132a019c05880132396273402f80c70e510516009899f028a136492c957302d348e42e6826508120c1c0b486c48b9b48e40098b2512bd0516009873b132a132c17c81450bde115626580130cbe5374a708950828b51e4062804f054e0f9c20b83010162019c2fd801309221c9432f81450b9a538407a82c108aa257a39dc0130922276c59784cd0cbe05142e694e101ea0b0422a89568e73)) (q (ReplayFast.packedGroup 6 0x27e6a487c9222a450c643408b807e2d52039cd9b1f8e087481b404f846e05c201fc03f009e1f64045403f809e022c272803f09b21b6c001815f09fe1d2c22e943d279500fe17e808b009e42742568119007e022c05580730bb205f4248850307ce013c9f480b92b8e027c69985cb0b92054c53c409f813e297a05cc07300fa022c0be80730922140c20e82d1007e4274256804f01720c9438c92fb264a0e6415994a6817302740559406813f2f7c1f88bd8811700fc272816909b2013c04580c1013e056c283930b002602e430482bd11ea141442f40b98182004c47986990579027e0b484d9007e013c04580c100e61394248815b1cf603ec71d80e7021234a4009809f017236fa084c03f02d2136408480e7002655cc1a84109807e004c045815b143903ee1f38013125a04240a4837527de0584571888b111a4f8c0c9874d0e9e10443ca87b30f4603ec56e410980260ff205cc07d161a15ac58c408b82d2022c02786db09b20512045c08b06ea00fa045c073007e1abc084892d234a01cc01f86af021224b421384d7090a42b4045804f021e3a548fc83630d3619f41b08141022a05ac05c89250292004c47d818727c610743a48601218e0faca0b416b80e600fc3578109125a022c26b91f90cae004c5d18357174d042601f808b02921abc0398013099e124408484d91cf60f9c04e86750e9e1e8c5878b170b920f0c1e283a906290426084808b00e600fc027816b0cbe06544928149002610a49f190a92b05065632f803f011601cc02781870b8a1b9c40a87511191061e00985051d0e2eaa0b5c14900261c9448089030a0a4f8c20387290e9a1d3c3ca87b30f4603ec7438b9c821300fc045807300262e8c5d3865f06ad022e3578073007e004c045892d0212293452384d3234a05aa084d40900e6013c084816980e600fc24e80e70bc202e2045c03f099e01cc0098169149a291c430885d080e061c26c8a3113321d343a787950f661e8c07d93b10d220ea404541878026291c267816b8c5a1c720b4d66f009d0586009816882b748e417c40af8b963702039c04f015e01ca0a9c50517d102be0a9803f05f6013c36d9259015e056cad9801306a2496405184d32b66004c91c8a49146212640b5415b82b6054e0a9804e82b7056c37282fa82b7039c17a8b3682a705f46d740e783c200fa045d573149100fe01f804f011652ec17e408b807e0bda039c0c1241a0bda01fc04f007e438c039803f039d01ce01f940900e6264402795b327be039c045847f1b5e132c21289c1137e26e44d093470c5d022e01f80e7009e56cc039899101162672073c04f21760aa495884ad0c664c2a045c27302b500fe0e282f5131a0714039816101561f3c132804f09ca136436d8507007e1bec15882b301161824890922708de1aac07381fd045e2a04415867a81cf433411d83e481171b6c26c86fb0d1a0d6412c949509ca10740458c3b03fa3624b008473224208c48d8408ba92a058436d8507031a43341c7804905da448418084bf08e6051cb008d8901cd00fe0e2826505ea1f3c8d2804f292a139426c86db13221bd401f84110c1234a4abd82ed2242489ca1d846f0602022c1378229045e0b5454082e70402019c360807c8117013c13281c5292a13646948259015646944c8808b181627a4ae381871395022e17a82d5054a29ec103403f838a01cc17a87cf04ca013c26c84e5083a00fc137807905aa022c1769227060208a40ca85d721ae051c9f540e7a21a02ec4c9408b84624bac8d885450b1d00fe13281c500e6058417a87cf083a55349ed86f5015613e4027949509ca136436d8507007e43fc87e83990b0a0bb489090d708e65804450808b04b2378a01fc41d02c24694a4a86db01ce0bb4890846f02a600fc53d8d891f8d00fe01f908c82a704d414b83a10bae0d940a990d681cf4bac2a282970e56096c60589e92b8e52d46ba8d7917a2362412080e6852f151c2a282d5026a29ec1d084652876081a132c073009e56cc0e2925905ea0584a4a87cf015626348d284e509b21b6c283917f0bfa099437d83590cae0ac414b86430ad22bb214bc2690446362461d42658bfa18f43f0838a838b05f417d41b9838a25a20adc9af089e2782039c073129e48f4027414585524c3434190fd0df502be242868f0e7101ce0bc894e809f13b417f801705fe0a5c027940902ba01cc182834d06ee027c1534073852e056c17f81b9015e4ac41328073028a17648d584a10b922fea0adc0af052e4ac41f382ff037201cc5318bc702b60fb45f083f117b50c160dc8b3885ff267c0dcc1b9052e5702153d409015e013c169805f1939099602783df015d06e60dc80af009e0a5c958940907ce05741328991060a263c16f83870cae2a143d98811054d099602780af052e50240ae92b107ce06e40398c8d13220bfc132830705be0e1c32b8a850f5e1e9c9a58992860f06e44c742658da63234a04815d25620f9c4aa89590abe0b7c1d483870cae2a143d883bf0f5e15a42de826b04c90c16057829705ff44ac4ce425f81ae34020dcc297037202bc02792b1091e13b416f8305002d06e6057825f0da60bfc14b92b107da0f9c0dc84bb101634d44c94305a26e0acc92186c907324bea17fc25f02b601cc057804f12ae275c0be92b107da0f9c4e880bb0bca4bbc3f686ee84bf) (ReplayFast.packedGroup 6 0xbd457c401d803a0134045401d803a01240268b6280930514026899d009201340aa924b161105560268a2c8093013458d80b900910516009804d1339013e99e8998809b013400e803f009e2d5a026c04f009902e61688dee809b00fc581803f132e1b4c01f814b0099025e422801311f1016e02d8b14809f007402781450c95013e00e814502aa270c0278bbd017256aa027c01d012e013c0a28a4302aa270c01f817f10b219a488a913d176d055600e8097028a26cc0aa8b95030e56aa0aac01d012e013c0a28a431366052447588ed05a201241ca8b8702e20cc404e949f07f20f9c2058b7d16e2104c1f9914c828b025c354804f012e01240b482fb0da6131c0a281550da60524aec8afc828b0b443698497072a07142be815d08f2051432b95a903962a420b4c6d314620b440b48a3f092e0e540e2857d02ba11e40a286572b5227ec0e5c26b039505a6263815b0b9628d2027c04f012e0074585404f812e1aa404b8af9009e05dc0b44155935e056c2e589a4809f073c17d86d3012e131c0ae847902ee421c0a287c90cbe44548a189af284e58740aa800101ea013c9f341cf8092073c04b8af8839f0b646f7414d9cbe271207dcd03161d025e17d801d012e05340bb80fb012e00741ca815d133e11e44ba8b3883970724a3581ca838b0ac4157924303274824a3f942e829b025c024801d029a03ec0b8c2d102e2064c2c9859128fe3d148e2826b02d72b041e48d0a829b0b4439a804881f703ec0a6899f03c22d8207dc965109e29f204bc6d5098e03ec9b581c5210e56ac0ae839502d6025c4b041c58f9244544cc894e832b511c74088c51ce1058695e816083274a8492182b3264905c624b92fb290204ea0b5c3091456213c4a741659d023114a234115840e082478840fb85a2131c024811d02ee05940ae90870f92450cb0e8001031a4f9c18583d91a9608dc0858170812f231c4cc4049807e01245aa8097003a012401f8b56812f01f402480fb009200fc4cb86d3029635ba024c07d00922c24700899c8093012403e84c70b8e216cb0e4049803a192c00e8049012e05ac0c9811500fa1b4c1ca84f502b904564d98b911486052408a8b788327064c4d6811d02ee349c4144193813e262a0c3c7c914522de20b5c09716d2027c4c640b98f9228a45d440978092025c05c807d02d60e540ae847906de26449258a2082d701f41ca815d08f205ac1b78990817300741ca815d08f202e20b5cef902b9025e00e804900fa05ac4c686d5098e13740a588af11560b641ca8b13084a11e43888d49081e549c3e38d5d293e195c8a7879d0b7e025ca97869f0e0e17942f183ad0a1105ae4e18bbb0e222ea20b0ca2b2496266a05cc0b9133d012600e804900fa131c58586d302c2027c4d7404980fa05ac240804882d738044cd4169823a37520b2c11d1ba10126024950480b7004c4cb401d807e0bec00e90710cee016c4a28ec71182058a02dc2fb003a547c17d801d20e20a744a28985295a1a9424b84e926e20c34763834f0cd61c641c78019096a016c1d383310e06238c417809f11d105162639122822b171c051840325ad02e6b1d80498f92450c1b8807c803b00745af801d133a007402480b91612052c13581c502ba11d459b40b98092007408a8145094a05dc08e84af028e08b40ae80b92cbe2e3a05cc01d009204540a284a5095e04740bb822d02ba051c0fa816517ce027405c41659c0201220a2ca791c02290208ac14905e10126045801d803a266c08a801d05a200fc5a9872306622334467804902ba0f1c59a4115803a00fc08a8b8d1716027e26a809e822b00740a586d52bb22cd200ec01d022a05144178831007e26acad587c9228648341358049032905160b282d10e461b5419891c91042051208ac01d022a26b42e3803f13561204263840f09de1f243d091430cba1baa08ac6d5003a05ac0b2801d830e00740b4803f0a6a045451d4169803a14d4427801d030e0b44391803f10d221ac36a814b09aa0cc419389992a461d4c28688170bfa4ddc024846108e6057443b847d24661bb407a85bd028231d40f3859b049100760c382d1032600740e78169094a051c0f0c4d529ad05a60b48a3c839f05dc3828a3c803b0b4401f8a3b11c2237c5c4830f094a05dc08e81730b8e097425784bd23b2007423084950dce1c7c5b788130bbe188a0c9c15f007e061c0c982d1039e05746e8811d144d073e01f818703260c3436a84d5007e230451388c324f24e4408e85651a9607d409080f5102a3b842388b3d0f2e2a549078b2283271b540a581771ade29ca0c3c1870292135401f81931605065636885eb02b9061e0a484d50326061c1688723066206540ae81c5a41a04642569072832b0c9c19886d50292135401f847d0cbe48cc07a88c111862164a9187530a1a205c2fe93770dda118423985bd028231d4a3f853d03ce166c7874187829213540c38193a4fe1f920c3c03f030e2e244928b74830f1b540a48dc682d7131c0ad85cb0b8e275a0a2c65f028905a6ad587cd0fde1f248a185c7081e1b9ca3b862a82cb00fc4cb41618b8e056a0afc6d509aa56f40add6092b55054e0008eee828b057408cc5fd061a05940244115ab561f245148a34809317f4906830d26ee012425685a682133fcc1518fac81f700fc58140e79b9a56aa05cc3f9293d)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe0ae80bf2996057405f8ed3004e0af451a40bf818e02fc05a94bb01b72b0c9258ad4818f02e405fc0c7016a057416f8af1017e03d49c940c7816a0574a5c85bd15e215a423c84c909e21f243e691150fde009c2648999147a103c31540bf8d06247c3518193055102d605a80c3161102d60ae8479099213c43e4911510b202fc05a40c382ba013e23c84c9009d02fe0ae8479099213c43e480271516286a05cc027140902d60138a2c813f0b4c0a286832972247c99181050d4609fc1524077852237c2038c7f11d960a1c75e406f881e33a2033c0fd1b61016e26486d8804f004c013805b15f1017608782d903cd016e0138013029603ea02ac65723fd01360c7818904b1010600f83451f9a044a013c0270a6a01040138055009a016c0ae88a502ee047425284af2a1a091202dc0fd06e64a8a026c041158605dc013830f05a2012419a825100aa120408e81730162013403e40558082009c4c291111726027c5c64041804e129425e920d02ee0474013830f02e60104168807105b60b0405884a5029e12f425789852222132403e805b090201540ae90732a1a352420793d70f8e23442b687a7017e226c22b8b4280b72a641318537055d015644f80de808305dc08e8027061e05cc2528147095e261488884c90a6a010403882bd02ba122c037813f2ac203d42e791150f921f94178893c808305dc08e8dd102ba421c3e9873f004e0c3c024833504a214d40b980b1094a051c03e840f01c6019c0204027804e05dc02e807705820b6c05c805500b612043f287c90f9615e43e280c32426057405a9365161502d626d848b0cae110c8898107057e02d2061c05b05822b6c9b28657121e0404129405b85b60b7c0bb8ad9153e243c25784bd04d63f4412a40558172017402a805b1615015605c807705be01740bb811d1726239456c88e70c4a057402a83b3121d02e603b82df00ba132405c80c31a362b42061c177023a0af40ae8ed909b6543419188bb1e1902e60a5807705be01740138177023a132405c87e50f9244540ac80f5045a243c25780c3057a05741d1950d0a4a0152061c027045a02e43f287cb0f8a120402e807705820bcc35b890f095e05dc08e88870352581a05cc07705be01740138177023a08b448784af15a20af40ae950d119a015203bcdef004d017605c802680b72c248f78ac2803b09fc00e40558616048a013c30b004e099c0bb943f004d010608e84c9028604ec23b80f518b1009e18582e7004e094419682ae804f0b9c168804102ee048408e856502e6015417e827702620b7c2768027018e146c55c805b00ee167c2108eb71cde3b8c6ff82892899009e17382d1008205dc090811d0aca05cc02a82fd09d6514425b8027108d010618582e705be05dc08e84eb28a205cc25b804104560bec74595ed199a070c0998eea808305dc090811d0aca05cc27680c701860d3c28d802100ba2ae40208043008e2374238842080832ae42768ee7084211c4020816a80bb05dc08e945102e6031c28d834f02421594061802105ce017425b82df09d613b4a8881330086011c0b7810b08e2035c06d8eb88267167c24a95f880bb514425b84af02ee04740b9812105a213ac276818b0486017402d80c703ca158ca868495026605745e584211bfe3b8c7728ea719fe03f430b81d515110b9e18582f502ee04742759451024205cc2b284b705ee0be402a82e7067a08ac17d876905fb00f40cf42fb84a202c426480c7013a2ae49b642e785ce167a17cc177023a05cc05884c9215e0cf412880c7013a2f2c9b642f782ee012419c42f58616449c07a9451028e01f4178c4c9222e3522173c5170ab20e3216ac60f1fc90afeaa88765008e38ca152c2a90a8e0a9215ec0fd0f090aee1bd8b968573012476c42b780920092159cdbf1b361ac46e242b19fee408a157c3111fa502f626a80bc82b7131c0ad402785b6009a0c3c21d030d0aa60249404806b0a3401a42a780920ec2152c0491b910466135811883a307441f44101809204020f1c0490e6100e60f18038853b469446b42978d460cda132c0492745096e02482be84b3012415c424980920ada120c04905f908de02482f68463012417c422d8a4e0f62104c0490e4d081e024877684030124a1441f5807e45d20f3c0492a1d073e02490d88397094453641c580921cca0dec46b19b106e65fe941e830f34e42f941718d4e48ba00ec01d057505a6186948e82ab0124a61414585ea1ff2085c1bd1235022e0098d8880b7031c1a79314809b132404e840f10f9012600e82f5007e016c026801d0116012400991a5292a487c3138481132a130c12c933a81170124009898b01160124009801d234a266c4cf8b5b1329022e00e82f50092004c1ff804d2646469416c92450116071418e82510371013602480131316051400e91a5009a01f402481552b8501360858145003a4694024801306020c0c4cd894f105a01f441589951922218c0aa899306423624026898f157a26420aac04900261e048c0908713d21204b05414580fa007417a94950092004c1ff91a50116570a085c0490026007417a83ff19521de43c0914f2302192c02480130dae1c2403e844b28262642045c7812302578a026c11d2c02041408593150c71012600e804905ea2632024c049029600748d284c90f3634448434049803a) (ReplayFast.packedGroup 6 0x5600a8887031a06240c78f4720062e0c141832920450056452818d031e09d2006c82d002a003426d83450916110407a801f0036009c42b401f80364e1c00f401b801a0414a1c88c2801b0104006890500262132006c041003600340bf88b1003e004c1398826801b08b4006401b80de00360808041001a006c05385110a3e174c48288f311fa4b4c4194041a8c6003428f85110bb6010415b81a0808302fc014c195066202f200fc029119d005600a834f06920d1c00f841525c5007e020851f0a221754a5b80c8802b0104014834f0692029404b8015120a23fc47b88f30cbe131447794e70082029400a8905005223fc47b865f11e6148c28886930a3e174c8c788fc802b004c00a869d01520d3c1a494e7003d02a601480410a22147c2e980a90a461a4ca5980ae8153004c020884c803f025c45984c5117d00560208029001a007c00d8015109a212c32f8840812f025c052c0a5108a029407d80a9020e171c42441078a3e144402080a90baa032629180290a22010434980afa0fe22740249058815303ec052834f0692539c0578041001a147c00d85110152176c064815d255620f2064c029068a24c40648922815f148c014851100821a4c006851f0036245c1cd80a90bb6243405080ae81f70104052884c81930284a574041905a004c458882d0082029602788c2808300a41a78345001a007c00d85190a22005403780a508221664020884b108209c441e404180de00a400980c9008223fa064c06f005224b41a780a528c610441a280c912424e7c48a40c980260d3c052841100de032402088ee8193144428c806f00520d3c05284110b32518c2b5809d1b7d02965b683d1047e08cc01f800d003602945e0406f869e105407d404189b200fc006851f003614442eb80a90e0202fc2db819d04ce0034288885303fa01240d04029a8c60324082804105be0d3c28f85190a2200fc0148c8d2256176c1f680bf081a167497d92a08083032415c8105068a041c7e6815d05be518c0068523003e144413d804103420f84750804f00de046437b8450820f03241208ed88203003400f801b002a0402064c00d003e006c00a80c902f205dc08340c9821603240be9463000604442d2884482230d147e6800d003e006c00a81108233211444a809d2c89042e064817d28c6042c1a2800d003e006c00a8e9b1186044602794e88217144428f85db001a068405f833103290326064817e817f4d8405f8cd68193518c1a7851f0a22042c20a84f70bae032207ec49721ee4a82064c34f28c6042c2088415007e125c006801f0036146400a80fd017e4d842ce81110232067c06482d9248611cc15a81408233003428882e10d8e4a840d082b508e650ba088c00d002a07ac03d40fda8c600fc00d885301fa16dc38040fd869e042c20a94b701fa3fca085c03f069e147c28883d116da533c2ff823f0466174c4294107812e009ca744105801a007c00d80151162040600994e881fb097409440fb8bfe2db207bc30d1aca05a206dc25101b6037a073cba100262752072c9fd0026252a071c0e31fc23fa43088fea81c7038c30d86151fdd038e16a8fe281bf390c30c861f20f5036e30b862120ed034616182c512ed01de03b8dfa818f342c44487748187085c7c340bf844e089409340bd9cf23bbc10f8d368173136428093ad083902de30381cd17a610045ee40b59bc60e0406880d71a0d02ce2c19624816332646478435184d027e12d80ed04b1026e35384932c4100a601f833e802f00a400b406f809e005a036c06f00da2bbc1fb406f80da33540d88cda80db338c5778f2080cf16844bd405b8a1e09ea02ac27b1d7500a6014805516be00a459b805b05d21f9202dcb090053019c02d8029004e01b49eb8a0480cf016c014806d009256ac3e49115275213743e386d502b6019c1da8c81017901b602d86d5029600a402a80272bb2297a014c14900aa016c0148d032492052402781e1124604645f140298052057c59a405b80aa2bf40738b0680ab013c02a806d161201b4027848900b62bf2036c14b00da492c3ab406d8296340c033c027144101560888ee8809f057423c84c909e2013c05a94bb00aa1f242bc87c700da484c56a94a5158501560ae8479099213c43e491150f8e431c05a806700aa01b4a5d809b060201bca058167269a02c422d863508f2132427887c90f421f1c8a7802702c24aec3868aff093e177c8fd8afd05de2bea037c027145e132427887c9222a1f1c8a7806e8137012416891e880df132427092ba80db057423c84c900aa02d401394bb16c213c43e38a2b294a2c1a033c06700da057423c84c909e21f242bc921300de01c60a48d03158d01be033806d02ba11e426484f10f9215e490980b880cf057423c84c909e21f2488a806700aa2b44036c15d08f2132427887c9222a013c93b807d016a52ec0618b0b0186013c0ae828100aa2c1c35088a3114e103c07b8479099213c43e491150292026c3e687ef0fa61cfc3e587c50026027412e806f01ca02dc05987210e5e1dbc04f807100d9027e207825715f901c616591a0809f0574013804f1435015605f80b502ba027c06d80fd092e0b7c02a80b505be02fc04f865102ba036c07e800300e1015672787f10dba031c02a40db816a02fc04f951f004e036c50240118022345a063c00d0081)) (q (ReplayFast.packedGroup 6 0x4c0828b2e845b18f42ee420d989a31441088c7c80cb0194010408981121f5a101c12d073d07be5ce8ba7176a2ab42968c188317124427d40c981922722033c06712e5048e4db89b52ca625aa082c5871671032609189ce80e72a842008aa280db0b640c54027804e25aa016c173046200040838049278e01b40828073058249ec01e8e370ebe01c42c9820305420324160802c82e71bd4083875f031208dc0b9800083bf318c1428c24820f09040828073058249ec00380491c6e01c49e386f5054207bc064402d83be00b2082c105020d07be0f7820a820f16f403980491c6e01c49e3854b0542041a0f7c049053a4fea082d27b000e250c03980491c6e4f1c03881ef043a04120f7c2c11f7a01c2082cd8f050a347206bc1830ece1f0c2a9853106fa1f9caa4857480e701b40248e3724f600f43af807303b607c406b8ff3020a012471b927b007a1d7c036807303b607c406b91391fda07bc7ef4105809238dc93d803d0ebe01b403981db03e2338c06bc0d7020a340206bc0492272083406b8dc2841b08746df8db7043a07fe0ee8d5a83df07747b141cb9ae208446e14073809238dc0368072805b08e40e5802c83cb11742a8406d8dea090200dc21100da006c6b581dd19410786000823681ef155c07b41d583de3d9a0e6cb15004e263208bc2c1182503ee07d82910506319a07dcc41050e30d2057cebb1a5e045c04380af012203ecae98c3915ce090475d40af843202ba0e5c1cb039a3f047db82851c5507360e681d5050a38b43078e2883ab3efc3078fc2839b3ee43078fb48397072c309861d1cae402c1429030839740cc0e582851caa185c72c41cba012185c80641c99ff23ccc145902a81c7012425840d19f2a40bc10b8d948153004c068407180e2012401f8acc80e302a4071804900e225f20e3c3c9046a001c9dc81fe8153009c05440e38092281206fc51d1fe2085c6c040db81c6036c30e80de837b08f442941b19b1e34741468dc480ef111403b41a99eda33b481d903f03ba41020d1c02b2ba21e1a0cfc09d09bd0656014802481c30db420f806f1da101de0c7815c80530124001802900ee00a40018049032a03846158c290156342c6d98ac0832b12c413b8f1b158103860148003038e038474f828b05123ab46fb86f5018d03860e38029000608645748003018e1bcc37c80ab1582301c602943a80ef507c86c88931c1900a603b80e101560cb40e38029182501de070832d0006071c02481950c9e444c03b4195809209e2070c32d00060124070419384d60002078c0f1054e09da0c7ce250ae208747259047086a415a07bc5b50251003600680f682a300340a8418b801a1cb20c3c00d189505de006848682e70034339416f801a46320b5c00d037905a6006931682cf003492d4161801a19aa0afc00d18d5056e006838282b30034b1b4157801a4c020a7c00d25d9052e006909e828f003492f4145801a45920a1c00d223104ce0069188825300342944021801a0082093c3a9150a0d342e592a48247272c5ac89cc80531bd4014412188ba11a40a14119858e2c6208ac423016e394a03bc077022a0a3c42841159d920a54733407780ee380a088c15712d1042e00082308213420c6094101931a0b0c4b440fb81f630dc638828b18bd03ee07d8c33187d03ee141829118c902be0578d9905163612057c28305223632054c04912f9003e006953d0baa14842d481508003003c057800f01f6012405481090202011ca7a80008213012405491390212042c0ae80fb06d1042e084800f009202a489c8447015d042600680fb01524f1c93d80070ebe012400a80091dc1041e0838109050a061c70e41098a7e357a083c2cd0422085c1428d72820b32b410e8ce282030a7436f40c983a6040414280c8817f02fc0828ffb051a40d2056c0490159041605f8293050a403a080cfb71b16083c7c6400f81f6003c77740fb80060902064c2cd1c3d02fe72d8e39050e390205ecc1f1f6e08646c540af80fa17242e38b368153003c0558028814b307c70c82851101025e69781cb12ba068c6cc828b1a7d003e2ec8049012e0574007876d2272000c37a8368801f025c0ae804927b609e42ec81c70dea1be437988cb014a16bc1e485d72976003c04686df0a8a382c196832305b606b4126860b0162139ca1d40a5815601249ed82790bb2071c37a80a4812f02ac2ec86f90dea1bcc49a843f0b5e025c02493db04f2071c052cc13065a045204bc76d0be101be04b806f07de0fe45ee409787f6101c2078bd480df2f942028bd680db3d5c10e8d4e80373e046b34015803600544564041814e4d8200fc4eb097d006e009882a802b005400d832d031a062419581148037005400d81c7031a06240c78c130dea007c12883250ac201047968f8f042a4042020c18d03120b94452401f803600540e38189031e304c37a818d1ef63ef47fe828305463caa00dc887003e00540208323003606240c581c910fd007e0c4801500820c8c00d818b03fe1484289806f0b26007a020c01b0312062c020806d05ba01be46885250a261a5403788cc80db06340c4818b10fe091c08a913300d901be0c681890cc23fd47d7820d1ea9010600d85210a26007e2ea818d0312234403e85c70211006e00a85210312144c0c7832d11a209ac2ea807d0b8e404481b82831ea5) (ReplayFast.packedGroup 6 0x152c1c740218032152c026800f001600fc27480210b06054409983530112214a010c02128660062010c0190a96002c0b086c3091e13ec0078039007e19dc15a8031025244942ab855b013612e4010823b2421008600c86c30016152c33b803f091e003c27d804d056a00c4094855709d24efc2ae88530086047c08d824b004100c628a86e302a200c407b88530086056c0a0404d801e006401f842f05da013429e80f70419013600780190d4a123c01f86cd009a0ab4034404d85da003c01f8f07096a08f490040418182046c09282a6801f123c3528f5f0032002c01c814f001d0066a68893f03ea002c01c848f007e019402081f10b0616340b08151047a0062020c0650082534449f804d007200fc900930b21660dfc6184065a9a224fc01c81f707b612b427e90ba809b0b640604041927e002c0ac83db007224fc2c58581001605840a8823d0b2e534424781f5087a00fc7838853009a0a64389400b8072123c01f801500161a0c0fa4019887a3c1a005c18d0312002c00c843d008101764ff80bb155d0136aaf8c55127d00e601c95b30bfa3ac43c787e1029500e6247924d0f1e12b427d82d90c7e4c42011c2df052e017498c859304da1a142fc804f0c85001e215802302ba02ac215800700462cbc046842b21a2033201bc3b9182a306c1db8c16800f02ac2338007031e076402380650796062425a8037007208bc1198c770e3e0132003c00707960792032c00700e21db41048c73184e0a4c64c40239906008c03282090856023486880b080cb02ac011818f03b2011c1e58189006e00e4119818900460f2c023818f03b200dc01c822f08ce008c0c78189008e1db425a871f18ee099c026c4b7086211a40b4870a807312dc259804c806f07640f6846508ce35141138566804710ac2188023007200da026c09300c900e6023829f0225008e003802318de318c01c807103be0a1c9e38c94807331f4011c023007207641108c4d190601c4736875f042e02d201cc42b086200dc02380390092044a01cc039006e001c215808d21a2008c6308c6d278e303c63c8c7f17fe0ef41438b1f158e0df40268c7a807300dc003842b011a4344011820103d65544a3f80b8806f008c01b820103d603ec2a5946c806f001c0f24023a936001c215808d21a2119c22e8023040e4f1c3658c7d18da31e463d8c7f0d6200dc01c8bff06fa077455981d9188d00e61038102806f075c0e08bff0072311a011c023000e08040f24023808610ac04690d101b254dcaab90892789001e00381e9039e00dc63e800703d2073c86c8299123254dc215808d21a231fc6308c23006a31e2003c1e9000e507c011875f2bde01c4217843104f6244405780b5042e3132011c1e9000e507c215843100d255b40114069896a12a42a58090804707a4003941f01f5001e0f482c108560234868828100920aac14c82ad01f6001c626802318fe31e406c8c0f18c2308c29c80a301d2462a003c547033a001c1e440238a8e0674011842b011a43440c28c7901b2303c6308c2303720d044e4897300fe03a403480fe81f710ac04690d101f502360468c83029b012489c4103825a30b205cc46708ba1b2c63c8c7f18da31ec6078c47077a1ac40e08ab6809b1504026408d811a02e207dcc7d085603ec06c8b2e81f7324c60740b9817200f403c819881c324ec36640b988ba11941d08541073a29d40558469034246640fd90b0816b300460e828d181102be6128c95051a318a048c70107a502360248c82809f023404880af0156013c120800317810236135808c815f013c2e1408d8bb2065413380ab009e00045e0406f81420d6c4ed404f809e05f4048404f8b5e0244055804f00060cc405c85da809f02bc03785af0a8e176c0ca829d28b20f24046830104da06340bb94bb015636acae3942b033e013c95e8823014202d48c089d500f211240a6404f809e562a057c0fb00df02ac667938d0b5e175c2a1853b012202ac199822502be02bc15895c7044e107c0378dba8173151c120938c813f08e404f80ed1d76005a048c0910482040c2d780910bb6151c05584530122090a057c2df025502460818091000202ac66780af067602e4112815f044e038205cc2250002057c92880b908be089c1f240af84464e32048c1030b5e082c04880af000e174412280fb815609ac9c640af85b600a2048c1030b5e082c0478091000e54cc0248071116e00a49dc826d19f6071c071857f085a02bc07d8ae6848b0684167819c820702ac0818d36848709ac2ec423f98ae005a087c10f1d2d08e612d8c03002d084e80e82171b2101be1f3806f217202da09dc3cb031e04ea032c46908ca10c403241e7842634120c7c547008e06720afc5d90b5a46ec37f407781560d0a031c0632a59016e0cc819b0012016a00bc077002e08e41358071170501de0388017047201dca0f826d03cd01de00b823900e209ac783801700e2079a00bc23904d608fca698239047e44e40388015002e065414e815f181a001c02383c904164fec03b40178472350c00b4077831e0f8c03b423f80e208e4121823f19ad090e03885af21f24e3200bc239002e25f211fc26b010e0f2431442398ce22b120f3cef126d22f020bbc2df02ed05ee0ea817a81ef063407b405d80ba00520e2c1e70029013602681c4846b151c2a08640820b))) (q (q (ReplayFast.packedGroup 6 0x16055800d001200ac002936100c610ea002c00d00120014022852b0056183411382250442003c31d854300c60ac4110802b203206dc029400f886e0e441d280cf1aaa35040d98072801b01142a38005005609ac0064009800a0114015826b0012151c006c2350156089c03b400980a200ac13580ab001a002431d85dc801b1c2c02b4009808a0014134826b015600242a285430c6214ac01582250442436c097813500660e7c0da8069001d0026015800d0c8100160268045005609ac1348009000a02ac11680ab0922142c28786ad05c6105c31e84e5000e24640cb878b00d50016004863f0c7a0144022850b005609ac134803d0082433c48c82d9002e016c7b38199000a06b40d4807f00b23dd482a81c3196e0a346724059a0a633d40e18f72808302ac036403d808a144c286850b0a96051400b80890322020a004c63d008a00ac004854b0c89002620a84170c7e18dc31e83e700a20134022850f0a1600ac135826905921ab40048041002e1d6404580ab00ce01bc15980988013139428580090442021c21b90cf000e023401e807b09220162043c09329a6153a004c009291650c4127405184d60c4a026c045005609ac134804d0a16143c28981670a1a061c13282e2808b021c134819d0336011402f8051005609ac023809b219e022c81182ad053200d682c900320ba412401a8e4e813716944c6406ba19e0f9c20b8385027a019c03585a513820c644db406b8116541c00980c9020a01ac1b5406781ca026c009808b2a12019a04dc96b154a2a845568aa30faa031204cd5c717362e945d6831b1765021e02f804500c901de189807680bb06d41bc805c808b09a4a41805f005659a41128221010e0e4c8e28045012218fc8288ded01a633da049c0450725024682c905520923dd40ee8cf680bf02ac135826900a2017c17182810c7a18c431d802b20aa414482d8dab005e51b42aa402f9b56510c7a38225044200bc2998ded279e3dd202fc06300bd02367b2901b297a339c3f3901680a30234028802b05b2408a046c02b04d2005c0cd9525010502260158f46810709ac134811080a700ac3068227044a088480f8de51eca014c1e681a50b46406c31d901c80bf00ac811405180a20b04134819b00c600acb34805104d209ac00b819b00560884055805e80e735546d380dd1b49017e0808013013a35546a081b3151d01461608063005609ac0398083001615241d5805f02f202ac02882230e16410481d8d9d013a0ef44c840518582018c015805126c1020e16080630056020c11180512cd1020e160807300c600ac13580831d3a04b405581c504924d841cb814b01e208940ba870a81070b04039826b04d2020c0ce80471d9e50ba041c2c100c600ac32240778e165182028c269033a011ca369483219e01cc031804d005609ac028808b00724c0c248838500ee0f9c20b84151b5601be045809d13a601bc586899101aa26e4265812680ef433c1ce81ef024602746d28d9f194e36842e582ba80a309a40ce804728da0624039806304d6125c0a08473023a05fc02892a10bea18fc95784ab0b7501ce031826900e6520ca25826928da520c112807680ff0394a848a8e80ef00ac2a6407380c600ac03b406d8e160e5a01cc08b0071019601585dc80c709ac1348063031a08842d780650082005c036850f0a86151c154406d80c616bc02685da80cb18c431d937f02564b2c0b780650ace051400b406380c602ac01582690c76510c206818f01f901a62f3807280c702ac31e863b009a00ac13582690082005c0458069215a436c031806d1f3a055415893c3040617a2036c06306aa433c1e5818f0a8e06742318005024606b404e82b3037e2aaa034c269011609ac055802b288600e409d4065808205bc9504051892e01b2026c02b204609a4135802b009a005c0f18051234a2c4c4c6809d099e019458a81cd143a05242d84065931a13643a380f3161e0d4450e405184d2022a020c0a9008101361ae8100808304645474039839a05fa013c027154d00c6808828d1cb900ae135823680433c2c10b8d46801330ec06881d3003200242f682011b22085c7c840098032074c61d80210012085c7ac822b0196376a004cd5303b2364402480710ebe39b40cd81991b32344c2878009051a09ec6c240218032077461d8021042e3e4c0a68f90804330ec6c98d61029a084a00cc1d318763e5c6cb8185203a01c4100814d0bda40a41be8531003240d43af93c703b239047b4805103061d8c04c878901f200aa00cd01d029a40a429880710092195c00c8e6d00b602fa00cc37d203a01c40d781d91ed2154c00c85770cca068a00cc7dd0f1202842b9400f9c8e3dbc6f4904f1e7e0604826400d844e4d82005c48f00160034007800b0072123c1ed826f0d4a1b8437180c102ae0b5a007c01900160084256930b009a006401894330042003c256930b240200fc02081bc80973a440704041891e1a9498d80210062010c0538083095a00fc98580391d22165c304841d009500c60078021095a4c2c900803f186100860078019001600fc0108f0700620104026c6770d0e058a020c23d191500c6010804d2176123c00c800b26161b8c27480c1028a0b6402081708043123c00c86a500421b341568ceb0032123c35280210d9a0ab4007803f0062214c170955e8063) (ReplayFast.packedGroup 5 0x82007d35b092e0b8436482eb1f9a003c0018236801f012436f86f50dee0b8424b8ea502424bdc236817303fa1ffc85a400d805a01c400780ad0019005e0148240802303bc09f400f817e003c10e801718790036016807103a600340084019803227da007c00f1109004e4f480131765009e038803f084602dc0e4402180e200fc0bf8ec2803b012438a401b84a23a0401081cb1b8636ac0248071005a44e46e2801d003636dc0d0850f0a82384c6df8d8f050e366c0ea81db03fe32b2010c251043a083c82c8fad00e200b483f8021008e0a6c0184021843a41640248251005a41fc038820f1f5a06842878e1320220a1c81b81d504bd006e0388047003500760388049033239b400dc29b0361006605282190436365c14180bc802f005c14982851f75005e71782871c41004606f8293059a3872007c00f1b1a0a146cc400f85260a346c2400d809244e40168071001a003c1668211182236d46e0829303a6075465580111ab206ec06b8dbd03e24662008c1db00b5003e016800d009244e40388d6d0a3a343414682931abe074c0ea805b03e2076c00d400d80e2083c10e800c8017206c005821f004100361408fab001e387cb11850f1cda3e0c7d4800d00320a1c8418f8c801b44e47d281d5001a337a007c28122723e94149828d1f2e3e340ea8cdf00b600360d781f103b607a47d480d71eb5002e6a38db9042a35a2004c0db00f90016002826e800f125c17080b2800b001c002854700bd00160078225044600ac1358045000a1434105808f02ea20da003c0ab00ca18f40159443044a36ac0d39050800b00142fe80450a1e00ac134966f2b66124405580070316436c11a84ad0e2e1c6c2378223045208bc9b08f9d03ce18ec2a1854525d2017400481350551001e00280ab0bfa00ac134863d002e433c00384ad09ee00cc38d4007800a4be400380c1008a105c005804d0a1e09a4087800d026a04b4008801c802f18f4032400d8c7e18f4015800d0c7a003e055802b18a5001e31e8005015617f4015871b0446314a002c005000e05e477e800e800f001c002802b04d609a4013802f2a4a005a017c02b000e01142868281005e00d487c9668806b001c01582810bba00be015863b0c62415482d80ab005d001e134826b005601142a3854b0a82001401a8006804f179c0134035a19e490c02d95ef006900ce1118138801f04740b6822f2519001e2a3850d000e04740078c5304461594105400f80861f5c9598084800f142c28786ad000e00e481185410a8e433c275850b026e04d40308090801300240988011047d00361108090800b0014015826b106d002604f8055002d)) (q (ReplayFast.packedGroup 4 0x1c00482e100f20804038803f0229003e170800e8017001c170800b0662003e0fc80808017002400382e1092e01c4024802d02161bd4001801101560062004c00705c201c40249327263a164c351823700060cc401680232c3e2b2c0fe81ab021a3c6c142827b1ff9001e00482670016001c118400b80120b8403880492a5e1b1c35181ed0211001e0248681000e03ac089803b00164c740f0400b80120b8497d8331046d001e00486f70d021bc400e80490dea001c00a81430cae03d401f86cf04c2002c0f685930002003c27383af097e108c01b80e7165e02dc942400f84c200fc20c81d11105002e13086f705c21a0424b86f1003a19fc37a8007009200540a1803f0d9a119c235816b097e16e41d7800f08320744b11800a801f00fc1dd400985c2003c1208009003e1afc0b98204803f012417086c70b2e005400382410b1a051c49a86df2632002401f9081084602dc7b040098482003c35180492106001c170807100f201d400493190d8e07cc08b8026801311ac2338049002a00fc35f86810dee050c37a811301d616cc32184230011003e98e810b26b6125c17086c905d601247e686df2102125c17086c90de21bd40038049002a050c37b935b05d63f3498e803f001e01d402584232a7e044c0fe8001016e03ac07685b9003e) (q (ReplayFast.packedGroup 3 0xda4a5380128003000c024933502a65984a0f826d0001001e001801b1fe6030c6c14003846e064c11b804f000e005c16d824100060cf411d8017219a012400a803f000202ac004830b047a038c32186470b1215fc2ca81470836139c1f2846500163e0c006400b848201c4024809700321bdc40140098482136c00080ab00060cf400b8049002a01c411e80e30c8616242bf81470df6041c0638018800f001c00b8236800f125c03882e1000e00243639209028207cc1ea4009801600240078049046205ec37a80ab02c9003e004800705c201c402492ff023609f401680948013002c003803f001e002476792fe8013) (ReplayFast.packedGroup 1 0x250156000411b8331009e001a000c0ab00065984055800100060124118933502a644e4b3d80050dea553c0f486c7088e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29626 : (runProg 6 (evenMask 217) (s29626,get4 s29626 0) p29626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h72 h76 h78 h87 h91 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29626 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R Z7703 u30 30),(R u1 Z9 1)⟩,⟨Z1039,Z5206,Z1039,Z1039⟩,⟨(R u8 Z2062 8),Z6034,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2827,(R Z7184 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z206 1),(R Z4284 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,Z5343,Z1307,Z1307⟩,⟨(R u43 Z2248 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2984,(R Z7310 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),Z4581,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1572,(R (R (R Z5657 u27 27) u91 91) u93 93),Z1572,Z1572⟩,⟨(R Z2485 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3208 u128 128),Z7411,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5117 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z5739 u93 93),Z1858,Z1858⟩,⟨Z2662,Z6980,Z2662,Z2662⟩,⟨Z3618,Z7571,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R Z7739 u30 30),(R u65 Z34 65)⟩,⟨(R u87 Z1175 87),(R (R (R Z5250 u27 27) u91 91) u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2100 u72 72),(R (R Z6098 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2859,Z7227,Z2859,Z2859⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4464,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1342,Z5373,Z1342,Z1342⟩,⟨(R u45 Z2310 45),Z6718,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3005 43),(R Z7333 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4636 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5673 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6918 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,(R (R Z7433 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z5138 u78 78) u93 93),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1887,(R Z5763 u102 102),Z1887,Z1887⟩,⟨Z2680,(R Z7003 u30 30),Z2680,Z2680⟩,⟨Z3672,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u78 78),(R Z7772 u30 30),(R u65 Z66 65)⟩,⟨(R u87 Z1192 87),(R Z5266 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2203,Z6344,Z2203,Z2203⟩,⟨(R Z2887 u128 128),Z7253,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4494 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1413,Z5408,Z1413,Z1413⟩,⟨Z2329,(R Z6769 u16 16),Z2329,Z2329⟩,⟨Z3087,(R Z7354 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z615 76),Z4716,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5690 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6937 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3412,(R Z7456 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z998,(R Z5155 u78 78),Z998,Z998⟩,⟨Z1965,(R Z5789 u102 102),Z1965,Z1965⟩,⟨Z2737,Z7032,Z2737,Z2737⟩,⟨Z3739,Z7648,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4215,(R (R Z7802 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1219,(R Z5290 u102 102),Z1219,Z1219⟩,⟨(R u107 Z2229 107),(R Z6498 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2959,(R Z7293 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4536 u93 93),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u76 Z1459 76),Z5610,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6820 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,(R Z5070 u78 78),Z724,Z724⟩,⟨(R Z1780 u102 102),(R (R Z5706 u27 27) u91 91),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2613 113),Z6961,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,Z7507,Z3498,Z3498⟩⟩,⟨⟨Z1020,(R Z5175 u78 78),Z1020,Z1020⟩,⟨Z2046,(R Z5834 u102 102),Z2046,Z2046⟩,⟨Z2789,(R Z7109 u30 30),Z2789,Z2789⟩,⟨Z3800,Z7673,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7723,(R u65 Z21 65)⟩,⟨(R u87 Z1084 87),Z5237,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2066,Z6058,Z2066,Z2066⟩,⟨(R u87 Z2833 87),Z7190,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4424 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z5348,Z1315,Z1315⟩,⟨(R u107 Z2271 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2988,(R Z7318 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z495,Z4587,Z495,Z495⟩,⟨Z1588,(R (R (R Z5661 u27 27) u91 91) u93 93),Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R Z6901 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),Z7415,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R Z5743 u93 93),Z1866,Z1866⟩,⟨Z2667,Z6984,Z2667,Z2667⟩,⟨Z3633,(R Z7579 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u78 78),Z7750,(R u1 Z38 1)⟩,⟨(R u87 Z1179 87),(R (R Z5254 u27 27) u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u64 64),Z7233,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z4472 u27 27) u91 91) u93 93),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1346,Z5378,Z1346,Z1346⟩,⟨(R u109 Z2314 109),Z6726,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R Z7338 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z597 76),Z4656,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1656,(R (R Z5678 u27 27) u91 91),Z1656,Z1656⟩,⟨(R u113 Z2521 113),(R Z6922 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,Z7440,Z3325,Z3325⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z5142 u78 78) u93 93),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u45 Z1892 45),(R Z5767 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z7007 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3682,Z7623,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4176 u78 78),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u87 Z1196 87),Z5270,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2212 43),Z6412,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),(R Z7260 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4499 u27 27) u91 91),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1431,(R (R Z5591 u27 27) u91 91),Z1431,Z1431⟩,⟨(R u45 Z2333 45),(R Z6775 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3101 u128 128),(R Z7360 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4732,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5694 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z6942,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,Z7464,Z3451,Z3451⟩⟩,⟨⟨Z1002,(R Z5159 u78 78),Z1002,Z1002⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨(R u22 Z2750 22),(R Z7053 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3759,(R Z7653 u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z151,Z4234,Z7818,Z151⟩,⟨(R u87 Z1234 87),Z5298,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2234 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2965,(R (R Z7298 u16 16) u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4546 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1487 u30 30),Z5640,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6844,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7388 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),(R Z5713 u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,Z6965,Z2628,Z2628⟩,⟨Z3553,Z7527,Z3553,Z3553⟩⟩,⟨⟨Z1026,(R Z5180 u78 78),Z1026,Z1026⟩,⟨Z2050,Z5850,Z2050,Z2050⟩,⟨Z2804,(R Z7139 u30 30),Z2804,Z2804⟩,⟨Z3823,Z7678,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R (R Z7729 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u22 Z1099 22),Z5241,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2080,Z6070,Z2080,Z2080⟩,⟨Z2843,Z7194,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z239 65),Z4442,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R (R (R Z5355 u27 27) u91 91) u102 102),Z1322,Z1322⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6658,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2992,(R Z7322 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z505,Z4600,Z505,Z505⟩,⟨(R u87 Z1618 87),(R (R Z5665 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2509 113),Z6906,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3250,(R (R Z7422 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1876,(R Z5749 u93 93),Z1876,Z1876⟩,⟨Z2671,(R Z6992 u30 30),Z2671,Z2671⟩,⟨Z3652,(R Z7588 u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4148 u78 78) u93 93),Z7760,(R u1 Z42 1)⟩,⟨(R u87 Z1183 87),(R Z5258 u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6300,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,(R (R Z7237 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z300,(R (R Z4476 u27 27) u91 91),Z300,Z300⟩,⟨Z1351,Z5384,Z1351,Z1351⟩,⟨(R u109 Z2320 109),(R Z6739 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,(R Z7343 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z605 76),Z4684,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1665,(R (R (R Z5682 u27 27) u91 91) u102 102),Z1665,Z1665⟩,⟨(R u49 Z2525 49),(R Z6927 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,Z7445,Z3352,Z3352⟩⟩,⟨⟨Z990,(R (R Z5146 u78 78) u93 93),Z990,Z990⟩,⟨(R u109 Z1931 109),Z5773,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z7014,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,Z7633,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1201,Z5275,Z1201,Z1201⟩,⟨(R u43 Z2217 43),(R Z6458 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4506 u27 27) u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u76 Z1451 76),(R (R Z5595 u27 27) u91 91),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2337 45),Z6781,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,(R (R Z7364 u16 16) u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5062 u78 78) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1744,(R (R Z5698 u27 27) u91 91),Z1744,Z1744⟩,⟨(R u49 Z2576 49),Z6947,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3456,Z7484,Z3456,Z3456⟩⟩,⟨⟨Z1006,(R (R Z5165 u78 78) u102 102),Z1006,Z1006⟩,⟨Z2018,Z5802,Z2018,Z2018⟩,⟨Z2771,(R Z7058 u16 16),Z2771,Z2771⟩,⟨Z3763,(R Z7658 u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4243,Z7833,(R u76 Z176 76)⟩,⟨Z1254,Z5302,Z1254,Z1254⟩,⟨(R u107 Z2239 107),Z6562,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2972,(R Z7302 u16 16),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),(R Z4558 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1491 u30 30),Z5645,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6850 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3191,(R Z7395 u16 16),Z3191,Z3191⟩⟩,⟨⟨Z774,(R Z5081 u78 78),Z774,Z774⟩,⟨(R u107 Z1819 107),(R Z5724 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2649,(R (R Z6970 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3589,(R Z7534 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z1030,(R Z5189 u78 78),Z1030,Z1030⟩,⟨Z2054,Z5856,Z2054,Z2054⟩,⟨Z2815,(R Z7173 u16 16),Z2815,Z2815⟩,⟨Z3830,Z7683,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7735 u30 30),(R u65 Z29 65)⟩,⟨(R u22 Z1107 22),Z5245,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z2096 u102 102),Z6085,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2850,(R (R Z7201 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z251 8),Z4456,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1335,(R (R Z5360 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u45 Z2299 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2996,(R Z7328 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R u43 Z530 43),Z4616,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5669 u27 27) u91 91),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z6913,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),Z7426,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z930 u86 86),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1882,Z5757,Z1882,Z1882⟩,⟨Z2675,Z6999,Z2675,Z2675⟩,⟨Z3660,(R (R Z7596 u64 64) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4157 u78 78) u102 102),(R (R Z7768 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u87 Z1187 87),(R Z5262 u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,Z6312,Z2177,Z2177⟩,⟨Z2878,Z7244,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4486 u27 27) u91 91),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1355,Z5399,Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R Z6764 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3076,(R Z7349 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u76 Z611 76),Z4700,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1674 u128 128),(R (R (R Z5686 u27 27) u91 91) u102 102),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3393,Z7451,Z3393,Z3393⟩⟩,⟨⟨Z994,(R Z5150 u78 78),Z994,Z994⟩,⟨Z1956,Z5784,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z7023,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3715,Z7640,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4210 u93 93),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5282,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u43 Z2223 43),(R (R Z6489 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2947,Z7287,Z2947,Z2947⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4522 u93 93) u102 102),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u76 Z1455 76),(R Z5605 u93 93),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2358 109),(R Z6797 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3124 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5066 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1771,(R (R Z5702 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u113 Z2603 113),Z6955,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3464,Z7491,Z3464,Z3464⟩⟩,⟨⟨Z1016,(R (R Z5169 u78 78) u102 102),Z1016,Z1016⟩,⟨Z2028,(R Z5820 u102 102),Z2028,Z2028⟩,⟨(R (R Z2784 u86 86) u102 102),(R Z7073 u30 30),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,⟨Z3773,Z7665,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4250,(R (R Z7839 u64 64) u128 128),(R u76 Z187 76)⟩,⟨(R (R Z1302 u91 91) u93 93),Z5308,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2243 43),(R Z6574 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z469,Z4572,Z469,Z469⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (R Z5653 u27 27) u91 91) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2479,(R (R Z6862 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3204,Z7401,Z3204,Z3204⟩⟩,⟨⟨(R u76 Z810 76),(R Z5086 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1849,(R (R Z5731 u93 93) u102 102),Z1849,Z1849⟩,⟨Z2653,Z6974,Z2653,Z2653⟩,⟨Z3614,Z7567,Z3614,Z3614⟩⟩,⟨⟨Z1034,(R (R Z5196 u27 27) u91 91),Z1034,Z1034⟩,⟨(R u8 Z2058 8),Z5862,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2820 87),(R Z7177 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3848,Z7691,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1040,Z5207,Z1040,Z1040⟩,⟨Z2063,(R Z6037 u16 16),Z2063,Z2063⟩,⟨(R u87 Z2828 87),(R Z7186 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z221 65),Z4300,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,(R Z5344 u102 102),Z1309,Z1309⟩,⟨(R u43 Z2250 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2985,(R (R Z7311 u16 16) u30 30),Z2985,Z2985⟩⟩,⟨⟨Z484,Z4583,Z484,Z484⟩,⟨Z1575,(R (R (R Z5658 u27 27) u91 91) u93 93),Z1575,Z1575⟩,⟨(R Z2486 u128 128),(R Z6885 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3210 u128 128),Z7412,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5120 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z5740 u93 93),Z1859,Z1859⟩,⟨Z2663,(R (R Z6981 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3619,Z7574,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R (R (R Z7740 u30 30) u64 64) u128 128),Z35⟩,⟨(R u87 Z1176 87),(R (R Z5251 u27 27) u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6198 u30 30),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2862 u64 64),Z7228,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R Z4469 u27 27) u91 91) u93 93),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1343,(R Z5374 u102 102),Z1343,Z1343⟩,⟨(R u45 Z2311 45),Z6719,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3028 107),(R (R Z7334 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4640 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1652,(R (R Z5675 u27 27) u91 91),Z1652,Z1652⟩,⟨(R u113 Z2518 113),(R Z6919 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,Z7434,Z3318,Z3318⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5139 u78 78) u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1888,(R Z5764 u102 102),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z7004 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R (R Z7611 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u87 Z1193 87),(R Z5267 u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2204,(R (R Z6346 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2888 u128 128),Z7255,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4496 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1424,(R (R (R Z5587 u27 27) u91 91) u93 93),Z1424,Z1424⟩,⟨(R u45 Z2330 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,(R Z7356 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z616 76),Z4720,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5691 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),Z6938,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3413,(R Z7457 u30 30),Z3413,Z3413⟩⟩,⟨⟨Z999,(R Z5156 u78 78),Z999,Z999⟩,⟨Z1966,(R Z5791 u102 102),Z1966,Z1966⟩,⟨(R u22 Z2743 22),(R (R Z7033 u64 64) u128 128),(R u22 Z2743 22),(R u22 Z2743 22)⟩,⟨Z3741,Z7649,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,(R (R Z7807 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u8 Z1220 8),(R Z5291 u102 102),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2230 107),Z6518,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,(R Z7294 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4538 u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1461 u91 91),Z5613,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6828 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7383 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5071 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R (R Z5707 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R Z6962 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,(R (R Z7511 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z1021,(R Z5176 u78 78),Z1021,Z1021⟩,⟨Z2047,(R Z5836 u102 102),Z2047,Z2047⟩,⟨Z2792,(R (R Z7117 u64 64) u128 128),Z2792,Z2792⟩,⟨Z3816,Z7674,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7724,(R u65 Z22 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5238,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u8 Z2067 8),Z6062,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2834,Z7191,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z231 65),Z4429,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,Z5350,Z1316,Z1316⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6630,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2989,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z499 76),(R Z4589 u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u87 Z1606 87),(R (R (R Z5662 u27 27) u91 91) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2506 113),Z6902,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),Z7417,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5127 u27 27) u78 78) u91 91) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R Z5744 u93 93),Z1869,Z1869⟩,⟨Z2668,Z6988,Z2668,Z2668⟩,⟨Z3637,Z7580,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4142 u27 27) u78 78) u91 91),Z7757,(R u1 Z39 1)⟩,⟨(R u87 Z1180 87),(R (R Z5255 u27 27) u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),Z7234,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R Z4473 u27 27) u91 91),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1347,Z5379,Z1347,Z1347⟩,⟨(R u109 Z2315 109),Z6727,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),(R Z7339 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u76 Z599 76),Z4674,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1657,(R (R Z5679 u27 27) u91 91),Z1657,Z1657⟩,⟨Z2522,(R (R Z6923 u16 16) u30 30),Z2522,Z2522⟩,⟨Z3326,Z7442,Z3326,Z3326⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z5143 u78 78) u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u45 Z1899 45),Z5770,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3684,Z7628,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4180 u78 78),(R Z7783 u30 30),(R u65 Z71 65)⟩,⟨(R u87 Z1197 87),Z5271,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2213 43),Z6420,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R Z7261 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4500 u27 27) u91 91),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1434 u12 12) u27 27),(R (R Z5592 u27 27) u91 91),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u45 Z2334 45),(R Z6777 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3102,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u45 Z628 45),(R Z5057 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,(R (R Z5695 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2557 113),Z6944,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,(R (R Z7467 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z1003,(R Z5162 u78 78),Z1003,Z1003⟩,⟨Z1996,Z5798,Z1996,Z1996⟩,⟨(R u22 Z2754 22),(R Z7054 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3760,(R Z7654 u30 30),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4236,(R (R Z7822 u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R u87 Z1236 87),Z5299,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2236 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,(R Z7299 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z437 65),(R Z4550 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1488 u30 30),Z5642,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z753,(R Z5078 u78 78),Z753,Z753⟩,⟨(R u43 Z1793 43),(R (R Z5717 u93 93) u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2645,Z6966,Z2645,Z2645⟩,⟨Z3560,(R (R Z7530 u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨Z1027,(R Z5181 u78 78),Z1027,Z1027⟩,⟨Z2051,Z5853,Z2051,Z2051⟩,⟨Z2808,(R Z7141 u30 30),Z2808,Z2808⟩,⟨Z3825,Z7679,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R (R Z7732 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u22 Z1101 22),Z5242,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2081,Z6072,Z2081,Z2081⟩,⟨Z2844,Z7195,Z2844,Z2844⟩⟩,⟨⟨Z244,Z4448,Z244,Z244⟩,⟨Z1323,(R (R Z5357 u27 27) u91 91),Z1323,Z1323⟩,⟨(R u107 Z2276 107),(R (R Z6669 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2993,(R (R Z7323 u16 16) u30 30),Z2993,Z2993⟩⟩,⟨⟨(R Z510 u78 78),Z4604,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z5666 u27 27) u91 91),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2510 113),Z6907,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3252,Z7423,Z3252,Z3252⟩⟩,⟨⟨Z907,(R (R (R Z5131 u27 27) u78 78) u91 91),Z907,Z907⟩,⟨Z1877,(R Z5750 u93 93),Z1877,Z1877⟩,⟨Z2672,Z6994,Z2672,Z2672⟩,⟨Z3653,Z7590,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4152 u78 78),Z7763,(R u1 Z43 1)⟩,⟨(R u87 Z1184 87),(R Z5259 u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2155,Z6306,Z2155,Z2155⟩,⟨Z2872,Z7238,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4480 u27 27) u91 91),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1352,Z5387,Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),(R (R Z7344 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z607 76),Z4688,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1668,(R (R (R Z5683 u27 27) u91 91) u102 102),Z1668,Z1668⟩,⟨(R u49 Z2526 49),(R Z6928 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,Z7447,Z3357,Z3357⟩⟩,⟨⟨Z991,(R (R Z5147 u78 78) u93 93),Z991,Z991⟩,⟨(R Z1939 u102 102),Z5776,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,Z7635,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4204,(R Z7789 u30 30),(R u1 Z100 1)⟩,⟨(R u22 Z1212 22),Z5276,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2218 43),Z6462,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4508 u27 27) u91 91),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1452,(R (R Z5596 u27 27) u91 91),Z1452,Z1452⟩,⟨(R u45 Z2338 45),(R Z6784 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3108 45),(R (R Z7365 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5063 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1754,(R (R Z5699 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z6949,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R (R Z7485 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z1007,(R (R Z5166 u78 78) u102 102),Z1007,Z1007⟩,⟨Z2020,Z5807,Z2020,Z2020⟩,⟨(R Z2781 u102 102),(R (R Z7059 u16 16) u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3764,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z177,Z4244,Z7834,Z177⟩,⟨(R Z1275 u27 27),Z5303,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2240 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R Z7303 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z455,(R Z4560 u102 102),Z455,Z455⟩,⟨Z1492,Z5647,Z1492,Z1492⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6851 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3193,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z775,(R Z5082 u78 78),Z775,Z775⟩,⟨(R u107 Z1827 107),(R (R Z5725 u93 93) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2650,Z6971,Z2650,Z2650⟩,⟨Z3591,(R Z7537 u30 30),Z3591,Z3591⟩⟩,⟨⟨Z1031,(R Z5191 u78 78),Z1031,Z1031⟩,⟨Z2055,Z5858,Z2055,Z2055⟩,⟨Z2816,(R Z7174 u16 16),Z2816,Z2816⟩,⟨Z3831,(R (R Z7684 u64 64) u128 128),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7736 u30 30),(R u65 Z30 65)⟩,⟨(R u22 Z1108 22),(R (R (R Z5247 u27 27) u91 91) u93 93),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6086,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2852,(R Z7206 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z258 8),Z4458,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1338,(R (R Z5361 u27 27) u91 91),Z1338,Z1338⟩,⟨(R u45 Z2300 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,(R Z7330 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4620,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5670 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z6915,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3261 u128 128),Z7429,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z931 u86 86),(R (R (R Z5135 u27 27) u78 78) u91 91),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1884,Z5758,Z1884,Z1884⟩,⟨Z2676,(R (R Z7000 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3665,(R Z7597 u30 30),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4158 u78 78) u102 102),(R Z7769 u30 30),(R u65 Z63 65)⟩,⟨(R u87 Z1188 87),(R Z5263 u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2178,Z6318,Z2178,Z2178⟩,⟨Z2879,Z7246,Z2879,Z2879⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4488 u27 27) u91 91),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1356,Z5403,Z1356,Z1356⟩,⟨(R u109 Z2326 109),(R Z6765 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3077 u64 64),(R Z7351 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z612 76),Z4708,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1675 u128 128),(R (R Z5687 u27 27) u91 91),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2549 113),Z6934,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,(R (R Z7452 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z995,(R Z5151 u78 78),Z995,Z995⟩,⟨Z1959,Z5785,Z1959,Z1959⟩,⟨Z2731,(R (R Z7026 u64 64) u128 128),Z2731,Z2731⟩,⟨Z3733,Z7641,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4212 u93 93),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u22 Z1216 22),Z5283,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2224 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,Z7288,Z2949,Z2949⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4524 u93 93) u102 102),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u76 Z1456 76),(R Z5607 u93 93),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2361 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),(R Z7375 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5067 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1772,(R (R Z5703 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3465,Z7497,Z3465,Z3465⟩⟩,⟨⟨Z1017,(R (R Z5170 u78 78) u102 102),Z1017,Z1017⟩,⟨Z2032,(R Z5822 u102 102),Z2032,Z2032⟩,⟨(R (R Z2785 u86 86) u102 102),Z7097,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,⟨Z3793,(R (R Z7666 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4252,Z7843,(R Z190 u72 72)⟩,⟨(R Z1304 u91 91),Z5310,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2244 43),(R Z6582 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2979,(R Z7307 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z477,Z4574,Z477,Z477⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z5654 u27 27) u91 91) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R Z2482 u128 128),Z6863,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3205 u128 128),(R Z7402 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z813,(R Z5087 u78 78),Z813,Z813⟩,⟨Z1850,(R Z5735 u93 93),Z1850,Z1850⟩,⟨Z2654,Z6975,Z2654,Z2654⟩,⟨Z3615,Z7568,Z3615,Z3615⟩⟩,⟨⟨Z1035,(R Z5197 u93 93),Z1035,Z1035⟩,⟨(R u8 Z2059 8),Z5871,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2821,(R Z7178 u16 16),Z2821,Z2821⟩,⟨Z3858,Z7693,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3863,Z7708,(R u65 Z19 65)⟩,⟨Z1041,(R (R Z5235 u27 27) u91 91),Z1041,Z1041⟩,⟨(R u8 Z2064 8),(R Z6038 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2830,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z225 65),Z4312,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1310,Z5346,Z1310,Z1310⟩,⟨(R u107 Z2269 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2986,(R Z7315 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z488 76),Z4584,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1576,(R (R (R Z5659 u27 27) u91 91) u93 93),Z1576,Z1576⟩,⟨(R u49 Z2490 49),(R Z6892 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,Z7413,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5124 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z5741 u93 93),Z1862,Z1862⟩,⟨Z2664,Z6982,Z2664,Z2664⟩,⟨Z3620,Z7576,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R (R Z7747 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u87 Z1177 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6218,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2863,(R Z7229 u30 30),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z4470 u27 27) u91 91) u93 93),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1344,Z5376,Z1344,Z1344⟩,⟨(R u45 Z2312 45),Z6721,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3031 107),(R Z7336 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4644 u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1653,(R (R Z5676 u27 27) u91 91),Z1653,Z1653⟩,⟨(R u113 Z2519 113),(R Z6920 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,(R Z7435 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5140 u78 78) u93 93) u102 102),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1889,(R Z5765 u102 102),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R Z7005 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3677,Z7614,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u78 78),(R Z7777 u30 30),(R u65 Z68 65)⟩,⟨(R u87 Z1194 87),Z5268,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2205,(R (R Z6348 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2889,(R (R Z7256 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z344,(R (R Z4497 u27 27) u91 91),Z344,Z344⟩,⟨Z1426,(R (R Z5588 u27 27) u91 91),Z1426,Z1426⟩,⟨(R u45 Z2331 45),(R Z6773 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3099 u128 128),(R Z7357 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z617 76),Z4724,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5692 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6939,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3417,(R Z7459 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z1000,(R (R Z5157 u78 78) u102 102),Z1000,Z1000⟩,⟨Z1967,(R Z5792 u102 102),Z1967,Z1967⟩,⟨Z2748,(R (R Z7036 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3756,Z7650,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,Z4230,(R (R Z7814 u64 64) u128 128),Z139⟩,⟨(R u8 Z1221 8),Z5295,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2232 107),Z6526,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2962,(R Z7295 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4542 u93 93),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1477,(R Z5617 u102 102),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6830 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R Z7385 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),(R Z5072 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1782 u102 102),(R (R Z5709 u93 93) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),Z6963,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,(R Z7522 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z1024,(R Z5177 u78 78),Z1024,Z1024⟩,⟨Z2048,Z5843,Z2048,Z2048⟩,⟨Z2795,(R Z7128 u30 30),Z2795,Z2795⟩,⟨Z3818,Z7675,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,Z7727,(R u65 Z23 65)⟩,⟨(R u22 Z1096 22),(R Z5239 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u8 Z2068 8),Z6064,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2840,Z7192,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z232 65),Z4431,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,(R (R (R Z5352 u27 27) u91 91) u93 93),Z1317,Z1317⟩,⟨(R u107 Z2273 107),Z6638,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2990,(R Z7320 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z500 76),(R Z4592 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u87 Z1607 87),(R (R Z5663 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2507 113),Z6904,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3236 u64 64),Z7419,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R Z5747 u93 93),Z1873,Z1873⟩,⟨Z2669,Z6990,Z2669,Z2669⟩,⟨Z3639,Z7584,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4144 u27 27) u78 78) u91 91),(R (R Z7758 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u87 Z1181 87),(R (R Z5256 u27 27) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6258 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z7235,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z4474 u27 27) u91 91),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1348,Z5380,Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u91 91),(R Z7341 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u76 Z602 76),Z4676,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1662,(R (R (R Z5680 u27 27) u91 91) u102 102),Z1662,Z1662⟩,⟨(R u49 Z2523 49),(R Z6925 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R (R Z7443 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z986 u91 91),(R (R Z5144 u78 78) u93 93),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1913,Z5771,Z1913,Z1913⟩,⟨(R u113 Z2713 113),Z7009,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3688,(R (R Z7629 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z87,(R Z4184 u78 78),(R Z7784 u30 30),Z87⟩,⟨(R u87 Z1199 87),Z5273,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2214 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R Z7263 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4502 u27 27) u91 91),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1437 u12 12) u27 27),(R (R Z5593 u27 27) u91 91),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u45 Z2335 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3103 u128 128),(R (R Z7362 u16 16) u30 30),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5060 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1742,(R (R Z5696 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,Z7475,Z3454,Z3454⟩⟩,⟨⟨Z1004,(R Z5163 u78 78),Z1004,Z1004⟩,⟨Z2006,Z5799,Z2006,Z2006⟩,⟨Z2755,(R Z7055 u16 16),Z2755,Z2755⟩,⟨Z3761,(R Z7655 u30 30),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4240,(R (R Z7826 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1245,Z5300,Z1245,Z1245⟩,⟨(R u107 Z2237 107),(R Z6534 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2970,(R Z7300 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z440 65),(R Z4552 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1489 u30 30),Z5643,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2435,(R Z6848 u30 30),Z2435,Z2435⟩,⟨(R Z3183 u30 30),(R Z7393 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z772,(R Z5079 u78 78),Z772,Z772⟩,⟨(R u107 Z1815 107),(R Z5719 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,Z6967,Z2646,Z2646⟩,⟨Z3569,(R Z7531 u30 30),Z3569,Z3569⟩⟩,⟨⟨Z1028,(R Z5182 u78 78),Z1028,Z1028⟩,⟨Z2052,Z5854,Z2052,Z2052⟩,⟨(R Z2809 u23 23),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3826,(R (R Z7681 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7733 u30 30),(R u65 Z27 65)⟩,⟨(R u22 Z1102 22),Z5243,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z2846,Z7198,Z2846,Z2846⟩⟩,⟨⟨Z247,Z4452,Z247,Z247⟩,⟨Z1327,(R (R Z5358 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6694,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2994,(R Z7325 u16 16),Z2994,Z2994⟩⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨Z1625,(R (R Z5667 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R Z6908 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3255,Z7424,Z3255,Z3255⟩⟩,⟨⟨Z924,(R (R (R Z5132 u27 27) u78 78) u91 91),Z924,Z924⟩,⟨Z1879,(R Z5751 u93 93),Z1879,Z1879⟩,⟨Z2673,Z6996,Z2673,Z2673⟩,⟨Z3654,Z7592,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4154 u78 78),Z7764,(R u1 Z44 1)⟩,⟨(R u87 Z1185 87),(R (R Z5260 u93 93) u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2175,Z6308,Z2175,Z2175⟩,⟨Z2873,(R Z7239 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z304 8),(R (R (R Z4482 u27 27) u91 91) u102 102),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1353,(R Z5393 u102 102),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z6748 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),(R Z7345 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z608 76),Z4692,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1672,(R (R (R Z5684 u27 27) u91 91) u102 102),Z1672,Z1672⟩,⟨(R u49 Z2527 49),(R Z6930 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,Z7448,Z3359,Z3359⟩⟩,⟨⟨Z992,(R Z5148 u78 78),Z992,Z992⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,⟨(R u113 Z2720 113),Z7018,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3712,Z7638,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4206 u27 27) u91 91),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5277 u102 102),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u43 Z2221 43),Z6464,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,Z7283,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4510 u27 27) u91 91),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u76 Z1453 76),(R (R Z5597 u27 27) u91 91),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2339 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3115 45),(R (R Z7366 u16 16) u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5064 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1755,(R (R Z5700 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R Z6950 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3460,(R (R Z7488 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z1008,(R (R Z5167 u78 78) u102 102),Z1008,Z1008⟩,⟨Z2021,(R Z5818 u102 102),Z2021,Z2021⟩,⟨(R Z2782 u86 86),(R Z7066 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3767,Z7660,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4246,(R (R Z7836 u64 64) u128 128),(R u76 Z181 76)⟩,⟨(R Z1278 u27 27),Z5304,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2241 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2975,(R Z7304 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨Z1558,Z5648,Z1558,Z1558⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6854 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3202,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z776,(R Z5084 u78 78),Z776,Z776⟩,⟨Z1833,(R (R Z5727 u93 93) u102 102),Z1833,Z1833⟩,⟨Z2651,Z6972,Z2651,Z2651⟩,⟨Z3595,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z1032,(R Z5192 u78 78),Z1032,Z1032⟩,⟨(R u8 Z2056 8),Z5859,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2817 87),(R Z7175 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3843,(R (R Z7687 u64 64) u128 128),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7737 u30 30),(R u65 Z31 65)⟩,⟨(R u22 Z1111 22),(R (R Z5248 u27 27) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6094,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2853,Z7215,Z2853,Z2853⟩⟩,⟨⟨(R u22 (R u8 Z261 8) 22),Z4460,(R u22 (R u8 Z261 8) 22),(R u22 (R u8 Z261 8) 22)⟩,⟨Z1340,(R (R Z5362 u27 27) u91 91),Z1340,Z1340⟩,⟨(R u45 Z2301 45),(R Z6715 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2998,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4624 u102 102),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5671 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3262 u128 128),Z7430,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨Z2677,(R Z7001 u30 30),Z2677,Z2677⟩,⟨Z3668,(R Z7599 u30 30),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4160 u78 78) u102 102),(R Z7770 u30 30),(R u65 Z64 65)⟩,⟨(R u87 Z1189 87),(R Z5264 u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2201,Z6320,Z2201,Z2201⟩,⟨Z2882,(R (R Z7247 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4490 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1357,Z5404,Z1357,Z1357⟩,⟨(R u109 Z2327 109),(R Z6766 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 Z613 76),Z4710,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1676 u128 128),(R (R Z5688 u27 27) u91 91),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2550 113),Z6935,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3397,(R Z7453 u30 30),Z3397,Z3397⟩⟩,⟨⟨Z996,(R Z5153 u78 78),Z996,Z996⟩,⟨Z1962,Z5787,Z1962,Z1962⟩,⟨Z2734,Z7027,Z2734,Z2734⟩,⟨Z3735,(R (R Z7642 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4213,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5284,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u107 Z2226 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,(R (R Z7289 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z372 8),(R Z4530 u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1457,Z5608,Z1457,Z1457⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6808,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z696 u30 30),(R Z5068 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1778 u102 102),(R (R Z5704 u27 27) u91 91),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),Z6959,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,Z7502,Z3467,Z3467⟩⟩,⟨⟨Z1018,(R (R Z5171 u78 78) u102 102),Z1018,Z1018⟩,⟨Z2043,(R Z5828 u102 102),Z2043,Z2043⟩,⟨(R (R Z2786 u86 86) u102 102),(R Z7098 u30 30),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,⟨Z3794,Z7669,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4262,(R (R Z7848 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1305 u93 93),Z5311,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2245 43),(R Z6586 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2982,(R Z7308 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z478,Z4576,Z478,Z478⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R (R Z5655 u27 27) u91 91) u93 93) u102 102),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨Z2483,(R (R Z6868 u64 64) u128 128),Z2483,Z2483⟩,⟨(R Z3206 u128 128),Z7406,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u76 Z822 76),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1853,(R Z5737 u93 93),Z1853,Z1853⟩,⟨Z2659,Z6977,Z2659,Z2659⟩,⟨Z3616,(R Z7569 u30 30),Z3616,Z3616⟩⟩,⟨⟨Z1036,Z5198,Z1036,Z1036⟩,⟨Z2060,Z5990,Z2060,Z2060⟩,⟨(R u87 Z2822 87),(R (R Z7179 u16 16) u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩,⟨Z3859,Z7695,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R (R Z7711 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1042,(R Z5236 u93 93),Z1042,Z1042⟩,⟨(R u8 Z2065 8),(R Z6040 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2831 87),Z7189,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4422 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,Z5347,Z1311,Z1311⟩,⟨(R u107 Z2270 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2987,(R Z7316 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z489 76),Z4585,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1582,(R (R (R Z5660 u27 27) u91 91) u93 93),Z1582,Z1582⟩,⟨(R u49 Z2496 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3232 u64 64),(R Z7414 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z5742 u93 93),Z1863,Z1863⟩,⟨Z2665,(R Z6983 u30 30),Z2665,Z2665⟩,⟨Z3632,(R (R Z7577 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u78 78),Z7748,(R u1 Z37 1)⟩,⟨(R u87 Z1178 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6230 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2864 u64 64),Z7230,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z4471 u27 27) u91 91) u93 93),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1345,Z5377,Z1345,Z1345⟩,⟨(R u109 Z2313 109),(R Z6722 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3033 107),(R Z7337 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4648 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1654,(R (R Z5677 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2520 113),(R Z6921 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,Z7436,Z3322,Z3322⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z5141 u78 78) u93 93),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1890,(R Z5766 u102 102),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z7006 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3680,Z7619,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4174 u78 78),(R Z7778 u30 30),(R u65 Z69 65)⟩,⟨(R u87 Z1195 87),(R Z5269 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2206,(R Z6366 u30 30),Z2206,Z2206⟩,⟨(R Z2890 u128 128),(R Z7259 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4498 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1428,(R (R (R Z5590 u27 27) u91 91) u102 102),Z1428,Z1428⟩,⟨(R u45 Z2332 45),(R Z6774 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),(R Z7358 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z618,Z4728,Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5693 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z6940,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3418,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z1001,(R Z5158 u78 78),Z1001,Z1001⟩,⟨Z1968,(R Z5795 u102 102),Z1968,Z1968⟩,⟨(R u22 Z2749 22),(R Z7037 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3758,(R (R Z7651 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4232,(R (R Z7817 u64 64) u128 128),Z141⟩,⟨(R u87 Z1232 87),Z5297,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2233 107),Z6528,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2963,(R Z7297 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u1 Z408 1),(R Z4544 u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1479,Z5621,Z1479,Z1479⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6839 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5075 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5710 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,Z6964,Z2626,Z2626⟩,⟨Z3506,Z7526,Z3506,Z3506⟩⟩,⟨⟨Z1025,(R Z5178 u78 78),Z1025,Z1025⟩,⟨Z2049,Z5848,Z2049,Z2049⟩,⟨Z2801,(R Z7137 u30 30),Z2801,Z2801⟩,⟨Z3821,(R (R Z7677 u64 64) u128 128),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,Z7728,(R u65 Z24 65)⟩,⟨(R u22 Z1098 22),Z5240,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u8 Z2069 8),(R Z6066 u30 30),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2841,(R Z7193 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z237 65),(R Z4438 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,(R (R Z5353 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u107 Z2274 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2991,(R Z7321 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z501 76),Z4596,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1608,(R (R (R Z5664 u27 27) u91 91) u102 102),Z1608,Z1608⟩,⟨(R u113 Z2508 113),Z6905,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,Z7421,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R Z5748 u93 93),Z1875,Z1875⟩,⟨Z2670,(R (R Z6991 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3641,(R (R Z7587 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4146 u78 78) u93 93),Z7759,(R u1 Z41 1)⟩,⟨(R u87 Z1182 87),(R (R Z5257 u27 27) u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z7236,Z2869,Z2869⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R Z4475 u27 27) u91 91),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1350,Z5383,Z1350,Z1350⟩,⟨(R u109 Z2317 109),(R Z6732 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z603 76),Z4680,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1663,(R (R (R Z5681 u27 27) u91 91) u102 102),Z1663,Z1663⟩,⟨(R u49 Z2524 49),(R Z6926 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7444 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z989,(R (R Z5145 u78 78) u93 93),Z989,Z989⟩,⟨(R u109 Z1930 109),Z5772,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7012,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3707,(R (R Z7632 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4188 u78 78),(R Z7785 u30 30),(R u1 Z89 1)⟩,⟨(R u87 Z1200 87),Z5274,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2216 43),Z6454,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4504 u27 27) u91 91),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1450,(R (R Z5594 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u45 Z2336 45),Z6779,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3104 u128 128),(R (R Z7363 u16 16) u30 30),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1743,(R (R Z5697 u27 27) u91 91),Z1743,Z1743⟩,⟨Z2574,Z6946,Z2574,Z2574⟩,⟨Z3455,(R (R Z7478 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z1005,(R Z5164 u78 78),Z1005,Z1005⟩,⟨Z2017,Z5801,Z2017,Z2017⟩,⟨Z2762,(R Z7056 u16 16),Z2762,Z2762⟩,⟨Z3762,(R Z7656 u30 30),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4241,(R (R Z7832 u64 64) u128 128),(R u76 Z175 76)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5301,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2238 107),Z6554,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2971,(R Z7301 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1490 u30 30),Z5644,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R Z2457 u16 16),(R Z6849 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z773,(R (R Z5080 u78 78) u102 102),Z773,Z773⟩,⟨(R u107 Z1818 107),(R Z5720 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6969,Z2648,Z2648⟩,⟨Z3581,(R Z7533 u30 30),Z3581,Z3581⟩⟩,⟨⟨Z1029,(R Z5188 u78 78),Z1029,Z1029⟩,⟨(R u8 Z2053 8),Z5855,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2810 u23 23),(R (R Z7151 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3829,Z7682,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7734 u30 30),(R u65 Z28 65)⟩,⟨(R u22 Z1105 22),Z5244,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2092,Z6078,Z2092,Z2092⟩,⟨Z2847,Z7200,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z249 8),Z4454,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1333 u30 30),(R (R Z5359 u27 27) u91 91),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6698 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2995,(R Z7327 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R u43 Z525 43),Z4612,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5668 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2512 113),Z6910,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),(R Z7425 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z929,(R (R (R Z5133 u27 27) u78 78) u91 91),Z929,Z929⟩,⟨Z1880,(R Z5753 u102 102),Z1880,Z1880⟩,⟨Z2674,Z6997,Z2674,Z2674⟩,⟨Z3658,Z7593,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4156 u78 78),(R (R Z7765 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u87 Z1186 87),(R Z5261 u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,Z6310,Z2176,Z2176⟩,⟨Z2876,Z7240,Z2876,Z2876⟩⟩,⟨⟨(R u8 Z305 8),(R (R (R Z4484 u27 27) u91 91) u102 102),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1354,(R Z5394 u102 102),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R Z6755 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),(R Z7347 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z610 76),Z4696,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1673 u128 128),(R (R (R Z5685 u27 27) u91 91) u102 102),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2528 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3392,Z7449,Z3392,Z3392⟩⟩,⟨⟨Z993,(R (R Z5149 u78 78) u102 102),Z993,Z993⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3713,Z7639,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4208 u27 27) u91 91),(R Z7792 u30 30),(R u65 Z117 65)⟩,⟨(R u22 Z1214 22),Z5278,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2222 43),Z6486,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,Z7284,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4512 u27 27) u91 91),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1454,(R Z5603 u93 93),Z1454,Z1454⟩,⟨(R u109 Z2356 109),Z6794,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3121 45),(R (R Z7368 u16 16) u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5065 u78 78) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1756,(R (R Z5701 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6954,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7489,Z3462,Z3462⟩⟩,⟨⟨Z1009,(R (R Z5168 u78 78) u102 102),Z1009,Z1009⟩,⟨Z2022,(R Z5819 u102 102),Z2022,Z2022⟩,⟨(R (R Z2783 u86 86) u102 102),Z7070,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3769,Z7663,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4248,Z7837,(R u76 Z182 76)⟩,⟨(R (R Z1301 u91 91) u93 93),Z5305,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨Z2242,(R Z6570 u30 30),Z2242,Z2242⟩,⟨Z2976,(R Z7305 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z466,Z4568,Z466,Z466⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5650,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨Z2476,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2476,Z2476⟩,⟨Z3203,Z7399,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z809 76),(R Z5085 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1837,(R (R Z5729 u93 93) u102 102),Z1837,Z1837⟩,⟨Z2652,(R Z6973 u30 30),Z2652,Z2652⟩,⟨Z3613,(R (R Z7545 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1033,Z5195,Z1033,Z1033⟩,⟨Z2057,Z5861,Z2057,Z2057⟩,⟨Z2818,(R Z7176 u16 16),Z2818,Z2818⟩,⟨Z3847,(R Z7688 u30 30),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7738 u30 30),(R u65 Z32 65)⟩,⟨(R u22 Z1114 22),(R (R Z5249 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z6097 u64 64) u128 128),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2856,Z7223,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z262 8),Z4462,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1341,(R Z5370 u93 93),Z1341,Z1341⟩,⟨(R u45 Z2309 45),Z6717,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R Z7332 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4628 u102 102),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5672 u27 27) u91 91) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6917 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,Z7432,Z3263,Z3263⟩⟩,⟨⟨Z933,(R (R (R Z5137 u27 27) u78 78) u91 91),Z933,Z933⟩,⟨Z1886,Z5760,Z1886,Z1886⟩,⟨Z2679,(R Z7002 u30 30),Z2679,Z2679⟩,⟨Z3671,(R Z7601 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u78 78),(R Z7771 u30 30),(R u65 Z65 65)⟩,⟨(R u87 Z1190 87),(R Z5265 u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2202,Z6342,Z2202,Z2202⟩,⟨Z2885,(R Z7248 u30 30),Z2885,Z2885⟩⟩,⟨⟨Z341,(R (R Z4492 u27 27) u91 91),Z341,Z341⟩,⟨Z1359,Z5407,Z1359,Z1359⟩,⟨(R u109 Z2328 109),(R Z6767 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,(R (R Z7353 u16 16) u30 30),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z614 76),Z4712,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1677 u128 128),(R (R Z5689 u27 27) u91 91),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2551 113),Z6936,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3399,(R Z7455 u30 30),Z3399,Z3399⟩⟩,⟨⟨Z997,(R Z5154 u78 78),Z997,Z997⟩,⟨Z1964,Z5788,Z1964,Z1964⟩,⟨Z2736,(R (R Z7030 u64 64) u128 128),Z2736,Z2736⟩,⟨Z3738,Z7647,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4214,Z7797,(R u65 Z127 65)⟩,⟨(R u8 Z1218 8),(R Z5289 u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2228 107),Z6494,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R (R Z7292 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4534 u93 93),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u76 Z1458 76),(R Z5609 u102 102),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6814,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7379 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5069 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1779 u102 102),(R (R Z5705 u27 27) u91 91),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2612 113),Z6960,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,(R Z7503 u30 30),Z3488,Z3488⟩⟩,⟨⟨Z1019,(R Z5174 u78 78),Z1019,Z1019⟩,⟨Z2044,(R Z5832 u102 102),Z2044,Z2044⟩,⟨Z2787,Z7107,Z2787,Z2787⟩,⟨Z3799,(R (R Z7672 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4266 u27 27) u91 91),(R (R Z7851 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z5340 u27 27) u91 91),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6594 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2983,(R Z7309 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R Z481 u12 12),Z4580,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R (R Z5656 u27 27) u91 91) u93 93),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R Z2484 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3207 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5116 u78 78) u93 93),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1856,(R Z5738 u93 93),Z1856,Z1856⟩,⟨Z2661,Z6978,Z2661,Z2661⟩,⟨Z3617,Z7570,Z3617,Z3617⟩⟩,⟨⟨Z1037,Z5199,Z1037,Z1037⟩,⟨Z2061,(R Z5994 u30 30),Z2061,Z2061⟩,⟨(R u87 Z2823 87),(R Z7182 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨Z3860,(R (R Z7696 u64 64) u128 128),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29626 ok29626)
