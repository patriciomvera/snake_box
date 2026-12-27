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
private def s31594 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 17114816747) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 7084333429808762830864) (lf 2751782949) (lf 2751782949)) (node (lf 532537) (lf 7822347334334842257472) (lf 532537) (lf 532537)) (node (lf 6510321745) (lf 801718803024461838) (lf 6510321745) (lf 6510321745))) (node (node (lf 10403029131) (lf 3326217) (lf 10403029131) (lf 10403029131)) (node (lf 3154436111) (lf 1135006070465789980) (lf 3154436111) (lf 3154436111)) (node (lf 8560262138234951729288) (lf 1004396184921784334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 882795691481989156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957257) (lf 3359067) (lf 5435957257) (lf 5435957257)) (node (lf 64324987412517) (lf 1144046255204073500) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 1071986467847127148) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 855781789896474674) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85837127663780156267462668) (lf 107215269134364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 32439015923739) (lf 8855301942174068244526) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023623) (lf 6567707499954620760076) (lf 2023623) (lf 2023623)) (node (lf 139104933028083) (lf 8781695128555888640080) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2483101701) (lf 9445872513900345131228) (lf 2483101701) (lf 2483101701)) (node (lf 3825541129) (lf 756691601501437980) (lf 3825541129) (lf 3825541129)) (node (lf 97926681115943859833552900) (lf 954873078608461896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 8707601874500905631764) (lf 1990851) (lf 1990851))) (node (node (lf 79174300680324) (lf 3227943) (lf 79174300680324) (lf 79174300680324)) (node (lf 131404458746023) (lf 113254932627484) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 1044951123033391140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1153051257985663012) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 864777994169171998) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595473) (lf 1153002877594271752) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 104457765879864) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 532511) (lf 107213658783784) (lf 532511) (lf 532511)) (node (lf 35738221977629) (lf 918833286473154612) (lf 35738221977629) (lf 35738221977629)) (node (lf 16711885001) (lf 7231871351402665394188) (lf 16711885001) (lf 16711885001)) (lf 9298276040563618513076))) (node (node (node (lf 1006706695) (lf 141304358953151) (lf 1006706695) (lf 1006706695)) (node (lf 11678343306) (lf 810740295393411100) (lf 11678343306) (lf 11678343306)) (node (lf 5302198343) (lf 1144027563506270286) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 81367887446036) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 3359035) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583686673) (lf 918844280247222300) (lf 7583686673) (lf 7583686673)) (node (lf 130305886822541) (lf 1062965522482430002) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501035) (lf 801734195918815274) (lf 8389501035) (lf 8389501035))) (node (node (lf 954862087049461892) (lf 3506553) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 1134993975838244894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 765686707202113544) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 1062977062656868408) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 352291) (lf 1080980471888609364) (lf 352291) (lf 352291)) (node (lf 35738356146207) (lf 954863183003811894) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 1062926485121597452) (lf 1810587) (lf 1810587)) (lf 17114783927))) (node (node (node (lf 4899282953) (lf 141304224686273) (lf 4899282953) (lf 4899282953)) (node (lf 303117) (lf 927837185984806940) (lf 303117) (lf 303117)) (node (lf 57729796874249) (lf 1044951121154342920) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 765702100364902436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842263877932630150) (lf 3391821) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945179827) (lf 113256140750876) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 127558314950716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152652) (lf 140748897353770) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 172041) (lf 3539327) (lf 172041) (lf 172041)) (node (lf 66524816023607) (lf 8855355982071061905448) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 1062924286098374664) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 1071971067906097212) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811120682653817520134) (lf 954842291477118992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691307167) (lf 116554675683386) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369941) (lf 8707908114877520871436) (lf 8389369941) (lf 8389369941)) (lf 141303956185305)))) (node (node (node (node (lf 1204357) (lf 14020088513050675347548) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 79171280125968) (lf 3825541159) (lf 3825541159)) (node (lf 17181450430) (lf 954868680561950784) (lf 17181450430) (lf 17181450430)) (node (lf 876647) (lf 936826793187835918) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3424531) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 900819985864507420) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 950352989795991572) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 1071946878650122276) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059465) (lf 3408225) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524332597) (lf 7084306415907579953182) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535388905489) (lf 6124949611188743929864) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058063) (lf 140749434191922) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 87421577519247) (lf 116561319460892) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550600218) (lf 927837187193028654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 9002677717688710758412) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 1153052360450097232) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630683653) (lf 1139548161054703836) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 86865311154204) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 1144024264971386952) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 6567806583544469602324) (lf 7047258149) (lf 7047258149))) (node (node (lf 112159649513604) (lf 3375405) (lf 112159649513604) (lf 112159649513604)) (node (lf 1071961176664260774) (lf 136347495383068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 1004396186532397094) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 1044926379994841126) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 7527136360068471586846) (lf 134152566751380) (lf 134152566751380)) (node (lf 132505178546321) (lf 738665109706276872) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 129749620326456) (lf 1974385) (lf 1974385))) (node (node (lf 6510092319) (lf 107214061436974) (lf 6510092319) (lf 6510092319)) (node (lf 4094074909) (lf 1116991671688233012) (lf 4094074909) (lf 4094074909)) (node (lf 1007709) (lf 7010528436916257636364) (lf 1007709) (lf 1007709)) (lf 9298276040562678857908))) (node (node (node (lf 9597689991) (lf 9445881521099733975230) (lf 9597689991) (lf 9597689991)) (node (lf 128654538793098) (lf 918826688060915740) (lf 128654538793098) (lf 128654538793098)) (node (lf 15503794375) (lf 1144030862041153620) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1062930883168141332) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431687) (lf 3350935) (lf 113809185431687) (lf 113809185431687)) (node (lf 532497) (lf 1080973869248479260) (lf 532497) (lf 532497)) (node (lf 8707800064226900869260) (lf 14965768248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 855777391849963562) (lf 7584194637) (lf 7584194637))) (node (node (lf 450583) (lf 3391869) (lf 450583) (lf 450583)) (node (lf 105015642742935) (lf 8855220874082240544808) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 7674611221371986198536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 882809985133166652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99517145063557) (lf 139651063988320) (lf 99517145063557) (lf 99517145063557)) (node (lf 34638576148511) (lf 1144014369366736950) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 882782497342455820) (lf 2056403) (lf 2056403)) (lf 66528306077753))) (node (node (node (lf 110512261111943) (lf 1157564759124345024) (lf 110512261111943) (lf 110512261111943)) (node (lf 892941) (lf 1116988373152940060) (lf 892941) (lf 892941)) (node (lf 128106595147973) (lf 950349690724188172) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 8560054952304818077732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 3490127) (lf 1187857) (lf 1187857)) (node (lf 1089971177462849682) (lf 1144027563506122780) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131405532717199) (lf 129757338239036) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 8560172049193664806954) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832359645192) (lf 878301992559493136) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4362543157) (lf 1116985074618466344) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038938879508502) (lf 8707745983091911983112) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 1071984262045827132) (lf 16577880243) (lf 16577880243))) (node (node (lf 100616656707719) (lf 1134986279256293392) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551833775) (lf 139646433230906) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369885) (lf 1153051256375050252) (lf 8389369885) (lf 8389369885)) (lf 1121531563521933528)))) (node (node (node (node (lf 1597575) (lf 14020088509751603462204) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 7600977371862391160848) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 1144019866924875840) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1098956382189092878) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3391773) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 100062001020956) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 1071972719723921428) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 8560172045895129923620) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 936828446616682632) (lf 3514795) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538661720085) (lf 7084333437505344225310) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750363153) (lf 7674476113383164837896) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191861423) (lf 1071954575231516722) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 999903581552459918) (lf 131954482479132) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723839311931) (lf 1135002771931267118) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288969) (lf 7010501415318493364236) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 1153052362060709992) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11074084997) (lf 14093884496544902398014) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 927828389891653660) (lf 92919873962120) (lf 92919873962120)) (node (lf 117111747289221) (lf 1080976068271931468) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 9002776801278559600660) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3195187) (lf 43432789811215) (lf 43432789811215)) (node (lf 385065) (lf 918839882200645660) (lf 385065) (lf 385065)) (node (lf 121510062301381) (lf 116009885696042) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 936839987327369254) (lf 16846282987) (lf 16846282987))) (node (node (lf 5704425477) (lf 3506545) (lf 5704425477) (lf 5704425477)) (node (lf 34638441930803) (lf 9371810767442782191646) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823225868432) (lf 9002749773083725561864) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856913489) (lf 1044939574134423608) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4362313745) (lf 13087014970) (lf 4362313745) (lf 4362313745)) (node (lf 1564735) (lf 100062001053750) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 8707628891700623392780) (lf 1007691) (lf 1007691)) (lf 8523800631))) (node (node (node (lf 10134610055) (lf 141304359002361) (lf 10134610055) (lf 10134610055)) (node (lf 892971) (lf 1116985074618007580) (lf 892971) (lf 892971)) (node (lf 15503777927) (lf 1144046255204073568) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 8781505944386189901844) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3260741) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583637521) (lf 927853678659469340) (lf 7583637521) (lf 7583637521)) (node (lf 1695823) (lf 17180549176) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 1098971775351849002) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159251) (lf 3506557) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 864783491727310888) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704470204565) (lf 74770817679368) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 140750239547452) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 125355601207428) (lf 756683904920027152) (lf 125355601207428) (lf 125355601207428)) (node (lf 69823216705567) (lf 927851479636181050) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 1071933684510588940) (lf 2056347) (lf 2056347)) (lf 13872496543863466033208))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365901) (lf 98959939239964) (lf 7315365901) (lf 7315365901)) (node (lf 114912455598217) (lf 116007872430092) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 801730897652367396) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140973577) (lf 3391829) (lf 1140973577) (lf 1140973577)) (node (lf 33538930286643) (lf 1135023662652096540) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125265038) (lf 134155384815676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 8707800044979138199594) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959644179) (lf 107212987154460) (lf 3959644179) (lf 3959644179)) (node (lf 8120639541) (lf 819750796135940142) (lf 8120639541) (lf 8120639541)) (node (lf 2023641) (lf 8781713103371979554824) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 140753326932028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 127005875364007) (lf 711647912404434960) (lf 127005875364007) (lf 127005875364007)) (node (lf 1144019871287656622) (lf 7600959383852160712768) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 138553297895628) (lf 666610814203101198) (lf 138553297895628) (lf 138553297895628)) (lf 8523849851)))) (node (node (node (node (lf 873778601320824964) (lf 141304224719085) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 7046766629) (lf 1080943082923098128) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 8855355999663247949896) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 6272631656766815633428) (lf 1990887) (lf 1990887))) (node (node (lf 5167521805) (lf 3408159) (lf 5167521805) (lf 5167521805)) (node (lf 105015105904783) (lf 1144014369366392860) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162629) (lf 1004400584444756004) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 1153035864822644772) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422724115) (lf 3178857) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 819741997492781086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 8707502788712033533960) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407143362735) (lf 1153025970157371442) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 2080612369) (lf 878297595452440606) (lf 2080612369) (lf 2080612369)) (node (lf 4094124061) (lf 98962489425972) (lf 4094124061) (lf 4094124061)) (node (lf 729161) (lf 8707601870102859120652) (lf 729161) (lf 729161)) (lf 139104664461493))) (node (node (node (lf 13221601413) (lf 141304358985975) (lf 13221601413) (lf 13221601413)) (node (lf 127554691563656) (lf 1116979577059786780) (lf 127554691563656) (lf 127554691563656)) (node (lf 8412634141899923931268) (lf 954876377143345230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7010564470111323176980) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723237347941498886) (lf 3408183) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362461225) (lf 1080969471201902620) (lf 4362461225) (lf 4362461225)) (node (lf 121510062301325) (lf 1004417077522071594) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 1153025969352065062) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 3408249) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170178103) (lf 927828391100006430) (lf 65425170178103) (lf 65425170178103)) (node (lf 1745107) (lf 747672308961034248) (lf 1745107) (lf 1745107)) (node (lf 7584194641) (lf 140750239547448) (lf 7584194641) (lf 7584194641))) (node (node (lf 794641) (lf 109964249792584) (lf 794641) (lf 794641)) (node (lf 69823350956091) (lf 9150449851752004452406) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 801717703244398604) (lf 1827037) (lf 1827037)) (lf 16712130743))) (node (node (node (lf 7305658333200028598407) (lf 141304358969537) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4093992973) (lf 95661404307484) (lf 4093992973) (lf 4093992973)) (node (lf 57729796874311) (lf 950352988990685192) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 9003074038853966594068) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198697607) (lf 3424585) (lf 113811198697607) (lf 113811198697607)) (node (lf 32439284424723) (lf 1117004865827602460) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028197523471) (lf 114354779979836) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1044928579018129450) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 819742003734659206) (lf 3408255) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813353) (lf 9150449844055423057960) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 855758700152324104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731804368) (lf 1071964470836232252) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 30239724216359) (lf 79168729743376) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216607263) (lf 1117004865827602490) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 1153029266142167052) (lf 6510321741) (lf 6510321741)) (lf 136905775554793))) (node (node (node (lf 1006739467) (lf 3178761) (lf 1006739467) (lf 1006739467)) (node (lf 4228243499) (lf 954862082686615580) (lf 4228243499) (lf 4228243499)) (node (lf 128107132035209) (lf 950367282910494732) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 1044925280483213348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 3359063) (lf 1140957193) (lf 1140957193)) (node (lf 33538661834789) (lf 138546787385372) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412365) (lf 1062972120357503038) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 1153049059365027882) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1946329101) (lf 107214597963804) (lf 1946329101) (lf 1946329101)) (node (lf 34638710399027) (lf 1116988373153038382) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 8707502790911056789516) (lf 1728663) (lf 1728663)) (node (lf 68727597867061) (lf 1153049061109858372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1035923583082487942) (lf 6420223621556246741008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1581121) (lf 7600977398250670227520) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 765690006005432334) (lf 778271) (lf 778271)) (lf 17114833147))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052860663513322) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 783705506442493968) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581246) (lf 927847082797678656) (lf 1581246) (lf 1581246)) (node (lf 12986944728738600517712) (lf 78069352562702) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3162383) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 1144013269854748700) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443769480) (lf 116008006680590) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 936838887815741476) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 663569) (lf 3391835) (lf 663569) (lf 663569)) (node (lf 64324987412501) (lf 1135043453861691420) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192783) (lf 1099008065611399276) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 1062947375842525234) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302559) (lf 109964249595932) (lf 1302559) (lf 1302559)) (node (lf 94902964506261946789871642) (lf 9371810776238875213870) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 666609714423037964) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 1153049061915164752) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630585349) (lf 1153060609606975724) (lf 4630585349) (lf 4630585349)) (node (lf 7046897705) (lf 783713199668314140) (lf 7046897705) (lf 7046897705)) (node (lf 117111747322053) (lf 8855392028460266979400) (lf 117111747322053) (lf 117111747322053)) (node (lf 1089999768121016514) (lf 9002749779680795328532) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 918813498284261508) (lf 3309863) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384938639) (lf 116553870163996) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1062965521542905892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 765703200144965670) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 86867861520414) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579145) (lf 6125057697579801018376) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762365821102) (lf 107756703416376) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 794655) (lf 954870335063883822) (lf 794655) (lf 794655)) (node (lf 68723839311925) (lf 927840485727911988) (lf 68723839311925) (lf 68723839311925)) (node (lf 136354006204616) (lf 8707610877302113878028) (lf 136354006204616) (lf 136354006204616)) (lf 9298276040563618382004))) (node (node (node (lf 2617319431) (lf 141304358887615) (lf 2617319431) (lf 2617319431)) (node (lf 15704899755) (lf 819747494782369820) (lf 15704899755) (lf 15704899755)) (node (lf 5302181895) (lf 1080980466318442580) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 1062930883168108564) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431691) (lf 3391803) (lf 113809185431691) (lf 113809185431691)) (node (lf 532521) (lf 927851479636181020) (lf 532521) (lf 532521)) (node (lf 130306960629901) (lf 1099000916571226162) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722662989) (lf 801734196187250730) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 116560313360516) (lf 3187075) (lf 116560313360516) (lf 116560313360516)) (node (lf 93696104703966975552176150) (lf 1144001175227203614) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 765686707470549000) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 1099008059235991608) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 417827) (lf 131954482479200) (lf 417827) (lf 417827)) (node (lf 69823350956079) (lf 1080963973644025910) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056415) (lf 1098955282677432332) (lf 2056415) (lf 2056415)) (lf 16577781943))) (node (node (node (lf 79791760605864921497911300) (lf 141303956250817) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 892965) (lf 954858784151683100) (lf 892965) (lf 892965)) (node (lf 99135754527527676485877828) (lf 1071972718918615048) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 765702100633337892) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574581174410) (lf 3490125) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 133602810945683) (lf 1080977167783411740) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644899552838074382) (lf 129749620514876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399416012) (lf 8707718980185845383210) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 466965) (lf 107212047613968) (lf 466965) (lf 466965)) (node (lf 3825655849) (lf 8855364989270316662824) (lf 3825655849) (lf 3825655849)) (node (lf 680007) (lf 1071931485487333384) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 1098992666072973372) (lf 16846332147) (lf 16846332147))) (node (node (lf 100617059377319) (lf 79171279880208) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117039) (lf 131948912312378) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820701) (lf 1153049057351761932) (lf 6241820701) (lf 6241820701)) (lf 9445854497302812360920)))) (node (node (node (node (lf 1597573) (lf 14020088513050675347516) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 864770299735310352) (lf 2751782921) (lf 2751782921)) (node (lf 17181450430) (lf 1080969471202164800) (lf 17181450430) (lf 17181450430)) (node (lf 942187) (lf 1044913185855340558) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3424537) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 918834384642424860) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893214411) (lf 116008409333780) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 1098968476816998436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697043081) (lf 3440993) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 756691605259616286) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 6272523563778688778248) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 855781789896507442) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 105014032031887) (lf 6442737692) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178115550791936065562) (lf 954858784957300782) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288981) (lf 1153002877862707212) (lf 6510288981) (lf 6510288981)) (node (lf 134706483601589) (lf 8781713156148537688168) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630814725) (lf 1153060609204256988) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 864777994168942620) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 927853679867445324) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 765693304271880212) (lf 7315693637) (lf 7315693637))) (node (node (lf 112159850864772) (lf 3178801) (lf 112159850864772) (lf 112159850864772)) (node (lf 1071952929991475342) (lf 138546787074076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 116009617293350) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1062940778772758566) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 7600923336363444011038) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1080978823360118984) (lf 7231862342004387381256) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 130849266171960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 237585) (lf 1080971124630487086) (lf 237585) (lf 237585)) (node (lf 8389107765) (lf 1135006070466150452) (lf 8389107765) (lf 8389107765)) (node (lf 761883) (lf 7231889365801174908940) (lf 761883) (lf 761883)) (lf 2023543))) (node (node (node (lf 10134560903) (lf 9445881521099197104318) (lf 10134560903) (lf 10134560903)) (node (lf 352293) (lf 954855485616750620) (lf 352293) (lf 352293)) (node (lf 13490512007) (lf 9298276022413756923988) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1071938082557100052) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938927759) (lf 3547567) (lf 96217938927759) (lf 96217938927759)) (node (lf 925761) (lf 1117002666804314140) (lf 925761) (lf 925761)) (node (lf 8707854109071898132620) (lf 107757710114872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 882798990016839722) (lf 8389501029) (lf 8389501029))) (node (node (lf 3691175955) (lf 3416479) (lf 3691175955) (lf 3691175955)) (node (lf 135802505322663) (lf 7084369471799921393704) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 8560054936911655288840) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347177) (lf 936853181466918972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 125906229469349) (lf 1117024662070427760) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705591) (lf 105559559241786) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 936825693676208140) (lf 1728667) (lf 1728667)) (lf 66527500640313))) (node (node (node (lf 92918464454789) (lf 1157564758855909568) (lf 92918464454789) (lf 92918464454789)) (node (lf 4093943821) (lf 1135002771930857500) (lf 4093943821) (lf 4093943821)) (node (lf 128107132035271) (lf 1004392886252634124) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 8707628904894762926116) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140973581) (lf 3211601) (lf 1140973581) (lf 1140973581)) (node (lf 133052988022930) (lf 116554675683356) (lf 133052988022930) (lf 133052988022930)) (node (lf 8781650092566125297862) (lf 130856044576828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929871) (lf 8707746001783609655338) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 878307490117713936) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 1144006672785342504) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777875) (lf 1153029265873731592) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 140753058463804) (lf 16846315699) (lf 16846315699))) (node (node (lf 127005875314855) (lf 1143993478645252112) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833759) (lf 1135043453861691450) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 1153052355886694412) (lf 14832804045) (lf 14832804045)) (lf 1153058410315186392)))) (node (node (node (node (lf 1204363) (lf 141304224768245) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 918813495263854608) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 9298239982621621616704) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 140747018305550) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3490077) (lf 1155085) (lf 1155085)) (node (lf 105015105904807) (lf 1080963973643681820) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197963) (lf 1098994317488193556) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 8707745998485074772004) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114358941237388) (lf 3162467) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325524299813) (lf 783713203023888414) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192721) (lf 8707493781512778776584) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485231) (lf 1098976173398392882) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552427150) (lf 136352529055772) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094124085) (lf 1144009971320225838) (lf 4094124085) (lf 4094124085)) (node (lf 8120967257) (lf 7231862344203410636812) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205941) (lf 1153052362329145452) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13221568645) (lf 14093884496544365527102) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580068) (lf 954849988058529820) (lf 127554691580068) (lf 127554691580068)) (node (lf 125908377182341) (lf 1117004865827766348) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 1153014973027663892) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863553039) (lf 3424565) (lf 43433863553039) (lf 43433863553039)) (node (lf 532527) (lf 927847081589604380) (lf 532527) (lf 532527)) (node (lf 130306155323589) (lf 116009885728810) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1044926379994873894) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704687637) (lf 3277173) (lf 5704687637) (lf 5704687637)) (node (lf 31339772796967) (lf 900806793335734302) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 1153011673687425032) (lf 696403) (lf 696403)) (node (lf 7584211049) (lf 1062953972912341048) (lf 7584211049) (lf 7584211049))) (node (node (lf 6509797393) (lf 105559559241763) (lf 6509797393) (lf 6509797393)) (node (lf 35738356244535) (lf 1144014369366425654) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 8781415867995595816972) (lf 614427) (lf 614427)) (lf 16712130803))) (node (node (node (lf 11208351879) (lf 141304359002353) (lf 11208351879) (lf 11208351879)) (node (lf 4093992997) (lf 1134999473395925020) (lf 4093992997) (lf 4093992997)) (node (lf 8486430125394151096454) (lf 1135043453861691488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 1153025968144105492) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955787) (lf 3342661) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124835161132302352) (lf 954875276826345500) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 44535523139599) (lf 17181696056) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127639757) (lf 855777391849996330) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671546503) (lf 3539325) (lf 10671546503) (lf 10671546503)) (node (lf 1107986125593821334) (lf 92365419659304) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406084) (lf 1044909887320424456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731837160) (lf 936856480001851452) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1026919682362613892) (lf 783705503086903312) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 34638307647519) (lf 109957605818426) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 1098955282677465100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543862660726840))) (node (node (node (lf 900799099506311300) (lf 3293443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532865973654683660) (lf 864790088797028380) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 128107668906181) (lf 76971384471564) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 9002812838871671652388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 139279) (lf 3424597) (lf 139279) (lf 139279)) (node (lf 31339638579237) (lf 1144030862041055260) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 17180549180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 1153035865225297962) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671579283) (lf 107213658325020) (lf 10671579283) (lf 10671579283)) (node (lf 4362543145) (lf 9371765740242601426990) (lf 4362543145) (lf 4362543145)) (node (lf 1777815) (lf 1153051256106614792) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 140753461166140) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 127005338427527) (lf 8855148803294062952464) (lf 127005338427527) (lf 127005338427527)) (node (lf 1144019871287656606) (lf 900825485033406528) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 8707529813608332689422) (lf 794719) (lf 794719)) (lf 8389615675)))) (node (node (node (node (lf 1089541) (lf 141304224719069) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1116971880478933008) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 7822347338732888768584) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 6567779561946705330196) (lf 1892547) (lf 1892547))) (node (node (lf 5167620109) (lf 3473695) (lf 5167620109) (lf 5167620109)) (node (lf 131404458746027) (lf 105557411708956) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388872717) (lf 116009483042852) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 8707908128071660404772) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82814444134824463330082835) (lf 3211625) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593222676) (lf 7084369466302363254814) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 6272559592575707807752) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773255855) (lf 1153035865762168882) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4362330141) (lf 878301993499017246) (lf 4362330141) (lf 4362330141)) (node (lf 8389107771) (lf 7822284277342989189172) (lf 8389107771) (lf 8389107771)) (node (lf 991321) (lf 1153011673955860492) (lf 991321) (lf 991321)) (lf 139104664330421))) (node (node (node (lf 11074183301) (lf 141304358985967) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 1134993975837704220) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 8855392031758801862734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8707664924895688933396) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723245044590043146) (lf 3424567) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3154452497) (lf 1116998268757737500) (lf 3154452497) (lf 3154452497)) (node (lf 130306155323533) (lf 1071979318270083114) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 8707745999584586399782) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 98966046916740) (lf 3424633) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307680295) (lf 954849988864278558) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 7010510420318724866056) (lf 1728707) (lf 1728707)) (node (lf 7584161873) (lf 1062957271447273528) (lf 7584161873) (lf 7584161873))) (node (node (lf 794689) (lf 112163273048140) (lf 794689) (lf 794689)) (node (lf 35738356211759) (lf 9298023804341949300790) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810643) (lf 9002812825677532119052) (lf 1810643) (lf 1810643)) (lf 17114783987))) (node (node (node (lf 1122313) (lf 141304358904001) (lf 1122313) (lf 1122313)) (node (lf 7315365931) (lf 864786790262095900) (lf 7315365931) (lf 7315365931)) (node (lf 57729796874309) (lf 116007603994632) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 747687701855387684) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198828687) (lf 3457353) (lf 113811198828687) (lf 113811198828687)) (node (lf 92484965266054652776169490) (lf 1135019264605519900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 116012436029500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 1062942977796046890) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 188437) (lf 3441023) (lf 188437) (lf 188437)) (node (lf 3825655861) (lf 9371810772940340330536) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 882780298319200264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011597586640) (lf 140750642249788) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 88858040197222780681601030) (lf 864770297587531792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691372719) (lf 113256140750906) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389402717) (lf 8560226075896518934540) (lf 8389402717) (lf 8389402717)) (lf 141303956300009))) (node (node (node (lf 2885787659) (lf 3211529) (lf 2885787659) (lf 2885787659)) (node (lf 3154468879) (lf 98962489376796) (lf 3154468879) (lf 3154468879)) (node (lf 8560262142083443769540) (lf 1062965519932293132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 1062939679261130788) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 139277) (lf 3424599) (lf 139277) (lf 139277)) (node (lf 33538661834773) (lf 139646433230876) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434573) (lf 1062965524495695952) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 9003074050948594499626) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4093878293) (lf 13086703644) (lf 4093878293) (lf 4093878293)) (node (lf 33539064487979) (lf 1144009971319914542) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 1152999579327774732) (lf 1827015) (lf 1827015)) (node (lf 66528305913909) (lf 8781713136357328388164) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1035927981128999046) (lf 7084306408210998558736) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362592313) (lf 918839883542921280) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 7231889366900686536718) (lf 1827023) (lf 1827023)) (lf 16980599027))))) (node (node (node (node (node (lf 1106053) (lf 2072701) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 810727104206766096) (lf 22542605918217) (lf 22542605918217)) (node (lf 17181450430) (lf 8855365002464456196160) (lf 17181450430) (lf 17181450430)) (node (lf 843877) (lf 1062927584633225230) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3244303) (lf 13624254603) (lf 13624254603)) (node (lf 4228243471) (lf 100059450884124) (lf 4228243471) (lf 4228243471)) (node (lf 8560262142083443753096) (lf 122605076447246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 1044925280483246116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286629) (lf 1144050653250650140) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395977) (lf 5239505895649074839560) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 1071954575231483954) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4228112399) (lf 112163272884252) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550665770) (lf 900815589428756526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 666609714691473420) (lf 2023575) (lf 2023575)) (node (lf 136905641320629) (lf 8781713142954398154832) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1409392645) (lf 1153060609606975708) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 810734797835190300) (lf 7046766601) (lf 7046766601)) (node (lf 125907840344261) (lf 1080973869248675912) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1153011674492731412) (lf 7852597349) (lf 7852597349))) (node (node (lf 918813498284261508) (lf 3326247) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458745999) (lf 6442926108) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 1062972118612672548) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 8707628905994274553894) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 99517749035156) (lf 1144001175226892318) (lf 99517749035156) (lf 99517749035156)) (node (lf 114912724066449) (lf 6272631650169745866760) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762097385646) (lf 114354578489400) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4362330129) (lf 95663954444323) (lf 4362330129) (lf 4362330129)) (node (lf 4362575901) (lf 954862083492184116) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 765688906225369100) (lf 761939) (lf 761939)) (lf 9150688575524852891828))) (node (node (node (lf 2617368583) (lf 140204578824383) (lf 2617368583) (lf 2617368583)) (node (lf 128654538793098) (lf 92362869375004) (lf 128654538793098) (lf 128654538793098)) (node (lf 98531217785703672605851654) (lf 1117009263874277460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1098959680723943444) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3440955) (lf 87420906365063) (lf 87420906365063)) (node (lf 335889) (lf 954873077803057180) (lf 335889) (lf 335889)) (node (lf 8707854109071898132676) (lf 5570527288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 9002812842170206535722) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7084333443002902364200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 7010528434717234380808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 140753326932024) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1351717) (lf 136352529055840) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 1116992771199860790) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 140746884055052) (lf 1826971) (lf 1826971)) (lf 9372063017957968363702))) (node (node (node (lf 92918464454791) (lf 1157564759124410608) (lf 92918464454791) (lf 92918464454791)) (node (lf 499725) (lf 95663954444316) (lf 499725) (lf 499725)) (node (lf 99135164195684672269221896) (lf 950340894631034892) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 7010528450110397169700) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581174406) (lf 3359055) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 100067639189650) (lf 1117005965339246620) (lf 100067639189650) (lf 100067639189650)) (node (lf 131405666967695) (lf 129756532932668) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930598604) (lf 1153025969620500522) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3825377289) (lf 878288798419763216) (lf 3825377289) (lf 3825377289)) (node (lf 66524279136297) (lf 954855486422417448) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 140746615652360) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 140751447654460) (lf 16443662515) (lf 16443662515))) (node (node (lf 96218610196615) (lf 1080943082922541072) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200686117023) (lf 136347495694394) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 8781713105571002810380) (lf 8389369933) (lf 8389369933)) (lf 1153058410315284712)))) (node (node (node (node (lf 1138823) (lf 14020088513050675216444) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 7527172381168909221904) (lf 7046766631) (lf 7046766631)) (node (lf 2097345) (lf 1116998268757999680) (lf 2097345) (lf 2097345)) (node (lf 106994141370981130044981282) (lf 1062927584633257998) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3490073) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 927841584031383580) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772262603) (lf 122605479100436) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 140748494700580) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 79724123619464) (lf 3473761) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 6715398556030482104350) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 630578718380752904) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 936846584397135922) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 999886538786652302) (lf 6442999836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026805) (lf 1080959575597514798) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901717) (lf 6272631652368769122316) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028053) (lf 9003074085033454960744) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 9463472261) (lf 2089087) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 900806791724777500) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907571875973) (lf 8855365009061525962828) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 765693304540315668) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3244337) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 139646432919580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 122606687060006) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 140748628885542) (lf 15906726091) (lf 15906726091))) (node (node (lf 3557007381) (lf 3457393) (lf 3557007381) (lf 3557007381)) (node (lf 134152566636692) (lf 864777996316704798) (lf 134152566636692) (lf 134152566636692)) (node (lf 1080978823360118928) (lf 8560027915313891016712) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856946257) (lf 134148203708472) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 532509) (lf 107214464090164) (lf 532509) (lf 532509)) (node (lf 68723570810909) (lf 1144013269855109172) (lf 68723570810909) (lf 68723570810909)) (node (lf 680011) (lf 7674611223571009454092) (lf 680011) (lf 680011)) (lf 8523817079))) (node (node (node (lf 11208302727) (lf 9445881518900173848766) (lf 11208302727) (lf 11208302727)) (node (lf 499755) (lf 92365419511836) (lf 499755) (lf 499755)) (node (lf 15503843527) (lf 1117024657037197408) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1098959680723976212) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124972175) (lf 3195205) (lf 113810124972175) (lf 113810124972175)) (node (lf 925713) (lf 1135017065582231580) (lf 925713) (lf 925713)) (node (lf 8707854107422429315212) (lf 127557509644344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 1062942977796014122) (lf 8389501005) (lf 8389501005))) (node (node (lf 3691241495) (lf 3441021) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 819747497601056808) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771093) (lf 8707628889501600137224) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057856721) (lf 1044939574134423612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 98967322140804) (lf 1135039060579942512) (lf 98967322140804) (lf 98967322140804)) (node (lf 34638576082975) (lf 1135012667535654970) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 1044912086343712780) (lf 2056395) (lf 2056395)) (lf 13872496543863466164312))) (node (node (node (lf 110510650499205) (lf 1157563659344281792) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315365925) (lf 1144009971319816220) (lf 7315365925) (lf 7315365925)) (node (lf 128106595147913) (lf 950352989259120652) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1153014974101405732) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3244369) (lf 1140973581) (lf 1140973581)) (node (lf 133053122240658) (lf 1080980466318344220) (lf 133053122240658) (lf 133053122240658)) (node (lf 8191291231262545068174) (lf 130856849883196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 1153029268155433002) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959660571) (lf 107212048171024) (lf 3959660571) (lf 3959660571)) (node (lf 3825639465) (lf 810743596881182766) (lf 3825639465) (lf 3825639465)) (node (lf 1827033) (lf 8707800026287440527368) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 1071986461069115452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127004935774343) (lf 6641539514444890226704) (lf 127004935774343) (lf 127004935774343)) (node (lf 140200551768223) (lf 1144050653250650170) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353237) (lf 1153055654421626892) (lf 16980353237) (lf 16980353237)) (lf 1153058410180968664)))) (node (node (node (node (lf 1597579) (lf 141304224768237) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 927820694518611984) (lf 3825541157) (lf 3825541157)) (node (lf 1630403) (lf 7600977402648716738632) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8707745986390446866446) (lf 1876163) (lf 1876163))) (node (node (lf 1946296333) (lf 3522845) (lf 1946296333) (lf 1946296333)) (node (lf 96218744414351) (lf 1116992771199516700) (lf 96218744414351) (lf 96218744414351)) (node (lf 8634004080183119200394) (lf 950352990869733412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 8560226089090658467876) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114358941237384) (lf 3195235) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325524299797) (lf 9371729702649489375262) (lf 64325524299797) (lf 64325524299797)) (node (lf 101553901283135817486237712) (lf 1152998479547695112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411798191) (lf 140749434224690) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 8191210140077751713934) (lf 138551552344092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504349) (lf 819754094670823476) (lf 33539064504349) (lf 33539064504349)) (node (lf 794713) (lf 7674584201973245181964) (lf 794713) (lf 794713)) (lf 136905641074869))) (node (node (node (lf 10000375941) (lf 14093884494345342271550) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 86867861291036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670172896167502018) (lf 1135019264605683788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 801722101290909716) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3506485) (lf 43433863667727) (lf 43433863667727)) (node (lf 385041) (lf 954868679756480540) (lf 385041) (lf 385041)) (node (lf 114912724033677) (lf 122606955495466) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1062940778772791334) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 918821191845249054) (lf 34638441930791) (lf 34638441930791)) (node (lf 942163) (lf 6272640657369000624136) (lf 942163) (lf 942163)) (node (lf 7584211025) (lf 1071961172301299768) (lf 7584211025) (lf 7584211025))) (node (node (lf 6510092317) (lf 105559559266368) (lf 6510092317) (lf 6510092317)) (node (lf 35738356244527) (lf 7600923349557583544374) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 9002776796880513089548) (lf 1007643) (lf 1007643)) (lf 17114800375))) (node (node (node (lf 11208417415) (lf 141304359002305) (lf 11208417415) (lf 11208417415)) (node (lf 2885984269) (lf 810743593928343580) (lf 2885984269) (lf 2885984269)) (node (lf 1646665) (lf 1144050653250650208) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8707800032884510294036) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198697611) (lf 3293511) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 112156629106716) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 116011630624828) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 882798990016872490) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282224791) (lf 3359103) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 864783493874843688) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8117540287063797563540) (lf 1062924286098341896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 1044942872669356092) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 125356406513796) (lf 810727101253779472) (lf 125356406513796) (lf 125356406513796)) (node (lf 69823216672815) (lf 1080973869248479290) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 140746884087820) (lf 1810525) (lf 1810525)) (lf 13872496542763149099064))) (node (node (node (lf 900812293645844612) (lf 3350935) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 900818886352863260) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 116007872462860) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 1153019372147982372) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957263) (lf 3490133) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579221) (lf 131948912312348) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 17181597756) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 8707908131370195288106) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671579275) (lf 107214061027356) (lf 10671579275) (lf 10671579275)) (node (lf 8120705081) (lf 864786790262194222) (lf 8120705081) (lf 8120705081)) (node (lf 1728711) (lf 1153055654153191432) (lf 1728711) (lf 1728711)) (node (lf 68727597867109) (lf 140753863868476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 819750800968704134) (lf 9150296708473952649232) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1144019871287591070) (lf 8855337980866691924032) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778319) (lf 738668408241160206) (lf 778319) (lf 778319)) (lf 8523833403)))) (node (node (node (node (lf 872488965) (lf 141304224653533) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 1134986279256850448) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 927851480844189768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 738671706507608084) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787531) (lf 3162407) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971407) (lf 109955995090972) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 116009483075620) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 8781713118765142343716) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 819742000042917918) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 666607515668217864) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 1153049059901898802) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6509813789) (lf 878307491057238046) (lf 6509813789) (lf 6509813789)) (node (lf 68723570860061) (lf 864790090944610356) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564368585) (lf 747674507715854348) (lf 14564368585) (lf 14564368585)) (lf 134705544077493))) (node (node (node (lf 13221666949) (lf 141304358985919) (lf 13221666949) (lf 13221666949)) (node (lf 3959808043) (lf 1144001175226662940) (lf 3959808043) (lf 3959808043)) (node (lf 8412670172895966150788) (lf 1080977167783559246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 9002812830075578630164) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044590043142) (lf 3506487) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583686697) (lf 1135012667535654940) (lf 7583686697) (lf 7583686697)) (node (lf 130306960629957) (lf 116010422599730) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1153029267886997542) (lf 1941613) (lf 1941613))) (node (node (lf 116558232961156) (lf 3449251) (lf 116558232961156) (lf 116558232961156)) (node (lf 93694038668630720082395158) (lf 1080950779504492574) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990867) (lf 8560036922513145774088) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 140750642249784) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6510092305) (lf 113262784675918) (lf 6510092305) (lf 6510092305)) (node (lf 35738356211743) (lf 9371810780636921724982) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 76969840934924) (lf 1810635) (lf 1810635)) (lf 16577880247))) (node (node (node (lf 4899086345) (lf 141304224751857) (lf 4899086345) (lf 4899086345)) (node (lf 7315218445) (lf 900815587817930780) (lf 7315218445) (lf 7315218445)) (node (lf 44535120437257) (lf 116007604027400) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 747687702123823140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 3490121) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 1144026463994478620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 122609505796156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167116) (lf 1071950177185005610) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825393685) (lf 3473791) (lf 3825393685) (lf 3825393685)) (node (lf 66524279136309) (lf 8855337967672552390696) (lf 66524279136309) (lf 66524279136309)) (node (lf 729159) (lf 936823494652952584) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 1044949469739221052) (lf 7852679219) (lf 7852679219))) (node (node (lf 88859811120685952419553314) (lf 918813493921284112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691372703) (lf 1080977167783411770) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321693) (lf 8707800028486463782924) (lf 6510321693) (lf 6510321693)) (lf 141303956283625))) (node (node (node (lf 2885804043) (lf 3227913) (lf 2885804043) (lf 2885804043)) (node (lf 7449468971) (lf 1080962874132037660) (lf 7449468971) (lf 7449468971)) (node (lf 7969930299079227113608) (lf 1098994316951322636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 1098968476816965668) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435957261) (lf 3473751) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299827) (lf 1117024657037197340) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523155985) (lf 1071972723750453328) (lf 44535523155985) (lf 44535523155985)) (node (lf 110621361578709332567638062) (lf 1153051258388316202) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 4093878285) (lf 105557411520540) (lf 4093878285) (lf 4093878285)) (node (lf 33539064487963) (lf 7822284274044454305838) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023647) (lf 6124985642184786214924) (lf 2023647) (lf 2023647)) (node (lf 68727329169461) (lf 1153051260133146692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1035927981531652230) (lf 7527028265980833103888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 532543) (lf 8855355995265201438784) (lf 532543) (lf 532543)) (node (lf 2089183) (lf 8707628892800135020558) (lf 2089183) (lf 2089183)) (lf 16980599019))))) (node (node (node (node (node (lf 1138821) (lf 68727329366077) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 819734303461523472) (lf 57727112241189) (lf 57727112241189)) (node (lf 17181450430) (lf 9298086860234290741312) (lf 17181450430) (lf 17181450430)) (node (lf 942181) (lf 882783596854083598) (lf 942181) (lf 942181))) (node (node (lf 10403045515) (lf 3293455) (lf 10403045515) (lf 10403045515)) (node (lf 7449468943) (lf 864791188308672540) (lf 7449468943) (lf 7449468943)) (node (lf 1663051) (lf 1071979316391034894) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 1062939679261163556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059469) (lf 3375457) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286613) (lf 1144052852273938460) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418185) (lf 5460866824533992112136) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 1098976173398360114) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86441664369572064459407374) (lf 113262784528412) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665754) (lf 918829987938271278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 8707529812508821061644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576213) (lf 1153051260938453072) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630618117) (lf 1153060609606910172) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 819741997224149020) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 1117002666804510792) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 8707610881700160389140) (lf 7047258181) (lf 7047258181))) (node (node (lf 112159850864778) (lf 3195179) (lf 112159850864778) (lf 112159850864778)) (node (lf 855780147877691534) (lf 131948912001052) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 1099000915631702052) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261412394) (lf 91263492096038) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013756563) (lf 3342703) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751396) (lf 7379562407478526738462) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178579089) (lf 738665109437841416) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372022478413690945710) (lf 127550328635448) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6509813777) (lf 95663954616366) (lf 6509813777) (lf 6509813777)) (node (lf 8389140541) (lf 1080962874132398132) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 765688906493804556) (lf 761931) (lf 761931)) (lf 9298262528114529304756))) (node (node (node (lf 4765048839) (lf 9445881521099734106334) (lf 4765048839) (lf 4765048839)) (node (lf 15704875146) (lf 864783491727163420) (lf 15704875146) (lf 15704875146)) (node (lf 13893181639) (lf 1135023662652194900) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 140747420925972) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 3522875) (lf 96216999387271) (lf 96216999387271)) (node (lf 925737) (lf 109957605818396) (lf 925737) (lf 925737)) (node (lf 8117504253868195217548) (lf 14160461880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 93462515351594) (lf 8389533805) (lf 8389533805))) (node (node (lf 253975) (lf 3375485) (lf 253975) (lf 253975)) (node (lf 105015642841255) (lf 783718700582027304) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 7231889363602151653384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 140753863868472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557105701) (lf 138551552344160) (lf 3557105701) (lf 3557105701)) (node (lf 34638576148527) (lf 1135007169977778230) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 855760899175579660) (lf 1728715) (lf 1728715)) (lf 2039929))) (node (node (node (lf 110510650499207) (lf 1157564759124410560) (lf 110510650499207) (lf 110510650499207)) (node (lf 892989) (lf 1080959575597105180) (lf 892989) (lf 892989)) (node (lf 99135754527527676485877768) (lf 1004384090159480844) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 7674611236765148987428) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574514024582) (lf 3457359) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 133053122248883) (lf 1135020364117164060) (lf 133053122248883) (lf 133053122248883)) (node (lf 113813078204559) (lf 129749620613180) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399366860) (lf 7674728333653995716650) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 466953) (lf 878294295977984016) (lf 466953) (lf 466953)) (node (lf 8120639543) (lf 1080956277062631464) (lf 8120639543) (lf 8120639543)) (node (lf 974871) (lf 1153025967338799112) (lf 974871) (lf 974871)) (node (lf 16846348531) (lf 1062977062656868412) (lf 16846348531) (lf 16846348531))) (node (node (lf 127005338443943) (lf 1116971880478375952) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015642808479) (lf 138546787385402) (lf 105015642808479) (lf 105015642808479)) (node (lf 6241755165) (lf 9003074034455920082956) (lf 6241755165) (lf 6241755165)) (lf 1153058410315284696)))) (node (node (node (node (lf 1204359) (lf 14020088513050138345532) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 900799096754339856) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 1135012667535917120) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1071934784022216718) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3375389) (lf 13624500363) (lf 13624500363)) (node (lf 34637770711055) (lf 954863182198259740) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 1062965520469164052) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 7674728330355460833316) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936828446616682632) (lf 3490145) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 783713200473751582) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 630578718649188360) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 1062947375842558002) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552459926) (lf 13087014940) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575931) (lf 1116988373153349678) (lf 4362575931) (lf 4362575931)) (node (lf 729173) (lf 738667308729532428) (lf 729173) (lf 729173)) (node (lf 139104933028021) (lf 1153051262549065832) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 10000343173) (lf 14093884496544902529118) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 918821190502694940) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 954875277631717452) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 8707628896098669903892) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3326257) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 900825483422728220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 1062965521677123622) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 882796790993616934) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704491029) (lf 3482023) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 8855301933377975222302) (lf 1499191) (lf 1499191)) (node (lf 1080978823360086160) (lf 8707601867903835865096) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584211053) (lf 17180360760) (lf 7584211053) (lf 7584211053))) (node (node (lf 794653) (lf 107214598307894) (lf 794653) (lf 794653)) (node (lf 8389107741) (lf 864791188308705334) (lf 8389107741) (lf 8389107741)) (node (lf 679963) (lf 8560054939110678544396) (lf 679963) (lf 679963)) (lf 8121147447))) (node (node (node (lf 13355786375) (lf 9408965512754617893054) (lf 13355786375) (lf 13355786375)) (node (lf 352269) (lf 1080956277062172700) (lf 352269) (lf 352269)) (node (lf 13893165191) (lf 1135039055815114848) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 140747420958740) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198713999) (lf 3227973) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583834153) (lf 1144024264971190300) (lf 7583834153) (lf 7583834153)) (node (lf 8707854109071898083468) (lf 129756532932664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 1071950177184972842) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546515) (lf 3473789) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161190) (lf 9150404808059149271080) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134705007206549) (lf 1153014972222357512) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347153) (lf 1062953972912341052) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 125356406538405) (lf 711647907975233552) (lf 125356406538405) (lf 125356406538405)) (node (lf 69823216705583) (lf 1144019866924613690) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 1062926485121630220) (lf 1663131) (lf 1663131)) (lf 13872496543863466164280))) (node (node (node (lf 110512261177481) (lf 3195139) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315169293) (lf 819754091852234780) (lf 7315169293) (lf 7315169293)) (node (lf 128107132035269) (lf 1004396184787566604) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 801730897383931940) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140973577) (lf 3375445) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 1117009263874179100) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 134154579509308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 8560226092389193351210) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3959676955) (lf 1080971122617221136) (lf 3959676955) (lf 3959676955)) (node (lf 66524279119913) (lf 819750793585803310) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777863) (lf 8707908112678497615880) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 1099008059235991612) (lf 2007157) (lf 2007157))) (node (node (lf 100617059360903) (lf 7084261372214724771856) (lf 100617059360903) (lf 100617059360903)) (node (lf 864796144030826654) (lf 7527172407557188288576) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980353229) (lf 6272559595874242691086) (lf 16980353229) (lf 16980353229)) (lf 2056315)))) (node (node (node (node (lf 1597587) (lf 139105067245805) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 954842292282884112) (lf 2751766537) (lf 2751766537)) (node (lf 1663171) (lf 918844281589432392) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1153035863346249742) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3359007) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 1135007169977434140) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1004396186398179364) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8707800041680603316260) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114358941221000) (lf 3342691) (lf 114358941221000) (lf 114358941221000)) (node (lf 64324987297813) (lf 810734800788160542) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 639585917903945736) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452463) (lf 8781505960878864318514) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253981) (lf 139651063988252) (lf 253981) (lf 253981)) (node (lf 68723570860085) (lf 864790088797077556) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120901705) (lf 8560027917512914272268) (lf 8120901705) (lf 8120901705)) (lf 139104664461525))) (node (node (node (lf 11074117765) (lf 115457101795695841518534718) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 1080950779503951900) (lf 127554691580040) (lf 127554691580040)) (node (lf 7822338331541218279556) (lf 1144026463994642508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 801722101559345172) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 3359031) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 925743) (lf 105559559241756) (lf 925743) (lf 925743)) (node (lf 130306960662733) (lf 1004407181917274154) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 140748628918310) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 8855355976573503766558) (lf 34638441930775) (lf 34638441930775)) (node (lf 679955) (lf 747672308692598792) (lf 679955) (lf 679955)) (node (lf 7584194665) (lf 1098982770468175928) (lf 7584194665) (lf 7584194665))) (node (node (lf 532497) (lf 107215269396544) (lf 532497) (lf 532497)) (node (lf 35738356244511) (lf 864791190456238134) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 1153014972490792972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16712130791))) (node (node (node (lf 13356032135) (lf 141304358969585) (lf 13356032135) (lf 13356032135)) (node (lf 7315218469) (lf 819750793317302300) (lf 7315218469) (lf 7315218469)) (node (lf 44535120453701) (lf 1144052852273938528) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8781587009179482718228) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3408201) (lf 96217938911367) (lf 96217938911367)) (node (lf 32439284441139) (lf 1080976068271767580) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806735) (lf 122608700391484) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 936842186350624810) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159239) (lf 3383707) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 8855301938875533361192) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 140746615619592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837136) (lf 1062957271447273532) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1368103) (lf 819734300642738192) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 1117002666804314170) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 8707745985290935238668) (lf 6510321749) (lf 6510321749)) (lf 141303956300021))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 918833285130780700) (lf 3154468903) (lf 3154468903)) (node (lf 128107668971721) (lf 122604942229516) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 90163980468260) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140957193) (lf 3539285) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864371) (lf 136347495694364) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 17181696060) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 9003056036550084984874) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86871821664394) (lf 107214463729692) (lf 86871821664394) (lf 86871821664394)) (node (lf 8120639529) (lf 95663954542638) (lf 8120639529) (lf 8120639529)) (node (lf 2023635) (lf 639588116927201292) (lf 2023635) (lf 2023635)) (node (lf 68727597867093) (lf 1153035866567475262) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1035927981531660455) (lf 9297870661063897497616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1144019320927797406) (lf 9298059838636526469184) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1040479) (lf 747675607495917582) (lf 1040479) (lf 1040479)) (lf 8255266875)))) (node (node (node (node (lf 1409359877) (lf 139104664527069) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 1143993478645809168) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 8855365006862502707272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 738671706776043540) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3211559) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105872015) (lf 112155286781980) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 122606552842276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 9003074047650059616292) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3309929) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 9371765731446508404766) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 8707529810309797806088) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017710) (lf 9003074055346641010738) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253969) (lf 107212987695134) (lf 253969) (lf 253969)) (node (lf 4362575925) (lf 900818887963639860) (lf 4362575925) (lf 4362575925)) (node (lf 16711885013) (lf 747674507984289804) (lf 16711885013) (lf 16711885013)) (lf 9298276040563618513108))) (node (node (node (lf 13221798021) (lf 141304358953199) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 783718697226534940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630279) (lf 1117005965339394126) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1153019371074240532) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3522871) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583834159) (lf 1144019866924613660) (lf 7583834159) (lf 7583834159)) (node (lf 121509793800333) (lf 122607492366386) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712141) (lf 8707908129171172032550) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 116560313360530) (lf 3473785) (lf 116560313360530) (lf 116560313360530)) (node (lf 93696104730989123407855654) (lf 1116979577060327454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728659) (lf 8707610875103090622472) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 1062963868517138488) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 116561319559252) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 918834385984782390) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 855760899175546892) (lf 2056413) (lf 2056413)) (lf 17114783975))) (node (node (node (lf 40134926016521) (lf 141304224751809) (lf 40134926016521) (lf 40134926016521)) (node (lf 499749) (lf 918829986595848220) (lf 499749) (lf 499749)) (node (lf 57729259970569) (lf 122604673794056) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3375437) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100617462112403) (lf 954876376337989660) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 127557509644348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416036) (lf 1098971775351881770) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3825393673) (lf 3506559) (lf 3825393673) (lf 3825393673)) (node (lf 4362543159) (lf 918826689403387944) (lf 4362543159) (lf 4362543159)) (node (lf 974937) (lf 1044909887320457224) (lf 974937) (lf 974937)) (node (lf 7986896947) (lf 1062963868517138492) (lf 7986896947) (lf 7986896947))) (node (node (lf 88859811084653856798556166) (lf 927820693310242832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 1117005965339246650) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 1153035863212032012) (lf 6241820749) (lf 6241820749)) (lf 141303956283609))) (node (node (node (lf 9597722763) (lf 3293449) (lf 9597722763) (lf 9597722763)) (node (lf 4228243495) (lf 1116991671687872540) (lf 4228243495) (lf 4228243495)) (node (lf 8560226109437932765320) (lf 140751649472524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 140748494667812) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 139273) (lf 3490135) (lf 139273) (lf 139273)) (node (lf 29140480991253) (lf 1135039055815114780) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 1071984262045827155) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332299202606) (lf 97860561862706) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 33537050976269) (lf 105557613084700) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576115755) (lf 864786792409727022) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 6272559594774731063308) (lf 1826967) (lf 1826967)) (node (lf 112434676543674628493180980) (lf 8707908152260916215888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1384489) (lf 756683908678221840) (lf 1384489) (lf 1384489)) (node (lf 532541) (lf 9298077853035035983936) (lf 532541) (lf 532541)) (node (lf 1826975) (lf 9002776797980024717326) (lf 1826975) (lf 1826975)) (lf 17114816755))))))
set_option maxRecDepth 524288 in
private def p31594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136c35e8486a11f17fc223851f211d44161b291038f5e1f4a81dc5ff07d640ea880c09f0031151e2998546a1ff122425150fd8882119a2abc59f0aad40b68168822a1f7214487cc7b50fcd43de01d813c90e70c9c87983288007000c4828872a1eb18bc31150f38076074247ac91111e923964ab88e4a1e300b405050e187aa4382877d069125143b63f1909120a524be2fe892e8aaf14e42ab45538a72154a820c539208124be429870f109524b6497892ca1d717bc36c8820a1d319943e950e78bfa21443da88488aaf1e342ab50e5916e241a871c5ef104d43860ec8344a1bf14747d650dd8bde20a24a4c7d1069f0d3c4a450db8b3617a4299812f0eee1524862d0c50fa14326299812f2191436686b83290f161e7431150d7827204dc00c50d58cc6119a869c5ed1051434624585d2869f252c49c434d869a16141a750cf8fe61de41cb880ca19b216c20350b18f8217f442a90b0a19714cc864c7770a91431e0638114a0e317042dc9070a18b19bc49c50c390c2103282dc7ad20b543061a090bf870e22e485ec94b118522de4ab88b6a1771c4c85a50b9a0d224da85bc44111f3255c47c8568a16b1eec3df8622a1672574473c92f11cd42c63fc8848a15f1e6c2f688249f371ebc1ae8f9a9f530b5c7d450ad8b2e198c3e950ab8b22143c30150a9819a3eba853c7fb1049429629084f0a14718d40e7504ba0962552821c5ff07ba410c0248192a08717fc1ee9073208605cc00c45578bda155a850c0cf1f5d22ee49e88baa13f242c445c93d111542763db87b30c45426e4a58949101d42662fe83e5109217440c7509790021ffc3115095806a04ec849c0130151424629e87ff0ed922c629c88b0a11f0334276508d8a7217ac2ab508b8a72155a2a9c4230aa5422628d848b098d421e31786de890f121c26650858a72154a487c911121d40b62f786a90e7e40b2841c12105c942062fe83ed0e1e2132829c67f20a541fe38987170c4541f63c287930c4541ee42c907987ca101a83bc7010e0e188a83ac35b068141ce2ff83dd20e305540c7506f82ea02fc0c648bf919622fa836c5a10d161faa835c90720d3255c4aa50678bde1b6441350658bee1ec41eb8830a0c70f1c78c50619296252282ec94d20ba1522479c8f3101a24f44a6505f85ae0c6282ec93d11e5416e2fb87f1209a20c482cc94920af252c4ac50558c96211a7d8cfb11291414e3da85fd0ce6188c4008701108d414629c879111e2188a448c94b1121413e4878911128141363f8880ca097255c44750498f6a411e3ca90458b3e1f9a821c175031d41062f584230aa940fe04182970e492276031889d128621e232cc65b0cb2161a81ec6b50e3d40ee3e08848a007196c8015039809a07e281bc03501512236488888ca06b020c0505033806a3e5c05050318c5e1a52817c6310d2940b631786e0a05718dc37240ab811a174a053c0a7000e02aa814c5a10b0d409e02981fca04b18f43d043ef83160fba4ffc9d1035e27fa811c64b0e3d0c8609083211f8140863dc901f8b421a443f4501d8ba63e5c25680a8a03702a480cc4af0986174a80bc449090540565129013834629ea808c121201f00d409d500d8c9a188a805c44b0031107e2078543083d402630b861d03fa003c1765007801a004c0fe861905d940162ce8586a007015c0fd50018eca0b9a3f6c2a103f91f963f285710fd93ffe456891d926a24727fec6a90dbd3e8632b80531f413fee30e82ea9ff317bc4124ff78d6a090a7fac85f08093fce14a8053048a3fc630b81fc90df21bc0014fef8c761b7a6b6c083048d34466ae8265049a099c6888d491ada3fb60418fca9fd71ccc3354fe98d6e174a7ebcfd705a510f620984c108791086207862d0a861082415c4bd0956174a411c8230b7e20aa499c4130879249602b858691a3192c34b477f881e10843bf88d1124a24ca7f3c63b1fcb1abc0e88fe3800e091a7f0c03703993f4e02981f8922f07d40fb800d1fa522864a1889c90e321c445048758c1a21d448b4fdf806e07527eec03b1fb718fc0ea4fd98d561ab42e94fd7913a250c4554fd582ae0d52453c945114d3f4e30b824485b7046416d4fd1882600fc32084389f9f210c4354fcd882600fc320843a9f971abc12348b18b3e1562267c9451161132626785bd09913f2624784ca919f24d44674fc7807e19040e84fc5806e02827e1c6b9011e091a7e0c76505d53efe31f876505d61b9e00481d48dc71b8c30886e69f7b0704022828903bd225e4ab88969a8b192c34940e58c661a4a071c0e3001a039269dc0430c8a077a69acd3b1a6a09fc6a24d3b84ee09e469d4fbb81123ee635782489f6f24fc46dc92f11b51a763a8869b8d3a183c34d4fad8bf63eb2239c297070111a623984690b0d0e0635a872086fb0e041be8ec69f6b3e8c0ca848582ea006223fc4850ade11fa478c6b30d62174a338c9090cdf252c47846058ce218143374fb382ea02427d8c94b121123a624984f290ef21dc4744faf8bf6111c245851709d93eb622384f09f57122c26247258d6a0922391c7250c2e1c8a7d4c16d072a0e1a7d3c08d048d23ae466894511d53e9632186a50df53e8e0a7817303293e8615181fc9f3f18c43494f9d8da61b6c31143a5874a0e3c5524f9b85ae0d027ccc59b06ce1f427cbc081010a174a7cac03b03a9) (ReplayFast.packedGroup 6 0x4816431906ca4071c34275520187c61c6c42651f3909221348f991ff8fd620043ff864b0c62188a8ccc3cf233147f60448244a3f7078c11946898cfa1a2431151f983ca08c28fbc6370d52188a8fac1e3046d47ce42c90f8a3e31a443f551ef87be425c42451ed8c7210e28f5c4530b0d47a64448940a3cf1ec48f2c8d512b5254e30c87a0918f231c4a951e38ec61e828f0c07f0141477e1ae87d0a3bb111c27551db8b62128a1c0c29d070144b636a912ca3b31ecc3b64437807210da8ebc5cf099547563469106a3a700e431e843aa3a3110485251cf8d1a1faa8acc5d70b16141420d9158a39b032400c51cb8d1a1f9206bc43b0c72132a068c0d101ae00628e4c66922093eae28c8faaa38f215c3da87eaa38b21443fc91c38f6a211a8a9c7b122a547063438622a37f190449951bd91ce24323e6c65f0f9946ee35486e0a373013411951b788321dbc84251b587d6063a8d9c3710fa146c601c8438a35f17dc0a487b11112257c41750b389b642cc41751ad927608e28d5c07f014946a62c2818ea34f1784099877d0a9146960aa87c107d60d428d1c5cd099946860f587c30cb9467e3e083eb109d464e3d69192a33b003c09d489b91ce226a8cdd1170ba546663778832a32f1fc441751958ace1f428c9c6ed105d46462c087eaa31f00d4050518d891a188a8c5c3e7228946267ce848d0989461e3de82e10ed946162d8882e8ad315a446d8466a307188c248870309d544762cd8371223945a63d687f111aa22244ad894d128245a28c0c7f122ff1eb44175065a0ca42e47cc517d802604ea8bdc6190f3d04a60a88128a2f3003403951778fea45d63d685f889d323c42748494a2070d9c8815173891e131a26ec44109b945c647e891aa2df18dc36f516d80de1a3c08b811508fe00e48b5c07f0151237e0ab88dea2d320bc3e688090dd2197c35e8754a2cf00e405446718ce215128b2c06f0b421a4489e5163832216142e8884ea2c342cc26d4d5582c235528afc8b71f35457627090b31065456e1f690e6a2b3151c33789090c0521de26d873d10ee24c28abc14f003145563d691538fe217e2828c5a10d224144240412985be04a23d4c48b09d51e8e3d486130f4545460a78128a29f195c0fe514787ce451a8a6c7c11091452e3198438a29317a43f9839d1019451e0f182aea28b078c1aa4fd583d23f52897c083015144a635a8246a24f00fc32081d4a2371fe442350e1a25e211a852c48909b5414e348848320a316043f45043a10a422c09c84389f6b122c2764d3b8dde0f5441a495783c60d324a5c4a70ba52516348847e92871ee43f4493d888e11ea49dc02f00661552027c04f0b0d24d6217908491bf054400c449f893e136c47288de924f201489444878bea121a491c78320a124862ed911a922b0554821477f8c5a1dfa489c5ff1f6924463d890e0920b215c8294903862a449a465c5fb21490b6e0e182da9063084c69d41db837e076a16ec1c305b9077e0df81de83bb06fc0ee423f838208fa20ec40f083913762fa84dc8a9314cc2a445458a661512301c5f30c0517e62fb8830830f17e40c348338bee20ca417c5f7105d20de2fb883689c717d427144e18bea138226dc5f509b5137e2fa84de918f232c463488992222222449c9111125237648888dc90fb24d443e48fd928a23f2437c94510dd23364a288cc91ab24f446a411b927a046a480c93d127522ce49e88b28d4f252c35348fb929623ea470c94b11c116de4ab85b69183255c46048c99192249a47fc8c91241234e46488d2888b24142224887920a221a43fc90510fd18364a1860c9107250c44146a792461a9a306c9130c1923f648a860c8b6f24042db48fb920616da2b4c8fd0ad1235647d8568911323fc2b4444591aa111208dc889023507860df81e0a15717cc85545538b3a17ac2a948358bee20d27ccc7af1f3141562fe9054925f1fe44974421805210827dfc31f1f7d11ce32b847291d317ec4744435882610d221dc41308751db629e876c825314fc094455b8a72156a2aac5390aa9156629c8558892b105c24a4437882610da21cc413087113b62fd84ec88a7105422944ef8bf613ba275c5fb09d513c62fd84f089e717ec279484f8bfa213a423c5fd108d212e2fe884a832717fc0c9418d8bfe06320c7c5ff031d21262fe8848909b17f442650e78ff2439a858c3df216142463dd90909f4717fc7d1514390021ffc383905320fa1f928a0c15507ce06562ff81949e773d0c2a18f3aa27f11242c3513d888e147c241513b8912127a89cc68b0fc506462ff8190a26f42e43e851358a4a11f2899c6190d2944c60a48344a0ab1efc82a512f8f2e1e1c83b512d8d9e42d2895c5fb088e161a894c82d0fe221a4406868b0ede1fa2893c30f062e39da837c5ff20dd41763be905c91c72444471505d8a6617a41d6905ca24b23d44a851238c6a1a5a82ec80d026a4172890c0bf018a0062864c59b0bd2432288dc5932235447e1b287af0fa144763d687f10bd20eb43bc911b9292203288cc4ff21f9445e3fe87fb0c45445628d84c4a22717042e8882891b324f446c51118daa444244ac8cb112944463678622a21f1fe41f6892ea21b1f4c49b895592ae17dc4aa8830a2171e3c3f350578fea17dc1e587b11061230e82b88c2a2131fd41e58fa8a20f1e3c3f244878e7a)) (q (ReplayFast.packedGroup 6 0x39a9adc04505224d5a9acc3c916f54d5e32381de961b17f42ff8b0c81bf01fc06f5355961206745aa5353808a19140ef487d90fa22b29a8c8ff11494d3e02480dea69b065c0d18a4ca69729340d18a20a693195c7e9433f860e0c2c745433d867e159c19e53478b4201d29a2c3270aa20c929a1c089052a091221ccfd1087200cc11c447188e23f4271ad3431c6a0c44737534385f60be470e50bf87c242fa885c85f221530b637b8832983f00b408291aa9833307c60c84ff185930562858c14a68313ec2808c16982b140c2878c14983f13e42828c1ea67f1aa436e533d8b3e17b43c690848e131c2422684eaa67717ac24585190dae4ce621784c4a66f034c7d9519b8bde466a99ac4750c6600cc21d53338b2213fc3015331823e021c00c532f8b224cb62ed8602a3331fd48cc532b82aa0f740c953298a061bb42ae882f0abe159430191bd09b515764ae895f11ce243c26d855d0c054c9e2c8850f12a94c96019863308ea10e2991c6af264318ec370531f806e02a298ec1af14794c6e98d8b3f032e2bda98dc1a3035e28e298cc35b17894aee3d692baa62f4c5c73c8e5f041e34b298bd3170406086c69e53179aa60814754496792ce06e44d049338bda17bc49953158c7218f44114d23843208341128d22a62739a476c824b1d0939a6126825f1cd1483e35a920e9b2f365c74282611b99365e132825f1b2d4c462f786db104d4c3e196930d82420bb297bd30d25ee369c12b8d8ea5ef097497b530d9b9e3a1c12a8eda84d74c3412c826b1cd54c366d882531b314c2e003801302794c26002800f02794c1e2c9850b197d4c1600a800b015136fe7648f2104b236fa981c9c50cc626e2980c03125ff18ec0e852fd938626e428089bca5f718fc0e752f99d0609846e552f784de398a97ac6b51ad93b2e2a18ecaa5e7366c1348ea0a5e33e9c2e94ca7994e1f4a977ca7f15520b5c54a52ed835e295a975cf9725520282974ca0303562992973c85508154b9600b90b4a5c718ec0e752e1806a05023e2c64d0f894b7e0d78978a5ab160c0a7815325aa13b296ec5d90c054b6e1f29120a5b317642858602a5af17642828602a5ab034c00c52d38ede154a8b8d1710cd94b4601d855aa59f00ec01f8554a1c3108c92c4343904e438441241c3837e070c1a152cd8b5a136a965c5b109b54b260c985cf0b0613ca963c6370f414b0e84292c321154b16845908502424b0e01e813aa58314a43478482a57f079c32e52bd8fe24aee3e890b9105d4ae6387884d109615c43df85bf0aaa422c31e9096a56f3e8c95a81951226173c22784eca56b160c0a984ed2567124c00c52b18b9e0652820c59d20814abe2ce8482a55b185c34952ab90b641e2954c035007215528b0c6f7088212248b08836a2434a2489050e18ff244b487052a783ca0a9a890d121090b4a240c9819102a61212952d0b510994a8e06080c700314a86035806500314a7e01b9246a53b1fcc406529b80fe038294cc4c1022d42ee42490bb10954a5e0378114a52b140c4aa52938fea2552948c5cd09894a3e2b9858309014a3622780c909d94a2e0d18a24a4b301bc92c523ba0ae22fc91d528982e6053c0c7515182e645427cdc16f072e1fcc7cd52878fa20d3c40852858356286a941c66d00c6247e43f891ea2db14a48b65109a212230c82b528182e6174a93fc4e50a5949f624484dea4f7026c6c252798356281e0d78a06a4ef06ac0d78a16a4eb04d4726515782a6455a85fc0cb03213e6e16b83c9217e3e6a939c7af0f5a2a62938c3e10196064a937c5710ae642628f4d1e90fa549b62e085bf07ca46a4935c3e5109142de2fa90b6a4d31c3c3a945698bea11042b452678fe61b14407526581b606427cdc14d1f35498e30e86e0913702d444d81869f370f247cd52618bb62522772c3c7047a3b9292fc801109d497614e8240a4b71b3440748b5916a417a92cc68f0a5211fa4a4c7791291495e3bc877717492dbe5b7824b04c2097c6d34b6f96de36341328e62a4ab092c131825f1db52dbe127824d1b1d2c3692a8b0d07b20f3c58c4b0d961a0f445b75255a4a60f2c1eb8b0ea4a70f4c1e383d5164949460678114a49f42e43e9506b906a11de835860288d711dc23585868c9f193c3268586a4934924276524d8bae1522925c5951889492615284eaa48b491459e521b8c62486a904d20902d125564aa8602a48f18ec0ea5245833e2862921c0cd03194906502819f162d48fe2ff85fd07ed48f6892904ca26f1de4827c7f1226e17e2661c90f0c0532fe3e88ca7a09e180a64cc7ad0f5e2f224b0c007048923d647a8cf1193e0c0465f48f591ea330c1898c9891eb0bf417c8ca6917f22fc4b048b591ea22d291dc3cb1f35417e1cb905ea4733e6491bd0b920ad48d683490569293252486752339092212c3dd912d20ee48c63cc8822a45f1c3c4264fab8db23eaa916d0590bf148ae387884a92ab255448341438bde1b64262413f8286002409f5229a37a1382913c7770fa148962d0868b08f5450e3da884922862132911c00700e548861ed8404a43f1bbc41a521d811200627f9c0891fe5486e3178822a433036c27952178fe2417290ac6af1fdd226e44d84e0a4271fd41e785f8a42324047cc520f81060912906c51909dd482e20b85d2a413016c23f51b38ef246ca903c63f0f3d) (ReplayFast.packedGroup 6 0x51a6308861d0f3d347e0b181671a3d519e1a382ec869b0d341aa815105d551963e0884ca8c71fcc3f88be8a8c34f548aa545f8ada174aa2ec5fd1f86020c2e98801048d516e0f182a6a8b31d94a0f54578c6e18e42ad4d559aaa390aa2ac3df080530862c685971841514e24484f90dee157441a444b8896120aa28c6af0485513e27c92dca39b216c20640c381864732a26c63f03a5512ea2583d107b22ddaa25cbe9079a2e4a89bc7ad226d4846908894ca893148427754478c6e1e7aa22c3670f5e240445d8f9906821dbc16a8328a8873b8412f8e6ca8831fe4413543f8e2250f606784eea87717ec2239004a873022415740d981b20062904c4190a8648228dcd1b9047127b60dc89eca83b50744a3543788921972a1ac3cf12a950ce3f9942ca37346e40395413a8263bd2a18c3d122ed50be1ef90cca85b0e6c92d542b9eca3bcc12d8f86a7eb14749fa542989f23012a13c3e5019a0642a12c3e510c9508e3f88954a843111c9d251df8f5e477a338c505083619c4301541f8c7e1e8299fc4ef09e6111c29846dda67e497c36e541da0d24552a0dc50512a950663bd8548a82f0f8c9734bb3847a0e2258fc63f10510ef61a787ce876f0ef41db8bb296332c6458f8b24a4fb0e8c3bc880ca3b71bc493e48fd8b52476a361c7790d8a202a35fc6c30d7e23f2404c34f1011505633b8683212d504e76687c91df55046123861103a9503e20a853b0b0d50369fe84f91585502e4b181bd131d50262fe85390bda1fe47cb53fd89ee14145705367834a4d9a7c6c0c703de4ff277bcf8d04a23bdaa03c269049e3baaa02c6110c2e1a629d6c44b2759208697181cf0c7e2082a01c40107fe3cbaa00c40107fa0ffc79053ff9e8e391c2a18f3ca7fb112c02c4b1f876e2c7a78dcef31e360dec7b253fb8a66177c47d53f9931200629fbc97900311f3e3e7855f0fa94fd638891dca7e741a49f153f1865a0c943b282ec9337266c00c53ef8f5a1fd437690b2a7db0ee41d98a98a7d705541f3819289e3033c38d84f0a52f14a494b53e98b9e063258fc3b307722c7a9f3c1b70376278a9f2c0c700ca043295ec7ad2579499e2f292668aff0f6c2bf5365877e4d9260ccc1518314d0628193409a771ec469d524b829e063219fc30f067d47562cd924aa207166c881453790ba475208dc5370235111620884449a47175c691533789264cda98fc083263d46d60aa91b4a34f163c8d347698ed2187430c87210ed6213a7eec3231fb94f8e3fa83b922e94b2e37692cb10654ace27884ef089e4aca9f0c7bf0f76425c83b884aa00b14e480250c58eee43142a244e989fe110426d408b8ba6022c274449f8912127a9efc32d064a1d943cf53dd9e960fec792449d9e5236f424e8f22a7b713cc29553d99de209347af53d790c61032479c77d11e5330e661895091e723cc2a453d592b2418440453d3a6d645529e8c3db055d4f3e42c8f8187c6102a7bfcf7f0e5e3e02949c7ad25254f3638f84f2a60f17649835303a606270a9d9c1a327654f2e3468236a793065c4cf53c7835625b29e2c00b002a028405481438a4e050a9e1c1ab131d09b60e292f704da09aa0a1c413082e050a9dec52127794f0620984170bde1b6426653bf9b8209446d253bd882e105490152258826105491253bb8b3e15529dcc1af130147c62d091f0a76f06b44c753b3832e263a9d2c0c3092613b298bc8572385348e2c586028b6b147449e43859a464c5a1c1c3850b6a0e0a8e0c67b238147fe32586b10c45204642691ff1091202e40585a910214976044925c8aff078c2bf52378b3648dc8814c9f98d632947f68c97993e32d412f8c96993f093464f537f801a02829bdc6310fba1a62652d3a504be099c652443d807218e421e525394162fec2848bf28e0b1c2c382862299e312cc7e84cd7991a33c42a18cd6962b4dfc9bd4b0d8bfa17fc5868b152766494c1e68bb2a76b17ec2ff80e7800a001c07340b181622e229d9c5fd0bfe2c549298b0d163d4ec61208243000e4e829d7c0831f7120c60858754837f06fc41853ad83ca01629d5c04d00e14ea608580a0a74f091c30f8018993f092c64f53a599d2098c64f53a3806e4bfa9d0c61103a132de133824d196d4e7e0418240a73b18d467cc03703a132de67c8fed196d4e6e32881f698d74e6c63b825f18d54e6e1308265193d4e6631a822f272f00c40e85379845a4de29cac6170dc14e4e0d38ab6a7230a9c32b871ca71f2a3c55183cb15e5319e0be817b18cd4e364b881a3131d4e2e32b81faa713065c5a053878e9640c29c2c3db08054e0e0d78b2ca6f74dec0cb81a3156d4e0630d81f300314dfe1ff840119914df6026804905554dee2ff8b2d035e28aa9b1d36316612ebe1e88baea6f319449bbc04d03f54dd651d81a315f14dce32b81f68aff15f42bf8354a6b3014c0fa4b7387b22f3a58ac5fd0bfe2c3458a935916e54dc60d18a22990f01340fa4c819902321a9b7c65103f14db62dc856d063a0c7c845536b8762100a9b4c1b5036227c29b3ca35037a273a0d2c1a5033606a44f14b19878a0efc1dc8b1896b70f445ad536587ae0f2c590535780864d5a9b1c3c9179d4d8632b81f8a6bf0cd40ee535d83662cb2643ccbb04f6321a654c7330c8619b2640c5fb0bfe09d413e8283050e32a4640805300fe039a14fc053053e))) (q (q (ReplayFast.packedGroup 6 0x91a73ece7d1ce63c4c1828f069cfb39f474582f31e5939f617882f91cf955c679483331e1d55be472906909bd101e1ee8406a3e70f7c3e088590b3e47caab6c0450502077aab5c04d045201d2ab4ce79041a396aab3c26304be09846e74d8faace099c6c755679b32099474355658cb247aaab1c7b10689558635b8242927b145c49e555f823e04ea270c7c1109d137e27084df0aca4612a8ec583031952fe38895229ff73fec1234e1d9c8239141898e1c826b04d41d48d84a4c3164c9305207a40e0ca2a3ad097297d1a163428679212d4eb62ed94d4926b1e442cf8934a3b701a49d64b1989f6476a1dbc3b716314f9e0d693e6a4570f8c915524d8b164932925c58b2a3930862c98c20a01305cc92546b98d7251d2803c3470526401c8048248a2d317dc8b452eb8a724baa8b0c4f722c14ad60a792b4a287215c8a151ef8f8247ba7dacfb5098d55760f1834caab71d642598752aab3123435d5557863e1d943d351918ade4642aaac7510e961322aa9c679089211eaaa8c36906b62eeaaa7c70f262d55363749522aa9718fc3d35549875641b26c7c2691b1d551e35786deaa8b3f74a3f8828a9933f6ca6481d4aa87105c20984ccaa831fc4407553f8d1a08e2a87c71b2a45301622684ec92230d8c4884bf5aa1e30145fa550f8a1e543aa9ed1c10471312e2ed85d7189548ae42d922aa0db1b1c4074927a0da1684493553b8b3e4232a9cc68b08fd54de0088015082a0374276553590c61012a0cc59328313a6612f8e98aa67160c1aa44f18a3e13c2a10c51f284119d63408674aa63176c86746758cea188aa97c48f01211e66a7687890c461e64a76520b8a76482aa96c42f212d4836386920ca40f481c192552b8cc61cf2a94cf6f04a23b7aa93c5db2099549636c85230989548e06795218a36547e24584eea833175ca0c551d8bae1512a8dc53f0a7a0bb2a6ac7f30d8e5352906c48b241943462fd90d0923710c42aa40d9897612bc27540d581aa0362233c66d083a233448d405f80be119aa8cc48b0a2e4772a8bc7c107be2132901c48b0a32480aa8ac5212405544e33a847e980b143c602551187322f2aa7dd4fb12b1543e2818bf0aa1b11342c354538bb2514aa14c50b2851542e3fa910caa13199488255078dda2aca833c7f910a6419aa82cf97015146262f7852500de154c211878708fe19f48c48688aa07106489d53e1a7c22122a80c4310ab553fe245928ca9fb143c2858beea9f742f41c44c0589fe3012a7cc03b028153de27a8112a9eb016c11b54f383d20162a78c8c9114944363d6910ca9df00ec0e654eda30e53ae7ce8828876f0f141db54e98d1e21aaa73c20b26ad13c622384f09f1b019c0ab8f8ca1a71e6c86950eb90a61fe487554e5819e1c44465490d91b62432231c4631f6f3edc85654e3a95a24e483086c2a9c3014c0fd542da0c250b2a6fc6390c6e42128efc77923bd47a601a813c9f6b18e436f4c238346065c6114c3b8b360d9c3d791e89847068455b4bdd8a363ed25c1c3cd17052f5630b86de97a32f4428784ff17b92f465e8850317a9306e60d850f09fe30ea60dcc230a06306aa6ec6af1f4d536e3638f6ea9b3243c99954d78d7a09a49df54c38756530aa6ac39b101d23ce2f088f2a9a7149421184c6a9a31e2c8c354cf80920062913c58d244d53361c88aa4a393165c8e4428d8a4e045a11fc28d047d035e06b84c6a74300dc04193a10489532e29384c8a99310bc2ad54c78f161db2a62c48b0a36132aa61c6c7101553060378116a3a313dc8e854bfa0fe52a21f4c1e30f820fa41aa50cb8bc2432aa5ec1a915f1402e211859d2016019c23e54bb884611faa5cc5970cc6110429991e8a96f01fc08b4cbf8b2632faa5ac70f29510e861d08aaaa04b1554812908aa96714a43ad51958ac246523eac6630b2e24043ea8565215952b61b794ac975f0f5c5d75257a962495c5d5513f8f8644faa58c2ef24ae1dec62354af8f321e243114f3d88363cf282ad0550d2552b633287cea9571ae424a5195920246528dbc6632205402e20a900a8fab240446c87d5236e118aa54c7c107d2213aa53c7c107d248baa52c1e30461158e2b188faa9471a3c3aa48f3826623caa50c24b1d192f3e3f887f3179d527e3178692a8671794a1942cfa93e2e341678b46a93f0ae415f8b66a7bf0cb431b93dea93b1ddc40653e585662d1a063c0c703ca4f947f682aaa9371e643c4907e8007000c451549988a219727d6c51f1f59525e03784828b6f122447285b70ac64292a4ac11709ca04324a9c60f12a5524e79683111cf938d671a8e771dfe0bfc72054918c2a18843d0548f83fa113432b84f2a91b195c11b548b8cb207eaa44c6150c361a4aa43c64f0d254f3630d84150c3e105c9e6548586ca2e521e9cbc907a62e4a98ac293046546fe01f91be886b4c5421a54838c22185c34a4ecf9d9e0934795548180de08daa3fc03b248d4c3e9878326a8fb18443098802a49f1eb48ba8665249d51ee0fa81f700aa1962a3ccf6f04be3a7aa3bc59b028e05a2a3ac08f0491498e3099262a8e73f0c2e94ea184be3a828fcc06523f135566aa83d107922f226aacbe907ae2ec268fcd1f1aa951c62b8857306a551be206840307be21928a5c46f2295432e2c690caa8db1d8c401546b8c2218743d054618fe251828a6c3df2299) (ReplayFast.packedGroup 6 0x2962222d0a907ca0f8452e92ed249e0ec40d78a6d06ce05242ed85930f5e1f1c2f991550fe2256c88689551202222c45d94450fa20d1409587750c8a05a42308213037e010c45188a511fe19b4394850310ca111466888d4a1530f84927962494bb493c1f08a5d2c4929a612e818094bb0f941f0840d2c4616542ed92ed07c20ec43d887f122a625544af81af121e29a44318a67264e4b642818a5d14be42a45305625835e29aa927c56107c2430c927962507c20f94b11859325da1ebc1f083b1035e2964533814906ce1fd482b910d12b6197c33188bb14ba586c1a2524fa18615849275623835e29b2927d2ed07c20f941d89625249e588ab12c1af14d1588e0d78a3ea49f164c1b281af14b229b453387f5249d4bb61ee83e125d93476b108e4102ce3472b10c16302c23542b0fc03100e958762f790d0ac37075ca4056198dda4292b0bc3cb2c155856346875aac171ec4b059056ac2706342e7908eac23257447391d0ac1f198c88651cf8f72473ab06c5cf0989582e45f907582920b5c83a45638dda158c8bf5609831e063406583f08ac74fbc2b18958a12700d4849813ca31705543dc918aa8cb0faca325565a59e3f6a492c9252ac9581e29f9280ac0b1ee42c34fab8bde3eaa35dc5bf0d7519ce3db86730fd547de3db87b30eb647dc3ac50f9829224427fcc7fb1ff2498a408c3e524de204487c56038e021aea8f7c3df28ca1c1c8f756018022005c0ac940e916b1df409991a706b622d2affc59f0fd557f63da85a10d0a1faaafdc2191d5157e6a498d38abef149426555f58bfa4dcca3d85c9238546a61f2922b210217448d455f383ee4dcc3df911aabe3064c0c885850ba249aa905c015002e05dc90555ef8a3a477234cc6190d3150660999418868717b43fc8342abdb18bc39f86deabd7010422f8063123e1812af4c0b7110e228a9a8c4b52295407601c901c851318cc8d842118c8a084402282890cd53ef6322866d26a23ef220fc029083d0786021864504260782af3c5eb25a1579630e86e4abc7034448955e19f8e15628aec44122b9577e0d68a7aa5a300fc96855dda36a17448cf55db81964faaaecd1570b0d457637b915cabaf1fd44195393a726348a876c7b521d9413e3bb87ad209d496e2f483af24b5575699986f7120e23948349185a30a13a25e1c3cf17652a4e5e18a92aba7032c89092a9127604325e1c1af178557463ca953aab831a44ae055cf8f6a407aae6c5d10319422e86b908aab9717b42e955c9879e571e4ac95c5a17a2ecaac5c2691ac1534e2ec84f92b15402eae185cf0b82149482094d3023e557c04e900b21ad570e2e785c10a4a109c04f84c6906f0f3c37b87f5106d57062d08482ab7f0c7484155bd93f22d1c0d98a3e9dcf11b434b466b83be4d443354d499dce117c6a455bb8bd6108c26255b987da036c42785cd0ba213cc2c18194a94f216ca5352f181a20a64944527d80a60a540fa51959f861abc978515f85ae0d6c1738efe8ac3217c20643a38fe61de41d1836b05ae1ebc8ca85ab24fa25244a3856122bd46563d78387218246544624bd58c1e2f52adbd46922dd40a625d86e28d2b1a5c34a87b92051398e92a8e8704a2398aadac0cd265544963bb9149224a432aad9d06d14c956c60ba818cab5f002417655ad87ba0bb2ad5cf750f923daaa49c21b041e397270ec4bb014d240e70e8903292539be1898e6e85fb0bf473e430186020bdc1868e70860339dc1808efeab53065c58952318daa48c2381c70323b9569e14186faa14b239483490a50aca20baad2c7b906a141b62f483af20d9441e42f9106ab4741649334a1786ce42b244dc441113527864f08a16880b0f8420248c3879e564c4619212ab432564acfd0bd2b255676abb90aaab370f8420155998b221414a198fb19f624b72acbc3dd080527860d789e0ab2b0f942014bb382da0e645d955938fe60e6c5d955918fe60e740b68386ab171bdc244855d185955be81d950b8ba246d2a2bc05703f149863d79260a72755bc48353699e2a3a341798f2e84af095c7705367a16a446a9aec6d70c454bde3c9862f0fc9400e0aa818e9e270f3ca854e738f6a213271ed4570ab6422c260859d2361363642182a50e4527be14a86511fa51cb6319843a862f126422e841c862b1cb426b85148623194417fd00303f601542c342fb88ea562a0d2c2fb034a0bfc9c989da85ff06640ce8a0a85f70bec9b4935d13dd0bee9b38a2a85f30bec17f831106260be471e42fb862e0bec74583031ce10bee17d83151ce50c5e70d8e1f05fa388a188c2ff1c6e0c0472642ff862e0c4417f8f1280e30034003807084d74bdc135827104b63632ac7c00703a156362e88194ab1718cc34c526587c24992528cb69035e2942973c3e525cd56268349198a5370a0c19e4f0980924a6a723c17303191dfe06d93ea8ebb1d743bf4e3f9c7e0c2c17f8f089c7f391c1798e3eab0f359422f8f5a8a6316842985585801e004c07055838e661cdc7c95581823e05daabfc5d70bb2177456952758efa49d2abec71d0559329e2c98ca6a9c71de4a71557b847208ccabcc04d03f94f9616193e4aaef242483093acaaeb02241204ddb8f92376a1e4c16f029a0f240c355738ff2214c81d55678c4e06fc20e88cd113d363eab38d8ea873090ca1c8246a6bf08249af4f2d8d6e)) (q (ReplayFast.packedGroup 6 0x265c9f784412416260a41bd069106e265c973938c912b17f44d148378fea464a2f3c1af02bd158e3bb89be82bf263c30f81431386244413689870016005c30d8563106e1c744e487f50f5a1bb48c9895b02be482c09e89bf025e0e64725415f91b224042cd89870bea522498192fd137233fc87e87d30882057c46a4563930e24440a18563131e05b413689c70fe60e744d589bf0bd64f1c4e38413082e187c30a85e70dbe13122f3c5e9138613d42929489260626e42f38093021612ec83686c712a235bc44981610301179e220859b0826105c26686bd101e251c4a8894d129e239446e8901125a43f4881848700b601844d786f1134247d44d44563931e05b44e189bb091213ec2f38563139220dc4e3839d0d8a499c4a888e30136128a2b1c5f50fea158a41bc98f25ce4f220a1c91104da261c2fa8973131e05b40cb81ab133e25b40a189bb0912225443092e713921fd43d691611e2626fc9fd8959106e10144d44895938e1fcc2f381ab12da065c4cf926d255627248aa942d12b1050e4c7816d0826105c30f80150286149c4e3824707321fcc2f488950bd649b495584c513921af48aa9059101d22564c789c70bd2002c31080170c2a04f44df879f0eee432409788f71c6222541278180a4db0ec48b090cd139145861e583cf135e576c4d44f139e26482c2b989b924e245844d44973835e25ca4d1d2e71345482e2ce8f138bda104c00580170aaa482c842497392e617642ed8985278226524b9c911130e25cc733c1b912c527363d68e6692e7002c00b8015002225cc3d587af0f5a4fdc4cb83df10b621242e891b512dd25ce20993c3130649644b983771e2625d49c685290b26104c0058017082a005400889cd2bb649c493693f70ae6265c1e5847b0cbe4432789c4132786260c92c897306ee14a42c98415271a49b44cb8e671e260f3c27c865f130a11ec0a1859d132a413c4c4526d8a52104c20b841510b60f94936926f2be211f423d81050cbe131c65384f913094f0e9e1899710b6068c83c8970a78713fc22085930016005c00a80110fea068c9e1895512e225d41e595db27ed4f0e3d687f51cce1bdc2d390b29ccf164c3fa9434939b1fd43f9899725ce26524e0c9c10eee27324b3ced704be399a222c38512cd06c60d88445036a502a9dbc1ad08894e4e0aa83e8a52b140cabb932e9877052461d520b8f3604ea892cee104a23dc2824c3ed01960ab20d8c1b10889395e9db8444836325b40d8898e9ca3164c2ed8d91aaee180a4d5c12f2249268e3fc920a93370fac81d81552b1925a615180e08ce3162c338426d84da4f0c0dc826d84da25a44ccc9c9035e265a4b4c91112d2263c83d896f834625c24b2c8590016005c4b29049027525a648881af10b2065c83c899e92cb1ed442c85fd0826167c2aa85bf109249ac1ef96009223588c222426dac4609b4222d3b9136d09b694a957d2766244441689870016187c00b861b04da1c74222896912ca258c4b78155137a17fc28186ed281e16844f0813d0a5e04bc72b44458016005c00a80111ca236442ff95db02aa4cac4d5940f015a140c3769393134509b60058017002a00441369535088a26641ed899aa52b55f49d9891107961ec42ca87f5130e4f1494a963710c606bc4b889a7081558de0d78990aafb4ecc488882d0c3e005430d896d133e26a44d380cb0816091c431957cac6b13fc9c94911905a186c30f82750e4e261c4889633a5be58c69d9899ea5bf068c728c1af12e1244637b83cf1ca224440a492de9ca317fc005801702aa0f74a078f35027a058c7284911a5be1ec441b895b117624443d8883712b242f41e787f52c622ecc4c756318f6220dc4af890f079e1fd420984150b2a4f140d7933312aa25cc4c184f50b421a4423d52dfa5be26ba6c8c1af27ed09b60d7896284d709b413546ff8dfe39941278d90ac5f0fdc2014e6f9cfa58bc7378300ac5f39f41848300ac5b2164739562789fe25529e2d3c5131e17a42f19626ac4b0e7493353c58bb658929e0d3c5278158ae1dc9628ac4b17742eb9624a3cf05248f39056ac531fd43768832ac4f104c4e3933d137d5896209800b002e005400893f9267a2652873c3eb21cd42063da88572101588e0dd93b6ac171e5409d540f8b3e1ee4a0755b38276156aaabc2d71e0d26f63dc9556930f261c4de55578bfe0554a074987835e261a993c5c90b86161a976c5b90b76193a88cc59122314ba604f806d022d1bfe130824b1b511bf65c983b517d1182637e86090dfd493e2f69084a1533f64843504b8c7e555a668c1b913c12d1e0798d1694bb06048259154934f11141f089a5a5d206e40d789d28d471a343a9444587c211145a386a327ae2e3a351c3e507c211145c98b770fea0f745b88149134a269c52e83b10b360d9c8ba910d226e25644ad8b6d217a4184480888b11763e64ab18a650eea1dc432285e9073a05b440783890d4621d445281bf170b05a40959444968f0f842228b8d088a0f845bb83dd16e20f945c98a5d20ae256483087f52b65297622283e107ca2e4c22283e116ee11141f08a5d0ac22e4252ec7f5088a0f741f083b116e22e3c5c881490f62415c1b3859b12b6443448088bb0cbe558c0eb840d10c22e348568665170a52045a34445888a0f840d78a5507ca0f840d78a6d07c24bb40d783b12c16) (q (ReplayFast.packedGroup 6 0x366429c881904ca32ac62e8c8b19d633bc07c801d11da010c44f88a3119a21fc2108a10919f233c1048269199e233c1058201041207fc64d930118b5233e46782651955233e127828f18c2328432888cf0a7a14ec72a4ca198c2333468c8ca0999b085410c8ccc98c3093c1478c611cde3aee132826919c939f62e385390b7646fc7e6846f099539be29e853b0d5e18ec3114c618ca231841108225199931863288e6f18c2088c62d4e6f8c1e07fc9cb4e558d5e43d2713c20d141928460318a1119a936c61328cc69b33093c1478db104d2099429e853b1b3218fc6728ff70e0a34fc67a4d99849e36641474e238f9233ba6cccd990651385613f935e9ae315dc2bc8d709c0b07e46f9c00d0e4936c6127828f1b320c926d0c26104ca32726ccc53d0a7e15dc2bc8ff705da35c614b829b06a934fe354863710321b7a68cc2231935343627287491b19342e321862504461f247f547ed8cae1fb264ac2292071077632381dc9913082419981dc98db0e6c581428f851e32546448c6d006e32c629c853f027932266448163196132ce45088ec98db32cc1328c6c9a1314e42ba856b0902120c25a91be98b314e429f94f8942311547e64a0d8c8a55b2103c629040e191433648ed8506539a147c28f1961221622f92e88a2b1aa4390428f851e221428a48eb80de029a442c02d0a7214fc09e81631911010602080f100c514560b38c58851f098463641db808a0a3c0ed441d805a14ec29f807f299d0c56645816518b909ae2b5945e80ef1074475851480371d143a587511b6209d4394826b0526221403b82671b1e1d446e58d770e8a374407a93990c6a1a8447681ff1f8e074400d83150416082468643159a12368424c831491db135c3948d9f0df7191c9ad80b9a9e21bea03bcddd1bca368c6bc80f509ae011403b93991a26082ca7388a31142221c45580bd03420b4a03bc647008a3664100935b1146229444388c90172569c03b869f048d2216135874b1b6209a41328d8f052609d43a8874b0e8a18d49cc8885007607447af8eb51ac23db470681ff01ea010c506935a910b4e6431a829304ea1d443a5874511da07440ff8a111a16221472a81651e7d342e70281651be522167b6804100f203e426b80b9110a21c4a738e2702ca3aaa508c2751a2235c469f8d1901ea01e402284d713fa4d6a476c7512732044414982750e961d1401f955511da34446b88d691a3203d424d84d714223f0c27748ed91da08841058eaa91db00fc7af80f911da3dec75d8e1529ce010c506c07909ae27f64518887017123b622e849b13fa1a3c506426b8e8a1d2c3a88db1055609ac31a9399045604447e381d12aaa00ec4768d0b04d2093ca038ef11a9a37f424d80f5044227f2685cd0b02ca388c6c34db18532240e4818e231b6209346e74e2384ce09446d34d0b9a160944689490384d2093c1328eda91db535c9df824f1d99233e130826919451df630786110e3d139e27384ea81bb004400a80dc89cf17ec2ba84e70ba50cfe04480dc862f303c3bb8c0c861b240c18b833f1c3e0c34726430196061df457742fd85fa0c0473e42fd85fa39ba18bc903067e0c141848e22862b0c5c22e88cf11da0c52806c7bd20194e0e090813ca6934f9c50581ab156d11de2ed859308ee46024d4d069230125d64d481af12e925a603f810709ca014c4b452e98046559a862c5e12189498629292e8a3532004b01462b90b646a218bc62b062d1c0e1ae92608ce31764338462d8d5257b2248c4910e05107e316841ea68700c4ab5532985361c92919c41724654bf69e68142811f023ca5549358bd624d2902d3bd02853f4e14a8fd30c2e4d0a493d205124d4b06209952c8f3317bc3cc52bd8bde53b2957c149288948262c792088b6f17d42db50c58b1a4312937c5eb299146ce2cd91b2a4db17bca925233aa6e050a905c06f2581431e03290c6975f0f145d747a78c1e18643db867b2bfe1e9a8f6c02d23c146160168083275145861f889a707ed362601c843d09824abc8f642a385464d2250ccd89037206ac57c49e593ca28640d58af493cb06e44f2513395fe06bc6274ea994d606bc5c84d89943a06bc4f449dd9b12277272fce5f13ab27545024e5f93aa06ac53d49d5837206bc4ea491b8bd6246a69ec0cb2ae934de72f8d370446088469e4d379cbe34dc1128ea89cbf0824105820d1aa5396e72d8201041255a272dce5b042a57ea72dce5b0446397a864c007002a02242424fe3839e07343088fe2a14b55d41208175032136260d581af142536066c18d8905ee36024f2ca19035e2792789c9ff035606e45264e5181960aba725cc231c9628ac0dd8a349c9706b49c14d918c2644ca6b7c853246533fe38d95b88ac7158c4e349b9849e3b1a4d7c7772579268e84283230aa9267e18e831f0ab525cea4895b2906f20dc4cf414392e6050c4d8482f80b6197c87e455d8bb212242ae90a5105e241c2af860293431d0c3a080ed1bbd26762ec84890fe24ca24a7c7b1129d261e37687b1105d25ce0a181af12f5253e376918491ef199c87e48e38826002c00b859f0bd64214b0588dd8bd64eea41bc971036a2672136c5431c91050e13681430bcf27140d7899282bf140c6c841438bce057c4c389110286264441b89950a06394241bc5030b2620dc48386031a4617542d38989112a) (ReplayFast.packedGroup 6 0x2a9442c87b5028a17f4739898f152236c445a8aea860302d442c8301034641e451443018602102e05a83df10b2102a180c685030e051405a830120f602d2180c301116a068c513430190b21ed43ff830112ca167c0d18a37120a1faa342c0b5030e216436181450fde0e5c2ca88f303461f3c2cf89650bb61e9c3b7880d12a2243c855860325b2140c3ea8a2d146228bc342842312791f5642c87b50bfa0f946d88e728f9f1ffc2e88a63146646d41f282e7151e0b5c83147a790b21ed482247a183722762361d3cf01690c060d18a32830f02d40cd8a7310b23e0453d928b0bfa02d40cd8a7310b21ed44bb818707ca39cc6d8813f0ffe20043fc85d1236a29544bb8a7105ce29bc1b183c71482394c78c91c102ca0ccc3f28d671d721e9cabc4187816a066c5398859202628941f28f3920262894538818714aa0f1ca858a6e830f404c512819b14e6174485f8e5e816b0c0453d8301028a1ffc05a8af7154a1de41b881872a160b9caab8a90830f061c18080b515ee2a940a285d10fde0d348da8a90869b0e5c1b8859b02920b5c3d783c7129216ac86041878ffe1fe43d086370c62051418087d5016a2bdc2cd877914ca542c548818715ea1b0c8ef418790b649a205ac7d5060205143ff87f915ee28d45528371028e3e6c1cb8a91069a1e84a0f86310c6e02d457a8187079a29948fd8a4d0cca0dc43bc87cf0d8724e483094c2885f067c4f1418787be33f47988f330e563cd205acaa502de216ca53951714ca1c341e68ae1016a061cacf8898869b24ec3ea8301028a2a9457b8a351f362a441ef87c1028e0dc43bc87ff069a04ac2178af5294e29941e68f36885f2a947cd8a91072e0dc43bc8f37079a2994217955d149910be1b88779295a538c4a08ad5111a154ca3b8061158d0d360a28aa515ee3e6c54883df0f820e5c3bc87ff0ff216fc812855b0b3a2b1c2178af50cc61f3c49c90610d862b549608f37079a0d34532442f87be05bc4c7885b257247bca8b8a65085e1ba438683cd15aa2b849fe889a92770c040a28aa515ee0e5c2cd87ef11e62baa3eac30103362ada31ec13315690c060a2819b0ba20c0455d8a9b14e61c0c54391b51c950c0618081a32b2a2892180c3010b2a05143ff87f90ba217342df8d1906e2068c6cc8e0107ca0de40c792890f4218f431886370ae6409409d92a91276133494790cd0ef21f545428aa7153e1ebc98347d58e0654c45498a8b1512253428587d49c03289c3818a289b3305143bc85db10021fe42e885cd236a28a4a988951129a243c48086030f9e13d4a178a370cc64b645168d99145d34662e88d1906b6380454a4e23834628e268ccd190ba238068da931a9a33051455483970602176c3ff87f90ba21fbc2df8a95034628e41f283790ede063c2b990250256417c459894d10190de62e885bf031e4a242b992c2860305143ff87f9027e1e8c68c82e706f2380454a92ef06020d6c7834e018ef20dc47118f07151e0b5c55143798ffe0b9c3fc87a3028a1fbc5388a7f14f229bc3d783670eee24847a38f07107a0de479b4d198ba234640d191b5144934660a285d11a32068c8da8a289a3316542e887ef072e23cc0d191b5146505163fc81451c023462722c1a31475388e1b881330ef63912700caf90ff217440d191b51475346668c87f9028a2aac54b82d70ffe0b9c700819b157a174457c81a31476388c41d885b15fe28640c890bf019a29ac57383c70de23c5a6d0d4df1b41388e0a287f91c02066c2058abc9c031fe40a2819b157a0f949ba4da18ea62eee3198631210905160d781450ff24e220a2cd1903361fe40a28bcd072a1fe45e687ff0ba246d41738bbb2aa2326a0a2cd191b4206bc3fc85d10fde0f94b168be718a60e540b683711c0242fc8da818f1d522f1c0a283c705ae1ebc8604e018ff228626d8c5d10b7e167c82287eb0c96248a4fbc1ab032e27da6d0c1af107621140cd87f90816303a6ccd5bb22de154a68cc7f9150206bc5d5419b833634060dd95de8cd7011432282810cd532860d08a3483370fe472581ad033606ec552419b83761ffc2e891b505ce06b40cd8ca115210d360f8834c99f7005c005841302764eea1abcfa11d6d066e67d8357033533f6422883b1ea1066e3fc81b503362d021d0cfb50dc50d5e67d83570ff206d45f3435799f606d467d87ff0ba246d417387f907420d5c16b8bc686af17448da87f9178e20043fc87ef06ae0ecc7d48f0b118a21141f688bb1e220cf45c88291051638048fe8ec299f71fe41d087ff155633ec1738a9706ae326a67dd50b0ff252f451d4ceb82aa032c0ca43a1871a0e82666c92506a932861ab839119370b5c77f4c61801a3fc262dc2992ae9233e467872f0e7233f2467cd010e6a33ea466c2952ae9077614181dc88434f7c40c832c804b00946d04003808a000a012cd99049e0a3c2ba8577084200941328ebb1cde197411483151b6100964668421119e3664127828f0aea15dc1328ebb1f8e322c6758cdf0c7639bc66a80250e66074432e80311fa6317464180f92bd52336127828f119a3f9c75d4a118bae32fa466cebb03961f1c29e8539119a1e7c40c826519e92336210826519be388c66344219d7618d4127828f1cde108433b8fe4884309942108cf490ff0ccc5494421849e0a3c9918497242a39bc3289399119e))))) (q (q (q (ReplayFast.packedGroup 6 0x450c1804ad395a606bc6175269a9b2257a7dbc50106ee3edc47b525587ba44828d6cfd1134542ce96791ac8b5b42cc2d691aea3e70f44b1448f78b32018447b51ef85d20be28f5c55b0b4518f6096863ca19f03348098521219e477e08a802d0225475680992a10229469e946848b22bd467638688cb819a148427788cb0b9e5472867c0cd00324ad49f4928ca19b3fc497049678f5e329a129c967219e094c86650cfa19e3a0a34cc6130d3145f69238fdb104545ee1068a0d85023f5c506515f800a00340545139808619149415115849638b287ac56f0ae21972877cedd050e37e2809c41720253ffe7ff82d29cff099476c4db79cfe3b841328db69cff093c1268dd49aaf1c141544d339aae39fc1108d329aaf085c10a8d56a19f09344b350cd84963b5a735d443049a5282275c415082e13ac0a14e639cc6495412682671cd53706866826504ce3702866cdbd04d23ca2860c0831fda418e79688269aab355458e8b2307962d0a82fc6c315493fae0418feaa0a3022408950258e0a3fda811c1971675406ea289561104d39867308e7704963b1a730c24d04be39823c3c5ed0ff61e1c4125013882a3cfc0a141dd9fae07726cdd01304be09946cd50139baa09847464f11a12a38f26dace1f038e2da2382c71102861c1265acf1128962c4c1e78b4298ef31dc6e9824f1dbd31de132824d1b6931be63b8cb504ca31ba63bc24f049a31da7f8c013001202a27f5c02d01513f9e1408ea29f6b29340cb8b0a9f6324f480a4fa98a72572a7cdca3303462baa7c0c03102193dee0d1931c9e8f56a45324f3f8a4213b279ccb431e6f065c57d4ba38dd21bb4a918ba29e6b00c49234f3381064e9a798c1ab143d3c662878ca69e2f22440c04f11a8962c8a785c0a123c202040c840d181a212126a0d5b50286448268dcd1b02c2058c6a04d1b9a36059c7154f078f623ae2782c0cd28913bc60b687ad1d713b160b68eb89d870904aba8ec1811a063275cc7f5047a0f3ca7d92129c6317b42ad4e299c5238ac76883031d8138a67148e3105ea3b12714c30f05ee38a2754d565210939ee12582611b6d38fe354873f2045389600481272035231671f88c51c490f661ec8a589cf3088473d4e75802600240504e6d9b36093c7364e558c7e3f7a055c0ab0481394e1e783d1144538e672182511c553806979826304c237a26d8c60f22f53666007812323d510b6216847e9acf1f040aa83551a335774151819299871ffc3b0884e8a27144c6614cfd82aa1f0484c43018f6a0c044244cfb8bd6167c8424c9b8442085c73c4c17a0ae0e74ad14ba5a69a2c2c0d78a2096b342f4ac8410f949a06a452340338b9e170404f851b019a131c019810e969f03340894b4b891644525a4c06f20a12c5e3d68593197e16a495d4ac1a1de1cf252ac2cb05862d224fac13f27060c9a4b9d417048524167cb903691e716843da8857227122d68e087e491670c7ca2640e181120382446c88d16960d9c5ac488d86be0dd45a747a7956206ec56a46ff8c1e4e520dacc17036a2b022b3c7810ed90ef62f784ca87170b8c3b643878b3e161a1bcc5ef098d066e2c791d4816b02d40cd831b87c6100a18cc5cd0b7e4ce2180c0b5279e066a0a2c7ff100241fc95240b5870e02d40cb80b506f20c6c18c814506020e742e8838b236a2cea1c5c7ef06990c6e18c813f06f2066c05a814506020c6c59d88b516390c6e09687ff05ce0e740b687ef07ca0c6c16b8bc1069b163c479431b9c720c6c5e08b71234e09e447788c107150c6e1e388b517150c6605a81af033616fc18c831b19f647ca18dc145016a0c041bc8197025a1bfc482839d0bd20d343bc83710b36433c4a8894d077a252444688b30cbe159c0b4831b00b6071411c8a54869b02d40cb86ff167d0c6637f83790602051405a87ef0632065c58e8b13069a2cfa18cc0b506f21bfc0cd814506021e9c3b7831912cb065c58e4319825a0e7416b835b063222cc4a691488dff56540cd4379833616fc2fe896507ca0de43da88592c5a27d40cd837910b225941f28301016a174409f838716da2e940978e53078e46d45ca43798602051405a8379035e2ea44d58ba486f3397c0cd8965070e2db42df87f912e60f9418087ff100217448da92db031e06441bc8b950ae647f4a0f83c725521bfa52ac1af167e2cf4585877906de19941de4a25835e065c59e49f599f636c24f8c7ff100241dc9524973802e002c209897292cb02d449ec19712792506002919c927b06bc58b493b835627c20d9c1b313e924168e6819a877b0ef48a448c59cfe0bd473a489b8a163ec4933489985ce3c523eac1eb06a9066e05a819b0faa20360d78b9c8fab203405a819b0ffe1744173832f0fa9203605a814506020e740cd85d10d0a1f5672591b5035e2eda3e7c00722f91b0e0cb8b22881706ac5044397882a050c90280dd0e1a13ca180c301032e02d2180c30103360e1c5e5907b16450c061808b99070f06bc05a4301828a02d40d783ad0bd217443f78be50ef220344a68901032e3e645d891b51645061e0d389d8816b061c0a2819b016a2a6c1cb87ff0ba2392c8da915f150d02d60c381450ffe1fbc3618301154a0e5c20582e7016a21141f283868d0b0d6c64d4387876229945488a3506b60b5c0b78f05070e231445d929a816b102c05a81870602) (ReplayFast.packedGroup 6 0x30ee1f68cff01b616140c9484d909a212c2c2958c98370fb41564c178af23e5a5f0c72524ba3b02254c4a90972174a5eece63241e363a1cbc417072d2f6e42b83eb28ca30bc3868142971718645c54bd38e36050c83f4bd1a12e470a19dceff1d4e0cec7904bc197a22f8c5e88bd317a214045ed4b8b8c3a1c825b2c0cd2a412d662b9819296771ed43c9878520fe213c15781e7212d2c660668bdc91ef140447b408b8be2022a578c0c500b116de27d96250de216da525c15519d6032c7c695c3122506fe45081be9467036c7d74a178bea1ebc1b386630a0242b422089371876239496645b78b6e251a4f8c1af060206b460449bf8f7a0d424ced4b7022926265ac895890931484a1f4811a0b24662315cd7b01ea377a296c7b524010d1699f852c860318ac18083450ac22bc21a2c62b15d616545518301068a2b4c4df8811151e4f5c57692d91836241c91a8af2902326fc3158aeb0b2a2a8c18083dd10922044579953513392126575859513122124579931d133b2bac1a28ad315da4b644ce890715be41a4ada919913c2298c8c582d1149521261ee81552b4a0b843dc885924d6545c2e88801109126fe3158f9a90232164952462b835e0c042b08be1060227c45e08c47068a2b4c408862b188520464df834515a6305c6248859102127c61808c4717c227c46218863080e408a4f8c39d068a2b4c933894711ca06ac4f08b1920451b1605a914c86030c0494d86c5142e27c48618af0942f0c04362819b068a2b4c4f88af115de2bb496c890720d2285c6658af314661fd43d6905722ee46648c9917f151e0ec45318adf0dd22cec0aa928a942f4b9c7cd49f1835e0c0244dc2df25410c063628be1188e0c048618c428d8b27c45518a170d8a0d14569819b11362a3c0d18a3316ca068c51988052b2a219244dcaef1136216c0d18af314661eb46688b3b868a2b4cada95db15be298c1e7945291370d14569819b15da0e6c44d4a178d8a066c4f88aa3068a2b4c59d8aed142e2a3c0d18a3316cb50cc569894712a241a44879057289e06e45798adf233a278259dc34515a64b644839069142e2a3c0d19057146656545794a178346101c51949f1835e1b161a28ad315d62f84362925715d62e2c362885b142e0e740b69277188a31243d695db13e11b165c58aeb073a31144df834515a61794402819b188621943629267128e25344728901035627849098b3b16324b6c5e083672206542484c865f16ca0724035823897172bac622834515a62e2c0cb8b3b080e495e5e0862ba866251c834862b20ae31225c5c39d15a6201462186c524ce251c47281ab13c2065c59d8b1917820d9c3718f449633576cada932b171630e40568b18a427065c5754811a0461ed4408484982aa0d549418194868b212424b834517c142662cd87af24ae4a1a772cf2904c639da67ec9a7080527c675c8b8a9093212424b834518864f5c24b834515d605b44f88c491092310c6228a170f5a3b944308c4724ee230c67e4ee58fea10145c595c9242533f65c589a7260d27c624b83451092310c575862b8c560f94811462b90b6065c59d862b171642947728cfd1781231e4f893e09093125c1a2830087bf05b42f488c686032bac18083df1782408c424959518912126622836715d605b41cc8a1707963c1c4d38f2087bf4aa484c430195d60c041ef819720f62cea1efcbc118921fd482b895920c241b42b08c4686032bac1cc87290f724aa462483df21622164623884906021b1c4008f7125ee1b7a954caeb0fea4e145c59229ab9246628aec86508194266a2a8c4899972bcca188aee942f408c575434595a64a6c0d78f9b2552285c547834519962bb44c492e707ca2bc42ed8c1b15de0d9c3d781b913c24b6c84c8ca70a1e140c5628adf2b86509a84cc9890cc64ac45624c1ba5ce2bc42ed898910b21ed493595fd1835285e50b92a8983756745624a179f36332c576834521622bc44c4815519a24b6c8da9271265656d4ae18a63015a2b7c60d8ac50de21104914932e868b33441a292a91f36055457987f519962bb44c483dd24e24cacada9121031e298c0568adf2b860f3c281915d15890d162ca8af319962bb4547938f20ae06ec4ac8ab520c206e44f0834515de158484c4345a0ae256c45d890102921ec41b39237142e54241a2865f158a586c5255099a75a2bc2665d2a91996068c519815526be2bcc3e0885b21314d7e66590c315e2068c51985db26be2bbc3d68cd107ba2624aed95b52562298c56f95d515894d7e665931d834628cc1ee953499972a3c7cd8ccb19a2216c1f29307214a3b945314ccb951e430c57893d715de1ebc1b381490b2a1fcc2ed89890be62bcc9c79153246e06e44aa895b12be278448088bb068a075c6658a4b21f24724531931d1589332e32f948104662b147e6845b08b2332c444535d8b7e1734263403382e600cc00c534d8f5a230a99cc10516dd3fd61f08ff4a63b0f8495853078a4e52fc0a191210196477a463d4d5118e564a979c3c723321fd4ae3520d819a4832977c86324414ba605a9316a5c31a0ca0a907709c14b3e368935c94ab0acc52a52c189e6050a95dc5232945460637b9180a5731ed44275101813a4402958d26122414aa60dd8ab4a54b0f94180529b835e2a8a945c0db25624cfa941c657054641f445a4c2f90ae)) (q (ReplayFast.packedGroup 6 0x9549eb836c880b1f3ca3f803b282244921b6c255005e0db42038c530f5a4d9c2028b90880f09541b6802f223a4c6c203889886db0db412a802f025a393c62a8c5726be1de47ba8a151fba00d46cd436d805e04b472787cf027e463c6ea80951426287c99f89351f2a366a12ac02f025a393c09f8cf519ee06b46078c110bd244743f88c0d06da302c363906d1ee22544a3f86e311263a342f589350dbe4264357816b1dc209540c0436d835a04b4727836d027e167c8e78bb706b63cba1b6cb5506da3cba017c02f069b2eb449e81ad173a565c2018b950f62071e0d68b9d134e3b145cc402f869a00bc180858f032e4e541a6812d005e04fc18081c710c6138c89988e3856e33f2271c58f242e41720e3c7a31c9a49d4a588c52805f0d340178863038e1f3c27190950dc626dc4818611048d138e0cb81c7005e0d3443184e3025a238c49a891b16822cf45a185e90fe255244a88893136e024c0c0816d1645280eaa68b3892373e542f589410a7217fc4db80352202557c80490991a7a398a0e3c34d005e218c0968197038e1b8c7248915940644cc3648c34838f167c47188dd2a76246c89387dd1c3e390468e81c705e60d6c71b891516162c7411983470805245648a900094071b1c3668c30805f138c1a6886514064dd4017955f142a41cc5e3cbc718ad00be01a802f00762ffc08b4a158276005c2f4925525fa22642cd911d25ed280e0968a151406314a50ac86509c60d340968a151e624d9c88e87f11866026c3668c3f1b0a3924613929f22da36d2798cc55186e1de43668e4d1c9251ac8154a15869a138c432812d0a4e28549b3911d138a3cc404f925511313cc66c28113049e09a406580bf1c5a3ee47244a1598aa280e1b88e40851b00d4017828c89c70d34271830103564e3a271c34d025a3cc4431859f035624ec50c89e5143e17a43f886c72a92251c83484e31406465c41987b1076249e4944815520e2569419092c294071ba437786ed1406499450a44e390c6392427186e2936f3e546c7954716dd138e46e91271c3e4ea413084c11b090d3609681ad181e219c60888690bd21fc41a68c09269249ec3e78e4b09c62fec84a809b0d9a373c3a7947f2779138e3e79349035a26dc49a8f95277e024c01a955f2242455c1d8818d015a032c066810516fe300c8a68c2d0dee2fcc4ac895d2592224447384e303014efe2938d8f277b044c5b780cb1f7149ee93d8e1f04c2092c1318d851c5a3fb4724527b8b3e06b489388dd0ab22fec72a927aa777026c6e753a99c3e098c72453959686485c5a0538f9432287c3f8834c9277065c49d4b898dda2e229bad35f26cf065c98d911d16814d7e0cb8b42a6a31f3c8c74f3183563cc499fca19223a286a5c8cbe71d8a2e42997c6132bc94c769cf8e6a98270f548a94bff8e9e363a5fecbfd0d8e1b245ff4bfd98261b345fe53199fb21b82983cfdd1d19054696292c302a25692153d38b054d06660cc8a1aa5fb0dc498c510990c6473a61fc89917ca576cada8b8f221230fa97bcc9912922fa2975c301027e4b860978e4ea59b1fc43f98bec8b5b14042d652c9887e110458c8c028b5b16643d885aca2130f3c90945ad8dda11042d6489998aa2f945d4910917891e1e3c38898a30714748c1943a9f834a247e0505d97d22eb43f9905ca4cb0f8493280db2591416e2f4905a8fab1f0c3ea52b391be50ea1abcf7306ae384a90fc0b5296942e6ac085d29af71eb490f90b92a112f1e6bd8bc6a027050c066901325f94ac60ba8194a553077ca7886f89427025450952a5814e17ac97552a383b20cf294dd08d1fa14a2e3f8906ca50f1d24088489b82aa41bc44d5283827217aca80442d80da10b26abc1e71aad49de1f48d668abb13e42ae526b89d64aca7e4c09d1f91359e1f58d66a09f16348275003882a400a296c8590a59159e3d98566a3db04148f64ceb87ce33aa69fc7411a7d499e18f9458956b0c0455a525780724d42248c51d092143b638387010e1a050c3114d6f8ff235ba43ac85721d91bf643a86fc9ff33fe441143a387660e8a8c1c5810f7a460a069c01901a6244a91ec4d70df70a4437d52358e6e3daa85dc3ed02892eee5dd86929f93149c7e4509b8bf61f0ca864877891221da801c6150c42400a2d9c3eb25c1138e2d984e2a0931c3c8245077a12e213a1a1c853068505160a290ba8cff215c3da867f0f2a1e0c83b92e8925702d4aa741e982ae07a41a9479180de251233fc59f0f2219fc3f1487789ee137239ec73d10ee24ac2d8909aa43341f48e54d7b9af62f9a845c59f0f2a422a8a6c523229910ae2158558999b1ee42cf853920423332909c6f72c2230b2900c03f08fd464e2768142a31b2fa411e8b92a29b1a2ca5d50fb8b3e1e3487d50df8f72411a856c5252aa51a5e2a98696a1333f6436f50898ae6063283fc1432545408e59191091639400e38284172432050a509c09b14253ece37b963490eb0f0c1dc8b768deb04ac19446f38de61bd443a4351852608c20f7c3e706a20d5416f81ef2bc5391e0868fb300d64a848ab8e469f3717bc84444258992132c212918c9f1b161c32c94569d8342743f44d7ba2122eaa668c3e72005332e91e854898931c3486f4c478bde1fe49888827104a1b4ca4d936691370d4444d8238988b563c1224c4387da30ec944814301a1) (q (ReplayFast.packedGroup 6 0x13dc61e52c393e22bb2960c367176d4aa60188116a4f33b5471685431dbd30567ae8d5d08be3d4a44ccc15113109de13b827f1da539ce93c8e72a50b093c6e55193882a105c8c94e73a50a35da47ac8f5053239ca942c0f51b95488e0069222a4f718bc3468fe4a4f303f40768e08a4eb0f6c121526f993a098463a526583724d226e9cd851b92150c6e952219d460a0c76e4ff997e613dc60147818f023fe290bcf9d014d44b6896911aa3af185c8fe46958c6a1a549cd4989852626228e1d35926e62e8a8d1c3cf18211a56328936f00ae1a52899d1331e514646002937ea2f347b411b514d85221a8467b4df99c1a09446fc4fd785063f5c4764e75806e39d409d926ea2670594724512381063f1288ec367175143be3fc90e293a728040d689d2a12b299c0d68b80809f01d4025c04b009d41b610682091e4d03be2e0960c803b010c00e40eb81d635dc0778d0ea0bb083c7944961839e07343088960a057167c2d08fcca04716fc8d14fe98b82475a7f3c6cd277539c65ab81ad149d38de60581ad15e938161f681a49ab72dfc0d68a648d2b015434a4b918cae3812468c63511a129ae7e684c4862b0c54663430b8c42105c5e98b9085173ac476b828b1ec1081698782e68407080cafc8ea68407080c10294931ced080e69482031aa10bce8c895c0843729ac10d8f2704063a12113c2271eaa11846ad422788b611746af421f843a39c417a8e1e843b0bcc1858e368437083453540f781ee3a1469482271ced03de07b821b043a357a07bcf27043e3542075c0eb01ee345a7cac1f703ea183c00281d091eb23d48e143878a720e1a535ceb31cba08747534a5394a629ac0ec8a969e632be40dd8abc9e2b003400380749c831e0c8224c2b9c8230aa788c34d15793bc6401946d28fa1dac1948fde9d8b17fcaec4e8da2ae0652726ce4d1bf209dc6fb4e4d84f63f9a720c10101f2372a3b3c767264d2e265c48d5d01ea345a707c76b05d937ce01893aa9b6b237c1a94cf78c8e4aa2646c037007e133200ec01d00c530fe0128c749857343c07e8d10984f1a8491e4c1d841a34e25ffccef19aa150c6454bad975a357c1108f26975b08941118d50968f03fc5a34ba3a1de09f413d8e0e973f098c7b34b9b82063d7a5c8c4152581247e22f891e971304040788e088173191c05c935696db0c646cd4a6188f22982585c0891f9528165028d6494c31d1c4db4a3b9ee2098c7464a0d8e76283250ac7432375247e01186270082247c6544a0582ce3cba4fec0791c4e01144fe49b78c9608bc89146498c7246c2167c6512245077e5db8b7f03b22d52023c649008e077a15ec2cf16aa302c15e8b7e935b2fec604841b17e521361f6870f109926266f987ec9283541c55f43bf92824fb455683bf1509250654d8abf07962a1a1ddc941077629641d98a5692832a6c52d83c7150d101e20383b592820ed41e18aac928329641dc8a6c927b561c7b543bb876a0eec542440988121bb43778a609237585c53d48f58d6e47f244cd341183a141c615475d8eba1bbc5c4475d98821bc45c945e5879a29b22a0ca371472198c51644e388362a72204cb0114da1bc4574435784ee09ec13e8356880f296c54d83cf157d0db62069403156d0d3655d877715690ce62f29540833f27a40cf8a3a84df1ae47f442578c2235b212ac6130c3a1b7a0bcc6b7100504d68648fca825b308c590411da0ae0f2c4c4403d805e201401e8cf719ea04b409a8179027e25042a085ed135a047484a8035092e44048be955f02423a3478a8255098240647ad881700561d747ba42559ee2430412b4179825a00f40178e4f025e09542f6817904de4a7c18ccfed1cd509be41190c11caa39aa0bcce4f02f2375212ac1ad25d62e6a09ace5f025b00f4017812d1c9e047401a813b22fa04849b4411d9baa0474a3f8d9a823b3dc4411826f260d00f601e834c80bb1b246e7403d805e04d409f87cf0a7217b408e933d0f1a21742cf9127007a4b14aaf88f500ba20a40e3cf2d1cc5047601781c7026a04fc2f6811d102a206412a8f11006a1304257955f04d6493a12ac135038e0474a3f87cf080d0476017813f0bda1f3c1b69095006a04ecaaf811d04aa55147ca81cd0c6a0c640858107031a065c19c8b4323ea408a19cc19726363d1c5a18ef1164509566528e631f863cb47d4405d902a18e402e4135805e071c09681ad04aa138c42f8c090672207440a881908120ce46468c8b026a093c8ca8e2c89c704b40d689f106722064726877b181a218462682b7171e390497e95db263509562f6825504c609a470f8d85224e39547184409a53e0c3219cce4904c609a41288e1f026a38b401b80832821071e017934910be0ce409f81c6867300bc2f683390f9e463c1b6947f080f3f2c5b7436d9206363c796954486734d2442f81c684ab392440c8e311c7a449c6c282611c3d071e0968e4106e24a1202ec82b263100be017825506da4bac02e8bad17561fc40e38ba70d8e0adc8368f7116da251c3718ba3244241a47978b95232e0ce441941c786da4f5c12a836d005e2eb45d487ad127a071c204405d940a02546ea80a700ba4d44820405d940a2e7c02e8d65080b00b48bc80a086db09540d68b9c84ab00bc67a8cf7025a393c09f825506da10147468d9b04c6425401a8f710bd624d4aaf909884ab) (ReplayFast.packedGroup 6 0x484a183c42b25650bc6287952a85cf19ec11b421da002429c17340b19c6a087418382f11c3502be05780b0a48b17242e1864f222d281e50389d6a26f2f240d78a989437279c0d78a1aa1d3166c8744ba9a5a628b250fc9eb035e287a4f9d245034627ca1b7c371226d0d661b78ba906b22f121d6c3ad15f12f1e5e38af8960f2c1c555426f84de0922a22ca8506ce2aa2a21ce1f1d02150c745508385fa420c186543f94de0d9c53f54358eee5182225c0690895505e54c8aad282e2a0a48dc91b15492dde1968121064d0f661e883d887a70f4c1ea83d716250f4e1e98b4294132ddc50480af16450dbe1b794849af7288c51b8a271af628f2872d0e525b950c62e491170caa3b1284fc5db0b2a427a4f9c1b913e550b60d196171479509e0d783aca83f165c8864b9997322932a0bc7031609489e2ca859b15ed40f60dc8af69aeb2eac52b83cf15312c1e5838a972c2e2a025d5cbab078e0f545564bab94b20f2c5364b9995f62be4548893b14c90eb601e83ad17ce0e545d543ad875a0e745cc444d89da13bc226903c81cf01b408681170a3e039a4d7c58d135d35ae3d690da9a4335d46b585431a4146ce2c7854883eb07dc0fa8619001e0ba251cc7ad236520263d687f10eee2024913493ba1f20f5445f9152836743e41ea88bb12b645520d3c3ad005d06660d381b30331069e57b89e7034e28e2217c93b0346065c2175355a6a2289249dd355127628d2a08c2e905f94d9e3dc936706a91c16196870506514a6e18e929b0ab10c2e0a180cf06151c1618e95e085c31c143c582e112ae21ca362c85b0d89503e060811282a3167c0a8540b8486398aa03c5ef29d50c2e30a830aa7fb215420653fb90b210329fbc86d140936867e78da0a7df0334b09536d87c20342860ce6b2182366a5e1cc2d12b242f45e153658bde2c642ba90d0a58300dc7314ec18f1e1fec3fe930f2382072c76052b791822f0a816c7f910a24714412902d0fc949c60d683af24e14ad63cd8e311f8e0cb2938c399179926fe17089be9b8b37143e48deca4cb56ac79751c38eea1dc437951a79f8e267a85fc3e124e24d9485f4917922e470a83bc1e7052e41da898c4fb2c3144b61ba92c08d2b08ac34a50ad90a644b24fec0ed13f936662e28d989833464c95a4171a3264ada08dc17102352f0e3fa8bc286d306b41b4449f89ee127a4fbc36722610dce1b989f69133226460c430581d2499210ec305043923d642b88f4876b06b41da491f844a247a0abc15729e539062d090ac9a33469c8c8479787d63462219c797086537ce1148df28f671ecc720457f8afe2c52324c4c10c91159e3fd8566a3ef4db464f4425aa861092712c0131c491f663ec91f694970f9c5255139842644e26ccc53f1b3135061ee8d408cd7083433553ed96de3f2c6c753e9a326477c89052a386ca4a8a75cc16d07323ae26bdc3d51af50bce34882f29a33055468c53e1836e278a21dc5ef1f86514421d40338916146c94690d102ea00ca21dc24304824e7c04684cd0c22001c7d4843a886710cc71853cf8e22232a9cac7f527293c663318f18a79b122c28d94c5251a44029e4cb41032e2be20ccc199167d102e2058aa482df05bc46153c78b8e1c229e2cbb7035a2a425a7c521169d4f0e25f901ca77f068c51447a1835e1e8286fc1a3147939b643190de9c0339b4a288e009cf71c9c3aa4e6d9cf639b29dec6570eb14ac60d781b913d52c46aba92b104810b661dc8b1082370b6408d53bb965a06b451a53aba0d250c498d53a9954a06b45e549a9a5161bbc4d48946a72b13d44aa5391835e2c1a9c7c1a3146d29a60b68a69260d43a61bb90e8a6ff199491b53758a0628c29b7c2b7058e2d129b4d21d12254d9e29c859f1f194d962e085732ba54d8e0308aae879b05bc1e653598f2a167c4a151878f0a461a9abc1a326ab06e40d789cea67f068c99f5351834606bc51b5341835e391299fc1af14514c660d781a30c0628dc2878a2ca507215c8e545b782da1fcc2f485b6a45f1d54421875aa13f05a484f8602a42349944edc1af13b54526908914897df14442868bee9943328455b415f8bb6057a0d9c19d0365061e51481871549144e2ed851327593d163b7877725060c02215c1390b3a10aa1e6c3cd2b2536860668b190b06064a2efc85b0e1e48ac1f1922f028a16fc6d0449f8836177c24f45578256155c31e436986be0da45374c078fe21fd4555449f8882127a573cae7035a301a1a7c7770bc2489c1a7929c975f42647a243b7876e2eba4a0c94115712cde36386cd166d4c1e3fa8388a5fb4e4415652ad81ea278278bcf1712b1479e3318a88964f2c9c0d68a2ca1ab165c86a4d058bee479a5dcd101099127de1bb83631771067e4fb819e977b10fc26d4b5b81fe03cc07d8d0496230f441e78b1096a318449564b0996122d6c5a84baf975e4d8c5de4baf975e4bf2959d421256517d62fa94b881a34a2406852298fea48a297ed3651635460e6118a36a2631ebc898433992b2418419c44298852460a665c5e119954bde4f88ab4a3df1784a4e4c15801200d48f74227844e3052964c60f259136862b88da0a5d7064c0d24a25944a2bd2964c6170dc93fe6357863b18892fc67fc850509f22fc2962c01504913c26114810c987b06b49aa49fb835a27ea612c1051e11306660c8c251862)))) (q (q (ReplayFast.packedGroup 6 0x187c00b8415002a004428c853124060292298c143082e14c49fa8975056a258a298c98301a60c044cb8963118a25e228cc143082a4814a72901325bd13ae09781bd1329029605286e509d504be09781bd035e271c1d780dd138a158c31086150f3e187c7ba885b13861b7ca6d412f837a06bc4e383af01ba2714180858d0ac626640978cca837b14c40de85188a6306f49c643798286187c30d951914661c7a0dec53101ba050c209800b082e005430d8615037a0c044cc8445014214ec0d7896d012a01747d583791362145c1cc93030d26373202ec095035e187c30a89bb13620e646ea886113861b8402e453b80160054050898f01a625e44b1853b0826105c27a850d06f22612222c1430016187c00b8415002a18540088b1921861112462c5110a77348c483906920ae25ea0dece570a6203740a1800b002e005400881af132e264c9fc89810f5a164c2eb81bd12c6033480995db23260efc9ca897a8a6314c4462898f130214ec0a181bd1876258c4ba9205057e2642462d2e70a774e34298d3b725ce14660d7963088030ffc2008f28888b1b8498284ea81bb037498284450c3e1854370800b002e005400884eba74e240a06ec91101ba050c28d84eb088a187c30d800b002e464c5eb93fb0e3d111620a814301ba539490290132c6506de2c892d681bb03740db8963035a25aa0dbc1ab01ba06dc4c040dd8ac2185406e861f0dbe187c00a8519048a002c22245198016005400b8011274e1462296c963059a264228cc42f01ba187c30a85190dbe002c00b8413267a04f40a1885f01b60f84310932b03260bb42b985852216185400581d5118a397a28cc00b002a1116050890281bb03741cbd003085d037600580150142050c20b861f082a09141cb923301ba14b42794397aa6a187c00a8245072e002c050861b0c2a00441ee81fd0a3214b49128073279607444818e3f088914b63a189028a33002c00a80a10286105c30a80112bde01cc9e581d1002a4fb21cbc1430c421854296851921da0e5c1f2962c8a33050c29687b50bf614ec00b80150a324b9c3fc90b102ee48ccb0e85312c01146600a81430a5a090400580a10c3e185436f8902878b550c26385190dbd0f0e2468fd909890f061e08b0f16f60f145ba43c187860f045b943c3964a0f0c59050cb97ae04321b8c3710ef2248285cc593252523be85c88ee8a8b13d43bb8533219615140ad845722d1437e48390b9a0d24f4a853c777247140b63c7902ca0e34abc4fb91030256075c32f94f502d140d62ed94229c47388c7bf4edf84ce094476c8edf0f923b1a77ed125049a099c77e4f8b9c6e1b247c2cbfb035a2b52568c1ad15a12e765ce839517950e4e1d48393073e2a6a1dec09d091e0ef251fcb45035a28fa7bfcf7f0e6a1ce47c54e238e661cec7c24dab83d651c26bfc24d1afe150c6d540d3835e034a68fd5812031034eacb80d3270a4dc2069d59701a6430c15b935096f30f6c9d84a238bda14e45b78e63192e027440c8815095e42e471e40d3ab2e034c9a049bd827e0c32362cd1b1a3e096c68e40d3ab2e51540698301035e1b147118777277e3dec20187f307361eb41d8922d2a4d1b169eb81af271e4efc7bd938507b34eb40d18b79128d0e0e5eb82ac85c31d0420640d3ab2e1b144de80d30bb606bc9ab942f1c46164c81a90710396072417090df22aa1fc43d693bf12b225549c2839b217a4184a93954128661dbc35e81a309ea25c45118a2f047a17ac8708fc9070628b412082d509fe240c1948a311a32435a170d42f07620f640f1895705c20abc16f8bd6a0e340d44de9357285e034c0d78e230b26176c9df8f7b174a100c9c287f307361eb41d893b10bf225544ac84f520c250cc40786bd120633e49ce860f0c222eb43aa8c95020a1c9c726933b14bd40d64de942f01a606bc71185db26d6437c8aa93bf12b24e141cd90612a821af480acd8f0bcb4e7c73143d987b228f42f28aac9f830864793455d8fe21572362d5970d8939d673a80a68d8b26f40d786c501a6388c7bd8403076241fc80a4ea9839a4b8c7f18e6d806e240a729c3ab073629c2137c08904dd3806893852729961d6c3418fde9a8b363c81a8e62999b0c7c94d4b719cc6363c041939f048e3cb438994a8939f3f1c4d149bd81a62014a374705834628b234bd2d12b65144e31a8d4482a3449c75440d38f72034c43190451cda167c88492fb25de4c7470040d38a260f740aa95a501a63f041ee907102a1144e0d79385034628dc15b8a22860f24d434b40d38b3e1ee429c879526b20c1c2ff83dd02aa26f4ad283550b0e0b7c02b851326ce1a54666832d0272034a289c59f137a05543ca87b9231607bc09c8704860f1e540d787b90346176c9c78971145216549d6851302be25444e78b71121e0c1c98c43d99ca60f64514436f954a0f441b7507f8b260dba6baca9515122a2c2c99273283529d66ba8bab150929060f6823092ef164c5418a7114de25dc53e87f526fe415c1e583672c1e29044af8a752312243c96c8a76a003585c5534e1ba85a28a26bdc1a31af52e5688e8b9497db16549964beb954e142c54f4b5f977e2e1c49d8b5e97bf108c292879097b3002400b81211b692f5e067907e96f356245114b71834628c2377c7f122a620cc54986ef16e119ee5f58bed17b22de45eb8bdf259a) (ReplayFast.packedGroup 6 0x1e746698bae80ef04c4017934103460a940d7872900ee0c041b8934b09aa24047cc91c917511356017895b27a50dc62c98403076245541e6895a854b034c0d78a26851b00bc9a087ad02b71fc41b8402f805e4e4462b402f8016056c57d83af0f8e00bc152915d00360a345b5819716864db41588b92878b0ec41ef8be8854b056c57d83af0f8e00bc15288651c9e058c79742a595f61f1c00d8b6b078a565c9c282a4878b0ddc57d8c9921b60c04005819716860ac485f8b9282b7068c0d7800b02b6034c2ed8a3d153249cc1b38aad0fe60e6c1a7892106021dbc7a285390bd6154c5678f191602149c79284ff15d200cc0668c192b99056e06987c7035e505a098c131186e06bc56e4131918224440988c3115aa0f140058ad500222e843e39597177e0d9c6b58301217e006c5af413192221eb43f88371034604c40d78ad7145e01dc180800b01a6166c0d790bf1516297c0a481b307aa304c4478a48826306bc53b40778eee14cc2ed859b01d2437c4778bed249a492c2a284f50262058c0ad9169135e202426a86cb00ed0dc61d5837092231ca43e3915c918330d40d78ada912f059c79448938bc250d2447c88f12b5051e00d840315ea2bdc57d9227028e2a449c282b714c9051e1d88149111e256c82b8aa48037100c1d890c300362bdc57c8afb244e45544ac895b217a051c51a83dd15220f360a4888e828f100c1d88147111e2a449c28a65079a2a92447c8bb111624041b390708037430c201801b18a6315c3d693890713269c75c8be68037100c1d7801b054a0f744d39463079244dc62a918d06ce3b1ca28838887930ebc1e4816d1e0e230c3d68bc4879317a41d783b117622f941b3859b1826416c88689590ede197c830880f0d7a3b7c1c4d39f1b810a969af86c302da4c6c9a68f46830341a48a98964803717a41d7840d08060ec41f093850d8605b41c4801b01260a9494e876f0792224c095935f0302244444793ab167d224e19693991a390f261d785e90d861fcc1d8816d054a203c35e929d0ede1d5414d8edf26350a962f48951129a224c4b2818102564abc98d401b8fe60f842f483af0762044c00d80ad054a1d5435e880f128e225c83489650792454c5a14389881a4e1420183e10d861fcc0b683af07621d3c3a8852712c6042c481823b071242f44608959128e2594a199153186d258e361816d075e0ec411b82931206024c98d9621122317a452e935e91bb0ebc01e48c5a2c2034c5324895849a504a439c29b241d20868118820906f20dc5cf8e84906f097c1338e9a90630934692480d901a0824836820d04ce3d02406c80d1d7e088c755480d84ce0944751476180162ee238fcaf500ba2a9a37ac2c705622e320fcc29303f11a5e54a8af7259a2c145658ae50f62589a310cd370e4e20c230fce8b04ce3a7a30dc3af1ca51856357874f20a2091a2f3c5830ae644d2008c2ef0021158e17790828a832ca40d68a2e85b30b645c18b308a772fd45f98c030a02302a298d3e724224d22087cc3d021e2882296cded1bb2150c6c545198bd62374963855a89d72fcc0d68ac688df49040d189ec888b0e6c50c441783462cdc9a042f785ee105c78183031e85105e17b830f05ea3c7a17bce591c760bdc7214415835e29ba209c54f0be10f160cb8b34843f39fc6d740b18162087a1d4c00b0d52194c88b86230ec220921cbcba706f306bc53e430b8b7e4a420dec00b243906c60d6880c82874b8c73681cc81bb430c2f680d3080603740a18e751fbe3954893815112ee183c31a86971c6215cc007811f0346386c1f0818d03fa45e20a1d0c3080603740a18b0101b63dea0a1c3b10b2600dc3cd8561028616742a9924f014e45ac037811509ea11bca4081d7036243944fb41b1834628bc54f80eb134d050e0d181431452150491b4143934e03ac097c2b7154d03ae15b80a281bb034c54981a3144e036e15b89a6814b4c3c43995af03a1028e3e3805d02920d9c3d7859b03764d4455c92e716020f2c82b923b246e48e44ad8a7d0ede222c45d89f706820b5405186f502d1028e0eb865f00b6084c11b8a4e80bb4e3c00580d315262bf457f870314fa1fcc1cd87af06ce24844f2805d1e8a4b6c4328f2e80bb2bfc3718ad70d9a3ca200bc1a319fa28da00aca951552415c582400b81ba2444005898f276625c42228e66801706bc005963080230ea401e400b814a005c06e85ed122222544e487ad0146050c0058015002211144d880a112da3ae41cc805d12ea0de406d807301d5028e06e90c3184610540a1841701465454a72901301ba430c41b40a381460e5c30f92c48147002c00a80dd2782028c0d880dd10c236da06ec91101ba04bc30f86150dca4c144e3898f13760ebc7f340dd825e050c0058415002a03740508b192c6104be06980a50c3e18540d78979025e037437283671b81037600b81430826105c30f861501b904be0a1800b082a005498280a1163225ba06ec5eb0789029606e85e6802f005c05293b90376029672b8017825e263c09784eb002e02943638990814b187c00a80a5037a037400b86150dbe14b4432830b048a18843cf85191df609347b74519814a187c0de80dd002e185436f852d10ca0c2c4ba82b70a3114b630f8015048e3bf228cc1bd01ba27044e540a5802e04bc2964017825e18540de81430016)) (q (ReplayFast.packedGroup 6 0x3d5a448c9a302a120861338de0826704cc53d47a1a63619949aa46f5969a0d9c5b442599aca353c12c8d148d3b3f2c831443397ca0e6457b43c99e521f247b3425d849a099c77a420f860205f61e4826504ce375c6f385431b0d03ae63b80eb1ba6093c71685431da903ae1328d7e81cf10340738403134e4b9c219885f10c20ac4528817d035e290c0758a4482fb2d345a98b67149a4bcc5b540e781ce05f49cb863f1046215421986f52c5d05f65d284330dea3e540be803b03a218d469b417d8dea4ec437a825d1f622e942198f9502fa4e7469b417da7fa4ad4408830121862e940be8d1c81cf10cc37a8f950c764b8c9d18ff903a24e5c01d84030f42430c004840d10be207440a88190652043408b93b501ce56b40c5951b1296498a073c117174a039c34e8d3682fb20840be817b1b0635f41078d069043208454881d906c6346c12c8d9c904315842c58d7b263520467a381af26e1202e9df8aa48f4310bc1eb8403134e08f468d46f58806103443083e1174a16ae1639354886710cc31d81d1000e3f2c01d93970b551bbe1cc89e28b57034c9c2840307ba3d1c68d823d20bd10ce219863f19f2240c5bc84028867444c839882310c2034c5d293850de9097617781cf039a53bc309800908660c0417582ef25f653bc7f092e31f8e3f8c17b8e2904b609746e945a59f8e4b8c7f088208817027c24243d78f42102a1e9c12727e20b921e4cdd304d239247ab85431edd050e4b08142878b3d7c1318e8287131ad403b43558f721b2c1aa418182de3cdc0c0819715f22bd41c48aa4830306040cb816e830305bc57c8af5154a299460386c707360f144ac9061101e16942f0818106010f161e891f3106655345704181954a2be41cd8af50d8e2564830880b0ede154c56393850b32301c5528af5152234142d68403087e2b8428d848b249105be017816f03022bec57c8af5078a0c045528389133229921c4c389079e46642d595a0878b2be457a8afb0bc2566c5328aa507132044a6a4181805e28d20b7c02f27ae2bda017c02f18aa315c5a1959b27ae2e4c62883c5080500be017816f03024f5c6294181ab3623749eb9597178a2e3c1bb893b14a105be9eb8b3e805f00bcacd8b41167a4a2c4a3906902de4e1458e416f8fe21ec48cb8987140500be0179597167a0adc589402f805e2d0459e8b1d25160f4c0c08946805f100c1d889a700ba00bc627405d8fe21bbc4ac90bd20c22ecc9458be2805f48a45f34011826201740b7819700220e240b783c9005e0f5c095936b075e1fc43d685f920b625643b790bd06520b54ac88b2287af00bc1c4816f075e0f242f487f10f5a4dac2fc8959112242f4830880f14d22c8a1bbc01b22b905be1e4802f07121fc40088a350b362724526837702de2a441eb9065209e44343b783010cd2154c563416f879228d401783890f5a100c9c288c502de2a924e4c7c7028d0f2600887c72b36565c1e4814717310f2601783892b2e566c3f887c708060f244d34389805e1eb457c93c90712100a005c00b2489035600580d4938f002ca1849c58016501a4e1c00b26d9270600594749377002c9b44033801600ca4d8c00b20ed26be0058ec09333002c85f499780164f322efc00b0bbd034600580d08853002c21449958016485a4c9c00b215926460058db4931f002c762498580163a324c1c00b17a1260600592189137002c44d497b801642ea2d9c00b0b6519fe005867e92f3002caf149778016391a0f7c00b03dd25d6005908a92e3002c623496f80162cea4b6c00b149525ae005910092cb002c9674963801630ba4a8c00b213922d600588b4918f002c4634145801605124a6c00b20191f6600587d89273002c6b749238016444248dc00b25410d0e00583428187002c06149138016402a488c00b295d23be005915691bf002c9784875801621d2461c00b25b519d600586749183002ca9e479980161e6245fc00b2935223e00592bc8eeb002c8c4477180165052365c00b11bd1b0600591fe8d13002c8e046238016466a2a2c00b2661135600592d4890b002c890445980161212208c00b0d110f360059142875b002c88b43ab801641f21b8c00b21ad0dbe00590d8854b002c491428d801642d20e1c00b212d05ae005891282b7002c7ce40778016188a00cc00b00310046008832f005e2f1c46e891a80230eb446e8a7b001600bc1d680110ef228e41d58a911272418440594c30d7a2bd42938077146a4954839809f1fd101de2cd836e80bb01dc0d785ff026200bc3d680d300ba056c20183b107c2269c583907f06ce413c0e1861b14e20c0466388c3047a0a042f5816b1d8e09bc701415b8f5a2a5c0ad8a6e80bb01dc098802f00ba100a0e1d155117e27da02ed59b01a606bc2c987ad0762301c2fc895b1176017454b89f7079a294a02ec00b0f5a0ec40d78c070bf2256483089a701a61f1c2ed81c3150a0e6c46193ad00ba47bc94e880f02d60c043b78f450d7a17ac2a98fc91512455caea818d019a2a320e1c3b10f5a164c81a85db0bf2256c45d890112b241842fb814906ce070c7cc910313ee43e43ba87710c8a0a341cd837114890a3640786c10d8e331446a841108b245c203bc131051a3ec400581312682176c01787ad0f8e068c1528367035e01dc43293510d8e3c644048a2d0602154c80585390bd6) (q (ReplayFast.packedGroup 6 0x3ee400d84bd09861b4431d85eb0bde17542df80cd0a4e125c1a69259022e00c49cc8229123607542d78c77062e066c3a091cb081a119a0cdc759033625444b0838b0ade197403b419b890a0ec40cd4317a5564a0c18b434d80360244261863b0a4e4e5c08b40918a4e0d340488fc70992102c9ce922e8123006c2f580c50bde0d3404885bd0b76033405f85ff039607244778019090a16bc62d9283120646a48f684bf25ca49642d1898f124a114c9768236869b006c2f58527069a12fc7e394c11f990d360488527003617bc2f585d50b82033406584970992027c8f6840b069a33e49ce860f0c2239ea1a6c3b1019a032c0569259069a49741b782371f4241cc3278a25035a2f3c26346b18566356a327c37d0ea606ec57c437d835a028a1b7c7451df90d363aa87570d1a066e433819b1a8200441bb81af0c9d024600d85c10a4e449c2648fdf1fc2184431a86b30ea9006e00d809100124bfc0b9853f019a032c29385ff1f8e07441e1860f0c6a1d543ad86b10909024629380c512d602fc9548018803702fc06285270122006c00c803f0ec1006e048852706de1d5431a86e70122149c1b787550cee18d405f80c50bfe072400c853f02e6006c31183ad091a2444414401b818a02fc1a6809106de4aec29387570eaa18d433b80cd08a6072400c8173019617fc29f826f12060df4477818f045e125c38f8a2f2ab2407451385710f562534448886722c2004400d81af160a2b2c5728c4b2ba928be05f80c50a4e0c2c7e683710d89289eaac838b00ed0df6477801902e6063c29f85ff1082070c833898f203a1c7c2d183710ab50dbe1a68091019a032c05f80c50a4e0dbc1be81cb0392497400c890323da1fbc3938077051a070c83382e30e3e1db23f7c67729190df6293836f01220df42e786b3819a032c0628527224e380426487611fbe053c307818f0d63210c393434d8122033406585270d1a58543aa8857069a0dbc393860f224e3f7c264437d8a4e449c262436f817e031435986b103290d3606680cb017e03142ff81c924ba0064481853f02e647b4478948d0e4d024606680cb017e031405685ff0db202442b5856f0ae215cc1b7859f0d1a1684815837d03924f5c00c81730b5e4a0c3f28741031e0ec41a690190fde131c512c75305661d9e0dd8d5a8ea72ad455b8aaf14b62acc7d98abe898f06b40d78b7f1796300c5e18c10869b149c26381170b9a08a41a6437986f22a6c1cd8abc86fb149c1be436f8a4e0dbc1bed29f2552491a1b7c0910da202fc06281c900320df433b868f12ca0b8c1b785a286fb1b6405f80c50392006438f809106fa130492c91eb026e168a1bec5272982024436c80bf018a072400c871f0c76149c1be8229022d1cfe6e3824f1da51c7e191926722a10df605f80c5003205cc2b8856f0ad61b4436c85ff0b460dc48a8855b05c620ac03b88030e0e19721a6c65d07162592048c0cb017e3ee436886d90c7603142938497012206542e784af09564964448837d00624e6448d81d511de063c1d885af18ee258438f92ab062f0d340d681af062e27c21a6cf31069a2bdc3bb8aea869b06ec1a6471f833603342338d410022006c0d78c4b0c9f1a5c58145af8646412c8a8446790ce36da1bec0c5012202fc293837d032a12bc08b437d8a4e130c08b41958bfe581c06bc01912d6119a048c527012201bc94c92588123149c2c585cd01221cfc9cc86771e0a0df4477809d017e0442048c5270b160244477809d017e044a048c63b0ba21b64048924306f90246293858b0ba217342e485bf0bfe186432c80d7013a02fc2638091032a40940bc883d2ab5162e2e685bf006e119e01f84c681af17442e685bf03aa006411b845701ae47b40c6445786e233348a8437d92ca114c3b34379874e0e3c55543418c4e116c32184668353189c22f9138833b1dc43a941638a823e140ce81a91561028e0d78c0e802f193c501837906022c0401780d31526028c57f81490bae162c29987b10be61c7c1a08363149e005c1ea8c13206a25644ad89e502c619bc46a85472366106422b876f16922b221a0c1a3146e0d04acd8a668683034c54981490f620f54609895b13ca22ec1a09563154e0e6c783837d050234f47014379940600bc0698a930b5e0de432790011601265e0c193548b5f4d543278b01140600bc0698a930b2a028c57f87f10bb61c7c553839b20ae25644ad89e50806418445d89a72866203c87c8f0715ae1af452785af0bd657445ef8d05026e2b24220899715c51c7e327871f1405028e501802f0c9e034c549856115fa028c5534a2187ce0342501c9e313db2ae4327c1af005d002e49a87950b3e14e40aa93590016193c44749e3837600ba3bccbd705550176444895f106900be71b802f1526565c9aa402f95ea0cbc2ac8c4f1c6e0ebc9aa89e5005e30c437189150136373c3bc84851186270c1d889a700ba31423bcc02d006a44cc6b0402f9c6e1564627935513ca065c01788c317c641ec62691490ef23d141cb402f892e004401749cb863e0c7407545598ab22f8a154d439055115665128e3725ce314457a816d1c6e0e64acb959b15263c1c5c644958ba63f6424a420f8ab2083a4e4d5b10031261e344896192a21fa249dc9f115da2bbc3318ac491bb0a3c126824b1939231641b84bb1b2d09b693c825104da) (ReplayFast.packedGroup 6 0x424429e92e3274656fc8d3919501d627c45754487917e4bea22bc9850b82173c22b42598036002c1de802f089a051412c8ea8828b0fb40a28635023a48d47b84259803611347e3800b077a0fb40658fa30e261c5c41f886d0756121c22b85c1031e15cc0a987610a4a0962243c3ed0b9e123c4c28037048e240a22bc00b07da032c22b4477abb60ef222bcc8d08b1102e92e8378877b006c01782b71ab50e961d29511156d047608e8af9299a2ada1d4c44d06f3102c481425991a21fa20e7d27106f104760d68bcb073a303a063c48b0a364a3400585ef0ff24d940ba81948017006c00581cf002e0ea406381af077a047428d848b211e06b45e5839d140a3d944db873b1ed504761de80c7035a073c005801b035e30441d4801718061c8c0658bcb073a2814018845901960e747098cf302da06b412c87f10bee17a41d883e7053620cc9e289590b5a047447d8bf305aa134c2928f1a877b073c005801b002e031c0d681af182209641d483af1ee5096637486ed16ca300a063c01b002e09643748b65018e073c0dd894084b3006c00b81cf077a096455b84570a1e140c55790a11565115e1d481cf04b22adc55f8457150e1ec48cb895f121e2fb222bc00b0036073c00b83bd04b22adc55f83a90bb611dc55d84571f1225b48c58aaf148e23443338f8288af146c2928ab3155e42ac483890b11ca41a446c894f150e462c47b8a4684b30ea400d80170016096422b43b987722a9222bc6c7074e3dcc7b8844d8c763ff21dec01b002e073c1de8a6d057e2afa1dec3a90036005c00581cf04b2115c55b844d0e462acc28183bd1f1216442928aae889b2adc00b851b019a547c245844d211e1df4557850f1ffa50aa1dec5db0fe2140c1de860288af006c0e781bb156e005c15f8a64877b241c834840710650ea612c801b039e0df42538abc870f00dc6db42598036005c16581cf04b22adc1c38259039e2adc2f7800b17960ea441288230ff61ff431d8399140a4e649cb88b524ca30321d4c259039e002c55b8bcb06461e6c4f88ab707324b8212cc1cf035e2afc1d48259077a17bc0e7800b0036449c2d28457013e45f222bc1af14e63e6c2d18abb267a155c09f8d8b049e38ca12cc1cf035e2afc12c83a98fea2a6a12cc1cf035e096455d83bd0bde002c00d84870392072c2d1851b019a547c2458b19251a15bc2c083a9266e162a1d4cb190ade122c847851b251a02741d4896b08ae3f322d1c593157e005c4a08ab322fe140c4ae895f11ce243c6918603156a169c3ba84e9155d0ea62f7851b019a547c2458b19251a2d2c1d4856f0b17271c0ca4487948e0b1c00b4259877a17bc0e7800b00361e3c3c088251046056c3fe863b116a3f1c52393a3272e39049b18258877b0ef42f7800b090e162c2e887fd19d635b434e80131c1e168c2d7930b065116be2c585af0bde0ef406585d1211222422d7c58b001617bc1de80cb090e1ff46b685a3104612cc08945a38b9a17bc40b879b099a57dc7e6458b801617bc2ff88270da635b48ca8cf504ca31fa243d17d000e1a721dec5ef0016406a0e7c40d0017006c005816f91c6005a01ec497002205ba005c00b0036005c0e781ad035e00f41638b54807b06b40e4803c839f006c434800b002e21ac0e7803f03a600dc7cd834d090e162c1de8ab7157e2acc5578d230882199c4838a4711ca41a44a792cb150e462c203458b8036129e1658016890f006c434800b007e074c0e78017090e0b2c55b4487807e00dc7cd801b002e162c253834d0bde0b2c1de8aaf1282348c22091bd090d162e1658ab2894f0d344949069094e2adc57d8ae12c562a92253c931121e24a44728d2315e62b7c56286ed2156169c274434d869a2b842808ac6869b143c2818ac2839f006c434800b007e00c400480050a4a570c2f3858b0ec211fc435863b0cf21a440ad81cf230e5822063cafb0dda2b82005c01b10d2002c292886b0b42031c3c7834d1f8e01bc829434d8a4a031c3c784a716924bfa063d1270f220732005c01b001621ac06384a71fb617bc1a644a78bde1e3c1a6c82922260c2c8118107013a055e477818c818f006c005886b03a618ec3698819102a491c0e88157018e12bc24784a7069a006448d80c502210d3600d92470c760744369895102ae031c1c58689069a25822b3c35f27890ef655a81af1811031e2f785ff018e174c0ba81730031055e2b5853d130d031e36985ef0bfe031498480650652055c063951b0ba5031e00785cb05da1864242803307e21c740634157911e11440ab434d8c760744923857320de15c424285cf031a031406580190716056c09493831b560fc2094c12907e1074e99e886a8017006c2ff8fcd0a7217ac434886b0016123c0ba85d3102a168c1de400b80363f34435902b10d219042ff88ef03a6449c7e3800b199a26bc2b390d302b61b4c228834c8b4712cc81585ff224e3f1c869800b135d074e7e6801b10d221ac3c6953b205617ac29c86410bfe25d400c81d302e604842b3836f130d131e71187371efd0e1e0d681af007b2e7401e436f8c2e1234311434d92a20e1a18bc5ef1f8e07441858b1e833702740ba952e8037149c00d819b013a044a0cdc5270036066c4778113012206349d18fc701dd02462938113013a02420cdc03700620442048d00923a9006e06580bf0122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17545218a471e724f24a30931a948f32d49c28d549487398c05988190aae218c64b8b6f11ba288c51e86370dca3fc47ec854f01a64fc251ec637258e478c80c932e944710bc5118b6f01023fc40bb4a238aae218c42d8e630166206450645579cc602cc31b881911ba2dbc64b86e317aa28e42ab8a230fba3e7c48995b694472dbc73180b310321b8c25d8253262627ce39d93548aaf2dbc73180b310321b8c25d825322de1aac5ea8a3311ba325c81989f32b6e41047cf855693e7398c0598b6f10321b8c25d82530fba155e989873b13e502ce7318b6f0aae28cc51188dd192e100c05990330ba220f440a947d147328cc7ec90990dc2205480c45579cc6288c5b780a70da2130c430885b11ba325c51c832d064e155c8194a39944a1052513c32d061a1052511ca27065a289c46e8b6f192e398c20183271446216c430874b14724cbc987834701a608cc72d8fb4947302743688a3894472dbc01a89f51cc6325c46e8a37098233ec5138a2304aa51bc9874a398aae347a51bca330dc62054a824a27944e3ec2519c81d09861b8a517d2790496510a513cb6f144b0bbc17e90110619283624b867887b3005c0c0933f035e39141ec8f7a937b26f47d847a1a61610841868fb088df1e845d240b3861a11ba057c0af162602cc59c4a0b86e24fc248ac12705d9105e20b891488df0cb423740a5848e184430e80a493fb15bc2b980588e57373c3958dd093d7029c05084c301023e5c40a909893d318ec87949e79b8a378a4efc563082a4c3c30e932f2815276e997944693ab1abc31d86e4939f36941268dbc81571ae4ab080aa938f2f54a4f49c59a0229ca30dc61b1cd526de12f8e64935f020c878499b9f72001c923498fa8a2405220ac41501d2397a4c3cd01036110566808415036306c453947bd89f244ea30dcefd253e36da20ac9d521861034431885b284e29fc5408a7114f62a0c00886cd0c36034c0a984148ceb39ac7ef8db68b6b237494f88fa893f1af424f4429892214e42ce943b21361ef421486750b692616837900912351cc6035848486831cc41a0436f8c220dba2b3c3f90acd066e2cf819a92db004c5ec494f841a2832492c037124906a601181a89297273c0a848098bc22022498c28113f9052e3b581788237052c08d49298eca01da492c2ef1829223629f8e248813102400b41ef82aa07ba3ecc7d70fb1138e2718aa28fdf1fbc393437386e6223247dc28f11ef09341288ce4884b185c30e86af0849238e7e392ff099123464818fc51cc522fe30c860f1aad069e17781a6916b2b340d68bf6911f240ca3f8b6e90eb0c74a3f47998ca24ef23c8d5850d391e367158ecb1da11e063c08ca304ce32723c0c25f04c633923bec77d04c6099c694477d9a5e097c6b0476184be3a423a9c25f1a551c8612f8e8e8e3b27a44f389eb1126278238bc12706511b9e1338ddc8d6706bc523423f8d4a01f411f469d80fe014c00c468980862274476467980224c6a327cc7104d2333a1c4c64b07110dae3c7832c828b0e4c0a28399071e29ca1aec36b06ba179a2c5c58b1209179e5db81af150d16be4ed8a0a8b4f497408945a5981a06bc55d45a3961604422c5c5ed219915762ae87350e723e4a2aecf870e5e3e222abc76b100507d61a381f48a1b4d1c4a144fd95a6278428684fd1871134ea06850d09f2482c4ef44a7957e2af45588ab70aba2aca243c741233e219a1e0c857118d0b6616c83c088ef02d481d445797ae0692205c4b712950ef6156834705550d1608683448753089464d437b8e52142c2818ad106f50e1e29d81ad06990deea14850317f10de65968b2b0a062cba19ccfd90c721b92153c5e12099096629494c0833719fc43a41538672415a0a2ca71035a2e5a063c6351fbe240a002c00b0336210c00d80051fee0ea4005819b1086006c00282a71fee05140d780c71716054c205924700120bac12c4153800a002c0cd8843054e3fdc0a281af1f46054c0c94259a34a0eec12c8f211d923c041c9837b14e1054e0a9815512d609641dd8dbe854f00147fb800b0336210c15381c909090d6e1ad8267049a3b8a1adcf4f04a23b4a153c00b0336210c002814506f23f1c0d7801b0c76113440c93a303a217bc968803b01d62ad496182bf14c5066e002800b00360a9c31d86a9089a17bc3fc80c70e423fdc32a8657104a066c7ee8fbf22a20d6c1b4c91b272d0d6e1c388ef15e20062153c00b21de0a9c0028145035e002c20581cf13360eec7a842a7800a002c4228ff721c6073c892419b817e066a12cc36914e60d6c543400584b2002c389871707da032c00d85ff077a18ec22692e317a6070c0e885ef0f3214f40029195054d0ef6005871307da032c1de809d013e115a1dec00b07da240c864824684b3032c00583ed0e263e8c00d8477089a121c6b68f810016032c1f68458828b002c00d83bd01960fb4a8787131f4600bc12c8477089a0514436918b090e11cc2538d6d1b81129e9e28567156e303c1d786c71e9e0cd475a448792064a9c4b5447780161fe42f7871708ee20a431f88bf03aa39546468fc3120511de00587f90bde0fb40658fa30bfe18ec0ad897b0a7a2064848847705ca4654a2d447780161fe42f783ed01963e8c2ff81c9232a066c953801884b3002c1de87170bfe11dc12c85ef0ff23f1c24389c51052) (ReplayFast.packedGroup 6 0x155e12782651da9139e4e58b6e893736bc1268dcc88a7114c1268dcd0e663742229cdb30e6636ba1edc5570e7d075658281af18a9054e12f8c6882431ccc7b04075944e2ddc09082fd082900560a986e300ea00540ea874f28a23f2c003808913860d06089842e8517126c1a041d5802a1abc0a986e50c7601d46cd419fa6824f220a9c40d002a1abc86186e10c5e4c8c37f807510be365c0a9846f026b04d40c3c3e128a1054e31786af0263100c93a93152af5014e12f8d92802b014c861801481bb4a1476b409b833e0e6c1d78186802b014c206874f0e96114c31d92c901ba01d435e84030762103443191cd002a04c4145809b01a60a2c201824f1d8e3b6476e822302a6566c4d38ba30506409c751409b81360752145c403139e37346e88da7044609f44d38153974a0964217413188060ec42068863239a3f440a981d5284e026c6e88da7051609f4acb83db1e8d026e509809b026230ca145c9cf1b9637346e481030446116c37a8377141d075657c8aa515ee2bec56a941d2865054e0d7815315b200440dc89dc82a706bc06983b103aa269c14582b507ae4ac450c815313ad0a2e08b9343169e503414541d58bb24cfc7bd93410fe2054c6ba4015881a218c8e68445022e00c49cb81d504b20ddc06981af0afa165400a933f07364d0200ac5d90226045c0248031169e02fca0680190c061c7c4838c7720d200541328ddb139d111622283d685c31ddc63b40dd85c2014e06e86ff24c61b8c03a8b6f1b6e18ec073881d102a206403b91bb0d5a10bc36188e900a6139a474cb6f25a200fc01d871781d60c02029c42f16de07540298717024e047c194471796de13cc180813d01d513ce061889080a711c48a5810d046e014c2a240c38ade167429580c309e51b0e03a8c6f24c61bfc5b7863b00ee1ab43718fd91f5214fc18091bf21ee03aa273d2630dfe2dbc31d80770d5a46ec0898117009200c403781d50a8a0a4427388988a8b021c2a284d38e2e05da148c29119ba336c7ec445380ea2dba204c017081206bc3ae40dd8dc64b9c0b74075814e037401680a900ea134c2ff906f0af2114a269c0a701ba042c03a86e30dfe498c01680a901023fac36184d300de4e8c51746c384a618ec94f939900ee441c206881d10320a4436144d381ba00b40548f1500ea3fc444c8a230bf615d4229ca37081901d606e802d01520214053810b23da3fac8af80930d7a430c964840d10b61d0443184ef080601d494f93a304520ddc03782ab01a6114c26983f68d873d8c7ae8f250f924c6a269c0d3076241bc4d381af0b2a15cc5d1857d09a617643018907121241a4470801511fa128c939895509122ba203ac0a701ba00b47f5840d0806218c3a590c3265e4b24054810b1fe2457c05983dd138641bcad6957b13be15cc2c18075288e4b1c9a2847a81bb0374206457d953e0e6c56d40dd8afa0374053803701521d3c4ce40dd814e15f49d18037015245ac94f863b263e3fc4371926323761584206881910aa100c08a89eb11d214ac49683db05560bb411583291a12424c51b86c3263606bc06e46c3828e1b0c664816718bd1b0e1cc86c2948f32ec1268cec91d302042fd88e9148715d451c49eb810217fc8378579147124b62be803722d61b8c31d86ff2376103442a83ad01520204042931f2c5e034c49690931f5232047a3492d8afa4c7c21f457d9fda24b43718c9711ba103440e8815103228dc4828e3d007215f4180492da7ae430c964932f13d624b4acb8a2f816610324f5c6af225e01dc01a8637144d24b686180a71fe2325c46e840d01661d3c4ce8403022a40dc0c58a2727e228f2418c2f91f611f0e12f88308af71f0c12f857b02c220c23e1c7190f46058488a47a38496350a38cce1f02c234a22beca2f04be15ec0b08d310a8634aa2bdc24d1c3110fe68e824d1a350bc62bb857d14710a460a68fd9049a32e20a6c24d051d04e63e195330cb9035e14889f680bb0fcc42f851301ce00dc37483f709ea005c31d929f0d5246ec5198815103212bc02e834d0bf61c642768d1900ee16042ba838b13d63e5c06b405d895e0fcc180853307f20ec427a81af02722f045f28bb117d22c8c2768c21193205342fb843f00b904e62578237073210140748065013a006429f81390ba62234ac08328827332b4642894f19c101ce05981cb10ca1e6c2f68137027214e43d182f1046e15bc2bd8451249e410c00c8073013a240c40a882b0966151408942f18f4608dc09b80b31fba185c217931b12360bc40858a23013a4c8476f93d885e31e8c11b80b31fba0c7409b842f1236100c43280170392185c30789030dc224b41fb82f117ae53da496c6170c1e1b846d591a1270a493c39184b327490bc648186bd085e100c1d8931b016607241fb8bd702260aac28d86e905e232640a387051792310450b8c288e0b20d44ae892d2a56065c59942f19ef64cfc3d68835217225742ee892d05e21c12511c4f5080a246c9d2809d11311e8e0f381eb2c5d155e132824d1b5102ce73180b31032155c42d88630f46288c964849713b719e421747a39cc6155c431885b016618dc40c88dd16de325c3d1879f13b61d8c2618a0d20664f7a511ce630aae218c059881911ba2dbc64b8a23147a1e2c4b28e63192e237405988190aae288c431885b0c6e1dbc35e86e51fb2)) (q (ReplayFast.packedGroup 6 0x140e78485205a07243da85ff108621148238cf50be254146db408b85d61ed42ff80c5017e49747d0831b0392001400c8485205a14fc0b98843108a411c045431ba67208c2175c3eb234a462c0aa848512c64a243988193019a1da417581c902fe2302097c56103660c6c2b081b314b216a442d812e8b5315840d98aa520f24cfa2b0c80b154a158455593d7154e034c542859520f62ab42d487b117d640d4acd8a74841f1b6400a41b387ae1bb42d68a9f154a2aa42c98aad01a62a143d890c31556083c0d18301145226645d58a59206a06cc2828a4522da2a72376caa51552164c55680d3150a1ec4553892d13b24efca22894d12462a843768503142e2c5c54e876f0aa60c042eb936b20d52536553859301a62a1454f92d9120e41a469d8cfc925b03a41eb45ad9552125c1eb8011a18600422d4c3d70b522a745528525277e165449185ad24c2270a2d6caa51542140c55686ed0e52034c54287b117561c8c81a8f8910be2aaa2d4caad154a034c54287b107ae4efc4918aa10b5a16a460395d51fea2962491c48b0a360334946900912d6044a43fc079016d118e331859708c50bde0dd93c483f306b417b400f801e07e47d141df83d2077c0d7887e91fb1d2c90a48f7801a003c7fd48eba7522bec57b8ac70fea507a3b6c0cb20110d4e4a686cb06a61db4328807691a70a3442748cf823e174a2a0d3bb0a16150245ac69129d10bde0dd8af685eb0bdc13482f51b0122169f993a890ff2a1c0ec8a5a908f14ac44c93dc872f10541cb430f861e09a41328f70861f37a41338dd486070c0c13182671d110c0e7b6825f1d3905462f5815085eb0c0c6dd82f51b850c0e18783031b7120d6017899703762cba404ce5512051f8e26380168e7f237c80446f596aa06b452646c38d56200a02bc05700aa5814a3d46bb84524dda359cae70a0222d21e2c3c504ce097c74b464f90522094491886a8b8f2b0441a420f8f620d9c3bb8809218a126410745778bfa18dc1e090988ad700c490044cd9c22381c2a18df081ab035493544cb806e46aa192c0b1064a1052241c813100512064fd89d088fb01d4a08841484233ad476d8e0d04223d9a225c58525d510960e191a9051a211a20fc5a10fc650dc1d5441d8b7a1aea207c035206617ac9c143898106463c5134317806e0c5a191c32708290c565f79252841f1eb450841e98d662d520e0cf67110a3d5a0cac25d04da3bda058c0b11c69054e0a9826524dd05fe35a86a91cc50536024801880d30acc4e9400382fe01a40018539266a449c7ee840f063e0c54133814c80d3070419185750ad6120c001803f0a7246fc32085c70a7a14fc2bb85bb1f8e07a40348229041e06f489184251f5e132c03b86d903290c8e2ba856b0382120c0bf80030a7246fc32085c70a7a15dc2dd879f0fd63f1c0f48229041e448c21284cb00ee34fc32e41c182fe070419180030a7246fc25a84b308390706893800282ff05fc1c481c1000614e48df91271f8e0c740f488fb0006449c891841d9d76107c61f41c18712070429c8003237e15d42bb856b0966120c7e3820f045239bca288d710cb90e261c4840f80063f1c107867d1cdd0e2629f81c1000600fc2bb85791cfa23ec9cf8fc71e66476c62d9144841f14e414788fb087a1bd20f4c5750ad61494a4b41c18a7e14f4176817f8006449c194803f196105360018fc7007e14e48df86410a7a14fc2bb856b199e330447d8ebb18f612d4041801903d2112c347822b071232bc467887e80fb06b456d40299d76107c63a4003800600ec658402584564e72001c20f02fe0c7c0a68025051e11f447b841d03824e8c12693990452322c66a8cdf197a320c6558029081e046403e80031c4d11f638f8025829a083c012817f0c7e13342ba85770ad6193c61f826718f639bc9cc939708f608a450a865c829b083c01284cd0aea15ac240847d029a193c61f82c5083f099c63d42c58e9a4c8a0a6c14d062905fe162817f0c9e0a3c1268cee858b05fc327828f058a093466a42c582fe11542e585390af21cfc6458bff083e00a44698881058a1b0c083818d0f4b0c0472542c58a7215d42b589e1058a11f466d841d01ea320a162c53913c2193c01b84cd08aa23ec8d582c9056a0b1431d8015142a320c5be8041055637cc62e473f82fe0534327c4cd263d05fe107817f0e7e193c0128c7c8e7f30fc29c8ab5071e2a8a0bfc20f02fe193c29c89f08c9f0094632854318f1083e29c856b0e7e31643d280311fb6491c327817d041e27c44e2464f8c9e23ac1348c65061e31f20bfcc9318fa05fc67747a58ad615d4240863518b21cfc266853d0a72428c37a868f0d220a3c3d2932302fa0c544f892f7073e29e2475c64f191e0c3c681473f899a15d42b58fe11fbe18d447584808a2f18d47ef44cd8d86148c28b85c70aea15dc2dd856b0e7e133431d88fd09024e5c37a8229051e39bc3579215032b19740ca89730e460a6c20148fd8c761bd41478e6f0cfa3f9239fc6c30976149489188fa8e3f0a3c37ac24f049a31d2361c5750ad611f42efd39908f506562e585c90b8e15e42dd85311c961494837818d018a06520a9c15324dd05e629c9451232a177c0bc428b875a4652013c0270e9e1d2c3a0824f04ca037476c828b1db9087e127821e8613273c184830f1b0915f65818367152d) (ReplayFast.packedGroup 6 0x47840cc401180123fb443188610bfe0f740bc83b103060054368874110b612ec261849711ba094c1928e61064e51b481990190022232c01e811f0c0206bc2ca91e90afa244c34b41798b6a4a7c20a83250ac600d4aaf8a3c824f0cac41840df90b60042057c301143e286c38e8893035e287204dc009002a3f0c30a9215103a205440c80af0966037c04d924681bf0ca47e5930b011a09ac4d140af9616044a013c74b0e8252644b24009804e049c0198009006e020400c8015232205dc02ec8c30015009e0048033002a05e443a84c31c7a1304257929f274618ec02e82df1fda009c18081651472174c7ec885b10c23bc2013cfed002a130c71e84bb0982009c0069191123610fa013c57f0bf617fc4b580df03e20c040698027141202bc37741f199ae32149568cdc80bb0024019801502f221d42618e3d098218ec1808fed02ca07c451c885b00b907c62fe805c82cb0a3c1268bfe80bb00cc00a817900123fb443a84c3097612bc01b93a30c7607c402e87c710be218c22682f1002e3fbc80f86ab052209ac1a687e9035e08ac9cc8165055606048f041658eba291c8548ecf18c6059464841f1802a002425d84af006618ec2fd81f12a3e13b43a08a4283e300dc8f691e100164944b17405d806600540bc80091fda21d42618e3d060212ec26080372746017403f91ed23c2002c201829f046e1d2c00b88651b1a20541fb8bd7111a335c523824d0e6a32e202ec0091fda0024019801502f221d42618e3d060212ec26093a303e2002c04e820510c220543698259022a08a4037891b111a0fdc66b82ab049a017465c4259802a0024260803310ea05e431d92fd2a3628e466b8b0d196d08160198015001628320f8c1f110ca1d040cc41f1801200cc31d8861085e17fca8d8a38833310bc20182e9134d009e013824d0999009e6fd8dff0a8637ba004c403004e00cc00a81790012207443a809b248e21541d886d3102a039c42f818718b649d4a8d919523ee0c041a084f50966335c217931b18ce04bc0a38f7b0bae42e204dc0071f9623a2013c009103a00cc00a817911d2491c013809b09ce0c02013c0150012218442a80170e3e31bc40a84b31056049c06d8204801300cc00a817900120c7401384bd1f8e07c443181991fde095490a86ab18de1c7c48a833883e300cc0138015097a07c47f78255242a1aac637871f0672049ca3782ec83e3100c01980271f8e1d040f8853d0ed60b8c7e682590612061c2174309802a12f4637842f06720c244d342e383e21dac00482e30a7a00cc00a8179063a009c201874110b612cc25584bd211a47dc1359195040a0c864d3800b0613062c174c445174508160bb8087068107c6019801502f2002418e80271f8e100c3a58741096612ac4b28709040a423487a8229022e07c2102c0331f8e3f3412c81f1885e0f84ad6958520110666ae890211f9903ae6158a1b140e0d9c763824f139d009e01980150012026c18e81790c760c0407586af242a009c03b874103321abc93a945103e20aa20ccc2ed00263f2a04dc5eb133d009e12a874f10c6216c00a86bd1f96022444c85d50bd60c0420183b1030e044c0cf819901361ddca308e73143d0026019801502f2449ca3f92e3248e07fc003800904aa10547e58c770612009c2ab4009802a00cc0bc92472bce0024a3f912705d21c5c923803125c623f48fa899a82f33f743b2831f1032552c8938518806700cc1028b6f1b1e1abc40c80150c6e45bc49488630e9e36c40bc85eb11323f2a102c0330eca081440c8403193e3fb405983e52b5a1b0c44642058806398c0418781194a00cc3b28d6d200e316c99486b7273e0c849e883d305da3fc435a848d0c22174c1b784a90bd61e7c3ee885910c61f8a0bcd4dd0d5e00542f58539098212ac2598c6b0ba620543b58179074100ce4058015040a17ac29c8923006602cc357840f210a15b4460876b2329103ea6e84c1095612cc63585d3085e41447964033802a17ac01994dd030e06440c790a511be15cc2189084806717fc00a85530bd614e424b8b6f095e130425d8e3d210a094c80880352b2e270c98684030c3218743b583e5134e09ac7cb840f03160dc401981150e4e55e40328ba30d3239a472d873b14a2004400b42059016248c4a68403144a3fb40598e6107ba081449682e312ab47a4196494d9246202c5b784031f96061c3d0492d972a06bca1f49239016217c43182550806081405986af118108161ee82049183100c93a82049133020c8b9461fa8f2098c30f484784423b92405ce631b1e263c6b6861d270a08123b4c5a70ea91c6e01b848523c11c4e124872524bd1bf63fa94d28ddb20ccaeb8bcf17990ce641583388dbb1ba45de4493892600622f8cc23277515866a982191a4d123e2478fa889c306bc55a4005800a138400545158dfa2dfc8d18bca85d7557c3e78156837f010c22f80230352018c15b81bf10f10786021889d03c1022e2b085150392230c04582ea8ac3032c2f84515a05a05fc36e8bdd04aa2f5484388c10a2a08cc032806b019a158236ec8570e0e26022f8c2eb07da456c840918b0e2625bc98786130dbe16b673185a9a5ea363a175c7b503960724461902d05d60fb4840871b000a073c4b786dd2b9e14ac44c884717fa3d7a2b0d14f07d60c6e0aa816a85d73fdc81681c91186))) (q (q (ReplayFast.packedGroup 6 0x146004809b002a100c1d889031cc600dc01e80a9010a02048b5915f026a00441f083e507ba269c0c685730b0616143f481d500a208dca47914f174610cc0d781b315ca1bf456c4051806e45ac054822900de042c7268fd1274a10cc927867b035e31b200ac4030012240c7318037007a02a4042808122d604d467c80e7273a0054307861101360f841f283dd031a07dc2b985830b0a1fa40988a511e7e188201ec135002200244818e63006e017401e9127018e33ec04d931a807b00442f580091cc604d4481803700ba027401e80152732019404d8975263500f609a8151002217ac0048e63120600dc02e809d002a00f498d885910be218c4ba90c707b100f60048e63026a240c01b805d080600540a881150022154c04e849711f61f1c06f809b007a1b140e586930c9a08ac18e83710a9626448638051247e521a01ec0091cc61f1c24b813501be00442a9809b0a26240c01b805d26aa100c00a85eb013a156c18583711052431c0cf803d0d8e4f620a8c0110bd600247318135120600dc02e809d096a041c4d18cfb0ab64c6c1b889fd002a08ac04dc09b1dbe22541e441358022002448180a70aa600244818405085e002473189031cea3f140428081014e17ac01b91e111f617fc78583e107ca269c0c685731346252c25a84d5026a0adc4f2413590c2066447887ee80230024180840300220f941ee89a7026a0f5c15b82b5002e287c503886310c228648538a1a826b0c044818e63006e01740a840118022100c18080091cc6240c217809b026a067c42f886126364d543bd82b71f6220440e581510bde20a42e683ad03ce05bc11b9481021629aa0b7c1e70c9619f41558fcd020e13120a8c09b1cc6240c84991bf04da099c1268eeb0a8638ba09ac09b07620c0473189030eee4c6c42c886326aa049c84991bf00e609b2093c3010bc220140c08135267e3dec37494d520b2575a075c073033d02be1d690dc813754a4133824d1df500460048e6306020044201890319f2183c9ce801507c20f740fb809b1a6e00dc849805d1e25026e8f6900923d100564818e63273a2e9400a809b1e52088c7b3409b84ba09341118ecc80e70ebc1cd812e802b099c1288ed904463b1a008c0091cc6240c9ce8fc7006e0654201801111a202a402e8ba5044638e43c682511e7500464818e63006e07341948cf90c264e7400994672b5a20345d24009815e01cc20180151f964c2c0c386af00220024217809b064a45bc09340af880600540c38fcb00e6004442f8819085e026c3d040158806004400a8b6f015e03ac42f885510c24c6c00b89a703aa002c1eb9229207a286a075c0af00222dbc2018073002a125c35e80eb02a2216c431801b0cf1054635e80eb16de0054226813110b2002c0cf813582f2005a098d425263503ae180842f14320f941ee89a70bc211141eb87f3101e251c15a9069143e304c50340af80222dbc20183b100e6005435e87c701d60f944d3800b056e0ad44f28861015d03ae0988011080601cc075842f0f8e0c0400a849701be067cadb82e081d72dbc31d80eb0012005440e8855102a1b4c40c88e918ee491c3e4832901b24c2c1a983f682631f1c008840301d61c7c6378b6f00e6005424b800907c60f844ed842f103a205440c88e918ee491c3e4832901b24c2c9cc95810816045a075c9cf04ca26e2039c0eb002a17ac00880730d5e3f0c0a8816f0dbe2f541d09087126a231409a813108dd05be008815118d6005403985eb0a7220548ca4151802a01cc07585eb0a72004404d9215085e20542ff919480e703ac008801516de18ec039924702a2579c2cf881928d61b7a039c01500222dbc63780eb001205bc9aa842f00e6045c08993990062012406c81a3089a051a0d1c81510320ca42a2848f06e101ce00a801116de05bc21780eb26aa18ec2f580090d7a13d425985250a36268c2b8859f2636068c42a88150da620640738e31298e23a4201813700ee0ec40398dab0cbe4e6486581f1040a09647bd41a3a6aa2dbc22689c7028e03620b7c0eb034621540b741a380222dbc31d8c6f01d600542f58539213256540088b6f089a0054190840281d7004400a849710b6218c430874b0e9e1d040d18b6f13b6002c1eb8445043e565c13589c308064584075823d1be64882135c03103922eb4789421f96de491c44780311a39068e00a8497026a276a0a3c453049e1ccc1328edc81b3087c24d4011802203640a3816e81b7036c00b4147ab2a03660088fed002a12bc26184c101260024059842f26aa4a7c9d1809d08060ec406c885f10aa205440c83290256560413589a323d214fc868828f034610bc0cb8146851f0c0498d842f051e051c5918b4302da178c1cc8f1722ed0a3e180933f1ef606bc2eb9375217109663d684090b8d08160a38c9916862ccc3ae8b390a021c120f8c1f126a9036600a842f1fda02cc0089355033e113406c88590f8e05e61ec81812a4616540d1820481b300447f680b3089a3fbc0cf825508060ec400a842f013a4a7c9aa84bb09861304004886507c600f41489581240e268c2b7858901b207c40bc8205a67e06bc0af8a30807b0ec401e81f183460adc7a3403d833e00f40bccb231e8e0f7c51a403d8a0606bc2878a312a3228b2008c015092e216c431886113b6100c3a088611fda0054008803700ba) (ReplayFast.packedGroup 6 0x2ce02b86d310323f746b68e6a80af009c01a8fdd1fda1b8c8b79029192e237412984c109861aac1e18f97023e006473588dd192e00240d987d70fbe1f74730804b2626088c11c873b1ce1015629e88dd0d5e01da013c0271fba0c62013c02710323f747f68c9711ba07dc0a081f30c6e1b94260874b0e9e254c6d8854d00ae18dc40c81f70dca002402a4057826e237464b803512d6015c32d865908f646e4a3d81550166069202bc2331cb63c4a013c8191fda3f7464b88dd03ee05040f9802710ae51b2013c619103218dc0fb86e5098600d480c8f97023e002400c80550fae1f7c01381ed00ad01562288619103218dc6d888670a9a0a342c38055004d07de40c86ab0da2104c4824141801220647f68fdd0c6e1b9425788dd0986325c03b87630ba640cc7cb814110ce090408f87410e961d3c01a81cf2b02031c2438ba323aa07dc72d8a3e84834124ac04141806a01dc1d587630f06233c0a041f38c2e07cc96484c30c32185c3a08fdd1fda237464b944712a604dc1208035231e4e043bc424180fe3e5c156883d100507ce30c86370dca130c257874f1fba3fb446e8c97006a1f6442b81f309063e5c2e9811f003107ce0f98026843f2c547d4420f8db200dc0548081041e2c5405393a30daa000c347925900de14a44998d89203a11241d64205849a26da0f8ca5526de2e041588b5683df497408a41d590ce39aa0e6c8691cd506ce4368e6a8347218c298419fa5120bb20cac1951b1d066617e8322832b0e2473141818d1a05e49ce8a2700ea06043ed8ca51cc61e048f480831e5a1a349ce8a27006a01d400c8195082a23dc17e4195810600d481b8cfb0bd64f0c0bb80a503de02aa0c0c1790d1a4e740c090450f661ee40c3d30f08f906060bc868d273a289c03a91e882f3363c069d39901a505be2428f0a82b3302460084f915a505461d48560829b46f40db4135805a01fc0a64131a5124d3a07ccd2101f214b2097d25d03260a6c5f04127ab063e443978f8e81d72fc40d6940c81bf0ca417a8414817b497494340bba3ce2a4a039c853104501c61df81ad035e179c60883cb275100ce36b88c6802306145974009802201cc05d89af0012363c0398033272e184405d801100e2091a05dc0330012004405d8d8f00e600c405e8ba5272e184412380891e2a044c29485aa817b270c9d840bb806601cc00880090216100c6b686110d6a4e5c7f580bb07c2263a05dc4970176216c431886113b502ee30b9355098e520c3ee8307024d000605d8001017900ce039801100120fe42018033273208a409783e105320a6c075813101be042c3aa935481bf01cc9cc800907f2037a098c4c70216037a075c40301d604be039803304524e6409740df826209a41338dcd1b3e35dc39b80de825f004400483f9273e3fdcaba812f026304c407d826500ba3ad47b3917b1c1904c66bc8da31bca3784079873322f504be1fc826904ce37346cf8d770e56037e079917a806700444c78011080600246c78d6d0c2e01cc016808307c20a4c11980330fba0284054806f092e4c6c06f8f9e8067100c1f08033064e0bf47d8412780660c9c4de4073802201cc093812f002201cc4c7412f86a2100a093c127002201ccacd898e824f2e9400480730efa211c073c267042e39e2039c0110806039c0398c5b021901ce073807308060ec40088d6d006e184430b81d1046e04bc1f1829907c204543a892570262149425c93550d261f1c42f87e1033e22440934131a63e0042097d39f0021039e00891230012034e6e0816701ce034a075c3e1085d039e0b380db84ce099468940d3ab16343a039c4030022316c039810d0022100c217829307ba0904630824280e700442018293273d0146731890319f24e7431f809a802b09346a640118012398c00889031caa100c7ee831f006e00544d3915100e6014406382671c99031e03f91e1018a0062028c0091cc6240c0088fdd0c7e014467c40738012398c48180111fba005420189a70c7e33e40398051120608dc8f68e4d007a05ec097823d1d4a0a046fe40158012398c0088fdd002a01ce9cc86c4807b093471740158012240c73180110c7e33e472a876f085e00f403980c726aa216c4318861141a0052063c26701871ce439b8f5c80e710bc0048e630022240c7ee810b0d8900f60048e6300223f74481863f19f210bc01e805184521b1201ec9031cc618fc67c83f9046e47b408593d9007a0974075886113e500f67b38e0d1d6a040c4a74015833e100c1d880a72636005442d80df06ee176436694611ef500560cf840300124d54432841700e6210c02e40118012240c7318037002200f40548015224e1f3c06388b10136014498d4015802a100c00489031cc600dc01e80a9010a3fc409a80110396039c9cc899d0ea2495c06980c307ca036a069d0d30bda1fec36084f28187039c00489031cc600dc01e80a9026a4e644ce8751002a072c20180851fe2457c00888fb033e034ca37886502b217f4420884308d6030ca4340d39206495c3a88e63273208ac0e5803722d621642cf82e70d22268c2958ccd0b7e476403980771c9a107438a8f4701a60fda073c01508060024481803d1fe2457c09a80110136014498d885f10c6167c4a187e9033e4d5420b858101ce08dca40810b14464f62073c7ed00e601767b387331ed9)) (q (ReplayFast.packedGroup 6 0x782047c10f021900fe0878e0d016e3db49ad88a111560a1c074840105a5009600e80250352034c01f808f16ba0b3c7b381bf268635820dfc45f1f8e3d5a047c025021e3c2201fc0250352034c4818293007e08ac0df403f821e02dc7d689031c1a3db400e8b6309ae3d7c292803f011e0d12069c0b701a601720d4c0b71eda00740ff81f70e6a01747af82cf08f206a20fbc02512060a4c01f81a98042358201fc10f003a00c422c8403106900960128f67007e02dc012805d1ece043c7068f6d050e007407481f7040e358448f8f571fa23f1c25a81e31ebe3ca454984610351081e00e810b04523d7c5ae8fc708b63d5a0fbc0b7004a01747b38f6d021e383400e8fad037e3f1c5b18f5709ae247c7af810b1ac106fe22a80b700ba3d9c0878e0d1eda0a1c00e80e903c63ca454981a986ce18141af8ffe816f00746728ce9016e3ad40d481bf0d2a08ac14b939d120506fe7b381a9016e3ad432b810f1c1a00740df890303c2042c35d8c951ebe3dc4aed82a10e7600247a7801187fa00420dfc657052e11cc9078c95292906a605b8eb51cc6363c041817f052e092205bc0b7112e35849cc85ac824718c449440b79ece02dc4818e630246042c6b08f67041a075c07481bf1eae08dc7e34123821e383400e80e9035102de0878e0d1ece007407481231ac202dc08581a99ebe253c39d89e2816f043c7068e271146221c1408045003a03a46e78079126202dc26881851e9e0a6c39188431ee1048e02d810f021a0454041820d01d206fc7ab84b522cd043e087810903c1043e7b880091ebe007450181a9021e3d7c00e8f710012280c39d8f670c661cd47b6864b19ca33a423a899d022e00e410381f7095a21ac4368fcf02de20fc3118469024605da103c10f1ebe00747b8800914061cec7b3932503c3225c6b0410f83c23d7c087873b1ece1cd47b6864b1ee2002400e8ce503ee21ac4368fcf10763d3c1fe8c23040e03341c089030e36398a103c3790a8203bcb0e41f78d220a8c79484011d6a08240f441e19ebe043c7b88009003a06a61c380cd03ed043e7b8801d00a30024501401d9e5200740b38d6080830064041805080430884794401d8042013400e80410a52042cb0f8d8e808301043aa810f2732363a087c0410eaa043c00fd399003d0106010804d003a4d849c582a1052e1c3c7a789031cc600dc0858a2107fa4e647b3875b00122c2401fc2231e51008600e810f0e5203a475a80211ac200fc7ab93251ece01043aa81a9020a38348bd8fc707fa398c4398f4e835300fc7ab801d017b3f1c6c74041821611c46c7403f9d6a00fc7b380211ac20104706810502121da44814041841a189c32280211ac21ca407480450502389c8bd88a3114a0fe444388ff0cda116c7af810b1b9e308c43f403f9d6a00846b0810f007e398c7f58d8e807f3ad401093991ac100ae1048f288043417400e810f004200ac22a803f1eae3f447318d8f04ae46c201fc72901d206a422e8f6704663d7a010c02300423d5c7e38e868057010c00e872901d2018c44088ff00563d9c0d48207227207847ab8e870c4a00fc7b788b32ae100ae0748f710e8a1a247b6401d803a1004015401f9fd6398a00ec01d017a3d9a00ec0411ac2007c4818dcf03fe043c074868f04563f4475a8f5704663d7c088845d24ba00747b68cb310f108ce3a88f70817b01046b0801f1206043c32f8237119a383408885291ee23f4405e82428083007c481872901d208a41178eb51ece10048bd8e0d24ba04243aa401f8e5203a412c8f67003e358408282291c1a3ad4200917a803f09647b3872901d2007c7ab81a904823ad200fc40104b2043c39480e91fa21154294875504663d9c0ff917b1d6a40fc76d804104f6007c1698e49115a3f7448e809b0c09090612c8f6704d6041c7b88e0d0e920902135c02304b23d9c22f840103fe1ca40748755207e3b6c020823384663832020c27b008109660ff810f01d21a3c9cc822b0512358475a8f570086008c7b887450ea23db47af88ed08ba2272015c02b1ece398c6c78083021e3fac05482331ac208d401c8e0d207e090e7ab8241923e3db2015ce631b1e3a1c0ff810f0e5203a4341868f23623d5c0158feb1ac208cc7068f710e8a1d447b68f5f050e1174020c2d310fa0102119c10f0466240c731803722d508ce0ff810f0e5203a492e8f6d119a3ad47eb8d611fd604246c7822f0ed1043e0748ce519d2149c7b88f5f04663a1c1208d6104b2090c0f68e6304d61d14087868f0802308c9dd8b2708ba13fc7ab8b2b097e548c055410f84663a1c1208d61042e07b408782598466090412c426b80423d7c3948f670eaa11843149139207e3ad212cc5271cc634f408a424184663a1c2938f5f0e520904121809d23da398c70693e9225235b49cf82931eda1a7c75a82012479090e1198d8e848309041198e8703da043c10a8ee4848308cc0328d8f12d647b480481f68467006c0fbc1ed1c950776104833503b907ce01886bb0452183c0e841ed80123dc202bc05725f106ce004840c81673f740138b6f0d5e02cc8b78d9b0e9e18dc37293ed261615442a7889882833eec08940b39fba009c5b7815318d6205c40f919480af097c1328d94804f3f7431b8035004e015c40b881f01661bfc37080550d5e325ca8241378106020464b88dd2031) (q (ReplayFast.packedGroup 6 0x7c60d983a483db06cc72541e1816606620eecb6d03af28ec1338ea0838b06443cc41c18fca1fac3db83aa80d30994034403d807a00441288e2c837f0944763401584ce005201ec267007906f60de81bf04d2372a0dfc2710dcd06f600882651bb905763638010826f09341338ecc826b17bc1d681350f12209209ac3ad02b6438a004c1b3001204d43c78b7716de0024731813509824cf43c78954826b398c36d815d001214c47358819102a04dc5b784bb0982027c04e8135037a11fc0338018837b00240ae8e630db639ac40c881516de04d429884bb037a094c4b58d19070e14ec0d69182826b327c29f8135147106f625d8253035236845b241b18a7e05cc51c41a9870e280a0cec5a50cc606565f981af155d04ee0d681af180504de7318e6b102a2064298815d0012327c5b788dd026e406409a896b02761a6ca4f891b148104ee40c8815026a154c8f48420826b327c08f888d065504c62458c04801304c4004815d002d00267358b6f1cc6002404f872902761b6c40c8815192e237409a8a3883232dbc25d8e6282bb1b647314009801214c209dcd01036200260048e6a82634ff43fc8b6f1cc623740988e6b1032261c04f85fd203204d609a813b061904d6446811f05f104c60d28b6f1cc61fe4098903b130e206451241319cc6261c73588190ac50466944869d08b1043e1da82d882030d1c19240fb8dea2bdc563866911d503d674c8f6481e702dc071c0d308ba09346a740e1816e034c22d824d1df1034e1268eec816f0934779408f875a070c4334079a3ae07f202ec3bb035a06bc2f38d5b078e4ea2022c70f0e0201148fe870f00ba216c3a48843008a483c739870f241e01a46bb8dbd00f2371a034c2690021011602e88430e92216c3878011008a09446fc835b00d23b5a03cc28507f62802022c70d0e1e240c02e8745007e00dc3c8804500f208da02ec70f061e483c77e40458e1e00fc022885b061e4e8477e40458e1a1c3c022805d054601e404782251839023e047820b1d6e1d14759408f9aca1d146af405d808a1c1c387803f00ba1d143a48843011e02dc4e982b90b5d02de1068b8901e632546fb408f9c163d747a6806981ea0a141fe8a0080bb0114383870f007e384c047805d1ed61d1c7b280f513a50176112820d1aca325475b40458e1e01140348e1300ba023e387828104f63adc5c88ee080d31c3438782a301c601e475b8d6500d20fac92e8ee101fe0d5c4fc40698e1e3d4413f95bc808b1c34383870f007e1d244218069054601e404793a12b7a34d44ff82770089023e03c8c2b13fd01e60248c2501c2240a034c4811ce62e249d08c951c9a0b245a2405d81e627e2022c1011d6100fe6c785e51b1e398c041803f0f023cb491580451c0a1c3c0418f2d295217f4157884f0ae216148c8948a808b1c3c7318d8f01063cb4a549317032a00fc2fe927d053224bc4278571254a51a4154403f8bfa363c80a870f007e398c0418045052a0a6449781951e5a330c427857100ba1a0c952879e80bb47b411a4045a02a398c387882d002201741498303008a098c6fa404583fe1ca402282631cb90116022914c80bb4054387805d033a212a02ec85b202a1c3c02e884f0ba206440d2405d90b6112a01fc8570d4500761b98f2e80233dc40048401003a00442d7402b80d216ba012c079008a0a04af48e26803b009400e8f6d00564974731402b803a3db492e8b9b002200747b68f710e9249fc48184b512d23ad403f8d0d1e9e3b6c13c84e5092e00ac0e08d61026204d2015cb9b003a3db453080ff1ac100960798e0c80430a0c1fd81dc803b07840f6801d004a240c010801100624782010c025003a00440108df31d6900867068edb04fa1a94010801d0dd2338c67381d70c8e55b444f88a52732133c45388ff11923d9c02e823f1f4a3ca437c84d91a163dbc7ee88091f7e39241778f0f066604641bf82dd0c0e1d7c0ae8fbd0422165c8f29176804b08ec00e80310dd24e647b3805d0c8600941148f291d6a00ac706803f1ede342c48c88a11c2a316c7a7403f803a00c411d93991ece3ca41148eb5005638340448049037a0a0c32180111fba3f6c72482ef063e3c3c8a88c8906660cfc9a7889f114a0a6426884cf11923d3c4ab860905b60fec1e88b1a80570a0c3218021003a07146718ce71c4e227c45288a1099e23fc46488ab1a163dbc7ee8fdb1c920bbc18f8f0f0666046416d82dd0c0e182c3af866b19521bec37c87cb0882057447c88891152257c13993e301da0b4a012c02501f603cc6e791ed1c19009601080110901008600e80211ac23ca411193991ecd00760f08d8f005a3514008c011004a00ac118802b003a004405b8f6d011e042c39a8f5e805700440ff8025007e3ad200ec0251d6a00440ff801c804b078400880b7045a08a402e808e803b00fc6c74011802200747b8800903e1004601280b70022363c7b6873500563d7a008c02500220784047ce631b1e020c087801d12363dc48048009106900460128e87016e3db40878e0d003a00447b38219011e3d7c26b8b631f5a547c5ae8b610a0a00ba047cd8f0057042c0f04011802200747b880091ce100460128e631d0e043c706801d0402085c75a8d6105264de47a795db1ee200240084025804a3ad4015803f816e00fc02e80d3273a4e6404740d3845e) (ReplayFast.packedGroup 6 0x2ec0dd811c817706cc099813f04f61f1c436956f036604cc09f827b0f8e21b405d8297035a0a8454940bb836604cc09f827b0f8e09c402d886d032a165c0d6827f07da30ec7a881a907664f1454b80bb151a4cb44869118827f06cc099827f051e095c1f682a90bce0abc09f898725120b94342413f836609040ca82550cce07a432f827f02660a3c12b8c3b0352067415482af0bce0fb415f852f027e0b3c79283351d62067c3da87ff0f0a213c3f48fa116b10afe1f6808b057e1ffc95c42cf987614bc1678f24857f1ed41f680cb0116306c728896f057e26c2167cc3b0a5e04fc1988f0c84ab06cc13f8195048204cc121828f04ae30ec0d4819d055e0b3c55b85e90f6a04ec22083ed04aa02d442786e90d8e1cf212ac1b30266090c0ca827f04820a3c12b8c3b0352067415482af059e2adc2f4813b08820fb436380110e7a095437492b90b7e17242e888010aee3fbc98742cf98764a5409d42af8736090a0cec1b30552179c1478257187604ec0d483ed0266090c120827f032a16940ce85970f5e0e6c0d9886d04e233cc7a88f2f00b60cdc2b442a982aa0a3c93b8256851f0adc120421d86ce179a099c21d051e090414f81b30266214410e85a50552179c3d78195051e090461d813b055e3edc13642bf83964c3a157c1b3043a0abc2d7828f059a0902157c1b3032a087461d813b08820a3c0d483ed026621442d282a90bce1ebc12087f925120d9c8db8149142e118c49f85f50dd2106446d92f7109e394486a85ed0ae216143df81e500b615545dd8979007608e2154c1b3043a0a3c120815505520abc1f481e8855f06ccaed82d10b5d0aa6147821d053e0902150c2bf14ad0a461d98290843b0b2c10e429186c23c8210ec28f03761562099c1b3051e1fe413f8195207604cc87d85ed215e0a844c3821d055206b413d838d1ed60a443c342a98366179c12085a505ae198c78e413382661fe481d828f04fe06543e382a9035a0abc33180bb12760d8416784351e7a2b5a167c1b30ff24c444bd82b321290abe3e382a1071e3daa154c1b3051e1f1c15087f904fe17f40ca82410cc63dac154814512e2095c21d823d1df10aa60d98195086a084c7bc82a3935a106c27042a18ff2486c82a413383660a3c40281330b4a09048ad829f856e095a148c2d701750a3e0d9910f100a0a3c09985a504ae02c429b82b104d90a3eab9885320ce0d0c21a8195051e0a440d78f5b053e2ad414b8a8e853f06bcab9906710a6106c1098a8b052f0d847974291851e06bc13f8195052e0a441c78ab4852f419c13f838f04250a461c781b3028a214c14886e90e0e1c0438689110276127c411429190a648c48878993223651042c287bf0b7a3b0c212428f8366065413f906710a60d0c21a828f156e26b41cc8f5a851f06cc1a190671f0a214c0d68aeb08360e3c7ad413b836604ec559428983662a6c0d793a884ff06cc9d481af036606ec54d427b83f24f9c13b80b104f6022c13690810572076213dc1b303f209dc42b8133100a51940dd811d0ace3cba13cc0611d6e321c6b242778596278a0ecc1b30ecd04fe3da83ed19fe14bc7a54133835a06ec57b81ad15f24f840d993a9035a439c548915b14ca43ec57591c510a21fe40ca81330f1e022c412826d2be617bc0ec8ad5086a106c75e4133835a2bac680813f02660e3472742739376001c389419584e606ec0ca4273836613aa138c1b327ed01160d9903b233e21b4243804484db06cc13681bb0de909b60d981e884d7032c08a42598e961d34091425783662dfc0d78a5a848f00b40188d8e848706cc1be8abc832b06cc0ca4241836627b20a5c1b316de363c357815318d616fc0a580ab048e001c6cd88151886219a0a5cd8f16da2dbc6c7885d10ae052c0f0c1e1064907163a790288333094c98984610f86089a059c0b31fe22dba059d32f05da02cc99782ed03321b8a059c6e301660c92092c10116de237464b818701660c9417681251fe225940e287df0cb10406080834703c107160e28964847f363c6b68e62844b08940ee423383660c12116c2a11d6d08961129247000e3f2c30d42258c360c3c98f91231c023f820a1c2671c41048e7ad8d6508ba3d92058c22510ae1ed420a92e912561c1c38091c70fce1a34091867f027e050c0584225844a215ca0142258366167c42b8415027e18f41c98e4e843323cc3838701075508466c782111205084e0d98ab1035e3e12108c11727321da2105c32d19f627d20dac1b329fa142c28781b4841306cc7c583a5002106a60d981a8840306cc29841fd836617c407dc1b3040e08040fe80fb2751081e0d983b9156d07f61008207019606cc55b87c7244e08240fe820704162a949f581b327c6256c45d888b0dea1eb49e29075029227dc68082131709082e065929681f706cc55b820701960ee441682090f8e03ec10580911f09082e0d9882d04122adc10380cb07721f1c07d8ac7244e07f43d693e312b624043e8862512ba239c45d827504162b844c6898b23a221dc3749147278a110433489f71a0a4d4c29a86f31149082e0d9882d019a0804290820b04220fc47d18171000e433a108d3cf0401082e06682072282173c424420983660dd455b4201905a0802103c1b30d622ada100c1b30f8e21ac1b641fd83661eb455b87d3110a24da0fbc1b31845))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1c03c84c10da23e9c5b740598366016436887012576001472540778366006c725405980b21b5c0ce405980f23e9c02c8db709823bf202cc0791f4e022401c84c10102398c893805921da1c3c421835b00ee01760d9805c80ef1b2c4df4059836601e47d380890982398c8938081096a00e414685d10eaa4aec427822f045619dc7e680770f16531ca68838b199a00642b7857300b2062c22b83ee81132dbc0f6801b040101e60d980790236069425986390da21b6404487410e96052c0b481c9011e219c41e81c7117e06cc1ed81cf045204e402e41cf83660f6c11b81eb00b90726893902b03721e541d58fcd034601bc80b41c7907a20e4a2889b12871052e08d81a5011201e40a58b6f0e9651447e591fb0026383c0f04089834a02240e38169836605a458a882a838f022403c814a811306945b681b3034a12f436c86390966046c03c8201038e556c346822f0ee2119c08880891e59071e0d985c30392071c7e681cf0b4e119a0e7d02b239619cc15241c7836601bc088925d05e6119a0e1c9e704ca49920d2c1b3034a070c29180790236149c2588169162a12942e981c7061d072e3cd88228393211446341c78c821d4448181a30366023cab08f2d03ce488c11b41c380f2084410041a580f2363a08dc0791f8e046c2598d8e82373f1c03c811b029731ac6c781531055046e08d80791f8e06cc0a581a48237046c7e3807916de170c2e485bf04de044a08dc079281e3f1c9f68079897e130408d82011f9201e47e381c680f3130403c8611033b190411f4079840212fc2608fc90236071c0d984c1040212fc7e4811b096a449c00d8079205606743ad8755011e20ec3858f2d07ea043c1ad40798366170c2e48039038606743ad8755011e23c432a870b0ca64c9c365883b048a01e20cecf2d0339070e346875511e225843ca83ab23a6195490541b98d1a25820cec1b30cee023c77e41998136067a08dc4c102361e040b4c53900063f3208dc1b3095a12fc58a85d280f706cc10982a30329017e32f868d00be09b2031d2691859008e0d981af120e41a4011800500c5008e0d9890720d206bc01180638332066a011c1b306ce1ebc2c9890b12021f4c32f8f990ede222c48488e1029214c40d7802304824674294834300e643ac09d8ab50d7a084c90487bc804706cc1b387af0b26242c48087d30cbe3e6431289090a6243a4330826d00de008c09d93ef0ae644f2011c1b30a6209b403787f90ede23841b381490f5e0c142c981af0be6140c0ce8ab50a661dcc46a8443004605842a180630f4e149468840638d921ef2011c1b308aa222c33788e1029225f44bf81690a8e4824011852500c6084c43c887b1536122430686bf02361fdc37586a7094601ec437419d8bda16742a98829249e084c35e9502833706cc55f81af1821066682b8a9a814706cc051418f8366261a0b5c3a7002104ce1d58942818b0664045c47f032901e60d983b707e60d6a030cc49000900ae8ee8194800b0014015803f858609b2002c1b3005609b400280bb0266065412185e7007e176c030819f0cd20d944b3851109fe14142d7813b241a084a030c1b3007e065405d81330486176c00285e7005609b41b18149037216bc8ce813b09fe1104030908103be09fc02e859117da427c4838909121622dc83088d9067a119416a819b09c2150c0e7929c807f06cc015826d000a02ec0998195023a00fc0cf908110ae077c13c403f836604cc08e80050bce00ac13680bb032a165c33487af220a0d9449b8cc5029242dc298919d027500ae0d98005017604cc13f81950056261c058819f0b2e0d7401f82430bce1ebc38189490bd22ada01fc1b30056261c00280bb0162067c099827f037606cc0d68af907464f12015c1b30266073c03c803f07da26940d982b5005501e601f83ed000a02ec03c80b50116215c421818e81170d5c14382811dc23dcc4c48eb680f300fc1f68005017602d40b580c50116067c0228f2f10863cac13e82831d8e01e4753408b90ae022c1ab88f51dc105ae00280bb1c2605ac701418f833e01141438f2a830f24f43a78226829f06cc17b85e6816b076412b403f8366001405d803f0b0616140a78187016a01720c3c00501763d44790816b90ae01140cf40b58e1e213c3ff877105da4afc0e181cb030e08e4192879d0c6e091c09e403f8366001405d813304fe00fc1e6819f008a3c8402e870f2512063c2e8884f0ae21eac3dd82ed016a0a4417b40b5836601147908eff06fe3b1c02e818f0b82090c2f3834f06764bdc14a81e5216605aa022c1b306ea087201fc6830d1a1dc446387450e96213c3dd8045030e398c01f8d8f0f3e020c58891f92512282a022c1c9188606cc02e8b1106b5001605d813302aa0fac5ed819f035200146b3819d03f100160d98255026602ec5ed81a907d602d490f8477233e011424387490e8a00445ee8f5d1e9a00147e88f5509320ff410942558366065409980bb17b6067c0d483eb0cbe19a413681f9016a487c23b919f008a121c3a4873117ba089c0028fd083f306cc0aa83eb0faa1f049c98fd5234a0b7c1398bdb03f2499c0e592650136070c24341f982aa0fac4df87d50f824e4c7ea91a505be09cc5b78b71113607a64b280a6835306cc0e7419f836607e42d2419d937e16ca09fc70d2bb902ee0d98133027e) (ReplayFast.packedGroup 6 0x7b217bc00b03d90bd6179810d010e1d340e08b6f0c761c7c6378b51293e144c370864d140a067440a884f0816062c0f6408785e61d340e0871f18de0254371862d210e2f544e384b70a361aac7ec8a05034a1f6c3f092b91b320434043818b02ed0bce08b809485df1d2c6db424f9a1e093c6a142d99b92093c76a42cd903a2812164c62f0e9a149437041c19616043204cc5ef1e5a20a204ac1f501fe30ac687823705920b3404a8099002207240e084b30e9a1d3c16c40f183ea35940ee80f10996384a16cc523127a065216bc2510e6e3b62163c72f0e6e3da2134d31f002209446a18ed908be3b5211bc2691a1d088611b800e842f34e46b18d5d184e345a086c10d16b607d2101c7390e5e3d820efc1df0442085469441df9aa2085c73b41198efa20dc22f8e80820b003403f8288801f003c10040f792da05a2020c8ef0511003e136800f0081013e14481ec801f003c1638247006e03dc1018e630ea227bc8ef4041858e0104082915f04da003c054916b0106398c47d939d03a2091430781ed051215cc2c1858502aa0bfc027810b0a521d240ca82ab05ae0b0c0ef404f933a11ec02741059f8e00e4025d12f1cc5010600782c70402027404f852703da01dc077801b04da398c477818d23da3f4c101400f840200bc00782c7002209b45d6810b0185003e0f682c7001e067c34d804b005a041403390090081012e9ce800f04da0b1c0258573033a09c410186510f2e40bca7091130319012e136811905b21614025820285b309b408c800f1b220b1c731820313de012c0c9834b10821f1208ccc9d042e3172025c5ff06220554aed8f8c801f1f6c3f085ff058e003c08290092732007c3c0804b12d5003e3ee82c7273a09b4731820313de19440078119201e347208cc32d064e00d48038118858f0b6413682c7005d082e3ee820a85cb44bc0548a330dc6325c46e88151f2d040e08180ff1ab90b66136874b05b21d2c9d18e85044639da16cc26d042a3f0212ccf231e4a116c793418784b2061a16bcd391d5e117c759422788fe089c0ca42bf8a520652144d0091391090e223819483eb4f9c16c416b8d8e05aa015c4f50a0e00aa0e7c02f048655cc0f6412f839e06bc09741e19daa3b5c22e845b1a863b649cc874b1cc504be097800503ee052a097c02f0a5207b41f581552ade577424287410e8a04bc2b58e62839f07b402cc00503c20a24017805903c200bc17281d9039e0fb412b82d503be07d410c82bf05ae047448b8ea685af214c1cc8f2e83eb09b41cb80b106b20e5416b8ea703ea3bfa172c1cf07da00bc0f0825705aa0ec40d782e504da0bbc1cb80b105ae067c95187031172090c337834328322ad2177c1df04da0b5429483630432067c4fb88bd116e243c49b82f305de4e6c75642f3833e16540d78853223e071c3b782af17da154c12a919d05e313e409d42ef83be3ab49b9875884331a2c42b88f30f6a1684afa82190f26107c30b898285cb016401741e1835a073c1f681bb0566299202cd16d00b249620e7c02f039e07840d682ef033e0a340f88291154907860e7802f051a0bbc0cf87af03b207844638853048617a424280450b36436c15e92f7229225243b7842b072d078601785290d0210b424241cf83764a240178485035e073c177819f0f5e078402282f1072e0b940a2868485e30bbc0cf81e11272071c0d487f312421dbc21582ae85df02c44798793078100be01781bb048103f631580fd1342385a0d9c1b324e105660d9815885d306cc18a410f8366043a0e9c1b303a507360d981cc83ab06cc0ea4071836601c200ec1b30039087e0d9821e81d706cc07542e783661502171c1b30a290b860d988b485bf06cc37641df8366077a0b1c1b302c50b760d986b285b706cc32742d9836616ba16ac1b30bcd0b460d989c4859f06cc25342bf83660dca0a2c1b3028904a60d98128857b06cc9d442b583664eea157c1b31e210aa60d98386854b06cc1bd42a38366119a08ec1b302390a860d98f84852f06cc7c5428f8366356a146c1b327890a1e0d98ca0850306cc4a0427d83660eda13dc1b3225904b60d9812c84f306cc15e42738366101a137c1b3135909ae0d98bfc84ab06cc3d3424583662c5211ac1b3136908be0d989b2843b06cc5fd421183662aca0fcc1b3176907ae0d98c0283cf06cc60441e5836621b20f0c1b3153507660d98ab6839f06cc54341c983662ac20e3c1b3157907060d98ab8837306cc43341a5836621a20cec1b310d506060d983f482d306cc1f8414b836628aa09cc1b307e5046e0d98c10814b14fc05540a18f861e8c694409192520c92047c385046a09b2044c7ad0eee17843f893d5232d01e608f91e880ef01e42e085cb0b8a174403b84c1011246545b7408980ee1b4431c84b3224e3f1c044868d205607044a881b90e821e541d58fcd0892405c114865c811306cc03b86d90982016403c85d10b8a172c2e0919508cd01de03c80771fd2149c100407780f217142e585c1096a01dc73182010112023c3aa875703da02ac11f861704d611d417d937b0301023e7318081225102260d98079040200e472580910316121203bc079007201dc04080a080b3419c03c85d10b8a172c2e080591f8e02246c78e63096a02047d38701262e1d54a02842328d202ac2e8861d296a029423e408980b2)) (q (ReplayFast.packedGroup 6 0x398c5b7802709863fc2013cb6f006a05440bf86170c22398c5eb81250bfa306c01384c10322130c04e805502ee0f0a013c6110c2e187473186ab028e049401381470166398a013c5fd16de398c0ad80550b16009c987412596de00d4731861d0c2e0494367815b033b0b947354125824a07520c4ce630da20732092c17f16de00d40a88bd705560e0c30e8e63024a07320a8ce6316de054430e8617132a1aac0bf8e6b034a079495c83ed085d054630e861703d1053e73186ab0d5a185c3088055192e174a0a3c61d0c2e18444e0814702fe4df45b791ed05560ab40f18b6f005a053c9a3834b0692398c30e86170c22015464b81250b0e005c7738b6f005a4d1c73187eb0a1a4c4c40c81c50e76094a0a7c26d0c2e398c0cf8101002e40c43329312828f187430b86111382398c09894a5029e051c81786cf03a9053e0bf8b6f029e0c9c5bb832d077a00d403f8bd7231d053ea52826d028a077a0a3c13104da1f746994131847209b40a882231936085469640e5923640240f6408f805e07dc17340839cc6363c041808f0efa091c7f5918523da039403b80e781de055c0f640e59b1e023c3be8e63230a00bc07285a9098d03966c7808f0efa398c04190f1230a0f148f68feb048e0394073820b03ad039e6c78e63011e1df48c28feb01de363c731808f0efa3fac3c080e7029e17bca2e40e5805e4cd423a84bf055253fc098897501c9023e02d801b011e06a2073c1e503ad023e7318d8f0106039c04790371fe24fc2047c05b1b1e398c0c4808f047e185c3088fc300361e041228077026a0dbc077814724da1d440ca845f106d039e7318d8f273e016ca52826d01ce006a0c4c0831e5a1e3c86e90370659023e047814f833a075a047c23f0c22187430b8d8f1cc64e7c4e0819f01063cb4869808f0cbe520c5a881890402006c0f8811509ea1494abf804512ce053a0c4c2950461023e11f86110c3a185c6c78e63273e27040419129011e3fcc149884f0b0a064c0f6414784ce051a0c3c57500064f6a0a0d3af0281051e12f8e9281d7115407584f701e102e6230845b1ad2096c6a340af80ee4d72043c5930b1a2baa025c5830ae63f1c2ef4021834a281200dc0870036008401c84c10c7210f405380a90102021403e804b133901f637186ff075a087a025c0870036008432484c10a52012a03cc07901710086043801b015e01f45028021006e18ec122813d83da048e51981b1018e045425d902922be02a440a8c170511008600d80871fda006c03e8a05004220540438a330233237464b8009120a15ea081c36b061a063a07fc2a5054213ec078c1eb035a2b82010c08700fa2814007801b2052079411389450d0e0654aa380208173206426940a1806e267405440218142094c010845d04963a0203ec0af0036021c0c381950a52544ca9c807d24b2089c9c381dc815f07d4081801b1c3a021a025c74f01e1006e00d81f5168e021c025803700364782025c01b03ea03fc3be401b8022021c025801b023200bc10180c30c9604f404f809d017218cc39684bf01ca02bc28b85ac815f004406182030c961b1c4ba87951a3202bc16e825122523b5a05cc04b0232065405c8122827b006c017804b0022021c39c8042823304f4008804b0036021c0178203013a44a408c8167037d04f6043804b003628140078011005e0a5c10180c305c2010c152942109e202a490792c0808700441e28251263e3b5a00dc04b010e006c03b80430246077403e81948087012c00d8077010e003c92c80428037012c043801b027a1d5c3aa868f001d04f609e8e63009607ba09ec01b0096021c03e916d1f8d04661288d4280fb089c92c939c809701f429385290037021c025801b01d3077498f8efc809700e47e8804a80fb01f4008802f058e021c5028221207e0b5a03ec08724ae004401786c70d9203a40a38ff100fa02a408c813d0f9e50240e981ca828f021c92b85250172281208cc0a901061b12074c011010e00dc01a82630e3102e600d802f010e004439780b9037e4bd479540b98036059c043801104a2350c041802f0e5e44a46b14043803600440218d5d0e7200ba021c087032a004412880210106010c89482028087006c01740219daa117476b401b8e520654043800f03fe03a400881190a4e089c346874504c609440cf81e1008634a46b1822b0036354410b8d39050600846ac82991021010e0088263032a07fc074804308ba3d841e2822b1e4a3ac41ba8fd6808706540ff80e91ea63d6474086a104563abc02182831fae02e467b81ad09fe07f208cc729032a021c00781ff01d2004408c87510e8a098c12881e1028e06247a98f591d021a841158f231d5e0a0c05c8021247a13dc27f8f491c0e0a645c3418988ba059c792414784c64c7c6944119832a021c008826304d2046203ec07d04d5025692e91dd019e1ae2043c087002208dc0b38dc0810f07045b782f3012a33c404a81950382021c06c82d908be093a04ac1c105e602542948b6f0c76149450a808701b2051c017408785e6070438f8c6f012a1d3404382c90a4a1aa43718a05059a3f640c4819d021a07b417ac0cb0316577402e83da83130bcc04381c10e9a025429286e3059a31bc164871f1fb228143ed846b021a06240f6408785e61d340e08b6f012a021c08682f5140a214417b852b019a) (q (ReplayFast.packedGroup 6 0xdc7358819020606540cf949f0cc639a2006c013000e0274006819d00260274006899d010201fc042802b0c7609149908a15030e3f62006c99d002601fc04e8007001a000c324801b00561b543a786751cd6034c01c8013013a01ec0d6838f09c6095201cd1ad0ae6013a001c0130006130421e80390c7202a40428081133a14a403e400380263fb402a801300061ff43fd88151cd610449d1400380aa18bc009802b011a00dc9d1929f041e000c025867d048a027480c8775026a048c03c408d8056046400940558056006c009847f251e041c25d85290dfe02349d78055009604c202ac5d10ff20eb40c6863b00a90236009847f097614a437f928f1fda023440a83ad0c7639aa046c013097614a437f926300560234025c003009502360098529020e00ac64b88dd1cd624140f6819327d60fb4059402984be3a52009c095120600a4047802b03da17fc00988290c7e51cc04681731a7a0da4086401383da02541878903011e00ac2e887f92ac23cb44098ceb001634f4009906f1c1e044c086857308e22244985817d01be08240dd92f6812b023c05080950db21494028c05103d902560508095011e18ec0158a15014614a400186e126461ff43568c6f0ba607b4053806f272d029e00d810d03e2062c17a81af04e60f6a051c0a1012a07b4047863b01461d3c37093230a561ab40668977272e0432051d4511b6d028604a808f0c7600ac08b8113028200c49cb806f18de36dc38f81ed102a033405f8485000a062c0058494812b07b4047863b005617fc06595db022604340f9939900624e5c6218985001615e42c18585142a197414582aa811f054c6358d8f16de00ac8ca8815218101a67c78d7308be3df2028c0bb0015012e01b82452a0900f61c7801a807701a44108dcc805717bc01e80a3007608042de804b120613d43b48113005600ba025c0a30bde00f402885ed237e00ec0478247040213d40548095032a01bc025810503d902562f780a301d2206c028931f007a00ec22a8073005e02c40cc408f89ea006c23f8195012a4c7c05c825c8077080405185ed0bde01448df803d273200ec0ca808f012b006c04a845d01b50256034810e811f4e6427a80a08077014410085ed0bde46fc01e85bd0076496401780ff211e023a01dc051273218d410080a30bda17bc8df803d09ea09b49ce81d1061e240c088803b103602540be82c302b1028e2f685ef00a200f42de881d103e028c0fa80a7016e06540fa91bf09ea36dc99180cf0eb257bc9cc868f13d203e427e40cf9b6e497407e40b78a22142415040a380a2207c40e85ef007a028c6db93230162067c05b9399038502de6db84f50b45028e028863b103e20742f685ef237e00f42de8037263e45ac05180b1041e067c0ca84f5016e4e640709264816f038c00d40a389ea00bc8dd84ef01fd014601e84f50bde16fc2de85bb0b72028c6c781d70106398c053881b0b163fac08a802b144e0142051c81d16d901ce0ca81b50a0e0a82015c0ff24ba03340158162807b00f4034803d012617bc40e881f00e6366c31d93991b6e4e5c99191cb0386067a039c03d04ca006a01ec5ef00e6028c0f6803d008601cc05181ed007a17bc40e80b6807b17bc05385ed0b82042c083818d212600f440e881f1fda10f40aa82d52126006c05380d31cd601ec9d18b49033e4bdc1b393fe807b006c2f780e91036033c98f801502c200f2067c01b0efa187c0418161031e0c4c0a140b79eca02dc98f80f48087010c1e2931f04ce4f62051c201019e17b42f78d8f237e043c07d802f037a01cc2ea811f024a2ad40e481d90146348c0ca89090a3e238487f8210824b033c2f785ed00e6363c8df810f01f600bc08f8011035e07c208fc6c90425043e6eb82671b9103ee2f68201019e06f429480730bde01ea067c5ef103a207c6ef8db71b360b1499180b113ce067a039d3e700e6500c0d685ef103a033c7f5931f0036020c1cf82d0819f033c9ec82670085033e085808787fe006a039c277010e214c039881f061d021e2ea85ed035a09dc058819f010e033c301890720d203ec1ff8dca81f702c40cf81ad0bda17bc294819501f6028c57993e3154503ee0d68add27c62a7a051d1590ce204ac3b780a2819f09dc0d680cf050d01ce42980731bbe1d0c4c940cf8162067c39480fb15f655cc02c40a38bda17bc051881d1b1e46fc0be40a39b3646fc2964091812206b4051409195f206ec0e340758cee1a0c048807481632174058878f044902c642e882303ba02c46db927b0fc902c694f8537274501560878181040900d6058908104320012013c02702a2032c0f64027804e05fc60d81ec804f054473186ad02fe187430b8055004e00bca1e8e63039a094c0ad80fe804f00d401381470c3a0bb4192405582a2051c0bf861716de398c25d810b020e0aac02a86cf22be0754a9f81fa80ab398c01381470d56187430b80551cd602ce5b78e63097620641728a33124a0b6c1b5818e80ab2dbc8148e62806b398c5b786170c3a02cc08f8151005e051c0bf805509861db409c827d055a041c067803480ab14fc0a38e630d561ab402a81390bfe4a0202ace6316de047c30b861d016605440a3817f055a041c06780cb04fa015208fc61d0c2e25947f840b382b63fc202ac02f031200d60d280ff1eed009e013811f029e) (ReplayFast.packedGroup 6 0x22ec16a91af008e27da027c00503fe06b439482d3115a21c40518e13009e0cbc0f181db1d6d013e0228f2e809b06b406d8197056a001c001804c803b06ac0f880070006065c15a81ad01b6028c9f5801d009b07940dc870f018d001e0018091009e065c15a81ad01b601c414683e719a24a240ba8007009901c60388007806200b400393ec80e30cbc001809101a617a40cb82b5035a036c1198c4304fe518c03880a3033605b482b8959217a4184983943329aa203c11d8213005e1af403b80b3120603bc04c8156809b05540d680db07ce25e4026835481bb18ec04740d58e22035206dc28f000a0762069c3af074e0762067c09d017102a6054802e819b131c065c755005d018e031802e8193028c9f540798eb21b7403c40c7814603041f69162816f02dc04540c5816e00ba061c081003503061f680a3032502fe12184ec8177044c0fa40b9822a07d2037c06f03e901b603681f4816f0afc0fa405f80be07d202ac05503e9027e04f81f48167149c0fa40ab8a3607d2054c52103e9029e08481f4814b042c0fa406b80d607d2051c0cb03e9019603281f4814303240fa409d819a07d204dc0bf03e9026604e81f4812f03040fa4043808606f204ac173025100d65ed8034804b03b4012408f8006551a046c003089902260019086810b000c36f4081800606a203fc0030dc501f600192c880f7000c316407988f60652039c427032901be292819480db01b40ca40678d1e0652031c68b0329017e037819480b31a040ca405580ce0652028c59d0329012e0fc81ad1519005e00182a280170e9c00d400583da000c0d680170122002c1208005033e012c4d4819a80970794ab74005801606bc13a804b04f206bc15e81ad0016090400280f122ca48a402a404b835a002c12082c103e9002e0488005035e03c400b8275035a04fc0cd87f1057a0b8cae281af012200140788017027e069c20a804b023a09d4171800b035a066c3f888d712b217e416f855f0aca1ba4028805f00b2084c3d4856f00be07d403181a3239d018e15d826c80bf09d40668f050d722e8a02cc497032a06b40fa82e900be025c9ac8dcb04de10dc7a940518a4206ac0fa404b800a06bc0788017027e067c04881ad03361fc413a804b12b242f415e82e31765012e3f8813f00a1002e04881af000a03c400b813f034e10540d6819b0fe2055413a842900162564025819f00a30b8c8ba404b8a3a12443dc85a10d1604cc9e3912a801702443f885e9035e4184025811d0015012e83081ad035e079c048819f023a47ba005c7b9124d001610081af035a002c01786f109a2005c13a81ed057a000c048811d0b6e012c10e800507d646d4ae1848480971c8c0d28f728017002c02881ed057a005c0d68bdb033e012c04880591356079a02cc017009602441ce83eb000a05543e085fd04ea14e42ce9005227e013c588823d00de40e42368ed91d460834136405180161ca40d6812e80971ca40d68805039d002e02c800b0bba012c0ca9333120e41a447284ff0dee137c27485b1050a018a005c1ed035a046c0018091034e1fc420a800b128e4adc15e404b809606b40cd807313e2201400b87f1035e069c20a81ed00f2067c028918080f31a2c9ac407380b201cc2c7868b0b421fc437b801712861dbc03c8833079e06bc15e40798bd2256433790610a9205ec15340738dee20140cf81b90b1a1ddc3d691810112256c35e89010f9a52ca02cc1ad033501560d680050335005e00b81ed056e06b40cd8059040100d6002803510ae1ed48f84017802e012a029c16902e1005e0f681ad035607d415b882d002e0b541ea81af100a069c3f89153082a01464ac9061001717a440281ad0366496c40782130d7a002c041404f875e006a025c003012100e60618010806f04440fa400380060802015c0dd04ca09346d640298e96077200fcd4908b611846a340159dde3ba422e8d4a802711fc0ca801b002600a43b0845d04be34b2009c47f032a006c009801508c21c8200ac7530035004e22d845f1a210036006826500a500366e482611d01000e0098003007200340858015003500360258013000600e47318037001a02a44ce8043009e00bc058819f003e398c01b88fb005607b42ff809b10265412027c073284203fa025c00d000603a400940398006004c0068feb263e006c0418144801b00e42938525000600340288082807300e4009809f022a012c06381ec8097004c01c81150036091404f802b0096029439f8299280207dc09683990295012e01c801b0006005600a8167026d00e6001800d0106004c04e810b23da039418b400d80260274001802b00723cb400688270012246c0a2800e8073004c001802b1cc62024893882906160514085801a801b004c04f802b0a7e000c04e80991fb63294055873f03d900260a2801a8007004c006809d1f960034009809d000647b400480e5274500360098003021600b4054912f001a18ec9d1806f273210e494f8245010202148af8ff123da00ac01c881510323e5c10f857923d20a240b287a4807306540709403007201ec7ad400d8056325c46e8f97102a39aa001c0131fda004c0018649001a012c36c80a9006e07743a5874f0189012e00980030c92065400d804b097603cc0258013013e091436d813c809700bc00680030036004c05490370dfe)))) (q (q (ReplayFast.packedGroup 6 0x3ac220859911120ffc66c40118002004401f401b800a000400580f101d20a84147800301221fc4909801127c9002e054801b017600b460c800b031a173c050401d800e00040d082b48023031402f80b8801730641444007837600060f6800501be165400582d50426000427a80a9018a4b7409d89070912004422088b711ca41a426d86e90056066c01980c7033e017406b82568003001406f85950042024c109800b0002001c09d809d00360064804802d0052014a003c1b71216236448488e1120e239428285d9091200448e884a3015a1ba435e80b9105e0332000c00501be165410985d90042024c00582d5004e04ec0178489289e242448588e11202128c35e8001033e008c0038f9900a20392000c005003a00cc03180010dd2032a003c00501be009c10985950276513c2ec800b05aa011400380230121009e010809d003602fc804802d00aa124a003c00500160b543d7821301be17640108093027600bc244944f194e32fc48389090cbe239447084a109461064403808b000e009a015d05704fd008600282130006024406f8021018a566413f402181be02ec015802f013a07b2008c14d10ed002e008819f01da09fc0aa800b0336032412b80df000a084c2ec89cd005e141404e818d0b9e13d405f400b800a03b40aa956f0182577401080db0016002401780428023001410980df002209fa00dc0a9019d0046002801d0122030c1cd86cd2b320044036805f00c601f4980826d043607b481c801b01a100be002802e8033027400c402f85e2084a015c005000600ac02b89d50379007e00f802e806700d4017402981aa00ba013c079005d008609f802e803b02c4017401b820200ba00cc061005d005e394807e802b215c017401390a600ba006c74f005d002e3a4802e80131d0401740058466000c002806f016600bc005826d0cce002406188c5014a0032005c081002e002c00a8012802f0014052801a802b0054025810c802b01ac047400b802602440048005016600bc0d28017001600847b58dd5014e01ac3998e1303da3dcc0c180d1004a08b2005c091000a02cc0d280170156002c07c8014802f002400280b3005e01bc25a84bb014a1b1c034401580120014059802f024e12ec1328dea802700140598040801b036406e803a8017500c0714009800a02cc017803901f600140138d8f010602940044005801600cc002800d005e0074009855d01de03d2009c00d0066007400280f8801700142648033001a002c01b801d1b6d003601980050016004c0f6807709921b5c3688029002a003402380311e6a4c0403282290176026c7dd8019002e02544a880f68053001403b84c9002655540148db72732013a023c00500ee13240f6800b002600540068031009202ea019c005008e02bc03b84c90dae1b4402680330e82234a026c047000a01dc26481ed006a067c005801307d60204a2882ef008a0962024c04901364a2400c40378d5e0374044804d0019005601b8fbb0029013e7dd8036803b000c0d2400b800a004c02380770992002c5b78fbb0175002e023800500ee132436886d70026002c6db955500e602dc02f88e280173eec0798c44800b002c00e804700ce016467c80290009011e0098040803b002c009801d0082030c9cc8029078900760058099013e007403b804701724e6401480e6808f47b4061401d80060244017850f003a47b4069801a803b00bc280850f00060244363800b0026011c1d3801100f60072023c02f0a1e036a005c01300160106017803985960a7a005c099002601dc01c801523da01dc00980990072005404f80410015005600d824d002900e69d787250ea9002e001809104da00e400582b104ad00e603a8081001d0076a8f80f08027004c01c80770992007404b80ba803b030c9f68fcb260236dc114874100960aaa009c039003a027c04c80130eb60204023800e8027026404f80132746011e06191ed0083019402040138132027c01c8077003a2db4009874123da3f2c9be8041808207b201cc081005e007401c8047011a013c042873b1b2d021600e802f0006027c04281a5011f310c0f6404f803a011c129805705960a7414d809f02de013c70481851e9502167b5873b1ec901d63ad930103b9012e05181ec803b007407d80278c5e00a4042808f004d007600180bd02f2027c04c80fb0106002400e818f00ca47b40178a2500321a34a35804b00e903ee9cc80c2817b02f49ce80058106051400240bd817a132207cc30f011a366a006c057001a116c6cb40f5811e36da039c06d00e6022a050c44f014213b2079c05f006d03be31c86330199012e17581ec808f011c39d87351ed1007e0f6827f01220e4479282b9012209fc1c880b5014630ec1f6870f1c060a4479584d700950056045801f002903b60fb804e8003000416740e98002081a072c001055d038e000828081c3000412a40df80020762038c00115f5013e000814a809b18e4042404782423d7200ec091028a0572003c05f001d001600781dc800306bc001811d003a001c0cf8003032e0ad40d680db0356028c026800104e201940358f2f04f60f9c18d4001803a06b406d81ab009a33cc0cb82b50146384c0ff8007033e166c0018091045e08d40028729109a0b4c0cd88ad115622bc3f888711106000402791751ea2416c4ad83e72386) (ReplayFast.packedGroup 3 0x4c0008091072200241f583ed1086003c00a819f017600346c78471008a1274070400f800a307c016800f2012019405a8f331745002600280230012307c01684588013008c00380090062012422c40099b1e2dbc35780092192031c124400ba8060002003c1ed000e002c00080a305660a3a005c00700e2001400385f70542007400580f10912006c9f5827f051a415c3d8895b12ba257c46c88bb11ce004427a80c500421372011c08700010086062827f00024fac00580f101d200f422084f5051a1ec40c185f700b602942b381490b32558c44490fd004a0ffc6394011800a4fac146800b01e20a8400081490022)) (q (ReplayFast.packedGroup 2 0xb52002c0050013000c0048090800300e4000401182be0002007d131000100368cc80008017142c0004005800a084a004c0050002005c0b540078fea09fa000c23303da002c0028023001a029c13f800700260004048839100120fac00a819f0032011400f8f2504da0384075805e801b0014011827f000e) (q (ReplayFast.packedGroup 1 0x37c2ca801104fd0006002819b01da30ec000400583da001406f800b0b2a4b744839069001a095c0038013001e04ea006c00d04fd004e3bf827f20ae) (ReplayFast.packedGroup 0 0x12000c00080910276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31594 : (runProg 6 (evenMask 217) (s31594,get4 s31594 0) p31594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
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
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31594 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3145 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z990 24),Z4816,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),Z5768,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u16 Z2450 16),(R Z7119 u94 94),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u65 Z225 65),Z3359,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1154 24),(R Z5125 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1887,Z6120,Z1887,Z1887⟩,⟨Z2666,(R Z7454 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u24 Z372 24),Z3733,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1316,(R Z5189 u78 78),Z1316,Z1316⟩,⟨Z2055,Z6690,Z2055,Z2055⟩,⟨Z2815,(R Z7689 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z696,(R Z4152 u78 78),Z696,Z696⟩,⟨Z1483,Z5547,Z1483,Z1483⟩,⟨(R u107 Z2238 107),Z6906,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2973,Z7834,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3205,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1006 24),(R Z5057 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1756,(R Z5802 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z7198,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3501,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1192,(R (R Z5141 u78 78) u93 93),Z1192,Z1192⟩,⟨Z1965,Z6330,Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R Z7485 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5258 u93 93),Z1343,Z1343⟩,⟨Z2085,(R Z6763 u64 64),Z2085,Z2085⟩,⟨Z2836,(R (R Z7733 u92 92) u94 94),Z2836,Z2836⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z4296 u112 112),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1531,(R Z5627 u112 112),Z1531,Z1531⟩,⟨(R u107 Z2276 107),Z6952,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3244,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z5075 u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨(R u43 Z1789 43),(R Z5846 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R (R Z7248 u92 92) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z3589,Z329,Z329⟩,⟨(R u24 Z1211 24),(R Z5157 u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1988,Z6518,Z1988,Z1988⟩,⟨(R u22 Z2743 22),(R Z7578 u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z510 u78 78),Z3863,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1383,(R Z5305 u112 112),Z1383,Z1383⟩,⟨Z2155,(R Z6808 u92 92),Z2155,Z2155⟩,⟨Z2868,(R Z7759 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4680,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1580,(R Z5693 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2317 109),(R Z6997 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3305,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 (R u22 Z1107 22) 24),(R Z5108 u78 78),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1856,Z6010,Z1856,Z1856⟩,⟨Z2633,(R Z7413 u92 92),Z2633,Z2633⟩⟩,⟨⟨Z349,Z3672,Z349,Z349⟩,⟨Z1284,(R (R Z5173 u78 78) u112 112),Z1284,Z1284⟩,⟨Z2021,(R Z6584 u94 94),Z2021,Z2021⟩,⟨(R Z2783 u86 86),(R (R Z7604 u64 64) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3886,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1420,Z5393,Z1420,Z1420⟩,⟨(R u43 Z2214 43),(R Z6852 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R Z7784 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z960,(R Z4762 u78 78),Z960,Z960⟩,⟨Z1606,(R (R Z5738 u93 93) u112 112),Z1606,Z1606⟩,⟨(R u45 Z2335 45),Z7027,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3179 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z994 24),(R (R Z4854 u93 93) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R Z5774 u112 112),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2495 49),(R Z7139 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3405,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,(R Z5129 u78 78),Z1160,Z1160⟩,⟨(R u45 Z1892 45),Z6182,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R Z7458 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z386,Z3759,Z386,Z386⟩,⟨Z1320,Z5198,Z1320,Z1320⟩,⟨Z2062,Z6717,Z2062,Z2062⟩,⟨Z2819,(R (R Z7696 u64 64) u92 92),Z2819,Z2819⟩⟩,⟨⟨Z761,(R Z4168 u78 78),Z761,Z761⟩,⟨Z1490,(R Z5567 u112 112),Z1490,Z1490⟩,⟨Z2242,Z6915,Z2242,Z2242⟩,⟨Z2979,(R Z7841 u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3209 u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R (R Z5062 u78 78) u93 93),Z1018,Z1018⟩,⟨Z1771,(R Z5810 u112 112),Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z7216,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3527,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1196 u88 88),(R (R Z5145 u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1973,Z6352,Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z7526 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3826,Z455,Z455⟩,⟨(R (R Z1356 u92 92) u94 94),Z5269,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2094,(R Z6784 u94 94),Z2094,Z2094⟩,⟨Z2840,(R (R Z7737 u92 92) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z787 16),(R Z4404 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u22 Z1536 22),(R Z5644 u112 112),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2300 45),Z6963,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2998⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3260,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5080 u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u107 Z1818 107),(R Z5856 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),(R Z7261 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z333,Z3613,Z333,Z333⟩,⟨(R u24 (R u22 Z1215 22) 24),(R Z5161 u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z1992,(R (R Z6536 u92 92) u94 94),Z1992,Z1992⟩,⟨(R u22 Z2750 22),(R Z7589 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3874,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1403,Z5336,Z1403,Z1403⟩,⟨Z2178,Z6812,Z2178,Z2178⟩,⟨Z2874,(R Z7769 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z923,(R Z4708 u112 112),Z923,Z923⟩,⟨Z1584,(R Z5701 u112 112),Z1584,Z1584⟩,⟨(R u109 Z2323 109),(R Z7002 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3067⟩⟩,⟨⟨⟨Z177,(R Z3314 u112 112),Z177,Z177⟩,⟨(R u24 (R u22 Z1111 22) 24),(R Z5112 u78 78),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1866,Z6042,Z1866,Z1866⟩,⟨Z2648,Z7418,Z2648,Z2648⟩⟩,⟨⟨Z353,Z3686,Z353,Z353⟩,⟨(R Z1304 u81 81),(R Z5177 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2038,(R Z6588 u94 94),Z2038,Z2038⟩,⟨Z2787,Z7613,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z589 12),Z4004,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u12 Z1425 12),(R Z5409 u112 112),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 Z2225 43),Z6865,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7788 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z970,(R Z4766 u78 78),Z970,Z970⟩,⟨Z1616,(R (R Z5746 u93 93) u112 112),Z1616,Z1616⟩,⟨(R u45 Z2339 45),(R Z7033 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3184 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z4876,Z998,Z998⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5782 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7143 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3452,Z244,Z244⟩,⟨Z1167,(R (R Z5133 u78 78) u112 112),Z1167,Z1167⟩,⟨(R u109 Z1930 109),Z6222,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,Z7469,Z2674,Z2674⟩⟩,⟨⟨(R Z402 u88 88),Z3763,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1324,Z5225,Z1324,Z1324⟩,⟨Z2067,Z6725,Z2067,Z2067⟩,⟨Z2823,(R Z7702 u94 94),Z2823,Z2823⟩⟩,⟨⟨(R Z774 u80 80),(R Z4176 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1523,(R Z5579 u112 112),Z1523,Z1523⟩,⟨(R u43 Z2247 43),Z6938,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R Z7847 u64 64),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3234 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5066 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1775,(R Z5828 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z7225,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3555,Z309,Z309⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z5149 u78 78),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1980,(R Z6410 u92 92),Z1980,Z1980⟩,⟨(R u113 Z2718 113),(R Z7533 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u12 Z474 12),Z3831,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1361,Z5276,Z1361,Z1361⟩,⟨(R Z2101 u112 112),Z6791,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2846,(R Z7743 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4536 u93 93) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1572,(R (R Z5658 u93 93) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6967,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3291,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R Z5085 u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u107 Z1830 107),(R Z5865 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z7269,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3637,Z340,Z340⟩,⟨(R u24 Z1220 24),(R Z5165 u78 78),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z1996,(R (R Z6565 u64 64) u92 92),Z1996,Z1996⟩,⟨Z2763,(R Z7595 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z554 107),Z3878,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),(R Z5363 u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2201,(R (R Z6839 u92 92) u94 94),Z2201,Z2201⟩,⟨Z2883,(R (R Z7775 u64 64) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4752 u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1588,(R Z5718 u93 93),Z1588,Z1588⟩,⟨(R u109 Z2327 109),(R Z7006 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3322,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1115 22),(R (R Z5116 u78 78) u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1876,(R Z6062 u92 92),Z1876,Z1876⟩,⟨Z2654,(R Z7435 u94 94),Z2654,Z2654⟩⟩,⟨⟨(R u24 Z359 24),Z3708,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1308,(R Z5181 u78 78),Z1308,Z1308⟩,⟨Z2047,(R Z6596 u94 94),Z2047,Z2047⟩,⟨Z2797,Z7619,Z2797,Z2797⟩⟩,⟨⟨(R u45 Z637 45),(R Z4124 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u12 Z1429 12),(R Z5527 u112 112),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u107 Z2229 107),Z6878,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,(R (R Z7793 u64 64) u94 94),Z2947,Z2947⟩⟩,⟨⟨Z980,(R Z4779 u112 112),Z980,Z980⟩,⟨(R Z1620 u93 93),Z5754,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7044 u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3195,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1002 24),(R Z4894 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1731,Z5792,Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z7189,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3462,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1188,(R Z5137 u78 78),Z1188,Z1188⟩,⟨Z1955,Z6308,Z1955,Z1955⟩,⟨Z2678,(R Z7478 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R Z5247 u93 93),Z1330,Z1330⟩,⟨Z2078,Z6744,Z2078,Z2078⟩,⟨Z2832,(R Z7711 u64 64),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z779 16),Z4200,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u22 Z1527 22),(R (R Z5603 u93 93) u112 112),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6942,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3238,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5070 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1780,(R Z5838 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z7240,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z323,Z3574,Z323,Z323⟩,⟨(R u24 Z1206 24),(R Z5153 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1984,Z6428,Z1984,Z1984⟩,⟨(R u113 Z2726 113),(R Z7545 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,Z3859,Z505,Z505⟩,⟨Z1367,(R Z5293 u112 112),Z1367,Z1367⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2856 24),(R (R Z7747 u64 64) u92 92),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z4604 u112 112),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1576,Z5669,Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R Z6982 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨Z139,Z3297,Z139,Z139⟩,⟨(R u22 Z1103 22),(R (R Z5104 u78 78) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1843,Z5978,Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z7288,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z345,Z3654,Z345,Z345⟩,⟨Z1266,(R Z5169 u78 78),Z1266,Z1266⟩,⟨Z2015,(R Z6577 u94 94),Z2015,Z2015⟩,⟨Z2774,(R Z7600 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R Z559 u76 76),Z3882,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1415,Z5379,Z1415,Z1415⟩,⟨Z2205,(R Z6848 u94 94),Z2205,Z2205⟩,⟨(R Z2891 u88 88),(R Z7779 u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z941,(R (R Z4757 u78 78) u93 93),Z941,Z941⟩,⟨Z1592,(R Z5729 u93 93),Z1592,Z1592⟩,⟨(R u45 Z2331 45),(R Z7021 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3351,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1150 24),(R Z5121 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1882,Z6074,Z1882,Z1882⟩,⟨Z2662,(R Z7448 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u24 Z365 24),Z3716,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1312,(R (R Z5185 u78 78) u112 112),Z1312,Z1312⟩,⟨Z2051,Z6616,Z2051,Z2051⟩,⟨Z2809,(R Z7626 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z682 16),(R Z4144 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1467,(R Z5539 u93 93),Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z6897,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2959,(R Z7826 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R Z985 u81 81),Z4785,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1625,Z5761,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7098 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3153 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R Z4821 u112 112),Z991,Z991⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R Z5769 u112 112),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R Z2456 u64 64),(R (R Z7128 u92 92) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3382,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),(R Z5126 u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1888,(R Z6134 u94 94),Z1888,Z1888⟩,⟨Z2667,(R Z7455 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3735,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1317,(R Z5190 u78 78),Z1317,Z1317⟩,⟨Z2057,Z6694,Z2057,Z2057⟩,⟨Z2816,(R Z7693 u92 92),Z2816,Z2816⟩⟩,⟨⟨Z724,(R Z4156 u78 78),Z724,Z724⟩,⟨Z1487,Z5550,Z1487,Z1487⟩,⟨(R u107 Z2239 107),(R Z6907 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,(R Z7836 u64 64),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3206 u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1007 24),(R Z5059 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1768,Z5803,Z1768,Z1768⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7200,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3505,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,(R (R Z5142 u78 78) u93 93),Z1193,Z1193⟩,⟨Z1967,Z6334,Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z7492 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3803,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1353,(R (R Z5263 u93 93) u112 112),Z1353,Z1353⟩,⟨Z2087,Z6779,Z2087,Z2087⟩,⟨Z2837,(R (R Z7734 u92 92) u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4400,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1532,(R Z5633 u112 112),Z1532,Z1532⟩,⟨(R (R Z2294 u76 76) u112 112),Z6955,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z2995⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3246,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z5076 u78 78),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u43 Z1802 43),(R Z5853 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),(R Z7253 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z330,Z3591,Z330,Z330⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z5158 u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1989,Z6528,Z1989,Z1989⟩,⟨Z2746,(R Z7579 u94 94),Z2746,Z2746⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3866,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1384,(R Z5306 u112 112),Z1384,Z1384⟩,⟨Z2175,(R Z6809 u94 94),Z2175,Z2175⟩,⟨Z2869,(R Z7764 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4696 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1581,(R Z5698 u112 112),Z1581,Z1581⟩,⟨(R u109 Z2320 109),(R Z6999 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨Z164,Z3308,Z164,Z164⟩,⟨(R u24 (R u22 Z1108 22) 24),(R Z5109 u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1858,Z6018,Z1858,Z1858⟩,⟨Z2645,(R Z7414 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z350,Z3677,Z350,Z350⟩,⟨Z1290,(R Z5174 u78 78),Z1290,Z1290⟩,⟨Z2022,(R Z6585 u94 94),Z2022,Z2022⟩,⟨(R Z2784 u86 86),Z7608,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z3980 u78 78),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u12 Z1421 12),Z5399,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2216 43),(R Z6853 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),(R Z7785 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z967,(R (R Z4763 u78 78) u112 112),Z967,Z967⟩,⟨Z1607,(R (R Z5743 u93 93) u112 112),Z1607,Z1607⟩,⟨(R u45 Z2336 45),(R Z7030 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3180 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),(R Z4863 u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5779 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2499 49),(R Z7140 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3434,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R Z5130 u78 78),Z1161,Z1161⟩,⟨(R u109 Z1918 109),(R Z6198 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,(R Z7459 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z392,Z3760,Z392,Z392⟩,⟨Z1321,(R Z5203 u112 112),Z1321,Z1321⟩,⟨Z2063,Z6718,Z2063,Z2063⟩,⟨Z2820,(R Z7697 u94 94),Z2820,Z2820⟩⟩,⟨⟨Z764,(R (R Z4169 u78 78) u112 112),Z764,Z764⟩,⟨Z1491,(R Z5572 u112 112),Z1491,Z1491⟩,⟨(R u43 Z2243 43),(R Z6916 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2982,Z7843,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3210 u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z5063 u78 78),Z1019,Z1019⟩,⟨Z1772,(R Z5818 u112 112),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z7217 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3545,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1197 u88 88),(R (R Z5146 u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,(R Z6366 u94 94),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R Z7527 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,Z3827,Z459,Z459⟩,⟨(R Z1358 u94 94),Z5270,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2096 u112 112),Z6786,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2841,(R (R Z7738 u92 92) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4408,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u22 Z1537 22),(R Z5645 u112 112),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2301 45),Z6964,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3261,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),(R Z5082 u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u107 Z1819 107),Z5860,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z7262 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z334,Z3620,Z334,Z334⟩,⟨(R u24 (R u22 Z1216 22) 24),(R Z5162 u78 78),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z1993,(R Z6541 u92 92),Z1993,Z1993⟩,⟨(R u22 Z2752 22),(R Z7590 u92 92),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u43 Z528 43),Z3875,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1404,Z5353,Z1404,Z1404⟩,⟨Z2196,Z6813,Z2196,Z2196⟩,⟨Z2877,(R Z7770 u94 94),Z2877,Z2877⟩⟩,⟨⟨Z924,Z4712,Z924,Z924⟩,⟨Z1585,(R (R Z5712 u93 93) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2324 109),(R Z7003 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3072⟩⟩,⟨⟨⟨Z179,(R Z3315 u112 112),Z179,Z179⟩,⟨(R u22 Z1112 22),(R Z5113 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1869,Z6044,Z1869,Z1869⟩,⟨Z2650,Z7419,Z2650,Z2650⟩⟩,⟨⟨(R u16 Z355 16),Z3690,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5178 u78 78) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2043,(R Z6590 u94 94),Z2043,Z2043⟩,⟨Z2790,Z7614,Z2790,Z2790⟩⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,⟨Z1426,(R Z5411 u112 112),Z1426,Z1426⟩,⟨(R u107 Z2226 107),(R Z6868 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z971,(R Z4767 u78 78),Z971,Z971⟩,⟨Z1617,(R Z5750 u93 93),Z1617,Z1617⟩,⟨(R u109 Z2360 109),(R Z7035 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3185,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R Z4878 u112 112),Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5784,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3456,Z247,Z247⟩,⟨Z1185,(R Z5134 u78 78),Z1185,Z1185⟩,⟨(R u109 Z1931 109),Z6226,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,Z7470,Z2675,Z2675⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3765,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1325,(R Z5230 u112 112),Z1325,Z1325⟩,⟨Z2069,Z6727,Z2069,Z2069⟩,⟨Z2828,(R Z7703 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z775 u80 80),(R Z4180 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u22 Z1524 22),(R Z5580 u112 112),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u43 Z2248 43),Z6939,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2987,(R Z7850 u64 64),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3235 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5067 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1777,(R Z5829 u112 112),Z1777,Z1777⟩,⟨(R u113 Z2551 113),(R Z7226 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z310,Z3566,Z310,Z310⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z5150 u78 78),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1981,(R Z6414 u94 94),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z7534 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3847,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1362,(R Z5280 u112 112),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6792 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2847 24),(R Z7744 u92 92),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4569 u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1573,(R Z5662 u93 93),Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z6968,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3292,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1100 22),(R Z5086 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,(R Z5866 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z7271 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z341,Z3641,Z341,Z341⟩,⟨(R u24 Z1226 24),(R Z5166 u78 78),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2000,(R (R Z6568 u64 64) u92 92),Z2000,Z2000⟩,⟨Z2768,(R Z7597 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z556 107),Z3879,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1410 u92 92),(R (R Z5368 u93 93) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2202,(R Z6843 u92 92),Z2202,Z2202⟩,⟨(R Z2888 u88 88),(R Z7776 u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z933 u81 81),(R Z4754 u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1589,(R (R Z5720 u93 93) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2328 109),(R Z7007 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3325,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1120 22),(R Z5117 u78 78),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1877,(R Z6065 u94 94),Z1877,Z1877⟩,⟨Z2659,Z7442,Z2659,Z2659⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3710,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1309,(R Z5182 u78 78),Z1309,Z1309⟩,⟨Z2048,(R (R Z6597 u64 64) u94 94),Z2048,Z2048⟩,⟨Z2801,(R Z7622 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u109 Z657 109),(R Z4128 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u12 Z1430 12),Z5531,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2230 107),(R Z6880 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R (R Z7795 u64 64) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z981,Z4780,Z981,Z981⟩,⟨(R Z1621 u93 93),(R Z5756 u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7049,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3196,Z35,Z35⟩,⟨Z1003,(R Z4895 u112 112),Z1003,Z1003⟩,⟨Z1742,Z5796,Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z7191,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3464,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1189,(R (R Z5138 u78 78) u93 93),Z1189,Z1189⟩,⟨Z1956,(R Z6310 u92 92),Z1956,Z1956⟩,⟨Z2679,Z7479,Z2679,Z2679⟩⟩,⟨⟨Z429,Z3794,Z429,Z429⟩,⟨Z1333,Z5248,Z1333,Z1333⟩,⟨Z2079,Z6751,Z2079,Z2079⟩,⟨Z2833,(R Z7722 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z780 16),Z4208,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u22 Z1528 22),Z5611,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6945 u64 64),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3239,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z5071 u78 78),Z1042,Z1042⟩,⟨Z1781,Z5839,Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z7244,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z324,Z3575,Z324,Z324⟩,⟨(R u24 Z1207 24),(R Z5154 u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1985,Z6440,Z1985,Z1985⟩,⟨Z2731,Z7548,Z2731,Z2731⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3860,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1371,(R Z5298 u112 112),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2859 24),(R Z7750 u92 92),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4632 u112 112),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1577,Z5670,Z1577,Z1577⟩,⟨(R u109 Z2314 109),Z6990,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨Z141,Z3299,Z141,Z141⟩,⟨(R u22 Z1104 22),(R Z5105 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1849,(R Z5990 u92 92),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7401 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z346,Z3656,Z346,Z346⟩,⟨Z1275,(R Z5170 u78 78),Z1275,Z1275⟩,⟨Z2017,(R Z6578 u94 94),Z2017,Z2017⟩,⟨Z2777,(R Z7601 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3883,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u12 Z1416 12),Z5381,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2206,(R Z6849 u94 94),Z2206,Z2206⟩,⟨(R Z2892 u88 88),(R (R Z7781 u64 64) u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z957,(R Z4758 u78 78),Z957,Z957⟩,⟨Z1603,(R (R Z5733 u93 93) u112 112),Z1603,Z1603⟩,⟨(R u45 Z2332 45),Z7022,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3083⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3352,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1151 24),(R (R Z5122 u78 78) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1884,Z6086,Z1884,Z1884⟩,⟨Z2663,(R Z7449 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3719,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1313,(R (R Z5186 u78 78) u112 112),Z1313,Z1313⟩,⟨Z2052,Z6658,Z2052,Z2052⟩,⟨Z2810,Z7628,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4148 u78 78) u93 93),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1471,(R Z5541 u93 93),Z1471,Z1471⟩,⟨(R u107 Z2235 107),(R Z6900 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2962,Z7827,Z2962,Z2962⟩⟩,⟨⟨(R Z986 u81 81),Z4789,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u24 Z1630 24),(R Z5763 u112 112),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7100,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z4833 u112 112),Z992,Z992⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z5770,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2490 49),(R Z7133 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3385,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1156 24),(R (R Z5127 u78 78) u93 93),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1889,(R Z6136 u94 94),Z1889,Z1889⟩,⟨Z2668,(R Z7456 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z380,Z3756,Z380,Z380⟩,⟨Z1318,(R Z5191 u78 78),Z1318,Z1318⟩,⟨Z2060,Z6713,Z2060,Z2060⟩,⟨Z2817,(R Z7694 u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z732 16),(R Z4160 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1488,(R Z5554 u112 112),Z1488,Z1488⟩,⟨(R u107 Z2240 107),(R Z6908 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2976,Z7837,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3207 u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1008 24),(R Z5060 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1769,(R Z5807 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R Z7201 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3506,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1194,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1194,Z1194⟩,⟨Z1970,Z6336,Z1970,Z1970⟩,⟨(R u49 Z2694 49),Z7497,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5267 u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2088,Z6780,Z2088,Z2088⟩,⟨Z2838,(R (R Z7735 u92 92) u94 94),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z785 16),(R Z4401 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u22 Z1533 22),(R Z5638 u112 112),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2298 45),(R Z6961 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3252,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R Z5077 u78 78) u93 93),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1807,(R Z5854 u112 112),Z1807,Z1807⟩,⟨(R u49 Z2579 49),(R Z7255 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3593,Z331,Z331⟩,⟨(R u24 (R u22 Z1213 22) 24),(R Z5159 u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z1990,(R (R Z6533 u92 92) u94 94),Z1990,Z1990⟩,⟨Z2748,Z7586,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨Z1385,Z5330,Z1385,Z1385⟩,⟨Z2176,Z6810,Z2176,Z2176⟩,⟨Z2871,(R (R Z7765 u64 64) u92 92),Z2871,Z2871⟩⟩,⟨⟨Z883,(R Z4700 u112 112),Z883,Z883⟩,⟨Z1582,(R Z5699 u112 112),Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R (R Z7000 u64 64) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3047⟩⟩,⟨⟨⟨Z173,(R Z3311 u112 112),Z173,Z173⟩,⟨(R u24 (R u22 Z1109 22) 24),(R (R Z5110 u78 78) u112 112),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1859,Z6034,Z1859,Z1859⟩,⟨Z2646,Z7415,Z2646,Z2646⟩⟩,⟨⟨Z351,Z3680,Z351,Z351⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z5175 u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2032,(R Z6586 u94 94),Z2032,Z2032⟩,⟨(R Z2785 u86 86),(R Z7611 u64 64),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u12 Z579 12),Z3984,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1422,(R Z5403 u112 112),Z1422,Z1422⟩,⟨(R u43 Z2222 43),(R (R Z6855 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R (R Z7786 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z968,(R Z4764 u78 78),Z968,Z968⟩,⟨Z1608,(R (R Z5744 u93 93) u112 112),Z1608,Z1608⟩,⟨(R u45 Z2337 45),Z7031,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3181 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z996 24),Z4868,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R Z5780 u112 112),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(R Z7141 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3437,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1164,(R Z5131 u78 78),Z1164,Z1164⟩,⟨(R u109 Z1924 109),(R Z6200 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,(R (R Z7460 u64 64) u94 94),Z2672,Z2672⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3761,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1322,Z5223,Z1322,Z1322⟩,⟨Z2064,(R Z6721 u92 92),Z2064,Z2064⟩,⟨Z2821,(R Z7699 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4171 u78 78) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1520,(R Z5577 u112 112),Z1520,Z1520⟩,⟨(R u43 Z2245 43),Z6933,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2984,Z7844,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R Z5064 u78 78),Z1025,Z1025⟩,⟨Z1773,Z5819,Z1773,Z1773⟩,⟨(R u49 Z2530 49),(R Z7218 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3547,Z300,Z300⟩,⟨(R Z1198 u88 88),(R (R Z5147 u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,(R Z6368 u94 94),Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R (R Z7530 u64 64) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3829,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5272 u112 112),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2099 u112 112),Z6788,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2843,(R (R Z7739 u92 92) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4452 u112 112),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1538,(R Z5646 u112 112),Z1538,Z1538⟩,⟨(R u45 Z2306 45),Z6965,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3262,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R (R Z5083 u78 78) u112 112),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u107 Z1827 107),(R Z5863 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z7263 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z335,Z3633,Z335,Z335⟩,⟨(R u24 (R u22 Z1217 22) 24),(R Z5163 u78 78),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨Z1994,(R Z6550 u92 92),Z1994,Z1994⟩,⟨(R u22 Z2754 22),(R Z7593 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u43 Z531 43),Z3876,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),(R Z5358 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,Z6814,Z2197,Z2197⟩,⟨Z2878,(R Z7771 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z4716,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1586,(R Z5715 u93 93),Z1586,Z1586⟩,⟨(R u109 Z2325 109),(R Z7004 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨Z180,(R Z3316 u112 112),Z180,Z180⟩,⟨(R u22 Z1113 22),(R Z5114 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1873,Z6050,Z1873,Z1873⟩,⟨Z2651,(R Z7422 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u24 Z356 24),Z3691,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5179 u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2044,(R Z6592 u94 94),Z2044,Z2044⟩,⟨Z2795,(R Z7617 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z628 45),(R Z4032 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u12 Z1427 12),(R Z5516 u112 112),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2227 107),Z6870,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z7791 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z972,Z4771,Z972,Z972⟩,⟨Z1618,(R Z5751 u93 93),Z1618,Z1618⟩,⟨(R u109 Z2361 109),(R Z7036 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3186,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),(R Z4884 u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z7154,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3458,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1186,(R Z5135 u78 78),Z1186,Z1186⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨Z2676,Z7474,Z2676,Z2676⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3767,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1326,Z5234,Z1326,Z1326⟩,⟨Z2072,(R Z6730 u64 64),Z2072,Z2072⟩,⟨Z2829,(R (R Z7704 u64 64) u94 94),Z2829,Z2829⟩⟩,⟨⟨Z776,(R Z4184 u78 78),Z776,Z776⟩,⟨Z1525,(R Z5593 u112 112),Z1525,Z1525⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6940,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2988⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3236 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),(R (R Z5068 u78 78) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1778,(R Z5830 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R Z7238 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3569,Z320,Z320⟩,⟨(R u24 (R u22 Z1204 22) 24),(R Z5151 u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1982,(R Z6416 u94 94),Z1982,Z1982⟩,⟨(R u113 Z2720 113),(R Z7535 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1365,(R Z5287 u112 112),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6793,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u24 Z2850 24),(R Z7745 u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4571 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1574,Z5665,Z1574,Z1574⟩,⟨(R u45 Z2311 45),Z6969,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3294,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1101 22),(R Z5102 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1837,(R Z5867 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z7279,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z342,Z3649,Z342,Z342⟩,⟨Z1254,(R (R Z5167 u78 78) u112 112),Z1254,Z1254⟩,⟨Z2002,(R Z6574 u94 94),Z2002,Z2002⟩,⟨Z2771,(R Z7598 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z557 107),Z3880,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),(R Z5377 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2203,(R Z6844 u92 92),Z2203,Z2203⟩,⟨(R Z2889 u88 88),(R Z7777 u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z4755 u78 78),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1590,(R Z5721 u93 93),Z1590,Z1590⟩,⟨Z2329,(R (R Z7008 u64 64) u94 94),Z2329,Z2329⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3328,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1148,(R Z5118 u78 78),Z1148,Z1148⟩,⟨Z1879,(R Z6066 u94 94),Z1879,Z1879⟩,⟨Z2660,(R Z7443 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u24 Z363 24),Z3713,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1310,(R (R Z5183 u78 78) u112 112),Z1310,Z1310⟩,⟨Z2049,(R (R Z6598 u64 64) u94 94),Z2049,Z2049⟩,⟨Z2804,Z7623,Z2804,Z2804⟩⟩,⟨⟨(R u109 Z659 109),(R Z4136 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u12 Z1432 12),(R Z5532 u93 93),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2232 107),(R Z6883 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2957,(R (R Z7796 u64 64) u94 94),Z2957,Z2957⟩⟩,⟨⟨(R Z983 u81 81),Z4781,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1622 u93 93),Z5757,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7073 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3198,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R Z4896 u112 112),Z1004,Z1004⟩,⟨Z1754,(R Z5797 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z7192 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z277,Z3498,Z277,Z277⟩,⟨Z1190,(R (R Z5139 u78 78) u93 93),Z1190,Z1190⟩,⟨Z1962,(R Z6314 u94 94),Z1962,Z1962⟩,⟨Z2680,Z7483,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5253 u112 112),Z1341,Z1341⟩,⟨Z2081,(R Z6755 u94 94),Z2081,Z2081⟩,⟨Z2834,(R Z7726 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z781 16),Z4216,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1529,(R Z5612 u112 112),Z1529,Z1529⟩,⟨(R u107 Z2270 107),(R Z6949 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3241,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1044 22),(R Z5072 u78 78),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1782,(R Z5843 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z7246,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z325,Z3578,Z325,Z325⟩,⟨(R u24 Z1208 24),(R Z5155 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1986,(R Z6498 u94 94),Z1986,Z1986⟩,⟨Z2734,(R Z7551 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3861,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1381,(R Z5303 u112 112),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7753 u64 64) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4656 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1578,Z5671,Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R (R Z6992 u92 92) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3301,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u22 Z1105 22),(R Z5106 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1850,(R Z5994 u94 94),Z1850,Z1850⟩,⟨Z2626,(R Z7402 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z347,Z3658,Z347,Z347⟩,⟨Z1278,(R Z5171 u78 78),Z1278,Z1278⟩,⟨Z2018,(R Z6580 u94 94),Z2018,Z2018⟩,⟨Z2781,(R Z7602 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z568 12),Z3884,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1417,Z5386,Z1417,Z1417⟩,⟨(R u43 Z2212 43),(R Z6850 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R Z7782 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z958,(R Z4760 u78 78),Z958,Z958⟩,⟨Z1604,(R Z5734 u93 93),Z1604,Z1604⟩,⟨(R u45 Z2333 45),Z7023,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3089⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3353,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1152 24),(R Z5123 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1885,Z6094,Z1885,Z1885⟩,⟨Z2664,(R Z7451 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u24 Z369 24),Z3721,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1314,(R Z5187 u78 78),Z1314,Z1314⟩,⟨Z2053,Z6662,Z2053,Z2053⟩,⟨Z2811,(R Z7629 u64 64),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z685 16),(R Z4149 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1472,Z5545,Z1472,Z1472⟩,⟨(R u107 Z2236 107),Z6903,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2965,(R Z7829 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z988 u81 81),Z4791,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u24 (R u16 Z1633 16) 24),Z5764,(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7103,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3176,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R Z4844 u112 112),Z993,Z993⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5772,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2492 49),(R Z7138 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3388,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u24 Z1158 24),(R Z5128 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1890,Z6160,Z1890,Z1890⟩,⟨Z2669,(R Z7457 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z383,Z3758,Z383,Z383⟩,⟨Z1319,(R Z5192 u78 78),Z1319,Z1319⟩,⟨Z2061,Z6714,Z2061,Z2061⟩,⟨Z2818,(R Z7695 u92 92),Z2818,Z2818⟩⟩,⟨⟨Z750,(R Z4164 u78 78),Z750,Z750⟩,⟨Z1489,(R Z5561 u112 112),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z6913,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2978,(R Z7839 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3208 u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R Z5061 u78 78),Z1009,Z1009⟩,⟨Z1770,(R Z5808 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z7211,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3519,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1195 u88 88),(R (R Z5144 u78 78) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1972,Z6344,Z1972,Z1972⟩,⟨Z2705,(R (R Z7522 u92 92) u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z449 65),Z3825,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5268,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2091,(R Z6783 u92 92),Z2091,Z2091⟩,⟨Z2839,(R (R Z7736 u92 92) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z786 16),(R Z4403 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u22 Z1534 22),(R Z5643 u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2299 45),(R Z6962 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3258,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5078 u78 78),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u107 Z1815 107),(R Z5855 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R (R Z7256 u64 64) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3596,Z332,Z332⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R Z5160 u78 78) u112 112),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z1991,(R (R Z6534 u92 92) u94 94),Z1991,Z1991⟩,⟨(R u22 Z2749 22),(R (R Z7588 u92 92) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3873,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1397,(R Z5335 u112 112),Z1397,Z1397⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,⟨Z2872,(R (R Z7768 u64 64) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u22 Z894 22),(R Z4704 u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1583,(R Z5700 u112 112),Z1583,Z1583⟩,⟨(R u109 Z2322 109),(R Z7001 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3052⟩⟩,⟨⟨⟨Z174,(R Z3313 u112 112),Z174,Z174⟩,⟨(R u24 (R u22 Z1110 22) 24),(R Z5111 u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1862,Z6036,Z1862,Z1862⟩,⟨Z2647,Z7417,Z2647,Z2647⟩⟩,⟨⟨Z352,Z3684,Z352,Z352⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z5176 u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2035,(R Z6587 u94 94),Z2035,Z2035⟩,⟨(R Z2786 u86 86),Z7612,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3988,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u12 Z1423 12),(R Z5408 u112 112),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 Z2224 43),(R Z6862 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2930 113),(R Z7787 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z969,(R Z4765 u78 78),Z969,Z969⟩,⟨Z1615,(R (R Z5745 u93 93) u112 112),Z1615,Z1615⟩,⟨(R u45 Z2338 45),Z7032,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3182 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,(R Z4871 u112 112),Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5781 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7142 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3451,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1165,(R Z5132 u78 78),Z1165,Z1165⟩,⟨(R u109 Z1925 109),Z6218,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,Z7468,Z2673,Z2673⟩⟩,⟨⟨(R Z401 u80 80),Z3762,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,(R Z5224 u93 93),Z1323,Z1323⟩,⟨Z2066,(R Z6722 u94 94),Z2066,Z2066⟩,⟨Z2822,(R Z7701 u94 94),Z2822,Z2822⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4172 u78 78) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u22 Z1521 22),(R Z5578 u112 112),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6937 u94 94),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2985,(R Z7845 u64 64),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3232 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R Z5065 u78 78),Z1031,Z1031⟩,⟨Z1774,(R Z5823 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z7223,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3551,Z308,Z308⟩,⟨(R Z1199 u88 88),(R Z5148 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1979,Z6386,Z1979,Z1979⟩,⟨(R u113 Z2714 113),(R Z7532 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3830,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1360,Z5273,Z1360,Z1360⟩,⟨(R Z2100 u112 112),Z6789,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u24 Z2844 24),(R (R (R Z7740 u64 64) u92 92) u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4496 u112 112),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u22 Z1539 22),(R Z5653 u93 93),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2308 45),Z6966,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3263,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z5084 u78 78),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u107 Z1828 107),(R Z5864 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z336,Z3635,Z336,Z336⟩,⟨(R u24 Z1219 24),(R Z5164 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1995,(R Z6554 u92 92),Z1995,Z1995⟩,⟨Z2762,(R Z7594 u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z551 107),Z3877,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1408 u92 92),Z5360,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2200,(R Z6817 u64 64),Z2200,Z2200⟩,⟨Z2880,(R Z7772 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R Z4751 u78 78),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1587,(R Z5716 u93 93),Z1587,Z1587⟩,⟨(R u109 Z2326 109),(R Z7005 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨Z186,Z3319,Z186,Z186⟩,⟨(R u22 Z1114 22),(R Z5115 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1875,Z6052,Z1875,Z1875⟩,⟨Z2653,(R Z7434 u92 92),Z2653,Z2653⟩⟩,⟨⟨(R u16 Z358 16),Z3707,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1307,(R Z5180 u78 78),Z1307,Z1307⟩,⟨Z2046,(R Z6594 u94 94),Z2046,Z2046⟩,⟨Z2796,Z7618,Z2796,Z2796⟩⟩,⟨⟨(R u45 Z634 45),Z4036,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1428,(R Z5521 u93 93),Z1428,Z1428⟩,⟨(R u107 Z2228 107),Z6874,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z7792 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z979,Z4774,Z979,Z979⟩,⟨(R Z1619 u93 93),Z5753,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2363 109),Z7040,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3189,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1001 24),(R Z4889 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5791 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7162 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3460,Z262,Z262⟩,⟨Z1187,(R Z5136 u78 78),Z1187,Z1187⟩,⟨Z1943,Z6300,Z1943,Z1943⟩,⟨Z2677,Z7475,Z2677,Z2677⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3774,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1327,(R Z5242 u112 112),Z1327,Z1327⟩,⟨Z2076,(R Z6739 u94 94),Z2076,Z2076⟩,⟨Z2831,Z7709,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4188 u78 78),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1526,(R Z5598 u93 93),Z1526,Z1526⟩,⟨(R u43 Z2250 43),Z6941,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3237,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5069 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1779,(R Z5831 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2553 113),(R Z7239 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z3572,Z321,Z321⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R Z5152 u78 78) u112 112),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1983,Z6420,Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z495,Z3858,Z495,Z495⟩,⟨Z1366,Z5288,Z1366,Z1366⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u24 Z2853 24),(R Z7746 u92 92),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4572 u112 112),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1575,(R Z5667 u112 112),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R Z6970 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3295,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1102 22),(R Z5103 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1838,(R Z5868 u112 112),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z7280,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3653,Z343,Z343⟩,⟨Z1255,(R Z5168 u78 78),Z1255,Z1255⟩,⟨Z2006,(R Z6576 u94 94),Z2006,Z2006⟩,⟨Z2772,(R Z7599 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z558 107),Z3881,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1414,Z5378,Z1414,Z1414⟩,⟨Z2204,(R (R Z6847 u64 64) u92 92),Z2204,Z2204⟩,⟨(R Z2890 u88 88),(R Z7778 u94 94),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z936,(R Z4756 u78 78),Z936,Z936⟩,⟨Z1591,(R Z5722 u93 93),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z7018,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3079⟩⟩,⟨⟨⟨Z194,Z3337,Z194,Z194⟩,⟨(R u24 Z1149 24),(R Z5119 u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1880,(R Z6068 u94 94),Z1880,Z1880⟩,⟨Z2661,(R (R Z7444 u92 92) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u16 Z364 16),Z3715,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1311,(R (R Z5184 u78 78) u112 112),Z1311,Z1311⟩,⟨Z2050,(R (R Z6600 u64 64) u94 94),Z2050,Z2050⟩,⟨Z2807,Z7625,Z2807,Z2807⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4140 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u12 Z1433 12),(R (R Z5537 u93 93) u112 112),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2233 107),(R Z6892 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2958,(R Z7807 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R Z984 u81 81),Z4782,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1624 u93 93),Z5759,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7086 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3201,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R Z4897 u112 112),Z1005,Z1005⟩,⟨Z1755,Z5798,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z7193 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3500,Z286,Z286⟩,⟨Z1191,(R (R Z5140 u78 78) u93 93),Z1191,Z1191⟩,⟨Z1964,(R Z6316 u94 94),Z1964,Z1964⟩,⟨Z2681,Z7484,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,Z5257,Z1342,Z1342⟩,⟨Z2082,Z6760,Z2082,Z2082⟩,⟨Z2835,Z7728,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z4236 u112 112),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u22 Z1530 22),(R Z5620 u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u107 Z2271 107),(R Z6950 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2993⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3242,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1068,(R Z5074 u78 78),Z1068,Z1068⟩,⟨Z1784,(R Z5844 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z7247 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3579,Z328,Z328⟩,⟨(R u24 Z1210 24),(R Z5156 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1987,(R Z6500 u94 94),Z1987,Z1987⟩,⟨Z2737,Z7557,Z2737,Z2737⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3862,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1382,(R Z5304 u112 112),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R Z7755 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4676 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,(R Z5682 u112 112),Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R Z6993 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z160,Z3303,Z160,Z160⟩,⟨(R u24 (R u22 Z1106 22) 24),(R Z5107 u78 78),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1853,(R Z5996 u94 94),Z1853,Z1853⟩,⟨Z2628,Z7406,Z2628,Z2628⟩⟩,⟨⟨Z348,Z3671,Z348,Z348⟩,⟨Z1283,(R Z5172 u78 78),Z1283,Z1283⟩,⟨Z2020,(R Z6582 u94 94),Z2020,Z2020⟩,⟨(R Z2782 u86 86),(R Z7603 u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u12 Z573 12),Z3885,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),(R Z5392 u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2213 43),(R Z6851 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2908 49),(R Z7783 u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z959,(R Z4761 u78 78),Z959,Z959⟩,⟨Z1605,(R Z5735 u93 93),Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R Z7026 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3090⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3357,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1153 24),(R Z5124 u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1886,(R Z6098 u64 64),Z1886,Z1886⟩,⟨Z2665,(R (R Z7452 u64 64) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3722,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1315,(R Z5188 u78 78),Z1315,Z1315⟩,⟨Z2054,Z6677,Z2054,Z2054⟩,⟨Z2812,(R (R Z7688 u92 92) u94 94),Z2812,Z2812⟩⟩,⟨⟨Z688,(R Z4151 u78 78),Z688,Z688⟩,⟨Z1477,(R Z5546 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6904,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2971,Z7833,Z2971,Z2971⟩⟩,⟨⟨Z989,(R Z4794 u112 112),Z989,Z989⟩,⟨(R u24 (R u16 Z1639 16) 24),Z5766,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7105,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3143 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31594 ok31594)
