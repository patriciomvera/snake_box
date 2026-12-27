import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s10782 : Store4 := (node (node (node (node (node (lf 57349) (lf 1728659) (lf 3514795) (lf 57349)) (node (lf 113259362508934) (lf 1827023) (lf 8264916047727113371672) (lf 113259362508934)) (node (lf 31338833174565) (lf 8855504637150434525356) (lf 9298113888429124780108) (lf 31338833174565)) (node (lf 1613893) (lf 2072701) (lf 1044925280483409956) (lf 1613893))) (node (node (lf 10000375941) (lf 1630359) (lf 3416479) (lf 10000375941)) (node (lf 5704458261) (lf 7047258181) (lf 1144008871808172072) (lf 5704458261)) (node (lf 24741897609229) (lf 62129722695761) (lf 9372081013107238862932) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 3293443) (lf 15838576700) (lf 1044945627757707400))) (node (node (lf 40134926082057) (lf 15101272265) (lf 954842291477217296) (lf 40134926082057)) (node (lf 10330573028832560988180) (lf 16040927463) (lf 7822338316140471222316) (lf 10330573028832560988180)) (node (lf 130303739076749) (lf 16980549845) (lf 8560027915313891016712) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 3359007) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 5167521805) (lf 2056347) (lf 8265069165716397735952) (lf 5167521805)) (node (lf 303139) (lf 1117024664621465828) (lf 9298276000423524368428) (lf 303139)) (node (lf 1999012) (lf 13872496543862660726840) (lf 9395748876) (lf 1999012)) (node (lf 62128917192783) (lf 3227973) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1138823) (lf 9003002018649834406084) (lf 3178861) (lf 1138823)) (node (lf 44531361898509) (lf 193520556802136) (lf 9371720692151699734552) (lf 44531361898509)) (node (lf 57728185999399) (lf 8523751535) (lf 9371954907919625748556) (lf 57728185999399)) (node (lf 5302198343) (lf 139105000128748) (lf 134151425392676) (lf 5302198343))) (node (node (lf 13221798021) (lf 8120901717) (lf 3408255) (lf 13221798021)) (node (lf 14295441557) (lf 15906709733) (lf 1135019264605519912) (lf 14295441557)) (node (lf 59926403964941) (lf 1126035163149394130) (lf 14161117196) (lf 59926403964941)) (node (lf 1663051) (lf 3326217) (lf 13153992772) (lf 1663051))) (node (node (lf 900803498022609030) (lf 16711884953) (lf 1134986279256391696) (lf 900803498022609030)) (node (lf 1269899) (lf 16040911015) (lf 8265069181109560524844) (lf 1269899)) (node (lf 4228210703) (lf 8523817079) (lf 1044909887320424456) (lf 4228210703)) (node (lf 1071978770998051014) (lf 3490079) (lf 1071978770998051014) (lf 1071978770998051014))) (node (node (lf 918813498284261508) (lf 6510321741) (lf 8265096187314162008080) (lf 918813498284261508)) (node (lf 1368227) (lf 15906726091) (lf 8265060189303468556360) (lf 1368227)) (node (lf 2015382) (lf 1121531563521933528) (lf 129751768203276) (lf 2015382)) (node (lf 62127843418185) (lf 3375445) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 872488965) (lf 974871) (lf 3252619) (lf 872488965)) (node (lf 1225023080250834952) (lf 1925349) (lf 8265096191712208519192) (lf 1225023080250834952)) (node (lf 57727112224777) (lf 140203773452495) (lf 8855446078252865290324) (lf 57727112224777)) (node (lf 1646665) (lf 139104597410012) (lf 11408998442) (lf 1646665))) (node (node (lf 11208302727) (lf 6510288921) (lf 954875284275494988) (lf 11208302727)) (node (lf 188435) (lf 16443613413) (lf 1080987063388209192) (lf 188435)) (node (lf 59927477723149) (lf 16712114419) (lf 1728572) (lf 59927477723149)) (node (lf 59928820162629) (lf 3522833) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 11476770955) (lf 1810635) (lf 7527172381168909221904) (lf 11476770955)) (node (lf 19193315342) (lf 66528037642281) (lf 9298113870836938735660) (lf 19193315342)) (node (lf 11142328850567259275278) (lf 2040055) (lf 1044909887320621064) (lf 11142328850567259275278)) (node (lf 8781650092016033906830) (lf 3326245) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 918828891648401540) (lf 761933) (lf 8855446040869469945872) (lf 918828891648401540)) (node (lf 10773348923200854310916) (lf 16040943787) (lf 9298113886230101524552) (lf 10773348923200854310916)) (node (lf 2048170) (lf 17114833147) (lf 747687701855387684) (lf 2048170)) (node (lf 62127843418129) (lf 3539285) (lf 62127843418129) (lf 62127843418129)))) (node (node (node (lf 9463472261) (lf 1777815) (lf 3506553) (lf 9463472261)) (node (lf 1187977) (lf 1990891) (lf 954857684640038952) (lf 1187977)) (node (lf 15772000427) (lf 1144046262788341966) (lf 9150666041026793046100) (lf 15772000427)) (node (lf 57729796874249) (lf 1720444884563640382) (lf 507964) (lf 57729796874249))) (node (node (lf 1122313) (lf 15101272277) (lf 7822104113566684741648) (lf 1122313)) (node (lf 1237139) (lf 16443547813) (lf 1135039055815114792) (lf 1237139)) (node (lf 130303739125925) (lf 16980582645) (lf 630578719991365640) (lf 130303739125925)) (node (lf 130305886822541) (lf 3490073) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 1155085) (lf 1826971) (lf 7600977371862391160848) (lf 1155085)) (node (lf 1253521) (lf 136904835915977) (lf 9298167914032467279916) (lf 1253521)) (node (lf 16107536528) (lf 66528440393785) (lf 90169349013516) (lf 16107536528)) (node (lf 44535523155985) (lf 3195197) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 647183) (lf 16980386013) (lf 1116976278524985368) (lf 647183)) (node (lf 1368103) (lf 139104396091597) (lf 8855365009061525962828) (lf 1368103)) (node (lf 173731159187500) (lf 17114816755) (lf 1044925280483213348) (lf 173731159187500)) (node (lf 62128917192721) (lf 3318163) (lf 62128917192721) (lf 62128917192721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102762089264516544363790356) (lf 3539297) (lf 77978150488493595035746308)) (node (lf 113259295359110) (lf 2089183) (lf 8855211858086892765208) (lf 113259295359110)) (node (lf 22542605918217) (lf 9298240007368015970476) (lf 9371900864724097204300) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 68727732084797) (lf 11006509092) (lf 97926681079912863791333380))) (node (node (lf 11074117765) (lf 2023575) (lf 3506557) (lf 11074117765)) (node (lf 10268876947) (lf 7047258149) (lf 954873077803057192) (lf 10268876947)) (node (lf 59926403964965) (lf 16175194349) (lf 9150666047623862812768) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 3350935) (lf 15972810812) (lf 8560262138234951729288))) (node (node (lf 79791760605864921497911300) (lf 16711950553) (lf 1008885487810969616) (lf 79791760605864921497911300)) (node (lf 10330573028832560988168) (lf 16577798375) (lf 8855355984270085161004) (lf 10330573028832560988168)) (node (lf 1062944631225090188) (lf 16443547861) (lf 90169080578056) (lf 1062944631225090188)) (node (lf 1062970472097415308) (lf 3408159) (lf 1062970472097415308) (lf 1062970472097415308))) (node (node (lf 5167751181) (lf 9224371956932425629850) (lf 8855364976076177129488) (lf 5167751181)) (node (lf 319523) (lf 1080992019110461640) (lf 9372080991117006307372) (lf 319523)) (node (lf 1998996) (lf 13872496542763149099064) (lf 107761535320076) (lf 1998996)) (node (lf 53331750412305) (lf 3342661) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 1204359) (lf 8117540287063797563540) (lf 3244397) (lf 1204359)) (node (lf 44531361898505) (lf 193520556802128) (lf 7822320290746845429784) (lf 44531361898505)) (node (lf 57727112241161) (lf 8523735119) (lf 9372081008709192351820) (lf 57727112241161)) (node (lf 13893181639) (lf 139105000128732) (lf 1044926379994841126) (lf 13893181639))) (node (node (lf 1105927) (lf 5973385241) (lf 3473791) (lf 1105927)) (node (lf 14295408773) (lf 16443580645) (lf 1080977167783411752) (lf 14295408773)) (node (lf 33538124849165) (lf 2007157) (lf 14966423564) (lf 33538124849165)) (node (lf 13893214411) (lf 3244301) (lf 129755526299716) (lf 13893214411))) (node (node (lf 900803498022609028) (lf 1007709) (lf 1143993478645350416) (lf 900803498022609028)) (node (lf 156136825323532) (lf 16577781927) (lf 8265096202707324796972) (lf 156136825323532)) (node (lf 7449600043) (lf 16712130803) (lf 9127264264) (lf 7449600043)) (node (lf 999912930287337614) (lf 3522847) (lf 999912930287337614) (lf 999912930287337614))) (node (node (lf 7527046280383705464964) (lf 8389402717) (lf 9150539902853831098384) (lf 7527046280383705464964)) (node (lf 1400995) (lf 15906726059) (lf 8855355999663247949896) (lf 1400995)) (node (lf 16510140566) (lf 136905708339416) (lf 134149814779916) (lf 16510140566)) (node (lf 44535388905489) (lf 3391829) (lf 44535388905489) (lf 44535388905489)))) (node (node (node (lf 2483101701) (lf 12618104419557378146326) (lf 3408249) (lf 2483101701)) (node (lf 79724190736521) (lf 1925351) (lf 8855392002071987912728) (lf 79724190736521)) (node (lf 57728185999369) (lf 1144046262788374758) (lf 9150593983432754987092) (lf 57728185999369)) (node (lf 40136939708425) (lf 1720444884832141422) (lf 129753781469226) (lf 40136939708425))) (node (node (lf 11208351879) (lf 8120901705) (lf 1144030862041055267) (lf 11208351879)) (node (lf 188423) (lf 15906676933) (lf 1117015860944044072) (lf 188423)) (node (lf 11611234469) (lf 16980549875) (lf 1826876) (lf 11611234469)) (node (lf 44535388872717) (lf 3375385) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 11476787339) (lf 2056413) (lf 7822320286348798918672) (lf 11476787339)) (node (lf 19193643030) (lf 66527500509225) (lf 9371900847131911159852) (lf 19193643030)) (node (lf 1417361) (lf 2023667) (lf 9127460872) (lf 1417361)) (node (lf 44535523156041) (lf 3162407) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 1171471) (lf 1024093) (lf 9150593946049359642640) (lf 1171471)) (node (lf 11611185285) (lf 15772246187) (lf 8855446071655795523656) (lf 11611185285)) (node (lf 2048154) (lf 16980599027) (lf 747687703466000420) (lf 2048154)) (node (lf 62128917192777) (lf 3359063) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 10000343173) (lf 2023635) (lf 3187075) (lf 10000343173)) (node (lf 10403094675) (lf 8929278100447367282850) (lf 1008900880973791272) (lf 10403094675)) (node (lf 1053936882281627786) (lf 1974385) (lf 9372026969911710318676) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1148555360443678942) (lf 13153894460) (lf 99135754527527676485877768))) (node (node (lf 22541666230281) (lf 14564368585) (lf 774698303698042896) (lf 22541666230281)) (node (lf 1237127) (lf 15369543845) (lf 1144046255204073512) (lf 1237127)) (node (lf 130303739125901) (lf 16712114405) (lf 76974940848136) (lf 130303739125901)) (node (lf 990904631520952460) (lf 3391773) (lf 990904631520952460) (lf 990904631520952460))) (node (node (lf 1140957195) (lf 1728667) (lf 8265060158517142978576) (lf 1140957195)) (node (lf 1843353) (lf 136905372803301) (lf 9371954890327439704108) (lf 1843353)) (node (lf 168228701880338) (lf 66528440295481) (lf 93467883945996) (lf 168228701880338)) (node (lf 53331750412361) (lf 3350935) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 79174434898054) (lf 16980353237) (lf 1134990677302902808) (lf 79174434898054)) (node (lf 10847144904496058220550) (lf 139104396091565) (lf 8265096220299510841420) (lf 10847144904496058220550)) (node (lf 1040447) (lf 17114816747) (lf 11006312484) (lf 1040447)) (node (lf 696403) (lf 3375457) (lf 696403) (lf 696403))))) (node (node (node (node (lf 1106053) (lf 102762974726248130400632852) (lf 3211625) (lf 1106053)) (node (lf 1187857) (lf 1843297) (lf 9150359763266782461976) (lf 1187857)) (node (lf 57727112241189) (lf 9298226494919463764140) (lf 8855446073854818779212) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 14020088513050675347548) (lf 127554355527716) (lf 8412634141899923931268))) (node (node (lf 13221601413) (lf 9076798002143725928598) (lf 3359103) (lf 13221601413)) (node (lf 14295408787) (lf 7315693637) (lf 1135017065582231592) (lf 14295408787)) (node (lf 33538124898317) (lf 16175194345) (lf 9298276029010826690656) (lf 33538124898317)) (node (lf 1044953874296258696) (lf 3211529) (lf 16375513148) (lf 1044953874296258696))) (node (node (lf 684626317392527492) (lf 16711885001) (lf 1080943082922639376) (lf 684626317392527492)) (node (lf 10268876937) (lf 15638257863) (lf 9150503889449974857772) (lf 10268876937)) (node (lf 4228210727) (lf 9298276040563618513108) (lf 747672308692598792) (lf 4228210727)) (node (lf 61028331806735) (lf 3440927) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 81000834017446539126980612) (lf 1810525) (lf 9150512881256066826256) (lf 81000834017446539126980612)) (node (lf 417827) (lf 7449976939) (lf 7600977402648716738632) (lf 417827)) (node (lf 1360022) (lf 136905708437736) (lf 9395896332) (lf 1360022)) (node (lf 62127843434513) (lf 3424585) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 1597575) (lf 974937) (lf 3342701) (lf 1597575)) (node (lf 1225023080250851340) (lf 123709958095064) (lf 7822338305145354944536) (lf 1225023080250851340)) (node (lf 31338833158153) (lf 140203907735759) (lf 9371900865823608832078) (lf 31338833158153)) (node (lf 15503794375) (lf 139105000063196) (lf 11140562982) (lf 15503794375))) (node (node (lf 1006706695) (lf 6510288969) (lf 3506559) (lf 1006706695)) (node (lf 954846693886673028) (lf 15638241477) (lf 1135020364117164072) (lf 954846693886673028)) (node (lf 59927477723173) (lf 68727597867093) (lf 14161313828) (lf 59927477723173)) (node (lf 1679437) (lf 3375377) (lf 15838576720) (lf 1679437))) (node (node (lf 1006739467) (lf 680011) (lf 7822194185559232315408) (lf 1006739467)) (node (lf 156136825651220) (lf 15503777959) (lf 8855392013067104190508) (lf 156136825651220)) (node (lf 7449436175) (lf 17114800375) (lf 9127297032) (lf 7449436175)) (node (lf 1071978770998050958) (lf 3227941) (lf 1071978770998050958) (lf 1071978770998050958))) (node (node (lf 918828891648401546) (lf 794717) (lf 9298113855443775946768) (lf 918828891648401546)) (node (lf 1351717) (lf 16846282987) (lf 8265069196502723313736) (lf 1351717)) (node (lf 66524279021593) (lf 136905574121688) (lf 738668407570071566) (lf 66524279021593)) (node (lf 62128917192781) (lf 3424597) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 4630585349) (lf 1777863) (lf 3424633) (lf 4630585349)) (node (lf 9731956877) (lf 1990887) (lf 9298113859841822457880) (lf 9731956877)) (node (lf 1400875) (lf 1080995317913796814) (lf 9298167936022699835476) (lf 1400875)) (node (lf 44535120437257) (lf 1720444884832141374) (lf 491576) (lf 44535120437257))) (node (node (lf 11208417415) (lf 5973286937) (lf 1144030862041055299) (lf 11208417415)) (node (lf 10268893331) (lf 15906676901) (lf 1135030259721961512) (lf 10268893331)) (node (lf 11611234445) (lf 16443662549) (lf 679998) (lf 11611234445)) (node (lf 59928820162573) (lf 3408153) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 11476885643) (lf 1810587) (lf 8265042144118633463824) (lf 11476885643)) (node (lf 19193643022) (lf 108807456308923179341512744) (lf 8855446056262632734764) (lf 19193643022)) (node (lf 1974445) (lf 2089207) (lf 127552476479496) (lf 1974445)) (node (lf 53331750412365) (lf 3457327) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 139279) (lf 15101305045) (lf 774702701744554008) (lf 139279)) (node (lf 15369347237) (lf 110016382146554406048989228) (lf 7822347340931912024140) (lf 15369347237)) (node (lf 16778608794) (lf 16980599019) (lf 8560036937906308562980) (lf 16778608794)) (node (lf 53331750363153) (lf 3424599) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 11074084997) (lf 1728663) (lf 3219847) (lf 11074084997)) (node (lf 945840594210685075) (lf 1876069) (lf 1116987273641295912) (lf 945840594210685075)) (node (lf 1417261) (lf 62129856946281) (lf 9298276022413756923988) (lf 1417261)) (node (lf 1044953874296258756) (lf 140204511772894) (lf 655420) (lf 1044953874296258756))) (node (node (lf 40133852274697) (lf 16711885013) (lf 900799095143464976) (lf 40133852274697)) (node (lf 1253401) (lf 7449944167) (lf 1144052852273938472) (lf 1253401)) (node (lf 11611185293) (lf 16712114389) (lf 6125057697579801018376) (lf 11611185293)) (node (lf 1062962225558880396) (lf 3440925) (lf 1062962225558880396) (lf 1062962225558880396))) (node (node (lf 1140957189) (lf 2056395) (lf 8855355968876922372112) (lf 1140957189)) (node (lf 1843345) (lf 136904835899593) (lf 9150666019036560490540) (lf 1843345)) (node (lf 16443023509) (lf 66528306077753) (lf 9395699724) (lf 16443023509)) (node (lf 62127843434569) (lf 3547567) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 927820697673220230) (lf 16980353229) (lf 1143997876691861528) (lf 927820697673220230)) (node (lf 15503515783) (lf 139104127590605) (lf 8855392030659290234956) (lf 15503515783)) (node (lf 565315) (lf 2089211) (lf 11006345252) (lf 565315)) (node (lf 1745107) (lf 3408225) (lf 1745107) (lf 1745107))))) (node (node (node (node (lf 1138821) (lf 134704470204565) (lf 3342697) (lf 1138821)) (node (lf 9346855575561) (lf 1585320401323098192) (lf 9297933715856727310360) (lf 9346855575561)) (node (lf 31338833174537) (lf 9298240007367613317292) (lf 9298167931624653324364) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 139104664527069) (lf 129753378816036) (lf 8412670172895966150788))) (node (node (lf 11074183301) (lf 6510288981) (lf 3383707) (lf 11074183301)) (node (lf 10268876933) (lf 7315693605) (lf 954875276826345512) (lf 10268876933)) (node (lf 59927477723179) (lf 16175177961) (lf 9372063005305799114848) (lf 59927477723179)) (node (lf 1044953874296242312) (lf 3293449) (lf 15570108478) (lf 1044953874296242312))) (node (node (lf 900799099506311300) (lf 14564270233) (lf 1116971880478474256) (lf 900799099506311300)) (node (lf 1269907) (lf 15638257831) (lf 9371864818334892130348) (lf 1269907)) (node (lf 2886000655) (lf 2023543) (lf 8560036922513145774088) (lf 2886000655)) (node (lf 12322785372643846045710) (lf 3473695) (lf 12322785372643846045710) (lf 12322785372643846045710))) (node (node (lf 774698310208405636) (lf 6510321749) (lf 9298086833846011674640) (lf 774698310208405636)) (node (lf 1351843) (lf 7315742763) (lf 7822338331533634011208) (lf 1351843)) (node (lf 2015398) (lf 136905708437720) (lf 127552744914956) (lf 2015398)) (node (lf 53331750395977) (lf 3457359) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 7158066364012550996100) (lf 729111) (lf 3482023) (lf 7158066364012550996100)) (node (lf 1225023080250851336) (lf 1892581) (lf 8265060162915189489688) (lf 1225023080250851336)) (node (lf 57728185999397) (lf 140203773485263) (lf 8855446074954330406990) (lf 57728185999397)) (node (lf 15503843527) (lf 1139548161054703836) (lf 1044926379995037734) (lf 15503843527))) (node (node (lf 2617319431) (lf 8120967257) (lf 954875282128011340) (lf 2617319431)) (node (lf 204823) (lf 15638241445) (lf 1144030862041055272) (lf 204823)) (node (lf 59926403915789) (lf 139104933028083) (lf 14966620196) (lf 59926403915789)) (node (lf 42336231399437) (lf 3457297) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 9597722763) (lf 1558312547454173258) (lf 9297933711458680799248) (lf 9597722763)) (node (lf 156136825651212) (lf 1908841) (lf 9150539918246993887276) (lf 156136825651212)) (node (lf 4228177935) (lf 16712130791) (lf 9127313416) (lf 4228177935)) (node (lf 1071978770998018190) (lf 3309861) (lf 1071978770998018190) (lf 1071978770998018190))) (node (node (lf 918828891447050372) (lf 761941) (lf 9371900831738748370960) (lf 918828891447050372)) (node (lf 88255274378863047984037892) (lf 16040943819) (lf 8855365006862502707272) (lf 88255274378863047984037892)) (node (lf 1392794) (lf 8523849851) (lf 9529950222) (lf 1392794)) (node (lf 53331750395921) (lf 3490133) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 2483134469) (lf 2023641) (lf 3449251) (lf 2483134469)) (node (lf 1187981) (lf 1892547) (lf 9371900836136794882072) (lf 1187981)) (node (lf 11611234443) (lf 1144046262788374734) (lf 9371954912317672259668) (lf 11611234443)) (node (lf 57729259970569) (lf 1720444884832075838) (lf 15570108472) (lf 57729259970569))) (node (node (lf 13356032135) (lf 8120901657) (lf 684626310882066448) (lf 13356032135)) (node (lf 1253527) (lf 16443547845) (lf 1144037459110920232) (lf 1253527)) (node (lf 15906218155) (lf 139104933028069) (lf 630578718649188360) (lf 15906218155)) (node (lf 59928551661581) (lf 3424537) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 13624500363) (lf 2056415) (lf 8855337954478412857360) (lf 13624500363)) (node (lf 157234323701774) (lf 136905372803303) (lf 9150593961442522431532) (lf 157234323701774)) (node (lf 1974417) (lf 2023655) (lf 78074720927756) (lf 1974417)) (node (lf 62127843434573) (lf 3309875) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 5301739535) (lf 15101305037) (lf 954846689523728408) (lf 5301739535)) (node (lf 1026915284114751620) (lf 139104127639757) (lf 8265069198701746569292) (lf 1026915284114751620)) (node (lf 8389107757) (lf 2072827) (lf 93469494558756) (lf 8389107757)) (node (lf 62127843385361) (lf 3359067) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 13221568645) (lf 2023623) (lf 3391869) (lf 13221568645)) (node (lf 1220629) (lf 7315726437) (lf 1135001672419213352) (lf 1220629)) (node (lf 33538124898341) (lf 62129856913489) (lf 9372062998708729348180) (lf 33538124898341)) (node (lf 972888033719779464) (lf 140204511707358) (lf 15570108476) (lf 972888033719779464))) (node (node (lf 40134926016521) (lf 14564368537) (lf 927820693310341136) (lf 40134926016521)) (node (lf 10330573011789929414664) (lf 7047274535) (lf 7822320301741961707564) (lf 10330573011789929414664)) (node (lf 15906218149) (lf 16980549861) (lf 738665109437841416) (lf 15906218149)) (node (lf 1062970472097464460) (lf 3522845) (lf 1062970472097464460) (lf 1062970472097464460))) (node (node (lf 3020038157) (lf 1663131) (lf 9150503874056812068880) (lf 3020038157)) (node (lf 15033630864) (lf 136905372803273) (lf 9298239971626505338924) (lf 15033630864)) (node (lf 1343636) (lf 13872496543863466164312) (lf 9395732492) (lf 1343636)) (node (lf 44535523123217) (lf 3195205) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 113259362508938) (lf 1843423) (lf 7822194189957278826520) (lf 113259362508938)) (node (lf 126455045701766) (lf 9298240007368016167084) (lf 9150539935839179931724) (lf 126455045701766)) (node (lf 1614019) (lf 2056435) (lf 11006361636) (lf 1614019)) (node (lf 1990867) (lf 3440993) (lf 1990867) (lf 1990867))))))
set_option maxRecDepth 524288 in
private def p10782 : Prog := (q (q (ReplayFast.packedGroup 6 0x9fa2e6c3390b9a0e2221dc16d08751746028811a8b9b0c9c1b2401f803e061a2e5c15701bd171e0b9816302be0dfc2e0c2b9068916e603c80d08b6b05ec2ef45af815e035e1b7834901ad0bce03a808e80af0bcc02b811a842f086410b8168874305ec1ba409b8842058c0b0809b0741150e099816e8a6b0df40b9438586de0d241c2436382da0b441b1442d80ee0342214c0e7000a03fa118c42908fe08c426544298456089c240431181c20c641e8430f86220c3c14d44278bce0d7a20ec08101a9105e2d78288882b013c033440f83160722206c3bb019505fe012817e8337062403b819b080109d613a820483370f740cd42fd865610a2010c02100cd03de1a980f681af01d40bd82fd01ad101e14a834480a7014c1834401878a03421fcc18b0395088e1a48222817302ec05c43f7848609fa1fac17b09310fae05780d087c709b414483fb010203421cac34906de0e521f0c1ab03910f7e1ba83db8b9610b41ecc309073109d62e680be847309d411c827e83070d24200417d8356072a05cc0b9001d056e07585b881cb03940ad40f182fa060a070c0e101e108160fd8204877310741ef43af883a0f621d3c40f075d03ee20b80fa86db105c20a4213884e084a194c3db080d0c661ed83e2849f0fe41d3421387ee093a07dc3f50425038e15f80e301f50a06075836c841703a4206420181d617020ffc283063103de0ff8328813b080404e40e781ce03da07fc0e901fd06160fe820a82ff05fc0c241cb8502072a08dc0eb0235073614081cc83930a040e441d1850207421cdc2830735070e07485b4826704cc0e14391848209da0c6c18d04490d861558345052a0b82162c2f507220f82146c2df048a0a32139c23704e60faa0cfc1a1033e0aac16282e0818708dc0b6804105a6030c1dc836087cb00a40af4375815e034a1b9c37506e60a6a1eec41707c90efe1ee83be894309e41f3439f873e083c1068412851b0d441b5420383f6080a048c03f012109fe13f828c893f06240cd442384e2108a24ec3390b91126e1a683668743009c056400380060fe41d0449984da0f2a23ac0c9060f03ac183443b8076030a215c1130a8510a60fd809f04090ec61ee83b088430ddc0b942bb81d60aea1eac37706720e2a1e4c2190b8d0f06215840f07a90a1e21083c101b611d40578287093a0d241e4849f08030dbc0bd841287930f0406d847504f20ddc1c585e302f60cac0578287093a08dc1a480d30a6a17741e4842708020fa42168395049608141a0849887830f0421043eb83f602841f543c182f60f02110c221043e05a2211c06101950f06143849d093608bc136828907f6109c1e085dd01aa02bc03a847501b210ea210c4a108330a0c20c422384d60dbc2e8416784fe10620b2c1650446059a1c9c36f069207ec114832d0725104e17e80d286e30d54141837087df094c12a817287d70cb41024393840a0fac1f784210802104c2148423070b0d7c1c9831d0709179e2d8841287e7109c1f9821287cf09fc120828c873b103c1f3437186e20e722f2c03d0185178e0508499068209ec1c545d7845e175613682888ba30e542e88288872f05ec1cb43b5858e0b8a143c3b50bca178c23a84250bc611d405785c309420fec21383c10bad08b611681f5050d109613685d48423109c1e0842501a608441cc43cb8baa02bc20180d307ba0f2a2f2c49b048617222f1c3b504921722060c26d0462175406083ff076f105c1db45e186ee0e2a2eec3c101a50dee2ee83c086f30dec1bc829a837706ac0dd43b385520bfa104c1fd0411012e1d980c080930124002804a8bbf01d406b45dd884e0fea1cfc28907f6109c1e08425073d176e12282df06d517461fd83ed884e10921dac33d09320cac1da849b044e09bc0fd826707fa10841f5820501420d4423a83bd816e05a21dac26f03f603742e880db087611d411580af040a0fac1f68421082e0f0c1da83bd01a202fc2ecc08701950be61bb827d05f20e322ebc17b01a517561188288872f0c241cb45d38316069220fc421083d174605080db08e9173e13781fb044e08142d982668b9b0fac21083b4873f0e7c06945c386fa170a19bc28307390cbe19783370535172e20083c88b930d441b343bb88420eea2e3c22306cd171605b835502d1170e141834d07391706028830685970b3416582248b7f0bc4189441986fa0d541ce43b9883210041dc45bd85520b82038c09500cd01b6036800700e116ee12282248b6b0b1c2064215842a085c2da436d80a6046a1b2c365042e0db2208c2b505fd0e46208840a87130e241298390830f05fc0c3441b85820b8a206c03301fd0e8e1d1840c87a7106c1e940fd8536003c07e829b001e0d5c05d816a8387039c2dc80f7051e0a440e145b9800a001c07f829302350aee175811a838703fc004811a837b070c12881bc8053039c01482bb01ed16de20583cd88220f32183c2f102350c0e1818291060d0eb61d68081884e0f0203fc07f001202022dac27f073609740e441cf8502073a0d3c051026a019a0d0c1a7042a06822d9c3fd0b6310841f545af877610841fe439f84220e520e7c18b039d0c661be839e84ef09fc13b828c862f0c64149831687670f0421383b285fb0e540b8c3c9080210b20b7c17104c205ba17bc2f705fa0a6a133c22704ce0a22077c0e101dd) (q (ReplayFast.packedGroup 6 0xefc271423981b608e402c430d82f6138a16bc0fb0859034619580d080e301d4038421f869e0b5c1b54103802a040a038c061043d019e0048066809f013c03842e380be018c22f42e1823a01b216cc0d502e20e5a120c2410bba103a161c35502d501a6004806881ab01d406a408d811a0a2a0d2c05f034909fe122834d09360dac19d833105b20c3a081c2a104fd03b607685730216040a076c0ed0222040a11bc17b072e05c4069423385c60b841a885ba820316542be81010b19088e2d2835d0b3d084e153812f042505b611981df07ba0edc24f835b0619012e19a82c308d6088c21c823703ce027c0bd804b02da1102111c33508820b0c0f383ef044602dc0b280c502de0ddc0b4813302f60e341ab83330659088e23685c508de0b0c23580db08d205ec111424b82f6092a161c2c306030c0405b80de86cf09f41ea434b86a20ef2161c24301b6079c1a88165001609641b540cf82ee033a13cc24304f20e9419c80410585088e1178222866b1064237430186a205a217dc03701fd0b0e1c5836506ce0b0c1b942db8b4215f40918590832b09e417d83a080830cec1548364807f00fc16d80410076114a01fc03f091503c60d8819501e1091e08e8300831b02dc123818c86670c9c2de430d846a17920cbc54d032e166a065c26d01960eec1fe828a838308bc1f1408d8382023215fc29f057e066419082d4860f0b241834289869e0d2c14d832f05110c1e183800901fd0b76124836684d309a40f7828a8023004414f81b704ff065c078416384fe058a14ac165052a0d4c1d542d985ba0b641bc401f848a007a07dc1df01f50bde1df83fa85b7110401e84a285130b6c1b240a381460ccc14d833f014509fe2e0815e835706ac0e6427180f2119a129c3b90809023e03a808e820715442c081030b1d08161368417019503de2138204814703dc17b838e813b028c04e40d582f60352063c33501ed0276063809c819f09c403180ce843f09fc06a4215842a0c3412882530392087c1cd424b869202bc125841284d708bc1358288831b0d5c0c643bf80ea05ec20e427f875a023210ac30d042a09fa187c30f07350e560bd8394875f0a5c07f403f88ee00fc21c43ab81fe00d40b4406b826a014403541e782ca150c0af40b583ce115a03dc005000e01ea04ec0b501390cb62a785a7022215fa0ebc1f103da075c23040e981d20cb2118c12f04610e7e11b843a86c708dc1b141fb85d60e7a0edc21903b507760f081dc8037006c0fd40cd84da0332047c03d011d0e9619c838884c309841c643a186ee0e321cfc13706010dee145837b01a9092e12583ca873b0b1c1578428814301440504045806201120e3c023038d0e4e01180e68707002408d437d855e0dd600e80e686bf0a4c1804359806203fa1a2c03104b30b1c07f425784ae09640b9432d81fe003414d431586de0e7a16fc031059203fa14cc2bd05a9032e13680ca84eb0b24105420782c2081c0af4273802603ba126c2eb026e0a02118c2a7042608ae2db82f48427005c07741db842613ac0ed84f8843307b410c41dd83ae0774274421983c207cc272421383aa079c277413985d60ad409c8300820f084c2bc8575020e1502109c213020204342a342138a92040c2c541af83960c52092c1250aee156c0958590824b06bc092811f0ab106be0d7857c8407054c06c8058815b05d41c5400b800a002c05641fb818a01120e3c2b501cd07061d88402835f157c0908590834b05dc067418981d605ba07dc3c7073a0f1403b818901f609340e3419d87860184138840c82eb094c12a81748327013c03e417980ea023209dc3cd0755012e057804b06e9035e003811a814304ec15d405980b2028426681790bbe0374268847f015e11340c984cf02ce035c269419388fe1134121835104ee176c260806d097e018401e8181809214ea00fc2df0bb60d9410f833b034a007c0ce41798b961332050c0a10183085c1f7827e8143016406085cb00b208c4050818109a9028602c80a10183172c24140a18462172c050826f09aa05e413380c107f905e60bc84dc830702bc0c1417989aa137c13385b304e505661a4817b07bd016602c80dd06360562068c0af045602841378275040a0fa41f88081077e1764068405980b205e4265837109a60fd423f417980b205e411881930902099c1ff836d090a0dc4244834901360cac1af82d1050d06a601180668327028402c837104de08c40c084db0462026c195820507d202041d04181814209bc13383fd0b620814195809a82f3016418d833906a20d941b38219048a0e240b582a9076903062d882050656009a02cc23101be178c02c847f0996133c057816f02f2027c060816d050d05e62e3816302be032415c83450532046a02cc08504de01642408487090a0cb413383fb07fa0ffc1f6841f06da0e1405f848880b309bc050805909b2135c1c984db017f0df429a835502de11d41cd4059815e028413781fb0636109406083fb07fa0ffc04083bb0b620edc06880cd040a080c05f8015005a0164270816d06b20fcc0c98043074a0ebc0bc405983020cac050826f019a032c02c81fb04e60e0c10981a9035e05bc1f78161098a070417584108bc70d4410b80bb86d605940b482c7017603fa013c351042e0da40b18161004e0abc07345df84f2085c13f45dd84a2) (ReplayFast.packedGroup 6 0x18a059c2e70b2102c605881ed016902c622e81f308a102be0a685a2814f052c2c8409386421672048c08b0b3902360ee84ed03d213da044c1e908b502060a6856e80ff16542be8101021a0b7c2a6404d86a20aaa00bc04d002d01de08582be80e7004c077407181260222031c01501e1016e01c80ec80a70dfc063404b86a20da201ec03d02c101260b78165042e086c08c82cb01d100fe13e81ba807b0bf40af403b844a0b2c17d401f84920a1a001c003003e00f401d804b03de01840f3809f019500ee06c803a807b000c00f803d007e055c025803b01b60dc428b809101a900fe01f80db007500fe01d834b011a144a01ec03b007a036c28883710006007c06c804b043e01c201ec03d0076036c06c85110a2a016c28b403d8b8a00ee01d80730006007c01e8381094206540ab830f00da018c01f403d807a0554039403f807e060201ec003003e00ec06e806d00b200f4025806100a600fc02485370a7205dc140405387ce09040c5805302e900f601d80dd00fe000c036801f009601842ab803d042501a6002806880e700ec001801f00e60204249807701ba012c04ec17b00e10206001801f007601cc06e804b06e2020428d80af02f608240ce40818006007c01d80dd010101ce01d8073092a124c06e804b04e2059c24b407380e6012c001801f00ea0fac048c3c3077608242114081809607c4030807505ba05e2039c0dd007500f6036807300b100ee001801f0076124401e809102ae012c13483fb0102035403b40918076124c01d8491012200f201dc5cb013a00f41b880b10076026c19580a681630fd428d40a787ea10941ff836d0a3e0d8c257409d8a2200f41b8851700760564289403d813a030c01e40a384ba097c0b9409d883200f404e83f50a410276001801f007a10941fe80fb0776033a01ec491015e145401e85130b86145c1b785cb046e144201ec0af0a2a106401e405f84a209741c5405b84e2012a001c003001f085c13b4003835a000c007805b01b2012c1a5851300be0be402e8514811b0364025851500ba017e20c851680bb03540b8839480b7003c06c804b035a000c288805b04fa0dc41ea85170a260d2410f830d07b1016e00780d9009606b400185110a2a016c138851680b71714007c5cb001d00f628b834906de087c209400f835a000c28884190a2e06b4001800f0a2606b4001803d06ce145201ec1ad00061244057836f046d003e0ac84908007007c01e834b031202dc2e28217013a059410d816f02d2095c165835301b2012c0468163052e027c05380a30a3e10d4219822f00ea08140e0805d00be016c05880b309a6000c08b8119079e0f5c007829b01ca00cc14e80f501c215b2051c04b05aa02f428e408d809605bc1bb82f9052e028c08c80d305aa09b428c808d099d034e136851b09a6023603a81f900be0232039c1770abd00f601e801f084a0fec04083f507d608840398419062a034a07dc20301bd034e0be850c80770ce41e4803a807b007c01e80c3892a02f420c8496817b09b4130403d807a024603b830902f608441fd85d5041e08341ed80d280ef0dc424b403d85f2124a01dc351093a173419c83a506ca05ac12280410769007e00f84fb0832140c01d804b01b20fd4246403b803e13ec136803b09fa07e4145803d07f500ee00f84fb094e00ec27f85d707f6055c025803d88320efc281403b82ae012c00f84fb04da0a340aa84e7045213040fa84030762024200fc01f01b6123200fc01f01ba012a00fc0c30a02007c27e80af086210bc1388075011e140c1f584e7078a0f1c1db83a7094e0e7c01d84ff05e609fc0f284f4803f02bc05e80c30a02007c27a82150a0616bc27f83f704ca16d41e183bb034a055402c401f815e01dc01e84e707d60f141db801f09fe0e7c253403d80ee02bc11a803d080203ec27f816d05ad03ee057823503be00f40cd82cf00ee090c1b5834701f60faa061c431085e030c13c84fe8187128427380db091a0dc42818349015e030c253408f83ee01d404782dd875a0faa144c1050a8909262a6857d0222167a037c005001201ba0e4c1c900a7014c02b81ca81af035c073421f82f6145a10ec249043e0cbc14482dc8437087410d816885b30a3c20342d585ee175a151c17b096d024602f80908193046c02b80c904c5005e097801681df0a8c08880ee83270a3c1af4095812a064a155c5c905560daa161c25305a90a060f584f084e30dbc16c422d851e0a44189422984ce08b427341b583ea07e427541b3836607c40f68454836711440fc84e8836306c42b185a9036a16aa0d8c1b10b5a06cc2b441b1836206dc2b2421380ea09c20e3c0b7058503c615280f0828305040e3413b84160a4c14040a384fa028a07ec18901f903de11480f68113006420a4065854e03ba00bc0170276084a00bc017036a022403243358af2042c2b841d583aa118a139c2a704e50cce2b285ad025e160a198c26d06f50a5e14b800d01fe0592104c09f03cd0616104815d03090c5605785b884c305ec18a419d833a034a12ac25504c101c60f88070861f177c125430d82e20352125c24b04721362125c30f090e1264142824b09c2170c186430f8662036c26c830f04cd0cc619684d0861f036422783fb08320c3a196c23f07de02a41f281848497136412580bf09c5092e1258486861f))) (q (ReplayFast.packedGroup 6 0x36006807708aa0224238400b806e002a006c06b002a13cc0f585048017002c00684490046036c23d81550972023c2528167097a02741c884a88047002c0068449096a00d406f8039097a055425a8043097100360aa800d06a2008c12180ba801b002c011816701b60a5c01e800d0896111c0ac84448047002c20c8023009a12c413884b68047001c221400d852a0034015800301a20582005c049008e012406d8295052e00340b281630056002c011816080930c0402681550832012c14a8155052e013406f80b704ae085c0f38049001a00ac0b48221013e03140018161068e09bc1958361056e03dc0d182d305a213ca026c00d0069010e03a81f9008500e611f81fd0071012e23985270a4609c4292404784860d4405d40458b0a165c0868554808705ec198403f839607340c785be807b10dc23c847d00ba11ea01dc035096500e605b828306aa00ec0e34007806a001c05481e6800f0a1406f8157000d00360b28039001a0eba01cc16f0232045c029802b02be058405580a5068603f2015c16f022e095c0c480f301ea02e40244007850a037c003841904d60ffc1b683fd083e0eec1fd83ed045e00d40b2825702de07f413681e7013e04cc04b8153006603340b08207037a06c40bb832b09860e142634007806a001c0b2825702de0a140fe80990266025c01981530002081c0de817703621312003c16504ae07f419e80070056058201bc42107de05bc12b825b04aa04dc00240358006089c136816502de099c1fe85b1026600f2016c21702ca0d4412b821b06d6013401a402385b203fa00fc1e3095900762b3855d06ba15aa00bc2230b29004e0098016802b02140224007867a08f402540018a9a0004016801f02ae0c8c19381550b4616742cf8199002a0a1c011824d000e16442be8121003a157a011c5a30ade022c0e28022802b000400f83270b3e00542a64023887a073c21f401f805a14cc2988001006616440118275003d008e00085310a6600b401980230b2100ce1758137006207ec17f827d0009008e2b780af005a02c4011402d8b1a0004016824d00c900b62b7814f0b31007605e806c800f082c1668293056a04fc073800704ea00cc00e82ff060a055c1f0807c803b04fc10582b501ce001c0a08029006600740ab8042803b064c01f8082803300bc238401783b613cc28281d30a1d004e10c808c800b0bac1bb80c880030594000813302ca0004002830702aa02c2002c165000215f42d085a305ca106400e80050b3e0c7400984bb061612ac00b855f025e08c4143806102a6111200bc1350276015c0e6401382aa055c1438019002100160b280010b4214cc29881c30ade001401a82910166005c2af400582aa00141438011825e157a000c00100220c6c2d085330a6205940158072800316442d0857d0246059400982870286054c2cc80a70b460b2401680ff0b3e0004034401d8afa00dc0b24013802601fc2d140138b2216840088165063a02042cf4011802616442d085330a620594008803905920b7c13a80ff0a9a00ac2b7859f008e013c0a9813d0abe021c00e8444809f00741434047823a04a42af800100dd00e62c8801f8072168a00ec5330a62165400f81530056167c089854d003a0d62015c2af0069007e2ca839d0b3e044c2a6837500e20ae411184dc80230b9c0aa815700520e7403380630b36167c2a6855f00220a9409481b70589004e2c885a10afa048c0b280390b460b7c13a801f0026013c12440138b2216842be81230072168c0b282df003e15341738287096200ac0a181530025007e1928155003d00e60a58598806f1654086810f0b3e0d142a64013835a004a01ac2c704b200dc01a4031851e0a441c180fe803b00740188039031a011a033c375051e0d62031c07b07260024031402d83860c94027400582ae09640028066804b047408d4019853e080403681a70b4606b40128019005901ee09e81a8802f005c2ce40738126167a038c37506fa0ae41b24065818e164201ac0350465013e02782c904ea03fc1aa8037066e097417681ae809f0b0418b8313045a0bbc1fc841a808b07dc0d94043841601ec14780e680730074022402b854e08ac13940238b2205242cc4001800200542a682df016a163200ac1130b290006000857d027a030c2c880150a9a0b7c2c6814700e10056000857d027a008c0d680150b1a030c2c88147009e15ba00ac039059209d407f80290ade00ac2cd81970206005418c83a90122010a000c0c30b220b9c0d6812300e6153416f858d020a0b7c2c680c30b22048c173829f0b3a0c8417a840908160f4c1e680650002038a039c29f035a01cc1e883a301260bd2063c1450b31030e17880b2817b0af42a681ad037216742cd8197063e0a841618102805b1534016859a816b04242ca40b3826a1742040c1c3010101c6038856e81630b2417884190625025617582b501ad00b60cb810304a600b2009c06d027a0474009859c80ef02c4035c1ef0369018e14780fe805f075422e402d863a0a62009c57d0a9a018c2cd8013021a1652009c025054e15340098273079e0f4412783a3065201ac016828f055a167c0cc80770086163401580fe805b00942a6817f030e064411d8043005600b4017856f0b1a070c2e9809480d702140f781f900d602cc17a40638afa0a9c2a680130622) (q (ReplayFast.packedGroup 5 0x9c0b04001806600d4017824d05d6003400e800b06460c9c0d5802500120004015801702ee007c22440098012006c0af4035801a09f400e816f04ae002c0198005800a004c298402f805e00ce050816e805f0074025402d808200ca010c0510042057a008c00b003a0042014c01100150076023816e802704940228055007209f41bb801d025614ac009401f803e12d2001c0030965005600a810700520a2429f402982220cd2013c2b100330bac0194015820e043c00a40178b0604ac2b240158212044c29e400d82de030400640138a520012006c00d05d6002c15a802f00690036006801301be0bac075801900160c8c1268327007201140ff81cd00aa005c0168377002a159c2b085590aba043c014401585c600541c3801d025614c42998262803b14b42978262802f006400580350562010400a802705c6155a006c01305d6002c01b8371048e0ac41548139008600641268041002a0b8c2df800d0ac9005600b801d025615ec2c4835d0b09004e1758019001600ec15a82a905620acc0278015009a0dc40ab824d0132012400b801d007e068409580130b05013e17580410077002c0ab8246802b01340ab837105660ac415482b50016012412680990062068401f85e1002609ec00a803a809b002c0ab80368033002c04b82e0801b00640e7800c809704940054049806e0ba402f82b1048d011e0998164804f01d403c84648017002c0134031823a00c2002c11d0009008608e8020808b047415d4043823a064a01ec11d076500e608e8056806f04741814035823a0c12019c11d05fd00be017815d03cd00be1bb80ad001602541c44007800e0fbc0b7825702ca028c10d8157012e00cc0df402d852e0872003c0dd005a1424003850a805b0374016818301ba0364001848e805b000c283402b808a00ac08781110a9500ae215857a802300442be85590262161a008c02b00221682015c12d025615a2014c003054500660158029003207640f1850480330064015c1d7005607840f2845a8057075c22c81f909ed00a6287802f03de13e2013c02900560cf4013402b80520d2c02c4029800605bc05f8165022a028c11080f90472135c26d834902f607242648079061605441e0839880470b6c0118587024e15da011c11f025a164a00ac05b0aa5000e00a80290016000c06c821702de05941f7802301360cfc0ad80e6800700540af8161013e0cac1a085cf00050056003802902ae00d4005824b005a0052014c28501be002c1968034804700a40c2401583fa002c10b816502de095c1f783070276088405181d1012e02640198133066606fc0b08207033e076a005c1530015) (ReplayFast.packedGroup 2 0xe84190016000c000800d02de09f405080048003000404b80288007000406081570016025c04c8029001a06b4003812505d60064016803d006200540014005800a004c2994001800200740058023003a002c0108011000300340078000800b00140b74001803a002c01a802f0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10782 : (runProg 5 (evenMask 217) (s10782,get4 s10782 0) p10782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h27 h64 h78 h79 h84 h87 h90 h91 h93 h96 h104 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u96 (R u91 (R u90 Z1440 90) 91) 96)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u90 Z1546 90) 93) 96)
  have u95 := (R u96 (R u93 (R u91 Z1599 91) 93) 96)
  have u32 := (R u96 Z1625 96)
  have u88 := (R (R u96 (R (R (R Z1673 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1674 u92 92) u94 94) u95 95) 96) u128 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u15 (R u14 Z622 14) 15) 45)
  have u24 := (R u88 Z1201 88)
  have good : Claims4 f s10782 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u107 Z2141 107) 109),Z3763,(R u1 Z3 1)⟩,⟨(R (R Z351 u79 79) u87 87),(R u109 (R u107 Z2419 107) 109),Z4961,(R (R Z351 u79 79) u87 87)⟩,⟨Z991,Z2783,Z5826,Z991⟩,⟨Z1731,Z3158,(R Z7474 u104 104),Z1731⟩⟩,⟨⟨(R u65 Z66 65),(R u107 Z2239 107),Z3875,(R u65 Z66 65)⟩,⟨(R u14 Z472 14),(R u49 Z2525 49),(R Z5326 u84 84),(R u14 Z472 14)⟩,⟨Z1101,Z2852,Z5862,Z1101⟩,⟨(R Z1886 u104 104),Z3325,(R (R (R Z7793 u64 64) u94 94) u128 128),(R Z1886 u104 104)⟩⟩,⟨⟨Z161,(R u107 Z2273 107),(R Z4793 u84 84),Z161⟩,⟨(R Z588 u16 16),(R u113 Z2602 113),Z5482,(R Z588 u16 16)⟩,⟨Z1140,(R u90 Z2991 90),Z6788,Z1140⟩,⟨Z1994,Z3460,Z1994,Z1994⟩⟩,⟨⟨(R u14 Z262 14),(R u109 Z2327 109),Z4884,(R u14 Z262 14)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z2676 u84 84),Z5506,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R u90 (R Z1355 u89 89) 90) u92 92) u94 94),(R Z3077 u64 64),(R (R (R Z7015 u64 64) u95 95) u128 128),(R (R (R u90 (R Z1355 u89 89) 90) u92 92) u94 94)⟩,⟨Z2057,Z3635,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2202,Z3810,(R u65 Z24 65)⟩,⟨Z357,(R (R (R Z2458 u16 16) u47 47) u64 64),Z4965,Z357⟩,⟨Z998,(R u23 Z2796 23),Z5831,Z998⟩,⟨(R u43 Z1789 43),(R (R Z3206 u94 94) u128 128),(R (R Z7488 u64 64) u128 128),(R u43 Z1789 43)⟩⟩,⟨⟨(R u65 Z71 65),(R u43 Z2245 43),Z3882,(R u65 Z71 65)⟩,⟨(R u90 Z501 90),(R u113 Z2549 113),(R Z5395 u84 84),(R u90 Z501 90)⟩,⟨Z1105,(R Z2942 u89 89),(R (R Z6098 u64 64) u128 128),Z1105⟩,⟨Z1890,Z3359,(R (R (R Z7822 u64 64) u104 104) u128 128),Z1890⟩⟩,⟨⟨(R Z192 u84 84),(R u107 Z2278 107),(R Z4797 u84 84),(R Z192 u84 84)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2614 113),Z5489,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u23 Z1162 23),(R u43 Z3005 43),(R Z6843 u92 92),(R u23 Z1162 23)⟩,⟨(R Z2043 u104 104),Z3465,(R Z2043 u104 104),(R Z2043 u104 104)⟩⟩,⟨⟨(R Z295 u78 78),(R u45 Z2331 45),Z4889,(R Z295 u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2713 113),Z5791,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R u91 (R Z1409 u89 89) 91) u92 92) u95 95),(R Z3102 u92 92),(R (R Z7033 u64 64) u128 128),(R (R (R u91 (R Z1409 u89 89) 91) u92 92) u95 95)⟩,⟨Z2061,Z3707,Z2061,Z2061⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u43 Z2224 43),Z3854,(R u1 Z36 1)⟩,⟨(R (R Z379 u16 16) u24 24),(R u113 Z2507 113),Z5042,(R (R Z379 u16 16) u24 24)⟩,⟨Z1005,Z2830,Z5853,Z1005⟩,⟨Z1837,(R (R Z3210 u94 94) u128 128),(R (R (R Z7604 u64 64) u94 94) u128 128),Z1837⟩⟩,⟨⟨(R u65 Z117 65),(R u43 Z2249 43),Z4628,(R u65 Z117 65)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u113 Z2553 113),(R Z5408 u84 84),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1115,(R u90 Z2976 90),(R (R (R Z6598 u64 64) u94 94) u128 128),Z1115⟩,⟨Z1955,Z3399,Z1955,Z1955⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z2315 109),Z4868,(R u65 Z226 65)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z2646,Z5497,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u23 Z1174 23),(R u107 (R u91 Z3035 91) 107),(R Z6869 u104 104),(R u23 Z1174 23)⟩,⟨Z2048,Z3496,Z2048,Z2048⟩⟩,⟨⟨(R Z299 u78 78),(R u45 (R u14 Z2338 14) 45),Z4894,(R Z299 u78 78)⟩,⟨(R Z908 u26 26),(R u113 Z2720 113),Z5805,(R Z908 u26 26)⟩,⟨(R (R (R u93 (R Z1514 u89 89) 93) u94 94) u95 95),(R u109 Z3134 109),(R Z7401 u92 92),(R (R (R u93 (R Z1514 u89 89) 93) u94 94) u95 95)⟩,⟨Z2065,Z3715,Z2065,Z2065⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u107 Z2230 107),Z3863,(R u65 Z62 65)⟩,⟨(R u88 (R u80 Z396 80) 88),(R u113 Z2515 113),(R Z5321 u84 84),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u93 Z1077 93),(R Z2838 u87 87),Z5857,(R u93 Z1077 93)⟩,⟨Z1856,(R (R Z3236 u47 47) u64 64),(R (R (R (R Z7775 u64 64) u94 94) u95 95) u128 128),Z1856⟩⟩,⟨⟨Z141,(R u107 Z2269 107),Z4745,Z141⟩,⟨(R u107 (R u91 Z554 91) 107),(R u113 Z2557 113),(R Z5413 u84 84),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1128,(R u90 Z2985 90),(R Z6725 u104 104),Z1128⟩,⟨Z1988,Z3437,Z1988,Z1988⟩⟩,⟨⟨Z247,(R u109 Z2321 109),Z4876,Z247⟩,⟨(R u96 (R u80 Z820 80) 96),Z2662,Z5501,(R u96 (R u80 Z820 80) 96)⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),Z3056,(R (R Z6945 u64 64) u128 128),(R u88 (R (R Z1250 u84 84) u87 87) 88)⟩,⟨Z2053,Z3599,Z2053,Z2053⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R u109 Z2358 109),(R Z4949 u84 84),(R u23 (R u15 Z320 15) 23)⟩,⟨Z936,Z2774,Z5819,Z936⟩,⟨(R (R (R Z1541 u26 26) u29 29) u32 32),(R u109 Z3143 109),(R Z7448 u92 92),(R (R (R Z1541 u26 26) u29 29) u32 32)⟩,⟨Z2069,Z3756,Z2069,Z2069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2177,Z3764,(R u1 Z18 1)⟩,⟨(R (R Z352 u79 79) u87 87),(R u109 (R u107 Z2420 107) 109),Z4962,(R (R Z352 u79 79) u87 87)⟩,⟨Z992,Z2784,Z5827,Z992⟩,⟨Z1754,Z3165,(R (R (R Z7478 u64 64) u104 104) u128 128),Z1754⟩⟩,⟨⟨(R u65 Z67 65),(R u107 Z2240 107),Z3878,(R u65 Z67 65)⟩,⟨(R u90 Z488 90),(R u49 Z2526 49),(R Z5384 u84 84),(R u90 Z488 90)⟩,⟨Z1102,(R u88 Z2870 88),Z5863,Z1102⟩,⟨Z1887,Z3328,(R (R (R Z7795 u64 64) u94 94) u128 128),Z1887⟩⟩,⟨⟨Z164,(R u107 Z2274 107),(R Z4794 u84 84),Z164⟩,⟨(R Z590 u16 16),(R u113 Z2603 113),Z5484,(R Z590 u16 16)⟩,⟨(R Z1146 u94 94),(R u90 Z2992 90),(R (R Z6792 u64 64) u128 128),(R Z1146 u94 94)⟩,⟨(R Z1995 u104 104),Z3462,(R Z1995 u104 104),(R Z1995 u104 104)⟩⟩,⟨⟨(R u14 Z267 14),(R u109 Z2328 109),Z4885,(R u14 Z267 14)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2677 u84 84),Z5508,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R u90 (R Z1356 u89 89) 90) u92 92) u94 94),(R Z3078 u64 64),(R (R Z7021 u64 64) u128 128),(R (R (R u90 (R Z1356 u89 89) 90) u92 92) u94 94)⟩,⟨Z2058,Z3641,Z2058,Z2058⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2203,Z3813,(R u65 Z25 65)⟩,⟨Z360,(R (R (R Z2459 u16 16) u47 47) u64 64),Z5023,Z360⟩,⟨Z999,(R u23 Z2807 23),Z5837,Z999⟩,⟨(R u107 Z1815 107),(R (R Z3207 u94 94) u128 128),(R Z7526 u92 92),(R u107 Z1815 107)⟩⟩,⟨⟨Z88,(R u43 Z2246 43),Z3884,Z88⟩,⟨(R u90 Z505 90),(R u113 Z2550 113),(R Z5399 u84 84),(R u90 Z505 90)⟩,⟨Z1112,Z2946,(R (R Z6100 u64 64) u128 128),Z1112⟩,⟨(R u109 Z1918 109),Z3375,(R (R Z7829 u64 64) u128 128),(R u109 Z1918 109)⟩⟩,⟨⟨(R Z193 u84 84),(R u45 Z2300 45),(R Z4798 u84 84),(R Z193 u84 84)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R u113 Z2616 113),Z5494,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u23 Z1163 23),(R u107 Z3028 107),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u23 Z1163 23)⟩,⟨(R Z2044 u104 104),Z3467,(R Z2044 u104 104),(R Z2044 u104 104)⟩⟩,⟨⟨Z296,(R u45 Z2332 45),Z4891,Z296⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2714 113),Z5792,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u95 95),(R (R Z3103 u92 92) u128 128),(R (R Z7036 u64 64) u128 128),(R (R (R u91 Z1411 91) u92 92) u95 95)⟩,⟨Z2062,Z3708,Z2062,Z2062⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u43 Z2225 43) u47 47),Z3859,(R u1 Z38 1)⟩,⟨Z380,(R u113 Z2511 113),Z5043,Z380⟩,⟨Z1009,(R Z2835 u87 87),Z5854,Z1009⟩,⟨Z1841,(R (R Z3232 u47 47) u64 64),(R (R Z7629 u64 64) u128 128),Z1841⟩⟩,⟨⟨(R u65 Z126 65),(R u43 Z2250 43),Z4689,(R u65 Z126 65)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u113 Z2554 113),(R Z5409 u84 84),(R u43 (R u15 Z530 15) 43)⟩,⟨(R u88 Z1122 88),(R u90 Z2979 90),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u88 Z1122 88)⟩,⟨Z1956,Z3432,Z1956,Z1956⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z2316 109),Z4870,(R u65 Z232 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z2648,Z5498,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u96 (R u88 Z1241 88) 96),(R u107 (R u91 Z3041 91) 107),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z2050,Z3498,Z2050,Z2050⟩⟩,⟨⟨Z300,(R u45 (R u14 Z2339 14) 45),Z4895,Z300⟩,⟨(R u90 Z926 90),(R u113 Z2726 113),Z5807,(R u90 Z926 90)⟩,⟨(R (R (R u93 (R Z1515 u89 89) 93) u94 94) u95 95),(R u109 Z3137 109),(R Z7405 u104 104),(R (R (R u93 (R Z1515 u89 89) 93) u94 94) u95 95)⟩,⟨Z2066,Z3716,Z2066,Z2066⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u107 Z2233 107),Z3866,(R u65 Z63 65)⟩,⟨(R u65 Z437 65),(R u113 Z2521 113),(R Z5322 u84 84),(R u65 Z437 65)⟩,⟨(R Z1091 u87 87),Z2840,Z5859,(R Z1091 u87 87)⟩,⟨Z1862,(R Z3258 u128 128),(R (R (R Z7781 u64 64) u94 94) u128 128),Z1862⟩⟩,⟨⟨Z158,(R u107 Z2270 107),(R Z4784 u84 84),Z158⟩,⟨(R u107 (R u91 Z558 91) 107),(R u113 Z2558 113),(R Z5414 u84 84),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1131,(R u90 Z2987 90),(R (R Z6730 u64 64) u128 128),Z1131⟩,⟨(R Z1991 u104 104),Z3452,(R Z1991 u104 104),(R Z1991 u104 104)⟩⟩,⟨⟨(R u14 Z249 14),(R u109 Z2324 109),Z4878,(R u14 Z249 14)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2665,Z5502,(R u96 (R u80 Z822 80) 96)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z3061,(R (R Z6970 u64 64) u128 128),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z2054,Z3613,Z2054,Z2054⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u109 Z2361 109),(R Z4950 u84 84),(R (R Z347 u79 79) u87 87)⟩,⟨(R Z960 u27 27),Z2775,Z5823,(R Z960 u27 27)⟩,⟨(R u23 (R u15 Z1592 15) 23),(R u109 Z3145 109),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z3758,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2178,Z3794,(R u65 Z19 65)⟩,⟨Z353,Z2435,Z4963,Z353⟩,⟨Z993,Z2785,Z5828,Z993⟩,⟨Z1780,(R Z3179 u64 64),(R (R Z7482 u64 64) u128 128),Z1780⟩⟩,⟨⟨(R u65 Z68 65),(R u107 Z2241 107),Z3880,(R u65 Z68 65)⟩,⟨(R u90 Z495 90),(R u49 Z2528 49),(R Z5388 u84 84),(R u90 Z495 90)⟩,⟨Z1103,(R u88 Z2873 88),Z5866,Z1103⟩,⟨(R Z1888 u104 104),Z3352,(R (R (R Z7796 u64 64) u94 94) u128 128),(R Z1888 u104 104)⟩⟩,⟨⟨(R Z188 u84 84),(R u107 Z2276 107),(R Z4795 u84 84),(R Z188 u84 84)⟩,⟨(R u80 Z602 80),(R u113 Z2604 113),Z5485,(R u80 Z602 80)⟩,⟨(R u23 Z1159 23),Z2993,(R Z6796 u92 92),(R u23 Z1159 23)⟩,⟨Z2006,Z3463,Z2006,Z2006⟩⟩,⟨⟨Z270,Z2329,Z4886,Z270⟩,⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2682 49),Z5789,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R u91 (R Z1407 u89 89) 91) u92 92) u95 95),(R (R Z3100 u92 92) u128 128),(R (R (R Z7026 u64 64) u104 104) u128 128),(R (R (R u91 (R Z1407 u89 89) 91) u92 92) u95 95)⟩,⟨Z2059,Z3654,Z2059,Z2059⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u43 Z2213 43),Z3817,(R u65 Z27 65)⟩,⟨(R (R Z377 u16 16) u24 24),(R (R Z2482 u104 104) u128 128),Z5030,(R (R Z377 u16 16) u24 24)⟩,⟨Z1003,Z2821,Z5842,Z1003⟩,⟨(R u107 Z1818 107),(R (R Z3208 u94 94) u128 128),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u107 Z1818 107)⟩⟩,⟨⟨(R u1 Z89 1),(R u43 Z2247 43),Z3885,(R u1 Z89 1)⟩,⟨(R Z507 u78 78),(R u113 Z2551 113),(R Z5401 u84 84),(R Z507 u78 78)⟩,⟨Z1113,Z2958,(R (R Z6346 u64 64) u128 128),Z1113⟩,⟨Z1943,Z3392,(R (R (R Z7839 u64 64) u104 104) u128 128),Z1943⟩⟩,⟨⟨(R u1 Z195 1),(R u45 Z2306 45),Z4807,(R u1 Z195 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R u113 Z2617 113),Z5495,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u23 Z1164 23),(R u107 Z3031 107),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u23 Z1164 23)⟩,⟨(R Z2046 u104 104),Z3491,(R Z2046 u104 104),(R Z2046 u104 104)⟩⟩,⟨⟨(R Z297 u78 78),(R u45 (R u14 Z2333 14) 45),Z4892,(R Z297 u78 78)⟩,⟨Z883,(R u113 Z2718 113),Z5797,Z883⟩,⟨Z1433,(R (R Z3104 u92 92) u128 128),(R Z7071 u89 89),Z1433⟩,⟨Z2063,Z3710,Z2063,Z2063⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z2228 107),Z3860,(R u1 Z39 1)⟩,⟨(R u88 Z382 88),(R u113 Z2512 113),Z5045,(R u88 Z382 88)⟩,⟨Z1042,(R Z2836 u87 87),Z5855,Z1042⟩,⟨Z1850,(R (R Z3234 u47 47) u64 64),(R (R (R (R Z7740 u64 64) u92 92) u94 94) u128 128),Z1850⟩⟩,⟨⟨(R u65 Z128 65),(R u43 Z2251 43),Z4691,(R u65 Z128 65)⟩,⟨(R u107 Z542 107),(R u113 Z2555 113),(R Z5410 u84 84),(R u107 Z542 107)⟩,⟨(R u88 Z1124 88),(R u90 Z2982 90),(R (R (R Z6625 u64 64) u95 95) u128 128),(R u88 Z1124 88)⟩,⟨Z1959,Z3433,Z1959,Z1959⟩⟩,⟨⟨(R u65 Z237 65),(R u109 Z2317 109),Z4871,(R u65 Z237 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z2651,Z5499,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u96 (R u88 Z1242 88) 96),(R u107 (R u91 Z3044 91) 107),(R (R Z6877 u64 64) u128 128),(R u96 (R u88 Z1242 88) 96)⟩,⟨Z2051,Z3540,Z2051,Z2051⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u109 Z2356 109),(R Z4937 u84 84),(R u23 (R u15 Z308 15) 23)⟩,⟨(R u90 Z927 90),Z2757,Z5817,(R u90 Z927 90)⟩,⟨(R (R (R u93 Z1516 93) u94 94) u95 95),(R u109 Z3139 109),Z7406,(R (R (R u93 Z1516 93) u94 94) u95 95)⟩,⟨Z2067,Z3719,Z2067,Z2067⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u107 Z2234 107),Z3868,(R u65 Z64 65)⟩,⟨(R Z455 u89 89),Z2522,(R Z5324 u84 84),(R Z455 u89 89)⟩,⟨Z1095,Z2841,Z5860,Z1095⟩,⟨(R Z1884 u104 104),(R (R Z3260 u95 95) u128 128),(R (R (R (R Z7786 u64 64) u94 94) u104 104) u128 128),(R Z1884 u104 104)⟩⟩,⟨⟨Z159,(R u107 Z2271 107),(R Z4790 u84 84),Z159⟩,⟨Z565,(R u49 Z2576 49),(R Z5417 u84 84),Z565⟩,⟨(R u88 Z1133 88),(R u90 Z2988 90),Z6779,(R u88 Z1133 88)⟩,⟨(R Z1992 u104 104),Z3454,(R Z1992 u104 104),(R Z1992 u104 104)⟩⟩,⟨⟨(R u14 Z258 14),(R u109 Z2325 109),Z4879,(R u14 Z258 14)⟩,⟨(R u96 (R u80 Z823 80) 96),Z2668,Z5503,(R u96 (R u80 Z823 80) 96)⟩,⟨(R u90 Z1353 90),Z3067,(R (R (R Z7000 u64 64) u92 92) u128 128),(R u90 Z1353 90)⟩,⟨Z2055,Z3620,Z2055,Z2055⟩⟩,⟨⟨(R Z349 u87 87),(R u109 Z2363 109),(R Z4951 u84 84),(R Z349 u87 87)⟩,⟨(R u91 Z982 91),Z2777,Z5824,(R u91 Z982 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u109 (R u93 Z3147 93) 109),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z3759,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2201,Z3800,(R u65 Z20 65)⟩,⟨Z354,(R (R Z2457 u16 16) u47 47),Z4964,Z354⟩,⟨Z997,Z2786,Z5830,Z997⟩,⟨Z1782,Z3201,(R (R Z7485 u64 64) u128 128),Z1782⟩⟩,⟨⟨(R u65 Z69 65),(R u43 Z2243 43),Z3881,(R u65 Z69 65)⟩,⟨(R u90 Z499 90),(R u49 Z2529 49),(R Z5391 u84 84),(R u90 Z499 90)⟩,⟨Z1104,(R u88 Z2879 88),Z5867,Z1104⟩,⟨(R Z1889 u104 104),Z3357,(R (R (R Z7811 u64 64) u95 95) u128 128),(R Z1889 u104 104)⟩⟩,⟨⟨(R Z190 u84 84),(R u107 Z2277 107),(R Z4796 u84 84),(R Z190 u84 84)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u113 Z2605 113),Z5487,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u23 Z1160 23),Z2999,Z6801,(R u23 Z1160 23)⟩,⟨(R Z2018 u47 47),Z3464,(R Z2018 u47 47),(R Z2018 u47 47)⟩⟩,⟨⟨(R Z294 u78 78),(R u45 Z2330 45),Z4887,(R Z294 u78 78)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2688 49),Z5790,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R u91 (R Z1408 u89 89) 91) u92 92) u95 95),(R (R Z3101 u92 92) u128 128),(R (R Z7030 u64 64) u128 128),(R (R (R u91 (R Z1408 u89 89) 91) u92 92) u95 95)⟩,⟨Z2060,Z3684,Z2060,Z2060⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z2214 43),Z3830,(R u65 Z34 65)⟩,⟨(R (R Z378 u16 16) u24 24),(R u113 Z2506 113),Z5031,(R (R Z378 u16 16) u24 24)⟩,⟨Z1004,Z2827,Z5843,Z1004⟩,⟨(R u107 Z1827 107),(R Z3209 u94 94),(R Z7552 u104 104),(R u107 Z1827 107)⟩⟩,⟨⟨(R u1 Z91 1),(R u43 Z2248 43),Z4626,(R u1 Z91 1)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u113 Z2552 113),(R Z5407 u84 84),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1114,Z2973,(R (R Z6348 u64 64) u128 128),Z1114⟩,⟨Z1950,Z3395,Z1950,Z1950⟩⟩,⟨⟨(R u65 Z221 65),(R (R u45 (R Z2312 u13 13) 45) u47 47),Z4811,(R u65 Z221 65)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z2628,Z5496,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u23 Z1165 23),(R u107 Z3033 107),(R (R (R Z6862 u64 64) u95 95) u128 128),(R u23 Z1165 23)⟩,⟨(R Z2047 u104 104),Z3495,(R Z2047 u104 104),(R Z2047 u104 104)⟩⟩,⟨⟨(R Z298 u78 78),(R u45 (R u14 Z2336 14) 45),Z4893,(R Z298 u78 78)⟩,⟨Z906,(R u113 Z2719 113),Z5798,Z906⟩,⟨(R (R (R u93 (R Z1513 u89 89) 93) u94 94) u95 95),(R u45 Z3108 45),(R (R (R Z7144 u64 64) u94 94) u128 128),(R (R (R u93 (R Z1513 u89 89) 93) u94 94) u95 95)⟩,⟨Z2064,Z3713,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z2229 107),Z3861,(R u1 Z41 1)⟩,⟨(R u88 (R u80 Z393 80) 88),(R u113 Z2513 113),Z5046,(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1076 93),(R Z2837 u87 87),Z5856,(R u93 Z1076 93)⟩,⟨Z1853,(R (R Z3235 u47 47) u64 64),(R (R (R Z7762 u64 64) u92 92) u128 128),Z1853⟩⟩,⟨⟨(R u65 Z130 65),(R u43 Z2252 43),(R Z4735 u84 84),(R u65 Z130 65)⟩,⟨(R u107 (R u91 Z548 91) 107),(R u113 Z2556 113),(R Z5411 u84 84),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u88 Z1125 88),Z2983,(R Z6722 u94 94),(R u88 Z1125 88)⟩,⟨Z1962,Z3434,Z1962,Z1962⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z2320 109),Z4872,(R u65 Z239 65)⟩,⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z2659,Z5500,(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨(R u96 (R u88 Z1247 88) 96),(R u107 (R u91 Z3045 91) 107),(R (R Z6900 u64 64) u128 128),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2052,Z3560,Z2052,Z2052⟩⟩,⟨⟨(R u15 Z309 15),(R u109 Z2357 109),(R Z4946 u84 84),(R u15 Z309 15)⟩,⟨(R Z932 u84 84),Z2768,Z5818,(R Z932 u84 84)⟩,⟨(R u14 Z1539 14),(R u109 (R u93 Z3141 93) 109),(R (R Z7422 u64 64) u128 128),(R u14 Z1539 14)⟩,⟨Z2068,Z3733,Z2068,Z2068⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u107 Z2238 107),Z3874,(R u65 Z65 65)⟩,⟨Z459,(R u49 Z2523 49),(R Z5325 u84 84),Z459⟩,⟨Z1100,Z2846,Z5861,Z1100⟩,⟨(R Z1885 u104 104),(R (R Z3261 u95 95) u128 128),(R (R (R Z7790 u64 64) u94 94) u128 128),(R Z1885 u104 104)⟩⟩,⟨⟨Z160,(R u107 Z2272 107),(R Z4792 u84 84),Z160⟩,⟨(R Z587 u16 16),(R u49 Z2579 49),Z5475,(R Z587 u16 16)⟩,⟨(R u88 Z1134 88),(R u90 Z2990 90),(R Z6783 u92 92),(R u88 Z1134 88)⟩,⟨(R Z1993 u104 104),Z3458,(R Z1993 u104 104),(R Z1993 u104 104)⟩⟩,⟨⟨(R u14 Z261 14),(R u109 Z2326 109),Z4880,(R u14 Z261 14)⟩,⟨(R u80 (R (R Z825 u78 78) u79 79) 80),Z2671,Z5504,(R u80 (R (R Z825 u78 78) u79 79) 80)⟩,⟨(R (R (R u90 (R Z1354 u89 89) 90) u92 92) u94 94),(R Z3073 u64 64),(R (R (R Z7008 u64 64) u94 94) u128 128),(R (R (R u90 (R Z1354 u89 89) 90) u92 92) u94 94)⟩,⟨Z2056,Z3633,Z2056,Z2056⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u109 (R u107 Z2409 107) 109),Z4960,(R (R Z350 u79 79) u87 87)⟩,⟨(R (R Z985 u84 84) u87 87),Z2782,Z5825,(R (R Z985 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u109 (R u93 Z3150 93) 109),(R (R (R Z7467 u64 64) u95 95) u128 128),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z3760,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10782 ok10782)
