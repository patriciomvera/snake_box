import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s32514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 123151745089566) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 950367282642059272) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 130856045379694) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83572078723204) (lf 1080971123154092056) (lf 83572078723204) (lf 83572078723204)) (node (lf 1107989974220062870) (lf 1080963973643681832) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826971) (lf 1044957718626762766) (lf 1826971) (lf 1826971)) (node (lf 17248985321) (lf 1153024867827154952) (lf 17248985321) (lf 17248985321))) (node (node (lf 14295441557) (lf 1135014320695902262) (lf 14295441557) (lf 14295441557)) (node (lf 140750441922720) (lf 1135020367338766414) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925283) (lf 950363985986175012) (lf 1925283) (lf 1925283)) (node (lf 17249067233) (lf 846768000148668454) (lf 17249067233) (lf 17249067233))) (node (node (lf 123708011454617) (lf 927825091356770328) (lf 123708011454617) (lf 123708011454617)) (node (lf 99740291179273090748661770) (lf 9372026958916594040896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 1044951123972915250) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 8560136018197622521894) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 130853293572238) (lf 1008906378532012062) (lf 130853293572238) (lf 130853293572238)) (node (lf 990909030104334484) (lf 140752454746120) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587536) (lf 140753327775852) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624500363) (lf 116561319460894) (lf 13624500363) (lf 13624500363)) (node (lf 4228276267) (lf 1144024264971190312) (lf 4228276267) (lf 4228276267)) (node (lf 16980386013) (lf 1004406080929234964) (lf 16980386013) (lf 16980386013)) (node (lf 1144052860663513322) (lf 1153055654153191432) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1253401) (lf 1144019869408149568) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 8265006136212335362102) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 116009617260582) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 104464342564920) (lf 3219847) (lf 3219847))) (node (node (lf 15369347237) (lf 819749700382408728) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 9372081006510169096264) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788193594314358860) (lf 127557509644344) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277113) (lf 1071971073140834364) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 12013838485) (lf 1135017065582231582) (lf 12013838485) (lf 12013838485)) (node (lf 1728711) (lf 1004407179904008204) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798484) (lf 801728703729385480) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 43432789794823) (lf 113262784528424) (lf 43432789794823) (lf 43432789794823)) (node (lf 16980091053) (lf 1144037459110920232) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 122606956314666) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 140751448145932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 1080976073842098252) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 8855446061760190873654) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1098994318696153126) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 114362363936836) (lf 3326221) (lf 3326221))) (node (node (lf 57727112241189) (lf 9371765728147973521432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 1044951124644003900) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195205) (lf 1071971073677705284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 100067101294632) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 950350790370050062) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 747672308692598792) (lf 16980549845) (lf 16980549845))) (node (node (lf 46730922074131) (lf 109964250415176) (lf 46730922074131) (lf 46730922074131)) (node (lf 17114341567) (lf 954868685662224448) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 129756533358700) (lf 827427) (lf 827427)) (node (lf 141304358985919) (lf 140751448162318) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14832279693) (lf 1080987068958376032) (lf 14832279693) (lf 14832279693)) (node (lf 128107132035271) (lf 8855355995265201438784) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960214593576) (lf 1062965521945559082) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522847) (lf 846766893926121508) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999369) (lf 9371873814539030609944) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 950340894362599432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 1062972120357503038) (lf 16175194347) (lf 16175194347)) (lf 3440975)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 12819194023) (lf 100067101294622) (lf 12819194023) (lf 12819194023)) (node (lf 1990867) (lf 122609506254856) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171752) (lf 17181696208) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 109961364447364) (lf 4496621598) (lf 109961364447364) (lf 109961364447364)) (node (lf 35737953443865) (lf 918839882200645672) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 1098994317085540366) (lf 2056395) (lf 2056395)) (node (lf 17181884648) (lf 1153025967338799112) (lf 17181884648) (lf 17181884648))) (node (node (lf 14295408773) (lf 900827140743299136) (lf 14295408773) (lf 14295408773)) (node (lf 581699) (lf 1135023665873649748) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 122609506484260) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 801734202898137130) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 1134990677302820888) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 7822347338732888768584) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1071979318806954034) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 936852087995072554) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 7583834153) (lf 900825483422728222) (lf 7583834153) (lf 7583834153)) (node (lf 729171) (lf 122606285062156) (lf 729171) (lf 729171)) (node (lf 1990771) (lf 7010393326728413020168) (lf 1990771) (lf 1990771))) (node (node (lf 11610988683) (lf 131954482479134) (lf 11610988683) (lf 11610988683)) (node (lf 11585104751533024952346) (lf 1080976068271767592) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 1810645) (lf 122609506353172) (lf 1810645) (lf 1810645)) (node (lf 68727329235005) (lf 936826797213990924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330573028832560988180) (lf 954873085252239432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377247941) (lf 7600959378354602573878) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 950363986120392742) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 130852622024760) (lf 3293443) (lf 3293443))) (node (node (lf 10847144912192706764834) (lf 927836091439497240) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912724033677) (lf 9298113888429124780108) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 130856044576824) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506491) (lf 1153051259596275772) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 16443220133) (lf 1080976068271767582) (lf 16443220133) (lf 16443220133)) (node (lf 2023647) (lf 122609506287628) (lf 2023647) (lf 2023647)) (node (lf 2007283) (lf 882793497022201864) (lf 2007283) (lf 2007283))) (node (node (lf 1006739465) (lf 123158389325864) (lf 1006739465) (lf 1006739465)) (node (lf 4362592311) (lf 864791195556511798) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 14966587448) (lf 193520556818524) (lf 193520556818524)) (node (lf 9445872513900345000124) (lf 846764700405825550) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 1144026468625399884) (lf 1269899) (lf 1269899)) (node (lf 8486430125394151096454) (lf 9372026953419035902006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 950357389318963242) (lf 16577847527) (lf 16577847527)) (node (lf 3178773) (lf 130855843659886) (lf 3178773) (lf 3178773))) (node (node (lf 31338833174537) (lf 7822284261949826400280) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322848423038629232654) (lf 9371954912317672259668) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368015970476) (lf 1071979319478042684) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3342661) (lf 1062977069367787624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 89620398538776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 113261241024552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679963) (lf 950357387439915022) (lf 679963) (lf 679963)) (node (lf 8523800631) (lf 7010528434717234380808) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243039678052057092) (lf 131952939393136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362592317) (lf 1144019870012129344) (lf 4362592317) (lf 4362592317)) (node (lf 876579) (lf 17181179987) (lf 876579) (lf 876579)) (node (lf 140204578824383) (lf 7231970434992514236436) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 990895282853200020) (lf 1144046255204073507) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 114912455598217) (lf 8265069192104676802624) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 1098994318964588586) (lf 16175145189) (lf 16175145189)) (node (lf 3260709) (lf 7231970443788607258660) (lf 3260709) (lf 3260709))) (node (node (lf 15772000427) (lf 9298167903037351002136) (lf 15772000427) (lf 15772000427)) (node (lf 123709085573321) (lf 950349690455752712) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 140751649882174) (lf 140203907735759) (lf 140203907735759)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1335429) (lf 1335429)) (node (lf 16040583339) (lf 123156845821982) (lf 16040583339) (lf 16040583339)) (node (lf 64327672045637) (lf 1062972116733624328) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363561) (lf 1071984269629177960) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2885804043) (lf 100066497314846) (lf 2885804043) (lf 2885804043)) (node (lf 1405154423445192728) (lf 1080969471201902632) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510321749) (lf 950350790772703252) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 1044949471886901256) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080563219) (lf 954868685058244672) (lf 2080563219) (lf 2080563219)) (node (lf 1663171) (lf 1144037462198173792) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1071972720797663268) (lf 7047258149) (lf 7047258149)) (node (lf 141304224686273) (lf 114360619106346) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1400995) (lf 864774695634141208) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 9371873840927309676616) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 116011093688376) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 140750105313336) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1008911876090232862) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 1004396184787566604) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 7010402333927667777544) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758472325) (lf 139651063988254) (lf 13758472325) (lf 13758472325)) (node (lf 173731159212093) (lf 1135020364117164072) (lf 173731159212093) (lf 173731159212093)) (node (lf 1826911) (lf 1062972117538930708) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 855771899526365196) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84122774184073) (lf 1080973869248479299) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 116012436733990) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 114361827065916) (lf 3547567) (lf 3547567))) (node (node (lf 12282290311) (lf 1135001674298916888) (lf 12282290311) (lf 12282290311)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 17181597752) (lf 132507057823949) (lf 132507057823949)) (node (lf 3350935) (lf 140751448555582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 134153036513428) (lf 1080980466318344222) (lf 134153036513428) (lf 134153036513428)) (node (lf 2023575) (lf 1071979316256817164) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 1098966279136378888) (lf 16980549861) (lf 16980549861))) (node (node (lf 149534520999944) (lf 131954482479144) (lf 149534520999944) (lf 149534520999944)) (node (lf 69823350956087) (lf 954863188104085558) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564942032) (lf 122608298491966) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 7010510423617259749390) (lf 2089087) (lf 2089087))) (node (node (lf 10403094669) (lf 1144027563506122787) (lf 10403094669) (lf 10403094669)) (node (lf 12101460469257547055112) (lf 7822320312737077985344) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266164902) (lf 1004406082405629994) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 1071986464424575084) (lf 3408153) (lf 3408153))) (node (node (lf 2751766537) (lf 9371810764144247308312) (lf 2751766537) (lf 2751766537)) (node (lf 131405666967755) (lf 9298240000213807661152) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 140750105600060) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244363) (lf 1099008065410072684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852209157) (lf 878301993096364056) (lf 40133852209157) (lf 40133852209157)) (node (lf 135802505322675) (lf 138550008840232) (lf 135802505322675) (lf 135802505322675)) (node (lf 104576584825608356753915930) (lf 1004406080526581774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023607) (lf 936846588155150344) (lf 2023607) (lf 2023607))) (node (node (lf 117108257235091) (lf 900827140072210486) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691421857) (lf 1080973873275338824) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990885) (lf 1004393987374891044) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 747687708834709540) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 1144052852273938499) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 936859236700815496) (lf 8265096213702441074752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080992019110461640) (lf 116010422566962) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211559) (lf 1153025969217847332) (lf 3211559) (lf 3211559))) (node (node (lf 130303739125925) (lf 9372080980121890029592) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579145) (lf 950352988990685192) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718443) (lf 1044951125180874820) (lf 17114718443) (lf 17114718443)) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 16040386703) (lf 864791188308672542) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 1099000913752653832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 1071986468652433516) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403029131) (lf 109962102112286) (lf 10403029131) (lf 10403029131)) (node (lf 4228358171) (lf 927851479636181032) (lf 4228358171) (lf 4228358171)) (node (lf 8389369941) (lf 950357387842568212) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 140751448113160) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 1080969474624847936) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115941660810297348) (lf 7379562420672666271798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 140752454975524) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506746634698944) (lf 846774597218435122) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1315106069458231330) (lf 1008889885857480728) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12249052438445024641036) (lf 9298167929425630068808) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792429645) (lf 116011630624824) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506487) (lf 1153025970828460092) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 1089971177395601554) (lf 927851479636181022) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974919) (lf 122604942196748) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 1153002877594271752) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 107214597963816) (lf 1171471) (lf 1171471)) (node (lf 12953559213) (lf 1135023662652096552) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 122606553661476) (lf 778271) (lf 778271)) (node (lf 141304224768237) (lf 936853185493450764) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87971199107220) (lf 1144024269602144328) (lf 87971199107220) (lf 87971199107220)) (node (lf 5302198343) (lf 8855364996966898057270) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 1062965521677123622) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 140750106132540) (lf 3195149) (lf 3195149))) (node (node (lf 1035927981061849222) (lf 7822239225953552613400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707800064226900869260) (lf 9371900865823608832078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 950367286131720252) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506497) (lf 8781713133058793504830) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 1144037459110920222) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 950340894765252622) (lf 5973385241) (lf 5973385241)) (node (lf 2007269) (lf 6936714436824497684488) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 107214598930486) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 1144014372453990454) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 14161674400) (lf 843877) (lf 843877)) (node (lf 14093884494345342271550) (lf 936853185627668494) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14832378005) (lf 1080980471888609364) (lf 14832378005) (lf 14832378005)) (node (lf 12101532535098123517960) (lf 9371846814931498893376) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960349040680) (lf 116012436766762) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 6936723459416915230756) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 9298059816646293913624) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 950336496316022792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 122609506697278) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3391821) (lf 1153052362329145452) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926082057) (lf 927831143637172248) (lf 40134926082057) (lf 40134926082057)) (node (lf 855784546461073558) (lf 918834384642424872) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 1004410478573158414) (lf 2056413) (lf 2056413)) (node (lf 17114783927) (lf 140746615619592) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253525) (lf 1008906383028650038) (lf 1253525) (lf 1253525)) (node (lf 106115624304800) (lf 1008918478260535372) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990887) (lf 116009483042852) (lf 1990887) (lf 1990887)) (node (lf 141304359002353) (lf 114360216453156) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 86441664369572064459407374) (lf 819738698689265688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1004407182454145074) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 846767993437749286) (lf 3326247) (lf 3326247))) (node (node (lf 130304812884133) (lf 109955994943518) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080978823360118984) (lf 122604673761288) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055)) (lf 3473755))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1062944631225090188) (lf 131948911853598) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696403) (lf 114358336774152) (lf 696403) (lf 696403)) (node (lf 7584211053) (lf 130856850686062) (lf 7584211053) (lf 7584211053))) (node (node (lf 900803497552822404) (lf 1134996726496591896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737953558569) (lf 1135007169977434152) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 1062972117136277518) (lf 1728715) (lf 1728715)) (node (lf 140753999134952) (lf 7231979435594699227144) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1220741) (lf 1144014371850010678) (lf 1220741) (lf 1220741)) (node (lf 140750441906336) (lf 1144027566593523790) (lf 140750441906336) (lf 140750441906336)) (node (lf 1990851) (lf 1004407181514620964) (lf 1990851) (lf 1990851)) (node (lf 17249067201) (lf 114360350670886) (lf 17249067201) (lf 17249067201))) (node (node (lf 123158188531864) (lf 954846689523646488) (lf 123158188531864) (lf 123158188531864)) (node (lf 13893214411) (lf 9372081002112122585152) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 1044957721042681906) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 1153024869840420902) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 130854635782286) (lf 1080963973643681822) (lf 130854635782286) (lf 130854635782286)) (node (lf 1098999269653364884) (lf 1004380791624548364) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153054011731837136) (lf 140753327874156) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7453250302387237781643) (lf 123156241842206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228210715) (lf 927853678659469352) (lf 4228210715) (lf 4228210715)) (node (lf 1843421) (lf 1004407180440879124) (lf 1843421) (lf 1843421)) (node (lf 2072701) (lf 720654015100207116) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 1144021520621748288) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377215173) (lf 8855301946572114755638) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 122606687027238) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 13959954488) (lf 3227907) (lf 3227907))) (node (node (lf 1026915284114751620) (lf 864785696656195608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 9371873843126332932172) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 127558314950712) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326265) (lf 1098992670905106492) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 16443138213) (lf 1144024264971190302) (lf 16443138213) (lf 16443138213)) (node (lf 2023635) (lf 950367282910494732) (lf 2023635) (lf 2023635)) (node (lf 1675407238955302996) (lf 87970057486344) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 13892706443) (lf 116553870016547) (lf 13892706443) (lf 13892706443)) (node (lf 2072765) (lf 1135039055815114792) (lf 2072765) (lf 2072765)) (node (lf 1585320401457348696) (lf 116010423418930) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527037) (lf 738678309348737038) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2080595979) (lf 1135019269370642508) (lf 2080595979) (lf 2080595979)) (node (lf 15503843527) (lf 9298167919530025418806) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1099000915765919782) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 140750643003460) (lf 3375377) (lf 3375377))) (node (node (lf 3825541159) (lf 7379562404179991855128) (lf 3825541159) (lf 3825541159)) (node (lf 61028197556295) (lf 9372081009808703979598) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 1044957721713770556) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227973) (lf 140751448604740) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 105564659515432) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 1004393985898496014) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 936839991085285384) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074117) (lf 116559776604244) (lf 46730922074117) (lf 46730922074117)) (node (lf 17114325175) (lf 1008911881190768704) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 129757338665068) (lf 876647) (lf 876647)) (node (lf 141304358953199) (lf 846764700808478740) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14832607373) (lf 1135030264486920288) (lf 14832607373) (lf 14832607373)) (node (lf 114912455614601) (lf 9298077853035035983936) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 1062972119015325738) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 114360215601188) (lf 3178789) (lf 3178789))) (node (node (lf 1400875) (lf 9298113859841822457880) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 1004384089891045384) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 1071972722542493758) (lf 140203907735783) (lf 140203907735783)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983951) (lf 105564659515422) (lf 11476983951) (lf 11476983951)) (node (lf 1728659) (lf 1044951121154342920) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 1062977069569114216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1138699) (lf 13086556190) (lf 1138699) (lf 1138699)) (node (lf 11511056563710617518104) (lf 927847081589604392) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1663131) (lf 140751649488910) (lf 1663131) (lf 1663131)) (node (lf 17181868264) (lf 936856483759947784) (lf 17181868264) (lf 17181868264))) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1144030865128407124) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1044951123033391140) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 93469226237994) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 1143997876691779608) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 8265069196502723313736) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1098994319501459506) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 1153024870108856362) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 925737) (lf 918839882200645662) (lf 925737) (lf 925737)) (node (lf 729159) (lf 1004392886252634124) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 936825697433911304) (lf 7852679219) (lf 7852679219))) (node (node (lf 13758472331) (lf 138549404860446) (lf 13758472331) (lf 13758472331)) (node (lf 11585104751532353863706) (lf 1135019264605519912) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16980353229) (lf 1044951121959649300) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1152999579327774732) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10330573028832560988168) (lf 1008916278633300040) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747289221) (lf 8265042165009354391606) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1004407181648838694) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 17181179960) (lf 3326211) (lf 3326211))) (node (node (lf 10847144904496058220550) (lf 954857689203769368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301325) (lf 9371900864724097204300) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639725) (lf 130856849883192) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178813) (lf 1153052359107919932) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 16443023509) (lf 1144026463994478622) (lf 16443023509) (lf 16443023509)) (node (lf 1826967) (lf 1044951121422778380) (lf 1826967) (lf 1826967)) (node (lf 139104664576213) (lf 114359947821064) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122893) (lf 131948911853603) (lf 122893) (lf 122893)) (node (lf 4362592287) (lf 900819992575541302) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 116011094507580) (lf 193520556818520) (lf 193520556818520)) (node (lf 9445872513899808129212) (lf 855771899660582926) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805797013) (lf 954876383787122766) (lf 10805797013) (lf 10805797013)) (node (lf 1646665) (lf 9372080996614564446262) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 116009885696042) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 17181573280) (lf 3227925) (lf 3227925))) (node (node (lf 57728185999399) (lf 8265006119719660945432) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 9298239993616737894484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298226494919463764140) (lf 1098994320172548156) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375433) (lf 1071984268622545000) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122313) (lf 107212584583192) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 116559775957032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007691) (lf 116008006647822) (lf 1007691) (lf 1007691)) (node (lf 2023667) (lf 936842190108573704) (lf 2023667) (lf 2023667))) (node (node (lf 1243039678253408260) (lf 131954482970736) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4362592313) (lf 918844286689706056) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 17181597856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 936852086518677524) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990895282853200012) (lf 1144046255204073539) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 128106595131529) (lf 8855365002464456196160) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1099000916034355242) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 936852087592419364) (lf 3309861) (lf 3309861))) (node (node (lf 1053936882281627786) (lf 9371954879332323426328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595529) (lf 1004392885984198664) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 140752455188542) (lf 17114734831) (lf 17114734831)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 16040419471) (lf 131952938975262) (lf 16040419471) (lf 16040419471)) (node (lf 64327672045589) (lf 1071972718918615048) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192074449) (lf 1099005866588143720) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2885902347) (lf 107214597963806) (lf 2885902347) (lf 2885902347)) (node (lf 1405158271937216536) (lf 1135012667535654952) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6510321741) (lf 1004393986301149204) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 1062963870396416008) (lf 1024123) (lf 1024123))) (node (node (lf 3691241495) (lf 954870336271843392) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 1135039059036438640) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1071979317867429924) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 1044928582776586282) (lf 17248952545) (lf 17248952545))) (node (node (lf 1466531) (lf 900803493189976088) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 8855392028460266979400) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 122608163455032) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 114361960480824) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 11289920813158002606098) (lf 1080969471201902622) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974931) (lf 950357387305697292) (lf 974931) (lf 974931)) (node (lf 16846348531) (lf 936826796945555464) (lf 16846348531) (lf 16846348531))) (node (node (lf 112711552835717) (lf 11544059944) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559213) (lf 1144027563506122792) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1071972719723921428) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 114359947853836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88520954929289) (lf 1080973874818842696) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670170696942895236) (lf 8855355989767643299894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 122609506500646) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 1044938478381236284) (lf 3383707) (lf 3383707))) (node (node (lf 15503646887) (lf 1144008873553674264) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629901) (lf 9372026965513663807564) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823917) (lf 17181696056) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375425) (lf 8707908142365311565886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 134152365310100) (lf 1135023662652096542) (lf 134152365310100) (lf 134152365310100)) (node (lf 1108007568218308758) (lf 1098994316951322636) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16980549845) (lf 140748226887688) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 138551552344104) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 1008906383632629814) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714698912) (lf 116011631378500) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544902529118) (lf 855761998687174670) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684845205) (lf 1144027563506122819) (lf 12684845205) (lf 12684845205)) (node (lf 12101532526851584983048) (lf 8265042170506912530496) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 950363986388828202) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 140753327358060) (lf 3424537) (lf 3424537))) (node (node (lf 7046766629) (lf 7600959361861928157208) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300559) (lf 9372026976508780085344) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 140752455172156) (lf 69826438324303) (lf 69826438324303)) (node (lf 3293515) (lf 140753461969006) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751668233) (lf 878307490654584856) (lf 2751668233) (lf 2751668233)) (node (lf 100617327796375) (lf 139649520484392) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 950363984509779982) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 846751500763332616) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220755) (lf 918841538581725238) (lf 1220755) (lf 1220755)) (node (lf 141300197744829) (lf 1135017068803883080) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876163) (lf 950352990869733412) (lf 1876163) (lf 1876163)) (node (lf 9445881518900173848766) (lf 765702107344224292) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777399830) (lf 1144052856904466556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1044945627757707400) (lf 8855392024062220468288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 122607492333618) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 1044949473765949476) (lf 3227943) (lf 3227943))) (node (node (lf 103915460059277) (lf 11543052318) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353741) (lf 1004396184519131144) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943823) (lf 1062965523690389572) (lf 16040943823) (lf 16040943823)) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 16040583311) (lf 900819985864507422) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632852) (lf 140746615840776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1099008065611399276) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476770955) (lf 109964249595934) (lf 11476770955) (lf 11476770955)) (node (lf 4094058539) (lf 1008916274136809512) (lf 4094058539) (lf 4094058539)) (node (lf 8389369933) (lf 116008409301012) (lf 8389369933) (lf 8389369933)) (node (lf 16980599019) (lf 1153049057083326472) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 1080971125838446656) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943859833552900) (lf 7527136373262611120182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 950352991003951142) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 855781796473192498) (lf 3162371) (lf 3162371))) (node (node (lf 10773348921001831055364) (lf 1080947480969150488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124496039062568972) (lf 9371954905720602493000) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13429788193594314408036) (lf 122608700391480) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178809) (lf 936856487249608764) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 12685041829) (lf 954873077803057182) (lf 12685041829) (lf 12685041829)) (node (lf 581655) (lf 950362884863918092) (lf 581655) (lf 581655)) (node (lf 68727329415253) (lf 738678308946083848) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080497675) (lf 105564055535656) (lf 2080497675) (lf 2080497675)) (node (lf 139101174472877) (lf 1144030862041055272) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 116009618112550) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 1153025967607234572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84122707067016) (lf 954875282128011340) (lf 84122707067016) (lf 84122707067016)) (node (lf 6912811079) (lf 9371873831031705026614) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 1062972118746890278) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 114361961283646) (lf 3244301) (lf 3244301))) (node (node (lf 2751782949) (lf 8264961083723387158552) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 8855446074954330406990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 1004410481660166204) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522881) (lf 1153051259730493502) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 34638441930803) (lf 1135039055815114782) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 122606285078542) (lf 6510288969) (lf 6510288969)) (node (lf 2007253) (lf 936838891573641224) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 105564660326464) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672799) (lf 900825490133680192) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 14966980768) (lf 876645) (lf 876645)) (node (lf 115457101795695841518534718) (lf 8560145012202737745934) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684894349) (lf 1135023667417153620) (lf 12684894349) (lf 12684894349)) (node (lf 114912455614661) (lf 7600977398250670227520) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 122609506533418) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440927) (lf 936839992964333604) (lf 3440927) (lf 3440927))) (node (node (lf 3825541129) (lf 7822338305145354944536) (lf 3825541129) (lf 3825541129)) (node (lf 8191291231262545068174) (lf 1004379691844468744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573198) (lf 1044951124778221630) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3457357))) (node (node (node (lf 79791760605869319544422404) (lf 927848735823216664) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1107989974220161190) (lf 927841584031383592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 116012436537358) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 7010609499510527197192) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441557) (lf 1008913531129298998) (lf 14295441557) (lf 14295441557)) (node (lf 140750441922748) (lf 1144026467081896012) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 122606552809508) (lf 1892547) (lf 1892547)) (node (lf 141304359002337) (lf 1044925284241702948) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12953329817) (lf 864774695634059288) (lf 12953329817) (lf 12953329817)) (node (lf 5302231115) (lf 9298167925027583557696) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 950367285460631602) (lf 7449960491) (lf 7449960491)) (node (lf 3162411) (lf 114360349818918) (lf 3162411) (lf 3162411))) (node (node (lf 130303739076749) (lf 112155286634526) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670284) (lf 950362884595482632) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114718415) (lf 129756331606099) (lf 17114718415) (lf 17114718415)) (lf 3490139))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 1062952877763674252) (lf 138546786926622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1745107) (lf 116012436488200) (lf 1745107) (lf 1745107)) (node (lf 7584211049) (lf 134154580263028) (lf 7584211049) (lf 7584211049))) (node (node (lf 109960357789828) (lf 1135014318682636312) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558553) (lf 1144014369366392872) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 1071972719321268238) (lf 2056403) (lf 2056403)) (node (lf 17181884660) (lf 936853185225015304) (lf 17181884660) (lf 17181884660))) (node (node (lf 14295408773) (lf 1144021519950659638) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 1008922876307046484) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 950367284521107492) (lf 1597603) (lf 1597603)) (node (lf 141304358904033) (lf 1044926383753330726) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 303139) (lf 1008889885857398808) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1062965522482430002) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 936853187238281254) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130854635749518) (lf 1135007169977434142) (lf 130854635749518) (lf 130854635749518)) (node (lf 1098995421161226388) (lf 950340894631034892) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153054011731804368) (lf 1099009165123027054) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1155085) (lf 123158389325854) (lf 1155085) (lf 1155085)) (node (lf 8254906411) (lf 954875276826345512) (lf 8254906411) (lf 8254906411)) (node (lf 14832804045) (lf 1004410478975811604) (lf 14832804045) (lf 14832804045)) (node (lf 68727732084797) (lf 6936615359831718608908) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330428896601853558792) (lf 927851485340483656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111478853765) (lf 9298023804341949300790) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 950362886608748582) (lf 15638241445) (lf 15638241445)) (node (lf 3252619) (lf 127554087092280) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 900814493675225112) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 129756532932664) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359035) (lf 140751448539196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 16443138197) (lf 954875276826345502) (lf 16443138197) (lf 16443138197)) (node (lf 1728663) (lf 1004410478438940684) (lf 1728663) (lf 1728663)) (node (lf 16980549875) (lf 846764700003172360) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 116561319460904) (lf 13892706439) (lf 13892706439)) (node (lf 16980091053) (lf 1144046255204073512) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 122607493185586) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345131228) (lf 765699907113009166) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 253979) (lf 1144026463994478627) (lf 253979) (lf 253979)) (node (lf 13893165191) (lf 9371954895824997842998) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 140751649685542) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 127557308776552) (lf 3457297) (lf 3457297))) (node (node (lf 2751782921) (lf 7527136356769936703512) (lf 2751782921) (lf 2751782921)) (node (lf 61028197556239) (lf 8855446078252865290324) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167084) (lf 1062965523153518652) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260741) (lf 1153051260133146692) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 13086515230) (lf 11208417415) (lf 11208417415)) (node (lf 34638307680295) (lf 109962706092072) (lf 34638307680295) (lf 34638307680295)) (node (lf 761883) (lf 950352989393338382) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 8560036922513145774088) (lf 8523800691) (lf 8523800691))) (node (node (lf 1243006692703223812) (lf 123156846370912) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 139650863194294) (lf 1080969475228827712) (lf 139650863194294) (lf 139650863194294)) (node (lf 942183) (lf 130856850292846) (lf 942183) (lf 942183)) (node (lf 141304358953151) (lf 114359947919380) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 846764701211852940) (lf 1144037461594194016) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 128106595147913) (lf 9371864829330008408128) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 1071972721200316458) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 1044925280483213348) (lf 3195173) (lf 3195173))) (node (node (lf 1342130965958639626) (lf 9371900836136794882072) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573325) (lf 116009215262728) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 1071979319612260414) (lf 132507192058063) (lf 132507192058063)) (lf 3539279)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 16040419495) (lf 109962706092062) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 1044957718224109576) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 1062977070374420584) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1006739467) (lf 11544059934) (lf 1006739467) (lf 1006739467)) (node (lf 1405158271937331240) (lf 954868679756480552) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2056347) (lf 140752454795278) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 8707745983091911983112) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 927847087293972544) (lf 2080579607) (lf 2080579607)) (node (lf 1614019) (lf 1080987067414872160) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1044957720103157796) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 846770199171924010) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351843) (lf 94568200863768) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 8855365006862502707272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 140751649783858) (lf 16846250155) (lf 16846250155)) (node (lf 3326257) (lf 1153024870645727282) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (node (lf 925761) (lf 927847081589604382) (lf 925761) (lf 925761)) (node (lf 974937) (lf 1004393985764278284) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 1152998479547695112) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 138551552344094) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548349) (lf 1008919572671741992) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 1044957719029415956) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347516) (lf 87970325921804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10330573028832560971784) (lf 1008916280780783688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172896167502018) (lf 8855337975369133785142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 950367284655325222) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 855787294031331388) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 1008900884732313624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 8855446073854818779212) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 134154579509304) (lf 130307900154029) (lf 130307900154029)) (node (lf 3244349) (lf 936856487383826494) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103366039732372) (lf 1144027563506122782) (lf 103366039732372) (lf 103366039732372)) (node (lf 2023623) (lf 1044957718492545036) (lf 2023623) (lf 2023623)) (node (lf 16980549875) (lf 1044923083607834632) (lf 16980549875) (lf 16980549875))) (node (node (lf 122889) (lf 131952334995496) (lf 122889) (lf 122889)) (node (lf 8523358271) (lf 918834391085056054) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 122608164274236) (lf 141302345474257) (lf 141302345474257)) (node (lf 9335178535360133824700) (lf 114359947870222) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805797005) (lf 1008919579315667022) (lf 10805797005) (lf 10805797005)) (node (lf 57729259970569) (lf 7527172407557188288576) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 122606955462698) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 1062977066146562152) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241161) (lf 8855301930079440338968) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 9372026969911710318676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007367613317292) (lf 140750105501756) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408201) (lf 140753059315816) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1677795335) (lf 94568939978776) (lf 1677795335) (lf 1677795335)) (node (lf 105015642841255) (lf 123156845821992) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 122605076414478) (lf 614427) (lf 614427)) (node (lf 2089207) (lf 1153014972222357512) (lf 2089207) (lf 2089207))) (node (node (lf 10268876947) (lf 864791194952532022) (lf 10268876947) (lf 10268876947)) (node (lf 4362575929) (lf 954873083708735560) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 17181696160) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 1153024868632461332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282450497676) (lf 1144046259834699888) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 128107132035209) (lf 9298086860234290741312) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 140751649718314) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 8560136017098110894116) (lf 3326245) (lf 3326245))) (node (node (lf 103915460059301) (lf 9298239960631389061144) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353743) (lf 950350789967396872) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 116012436979780) (lf 16175194319) (lf 16175194319)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 12819161231) (lf 138550008840222) (lf 12819161231) (lf 12819161231)) (node (lf 64327135043605) (lf 1071979315988381704) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 1099005867393450088) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5033517067) (lf 105564055535646) (lf 5033517067) (lf 5033517067)) (node (lf 4228358195) (lf 1144019866924613672) (lf 4228358195) (lf 4228358195)) (node (lf 8389402717) (lf 950352989795991572) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 1071971069651173384) (lf 1040507) (lf 1040507))) (node (node (lf 10268893331) (lf 1008911880586788928) (lf 10268893331) (lf 10268893331)) (node (lf 46734412161093) (lf 1144046258291196016) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1098994318561935396) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 140748898172970) (lf 17248952513) (lf 17248952513))) (node (node (lf 1351717) (lf 918817891967893528) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 9298113886230101524552) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 116011227922488) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 129756331606072) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 1135012667535654942) (lf 12282388627) (lf 12282388627)) (node (lf 679959) (lf 1004400582834143244) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 1152999579059339272) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758734477) (lf 13087637544) (lf 13758734477) (lf 13758734477)) (node (lf 1581245) (lf 1008922871206674472) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 1098994317488193556) (lf 778319) (lf 778319)) (node (lf 14020088509751603462204) (lf 140748226920460) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 88520954912905) (lf 1135017070347386952) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670172895966150788) (lf 9371864823832450269238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1044951123167608870) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 1071960076145508412) (lf 3293449) (lf 3293449))) (node (node (lf 15503515783) (lf 7084369463003828371480) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132676) (lf 9372081008709192351820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 950363987596787772) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408193) (lf 8781695118660283990078) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675118133396) (lf 1080987063388209182) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510288981) (lf 1099000914021089292) (lf 6510288981) (lf 6510288981)) (node (lf 2072821) (lf 6125057697579801018376) (lf 2072821) (lf 2072821))) (node (node (lf 3422724115) (lf 139651063988264) (lf 3422724115) (lf 3422724115)) (node (lf 4228309023) (lf 1080963977670688822) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564941984) (lf 122608701145156) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14093884496544902398014) (lf 936852086116024334) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684845197) (lf 1144027568137027662) (lf 12684845197) (lf 12684845197)) (node (lf 99135754527523827993837576) (lf 8855337980866691924032) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 950367284923760682) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 140753461575790) (lf 3522841) (lf 3522841))) (node (node (lf 31338833158153) (lf 7822320290746845429784) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 9372081019704308629600) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438291535) (lf 1004410481794383934) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342667) (lf 1153051262549065832) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899151881) (lf 900827138058944536) (lf 4899151881) (lf 4899151881)) (node (lf 135801968418983) (lf 864791188308672552) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 1004407180038225934) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 114358336552968) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 927848737836482614) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744801) (lf 1144024268058640456) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876131) (lf 1004396186398179364) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 90170691354660) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 83565568311320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044949476249747592) (lf 9298113881832055013440) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 950362887414054962) (lf 7449976939) (lf 7449976939)) (node (lf 3260711) (lf 1062963872275464228) (lf 3260711) (lf 3260711))) (node (node (lf 130303739125901) (lf 100059182333982) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 950357387037261832) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 1062972120760156228) (lf 140203773452495) (lf 140203773452495)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 104465014505614) (lf 918834384642424862) (lf 104465014505614) (lf 104465014505614)) (node (lf 134704470204565) (lf 140751649439752) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 1099008066416705644) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624254603) (lf 112163272884254) (lf 13624254603) (lf 13624254603)) (node (lf 4093992987) (lf 1080973869248479272) (lf 4093992987) (lf 4093992987)) (node (lf 15101305045) (lf 122605479067668) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 1153051256106614792) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 117111747322053) (lf 7600923349557583544374) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1004396186532397094) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 1044932980823097394) (lf 3187075) (lf 3187075))) (node (node (lf 1315106069256880132) (lf 1134990677302902808) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601153036) (lf 9298239987019668127816) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429734148749317144652) (lf 14161674296) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211577) (lf 1153029269363392572) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 12685041813) (lf 1008916274136809502) (lf 12685041813) (lf 12685041813)) (node (lf 974871) (lf 1004406080392364044) (lf 974871) (lf 974871)) (node (lf 1675407238955417700) (lf 747685508200841224) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 2080497671) (lf 107215269134376) (lf 2080497671) (lf 2080497671)) (node (lf 16980123837) (lf 1080987063388209192) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 122606687879206) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 936856484028383244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87971199107208) (lf 954875284275494988) (lf 87971199107208) (lf 87971199107208)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 7986798631) (lf 1071972720931880998) (lf 7986798631) (lf 7986798631)) (node (lf 3260685) (lf 1071961175657136190) (lf 3260685) (lf 3260685))) (node (node (lf 31338833174565) (lf 8855256894083166552088) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854107422429315212) (lf 9298167932724164952142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 116012436914236) (lf 139104127590573) (lf 139104127590573)) (node (lf 3547567) (lf 1153052359242137662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 31339772796967) (lf 1144046255204073502) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 950349690858405902) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461525) (lf 8560027915313891016712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 107215270019136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575607) (lf 918839888643194944) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 127557510103144) (lf 942181) (lf 942181)) (node (lf 141304358985975) (lf 1153025967741452302) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 14832377997) (lf 1144030864524427348) (lf 14832377997) (lf 14832377997)) (node (lf 128106595147973) (lf 7822338327135587500096) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 1044951123436044330) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473695) (lf 8560036937906308562980) (lf 3473695) (lf 3473695))) (node (node (lf 7046897705) (lf 9371864807339775852568) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 950337595827666952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584177088541540430) (lf 1044957721847988286) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3359055))) (node (node (node (lf 110511187370119) (lf 954870333587488792) (lf 110511187370119) (lf 110511187370119)) (node (lf 1107989974220161174) (lf 954863182198259752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827019) (lf 122609506304014) (lf 1827019) (lf 1827019)) (node (lf 17249001717) (lf 7231970428395444469768) (lf 17249001717) (lf 17249001717))) (node (node (lf 10268876933) (lf 1080963977066709046) (lf 10268876933) (lf 10268876933)) (node (lf 1153027620231151776) (lf 954876382243618894) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 950362886474530852) (lf 1990891) (lf 1990891)) (node (lf 141304359002305) (lf 140748495519780) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15100813465) (lf 900803493189894168) (lf 15100813465) (lf 15100813465)) (node (lf 7181279307) (lf 9371954901322555981888) (lf 7181279307) (lf 7181279307)) (node (lf 7181262891) (lf 1004410480989077554) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 1044926379994841126) (lf 3195179) (lf 3195179))) (node (node (lf 130304812884109) (lf 113254932480030) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670280) (lf 1004406080123928584) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 129756533751916) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 1062952877763625100) (lf 139646432772126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728707) (lf 114358336872456) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 17181597904) (lf 7584194665) (lf 7584194665))) (node (node (lf 109961364447366) (lf 1144021517937393688) (lf 109961364447366) (lf 109961364447366)) (node (lf 31339772715033) (lf 900825483422728232) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728667) (lf 1071979316391034894) (lf 1728667) (lf 1728667)) (node (lf 16510779624) (lf 8707718961494147710984) (lf 16510779624) (lf 16510779624))) (node (node (lf 1745045) (lf 900825489529700416) (lf 1745045) (lf 1745045)) (node (lf 565315) (lf 1080980470345105492) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 116012436717604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358904001) (lf 140748629737510) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 319523) (lf 1080947480969068568) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 9371864833728054919240) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 1071972721737187378) (lf 16846282987) (lf 16846282987)) (node (lf 3178801) (lf 1044949473900167206) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 532521) (lf 1144014369366392862) (lf 532521) (lf 532521)) (node (lf 9003002017000365523092) (lf 1004384090159480844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011597586640) (lf 720652915320127496) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1207006482449645572) (lf 131952334995486) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11585104751533025017882) (lf 1008918473160097832) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 16980353237) (lf 116012436586516) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366077) (lf 7010402336126691033100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330573011789929414664) (lf 954873083104755784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125907571875973) (lf 9371810780636921724982) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 1004406082137194534) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 129753110380600) (lf 3285391) (lf 3285391))) (node (node (lf 10846928731713944436742) (lf 918828892184739864) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130306155323589) (lf 8855392030659290234956) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 129757338239032) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391803) (lf 1153049060572987452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 12684927125) (lf 1008918473160097822) (lf 12684927125) (lf 12684927125)) (node (lf 1827015) (lf 116012436520972) (lf 1827015) (lf 1827015)) (node (lf 16443662549) (lf 855771899257929736) (lf 16443662549) (lf 16443662549))) (node (node (lf 113259295359110) (lf 123156241842216) (lf 113259295359110) (lf 113259295359110)) (node (lf 1564735) (lf 1144052852273938472) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 14161281080) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345131196) (lf 801728704132038670) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 1144026463994478659) (lf 1269907) (lf 1269907)) (node (lf 15503777927) (lf 9298239977124063477814) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 140752454991910) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 129756332032108) (lf 3522833) (lf 3522833))) (node (node (lf 7046766631) (lf 7600923333064909127704) (lf 7046766631) (lf 7046766631)) (node (lf 12322920488879339946054) (lf 9298167936022699835476) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855504637150434525356) (lf 1071972722408276028) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3293509) (lf 1153052359644790852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 107212584501272) (lf 13356032135) (lf 13356032135)) (node (lf 34638307581975) (lf 112161729380392) (lf 34638307581975) (lf 34638307581975)) (node (lf 1007699) (lf 1004396184921784334) (lf 1007699) (lf 1007699)) (node (lf 8523800679) (lf 1153012773199069192) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981044251920580612) (lf 123158389948512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 1135012670757371968) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 134155385176180) (lf 942187) (lf 942187)) (node (lf 141304358887615) (lf 6936714443421567451156) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 990879889287708812) (lf 1144037463741677664) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 128107132035269) (lf 7822347334334842257472) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1071979318270083114) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 140748494667812) (lf 3227941) (lf 3227941))) (node (node (lf 11611234443) (lf 8855446045267516456984) (lf 11611234443) (lf 11611234443)) (node (lf 132505178595533) (lf 122606285029384) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 1099000917376532542) (lf 16175194343) (lf 16175194343)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 12819193999) (lf 116559775957022) (lf 12819193999) (lf 12819193999)) (node (lf 64327403610133) (lf 1062965519663857672) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107217) (lf 1071984268823871592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2885787659) (lf 13087637534) (lf 2885787659) (lf 2885787659)) (node (lf 1405158271937331224) (lf 1008911876090232872) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956932425629850) (lf 950349691261059092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 1153029265873731592) (lf 8523849851) (lf 8523849851))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 1135030262943416416) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 141304224686305) (lf 855777398426681386) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1368227) (lf 819738698689347608) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 9298086864632337252424) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 140752455090226) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 855787287454646328) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 167133284139048) (lf 954868679756480542) (lf 167133284139048) (lf 167133284139048)) (node (lf 729111) (lf 950352989259120652) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 720654014831771656) (lf 16846332147) (lf 16846332147))) (node (node (lf 11610988677) (lf 139648916504606) (lf 11610988677) (lf 11610988677)) (node (lf 8389140541) (lf 1080977167783411752) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 1062965520469164052) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675216444) (lf 846764700271607820) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88520954929301) (lf 1080973869248479267) (lf 88520954929301) (lf 88520954929301)) (node (lf 7822338331541218279556) (lf 7822338321638029361206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1004410480183771174) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 882808891795603516) (lf 3416479) (lf 3416479))) (node (node (lf 10847144912192639614982) (lf 1080958478770372632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306960629957) (lf 9298167931624653324364) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 134155384815672) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277117) (lf 1071971073275052094) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 134153036513444) (lf 1008922871206674462) (lf 134153036513444) (lf 134153036513444)) (node (lf 1630359) (lf 1062972117002059788) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 1062937482117349384) (lf 16443662549) (lf 16443662549))) (node (node (lf 106505) (lf 131948912074792) (lf 106505) (lf 106505)) (node (lf 35738356211743) (lf 927841590339813430) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345375905) (lf 116011228725310) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872510601273245884) (lf 140748226936846) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12684894363) (lf 1135020368882270286) (lf 12684894363) (lf 12684894363)) (node (lf 12101532535098123534404) (lf 7600959383852160712768) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15503777959) (lf 950362886877184042) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 1071984265401319528) (lf 3375385) (lf 3375385))) (node (node (lf 3825541157) (lf 9298023787849274884120) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644899552838074382) (lf 9372081013107238862932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 140751649865788) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 1071986467645800556) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666164743) (lf 107213927677976) (lf 22541666164743) (lf 22541666164743)) (node (lf 105015642841239) (lf 131952938975272) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007643) (lf 950362884998135822) (lf 1007643) (lf 1007643)) (node (lf 2023655) (lf 7010564463514253410312) (lf 2023655) (lf 2023655))) (node (node (lf 10268876947) (lf 878307492667850806) (lf 10268876947) (lf 10268876947)) (node (lf 1441187619047702584) (lf 1008916279237279816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 950350791846445092) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 1062963871201722388) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853150860) (lf 1144052852273938467) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1044949476249747652) (lf 9371873836529263165504) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145161) (lf 140752455024682) (lf 16175145161) (lf 16175145161)) (node (lf 3162407) (lf 1153024869706203172) (lf 3162407) (lf 3162407))) (node (node (lf 95119232770189) (lf 9372026936926361485336) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 1004393985495842824) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485263) (lf 122609506746436) (lf 140203773485263) (lf 140203773485263)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 16040583335) (lf 139649520484382) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632900) (lf 1098994316682887176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 1071986467847127148) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9597722763) (lf 107215269134366) (lf 9597722763) (lf 9597722763)) (node (lf 4228358187) (lf 918844280247222312) (lf 4228358187) (lf 4228358187)) (node (lf 6241820749) (lf 1004396185324437524) (lf 6241820749) (lf 6241820749)) (node (lf 17114833147) (lf 1098992667415445512) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 1144052855360962684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 140751649669156) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 97867272749106) (lf 17248821441) (lf 17248821441))) (node (node (lf 1315073083908046852) (lf 927825091356852248) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12249124504285601153092) (lf 9371900862525073948744) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 122608297689144) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 140753058463800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 1144019866924613662) (lf 16308953267) (lf 16308953267)) (node (lf 778263) (lf 116007872430092) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 936830095480487944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 100066497314856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980123837) (lf 1080980466318344232) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 116009483894820) (lf 1040479) (lf 1040479)) (node (lf 141304224768245) (lf 1153024868095590412) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 720660063086346376) (lf 1144024267454660680) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 8265069186607118663734) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1044957720237375526) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 1098981673909780540) (lf 3178765) (lf 3178765))) (node (node (lf 127005875298439) (lf 7379517368183718068248) (lf 127005875298439) (lf 127005875298439)) (node (lf 8117504253868195217548) (lf 9298113889528636407886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 1004407183125233724) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440961) (lf 1153049060707205182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 134153036398740) (lf 1135030259721961502) (lf 134153036398740) (lf 134153036398740)) (node (lf 5973385289) (lf 140752454778892) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 738665109437841416) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 100067102187574) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 1135007173199233078) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564843680) (lf 13959954515) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14093884496544365527102) (lf 1153024868229808142) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805747853) (lf 1008922877850550356) (lf 10805747853) (lf 10805747853)) (node (lf 12101532535098123534344) (lf 9298059838636526469184) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282160193960349040712) (lf 1004410480452206634) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359007) (lf 747687701855387684) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999397) (lf 8265042148516679974936) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967695) (lf 9372081028500401651824) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 116012436930622) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3375437) (lf 1153052362060709992) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899282953) (lf 918841536568459288) (lf 4899282953) (lf 4899282953)) (node (lf 105015642742935) (lf 900819985864507432) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 950367283044712462) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 1044909887320424456) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876933) (lf 954870335600754742) (lf 10268876933) (lf 10268876933)) (node (lf 141300197728417) (lf 954875282731991116) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925351) (lf 950357388916310052) (lf 1925351) (lf 1925351)) (node (lf 17249067261) (lf 846766900637040676) (lf 17249067261) (lf 17249067261))) (node (node (lf 10551960982613777367054) (lf 94568200781848) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1044949476249731208) (lf 9371900858127027437632) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742795) (lf 1004406082942500914) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 1153049058962374692) (lf 3309863) (lf 3309863))) (node (node (lf 103915460010125) (lf 105557411561502) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 116007603994632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718439) (lf 1098994320709419076) (lf 17114718439) (lf 17114718439)) (lf 3440987)))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 130854635782310) (lf 954863182198259742) (lf 130854635782310) (lf 130854635782310)) (node (lf 1098999269653364932) (lf 140746615939080) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153054011731837160) (lf 140753326932051) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476787339) (lf 113262784528414) (lf 11476787339) (lf 11476787339)) (node (lf 8254890027) (lf 1135017065582231592) (lf 8254890027) (lf 8254890027)) (node (lf 15101305037) (lf 950362885400789012) (lf 15101305037) (lf 15101305037)) (node (lf 17114816747) (lf 1153052355618258952) (lf 17114816747) (lf 17114816747))) (node (node (lf 819738705199775878) (lf 1135014321366990912) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 125907840344261) (lf 7822284278442500816950) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 950357389050527782) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 103364830920760) (lf 3195139) (lf 3195139))) (node (node (lf 11611185285) (lf 1143997876691861528) (lf 11611185285) (lf 11611185285)) (node (lf 12249124504285601103884) (lf 9372026963314640552008) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788191944845590604) (lf 14966980664) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227961) (lf 1044949475376562236) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 16443220147) (lf 1080973869248479262) (lf 16443220147) (lf 16443220147)) (node (lf 103367511432038938879508502) (lf 950363984375562252) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1675403390463279188) (lf 765699906710355976) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5301854223) (lf 112163272884264) (lf 5301854223) (lf 5301854223)) (node (lf 1548461) (lf 1135030259721961512) (lf 1548461) (lf 1548461)) (node (lf 2089183) (lf 116009886548010) (lf 2089183) (lf 2089183)) (node (lf 141304224719037) (lf 1044949472155336716) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87971199090824) (lf 1008918479804039244) (lf 87971199090824) (lf 87971199090824)) (node (lf 15503794375) (lf 8855392018564662329398) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1071979318001647654) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 140750240350270) (lf 3293453) (lf 3293453))) (node (node (lf 22542605918217) (lf 9297978751853001097240) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 9371954909019137376334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 122609506680892) (lf 130307497500845) (lf 130307497500845)) (node (lf 3178821) (lf 1062963874422947908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 34638441930791) (lf 1144052852273938462) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 1004392886386851854) (lf 5973286937) (lf 5973286937)) (node (lf 16980549861) (lf 1153011673687425032) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 109962706837576) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 927847087897952320) (lf 140200686117047) (lf 140200686117047)) (node (lf 827459) (lf 127558315409512) (lf 827459) (lf 827459)) (node (lf 141304358985967) (lf 1153029266276384782) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14832607393) (lf 1144030866671910996) (lf 14832607393) (lf 14832607393)) (node (lf 110514274869385) (lf 8265060184905422045248) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960348811304) (lf 1044957720505810986) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490079) (lf 1153012775078117412) (lf 3490079) (lf 3490079))) (node (node (lf 7046766601) (lf 9298086838244058185752) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125265038) (lf 1004380791356112904) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 1062965523287736382) (lf 140203907735787) (lf 140203907735787)) (lf 3408207))) (node (node (node (lf 110511187370117) (lf 1008913529116033048) (lf 110511187370117) (lf 110511187370117)) (node (lf 1107986125593821334) (lf 1008906378532012072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 1044951121556996110) (lf 2056415) (lf 2056415)) (node (lf 17249001705) (lf 936852085713371144) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108257235077) (lf 1080971125167358006) (lf 117108257235077) (lf 117108257235077)) (node (lf 1153027620231151776) (lf 1008919577772163150) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 1004406082002976804) (lf 1925315) (lf 1925315)) (node (lf 17249067249) (lf 91270202982438) (lf 17249067249) (lf 17249067249))) (node (node (lf 15101075617) (lf 918817891967811608) (lf 15101075617) (lf 15101075617)) (node (lf 5167996939) (lf 9298239982621621616704) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 116012436832306) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 936852087726637094) (lf 3244331) (lf 3244331))) (node (node (lf 846771849111306380) (lf 116553870016542) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1080987069898653896) (lf 1004407179635572744) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 129757339058284) (lf 1974385) (lf 1974385)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p32514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c41a583190f8a41bc3938e71108609b431f8e850c520a5c28385851cd5109e023804b033e29ac2e484a5084d103e023804b03ba067c82340eba0b239fc2d0905b03e239ac81d80ea853b151c0dc806500ce19fc22940eb882638ac2d0905b03e239ac04781890a56416473f90251d2e18f474c86a305da38dc128802d052e0a74742840f03ca1dec38e87370e921e1c053838f0196392c71980d30b8617fc30b822f03ba3a42069ce2b1c6e00b40c68c05181213fc069840d082a0cd474540d389fe13f417a80e901d6034c0908239030609bc13884a3207e130e0318452881f3a142098e2b1c6e00b482c8e7f011e409474b863d1d321aa435286a30b4214ac2c982ed180e300c27184e70ae615ec2be8e9508e2183437387f30fea170c399872f071e1ffc41a885b014e1b5c39c873b0e421c9440b88410c7e3a64603840f20a2130c1a586410c1207742ae464197021c5c5e9463d8b4214ac2098e2b20b239fc17690251d2e18f4412905b03e209047358e370312023c01682b10f561eb43d7871d0e4a1c9c3bd88410e7a079405384e7071e190420684151d16410e1868334904b416473f82ed204a3a5c02580471d1638dc20a90748c7b41648128e710c7a416c02382508c7b168482c8e7f03e2410a2d0c5a100960c3482c8e7f05da409474b8e930d4e41240d085130c7a0e3c19a840d104a0904738862b20e21902412cc05207918f682c8e7f05da409474b8e930d4e144c15887ad0f5e1c943938841104a167c273863c8b43416473f82ed204a3a5c74986a72092068428984131c563a2c1838031072a41ec71b82411ce218ac8408317069641fc39388250b4217fc3038fe51d22420e2a08570a0ff3a2c2098e2b1d26409474b851320b239fc17686a720f638dc1208e710c5641fa840d0251d2e416473f8e930d4e144c3e2872720ff210c31e507d8f8a20c4421507b872a00c418386a70a261054158831b0f861eb2824c413204a3a5c819905b1d16011c71b84152091104e82c8e7f0086416c0f78e6b082641de81d8e368827416473f804320b607ec8128e971d261a9c0d0851303de39ac2bc8189014a301c6019077081a10542098e8b061a0cd41c7859f103e1c743bd81e5053a0a7c04a809108e21fcc399874301a141de82c8e7f05da010c82d81fb20ed41e610b8e84a0ef409474b90591cfe3a4c353851320eb190c838c8410e4a1eb4158505d8b3608bc8398820a0b7416473f82ed204a3a5c0c681a30a4a14ac7488e930c0e07743538a6f14c629c43888626a0b3409474b818d180a091c71b8e7520b2010c0fb81a3206614947458e91082a0774823d04714d5416611d8e71048e38dc8128e97031a38ac016905920663a2c1838519082a41bc18d905b072a3a4c29585850346003c0f5505b9c5641648198e8b204a3a5c1238e37005a105411d8e7101aa39ac82d808f048e38dc11d8e7101aa409474b862b031639d43bd878f03ca08cc82e857b04ba3a1474a82171cc541be31587c50e4e210c31f5059848e38dc11d8e7101aa409474b862b031639d40f681f9033e06847358e930af2023c28981e50ef61dfc38e8725103e20fc3c9823320ba09747428e6320b20e3c1ca8e8b061a0cd4206863ea0b33a4c2ce82171fc940e62bc818920dd409682c903920e207bc71582431ce20a54742820f204941ce4258788a0e340e4297818d0346090c0218e71052a3a141079026a073092481c8e7ea0df023c1ca859d103e1c743bd81e490533a5410d8e328e5b1cb4414506d90921dba835c60d1d311dce3928772a0d31e14409c4eb0e5a204a833c5c320cb16042c1848ea0c708bc3b788490f0d06de2838025036e141c012867b023a0a02830c77120bf212c3be505d852e0a84738823b1cfd416e38e874901d11e563938794a07339ac1219038a0b3092473f50578f1e21243cd5055a08a1cda829c30d009614c41985051881a1054745904f861a012c2988332a09b1294211504b830e06a2824ce2b1d16301474983b9072a2bdc823c4a9084d4116424877aa0870a6c735479190961e42820c18b000e013c119825903710efe338868687730efc23b83b8a07f40340b6473f8ffa1cfa81ec4a9084540ee1209039853639c281bc73b0f8721143e15035811e029a819c18d009614c40d15031904640be4228766a05b145c019819ca057163c05081ea90231c9440884eaa05314dc2ac50279c5640960658e32a047127426945cd83fa17262e484ef0b9940860c480530355407e42c8756a03b10fc3ad88470fdd406e02885390355406615f819f0206095a80bc4bb202b1014229501389761c4c26a4c3f987e310422950118b0e17f2807c30d083a14b419a45878b12161c247500d828e0524012500b9002158642887e88abf158426c855ea0132144400500786f60e6236ec4bf08a61b742475005820204ea21bc43d086e1b52801c4bd067a0e0c1f183daa0030cf425d83e907b53ffe25d83ef093e13427fec38307693fee0958ff98eae21643a74ff78972051434a81751feb1b547f9c75f101221827f8c5790b3516ee29b857b0bb116a62d485bb0a0d3fbe2d585bd0a0d3fb61678fe69fd712cc22a8491098d3fa624984c89fcf044c0b94fe59d2a180c7494fe3896611742654fe189263f7e2598fdd88ba130a04cc099013a123a7edc1850335) (ReplayFast.packedGroup 6 0x42663f482c71cd629cc0af870305f91fa63f489f2a12f2004428884f212b1a4c82dc2af0d5d1fa682d81450fd1424e376902b8bbe178c28347e988aa40ac20184b30c723fac3ff880110b221443ab87e902e6106c085810d01be04e44c64e6b9cd639d2812c4b72049424642c87fe9c6f12dc71b4e6b8cb629ac24c86391cd6298c8048a6d08aa27cc34a84b705b20514812c4c70ffe216471bc75710ae38da735c499059a0abc3548e6b204a213a3bdc4b70ef5423e535865314e14236177880710121ee2393c4bb02fa1c9a845c491205642260be8a6ca10f15bc3445085822a045c012500989764022840c68f1fd641c483fc7ff20f7216442b5079895616d43655077896e19a416886d4a0eb03e40b4507381f605a2838c4b70cd20b6c36a500982fe40220afc15f20b7196c53550598daa414642b904990b21ecc177477b892a1aa4735884f085a214440084c682bf057c815877aa08f03dc0768024a05712642488a7114da409e25d87268ef7057c15a8a63055a18e4161877b14e229b434984bb0946135438086af14e6213c1668e6b204b214421e8759201e27ca811c4bb1d23128c26a415f82be27ca533c33d06e91dee24882ad05863a42359c851109d057e15a815f131a05f4536877b1ce9057e25c815f02b60ad45318403055a18e422c810d028a403c3ab875910b221443f3884d0fea0b0c53884990d26105c35984710626164c1bc8391077a299a807c4b9059605140b9500989461c5c26a4fe58fd23a5e42887cc9d2329c434986af180e3faa73ac65514e139c68058fea9cd712dc34786a90daa398e427885110b5396e3f488510ea138de0b9843d0da938ce2a086ec980f40244274c058cda12fc2b185070d3e177c3764829823204e23bdc2ad092a27cc31c8a630ede298408c86710ef620a4428884f10871a4c357482994c612e43ac88011fd6131c535842f08b610140b98a6505a603ec539813b0b4212fc3e3c35f08a51dee24a84b908de1abc4278851100213223b7c495097218e432d8a6b1fd61ffc400885910a21d5c4278fed08de1aba3b3c6450ca2141a398c8090ebd1c9e250870b09a91b063ab88590f651aa634786ae8d4b12ec811419b806e066a2d0c4a90841103e252831d08410cd62a7854d08a5019e0c7854f00cd09960f48506835309940aace85047a39c41508e6b0352082c81382651d0a08f473882a11cd6064414a8e7f03e630146048154835309940d48e8484cb09940698e5b039e39d2132c0d31cb606141328e630412085c10a8e6b1d2a38cc420877f108a1d9c19a426584ca39ac0698e5b066a1df43b18e331092086c3934265847a39c41088e950a760994603876e847b034c72d81851cea073c815876310921dbc11e8e630b423a143528e6b041e103c71946a58b423a1411e8e6320561d8c4248e7501a6396c0e786a90efa20a22d0c23d0353398c815876310921dec3b78e7501a6396c0e7818504be16840d481a71cd6138c35245cd8082009211ec23d1d0a40ac3b188490ef6034c72d81850412085c10a88431cd508f6815876310921dec0698e5b030a08f471580cb1c6608641058e951cd615ec807423d9cea0bac0698e5b039e061481587630eca1dac424884b0ffa1dec3c487c7045e17fc8238e6b0e6238cc10c8e951fca15ec14b860503ca39fc7488e9900061a043608e970b9a08f41c783b1204a38da398d02b0ec621243bd8e4b0e62056c73f5047832608347f2903b8b0a026c0fa81eaa05739d40698e5b039e0cd2812c4e11d15403e04781e4980f21243b18334980719b434348439d2a38cc420c57b10310cd60698e5b030a0cd23bec053030a1df40d584d909c606643d588188efb06143b787711092212c3b1877d0332136c40c433583321cbc0cb85171d2e0cd4749482580be114a3d7c8310f5d206604881e484eb09d422947c5860e0e5418d47aba08a1d8a3c7c7fd0f8d0ece8368762833b06140ce43a5874a0ecc24747558a86141a392c6010e491d26353859a8e7b0d040124739860e105418c473181221cc2399c76520e608ba398c0d31cb606140f2857b052e41e474a43358a4e034c72d8027006e00cc0178e8b1c6e38ac186841d06691cbe0c2851b03311c9e74a86a98a7615ec35447258aea166a390c5ff0b851c7e290857080cf019c0dc471d8092403a38dc607045d1b1e42288188d5306243b7877b03561a9600281e48c830bb4117463d8e36002a207c5a100a63a1420781aa8c531c7c0054265830e06a40d5826500a63a141078e32881f14ec20745a1830e097c0d481a70a76014c74a82131c65163629b81638c0a15620aac09b02c6055481581eb0b1a123a2aec30d066b0ec419a44e1860e146420a831a875f0ebc1d1848e884f21243c7441382561cc43aa40d381a639d2207c2111d290a763c988450efd03ae36384790d9d034e82c8e7f204a3a5c17684131c56168407584db09c2143428c8e911d16012c81981f11cd6023c0f2877b0e3a1cdc3a487ab20ee38ac047852b1cfe3a5c06f802d04a20ac405382970d46032c1c78e851d32392c71980d30c2e170a075c5a1204a3a5c6028e9901d6012c0238e8b1c6e10542078e910c2e30148128e9701d6011c71b804b1d1610542078e9120b239fc1838027002618f474c86a30b4214ac0c68c09084e070c731829d0a8e)) (q (ReplayFast.packedGroup 6 0x44fe22e8fdd896604ac8608fdc882711742098feaa1c70e0c1dd44138826202a367c709095e195416190e30d921b3c891513d80720202719c6771c65168e36785a30d9542e62548405020e42e22d1c5a31c6d1b3e2d7865f0d9d44ee25e833d08a544e631c8686a26f04e409f845100d61a1c2a983589ef307147bc51358f4e1d62899c4bb093e0fbc26944d789761c4c1fa84d68f7b1ef442a50cd8976433274bc339200e0d4474b87d8a26314942b8512f8d0a1a243248568a25b18e4342512b8b2e3ea2894c4b3098d449e25c810d02e5449688b8ad4a2471a6c34c8506a24311ec88fc48d0d991f3e42387cea23b117c095470f89421c3a88dc6f90d2e424a42bc859096e215c36a5093897e424a3c9c8450f2544663848697097e19b484951178ce2445632a8684a18f1a54863511385b240968129111885e10b4530510f8ce21a22886c6550d15442e2058452a21302941ce5107a1de1f2a20cc4030831107e20f90a70646171a882c33906ad440e05f8adea2031a242a28452a1ff1bdc87ec66d0d0943ee18a834e9fcf12e48788fe715d20b1c87050f98956129c56e831515c143de8018ade8e53002c3fe8728a16312e48584a698cc229a287ac51f0a0d43ce0868128a1e312e416d8fe683c3078472f50af8806037c20d47eb867a42ba3dec8090fd51d1e3de8746a1df21643ee50ed80760202875c5410bf904b6039807713490496096842f02491c3e3878a6ea1d341ec41a50e787e20ee2862c4052189429e20290a6881f1014207483b907a20ea872c4510d09438e33785630d05438625f86f70cda1bba862c653218929a620284a714d11b06165810d05de1b0480750b785b2298625b8a60a0b312dc82c4109821242da86fc71105f542ee1c1848e8b9712cc24a868f0b953fd616c8f3e84f7174479a427984f2114413d4a619fea05ca37ec679097e1bf4530498d8d2a263285cc661084542d615782ee82cf40340b347a790a21e9a847c403062a105a839c4a920e541262f88e36a07b025c01247ed90b21fb421f4e378ce619dc2834a6d859e29b48524a73880a40f2538c46f20e129be25d83f509a129b63ab82af20911eee3de87ba94d703e4532c4af058605a2531c85f0fc720f43f14a618d2e1bba4f9c07502551d7e25c82db2171172e36a907f098d057e0af8a6d2012298c85d8713211d057e85d85cb14e6057c3af870d14e21a3c24a8a6f0ffe21644f9898d85b242d23afc98d14c6172c539815f0ebe2984338868713e60b4c26090bb14d629c438c868f092a15bc532845b028a4092535c15f095e38dc22a8a6b080a29a286ec07503511d7e53185cb14e60b443af89f2a1b701d4725498d931a117471bc9f314c6172c53982d31c6d436604c80249c6f172c53984b70d2a051471b88590ffe132a86ac0f91051430e20a8126a177057c86a89f32176402453685cb218629ca86bc6990d9142ee0af8a630d0a19c453090bb13e543568688a60a1a703e409c50d18ce21a12867c68f20e1433624f83f309a1432e21d8126a19301d409350c7896e19a416b86d4a1731a3c85c8fe6898b116c26250c5894e108a82dc2a7046209f2403c7b30f7221644048757100e416c0b947618f7a1d82861c2db0ebd09a61348797908e1e5a860c803217f211c3a950b38cde19ac283475f8b9629cc25b815f216641c442b886110b220243ff875f14de11947f350bd894642a285dc5cb14e61a5485290b99fe641c285bc0f5004942d60a28e36a167172c53984b702be11bc2318fe7212229ba828c2d120a241da2e5c15f0cda172c53187030d0942c6086817321223f72857c5e907b142468488756a15b1a7c34e8506a157147c2b8504d880a4132854c4050845429e18e841e94df12cc7f584c714d6117420284a914dd4296089900ea1471254850c4b30ffe132284dc2ed1e41425e202841ea11712bc844c2c30d9139ae4048806980b12bc3624a6f931a29a607d8422916b3fe409448b3821a403a427c5eb0de502261a08452810f021c00680888fd3128436445698ad230123b7cfe30ffe21643ab900e8b97423c33684bf02be22cc45a86ff0d0615a4602869d2125057e4f98a6914c639ac539884f05961a5c53882af0b9626343f4815f045a29bc37f8f9905c629843b79088a0b710bc263484f94d2298c7358a730c72213c37b870114e229b42598495212e1322427ce6b14e619b425f86ed213629ac2e5898d211629a453187e902fa29b47f5880110a2213c82d908ea13f154c344509b9cd629cc45988b50c8e195c73ac5f10bee141a2e5c6551cd629cc73a8a6d0e0219b425f88b3116a426c25186490cb213448158c0507e61bb434f85cb0c3d427603a8350a13729a4531908f845a29ba73ace75092212548474e7588ba12cc263880110a2213c73a8a6914c618e484a50998c921964283505b94d2298c7358a730cda12fc31c88b3116a1bfc7488a7120b6424e2f586eca0b71a3482d4e918dfe19b425f86450ca21a5c8494a698fd239ac539866d097e1c0c53486f30dda0b1c16f869713e6298453884b9028a3f9c3ab900902f62164536898d0ffe3a42534c9f31cd629cc3f4900902f629b44c6810d14d21d5c42c87ff1fc53a4624a8fdc94d3051425c8171017e17ec53447e99cd629cc25f87e914da1c0474847e98fd227cc84c82cb14c5) (ReplayFast.packedGroup 6 0x3428c6c6710cda463456482db15d147a63f18804a3cf10ec1e44fe787d62b7c1bd80bf1fce0f22428c0bf10a145fe2638ae101f2124422a917f2251479607c813ea3070cf48819182a2ff20042b084c70ade45fa8f1d00d14c9478616a8145214d468e5388ae88fbb045c3ee4fe78876468a538ca711fcd477e2e891dd879a0f2c21d846d02e1476e19e83faa2ff45fc09d51d98456057a8ebc5f70be21d9a8eac57f0b8d474e0228330a3a3105c3dec7bd0d55207685f881ca39f128c0b551cd8946404a8c8c3eb2321472e19c80bf23962072897d12f0835472e3e78356a1970d641ab8415219545fe227845106e645fc34351c9887604aa8abc14522ad471e02b8082a38b217408787d2a3871bbc37682c70b9e05dc1e591c18fc61d72044c05f011142be31c90aea37f1a3c36951bd8aa60d5a8ddc0b901a146e62268688a36f0ed40228332a36b0e1428351b38cea08dc31b51b188d61b4a8d7c74f235b407c83d90f194e243c28bcc4a122f143de05c80bf21ed46ae2ba850b0ab616748d4c7ef102d469e01d8082a34b0d647f2cfe5082d458e08d9162a31302ac8c451a3828a05c240ec75b0fc220728bec2db22fa41c28d0c7ff233f407c8cec2d9233705148935199a18a194c06f9097024e0c4c8cbc43b06a1465601c80b7002a020a8c9c6550d0d464619e83daa31f0b0c366518d8cc619b48c65183866e0cf48c1518d8b962ba28c5c52d208545fe31c917ea3130e1c1db518786720f228c2c5590fea205a89cd1390d55460e8aa8adea30300fc19745c58a4e17128bfc313082d20c608e8830a2fb21843988176a2f71c4c26851798e1613428bbc2c302d945d634a86d2a017402c20b5173a0fe44a28b8d01f02ed45be20c856122db2004894516b8fe221820b3c4a302cd45a634786d4a2cf0b540b951658aa61a1a8b1c23501b945862968330a2bf173c8aec38307b1456e19c83cca2b3128c26951578d2a0b54530515586f60f228a9c46d079145462888fdaa28708f4069824ea283148c198512f9cb6049a1e2c3c50f61410609590bf1006132a816d01f0ffe132a80dc37b078d3f9e7f390f10d2e2ba21ccc0a507313fde291832c9fd30cf41b74859850e4502428c3db15bd212e31c86aa909300ec01f8420908f0474422c05d08a50ca61949096907b127426848338c72164c355483182360092415c397078e43bc3eb48218dfe44ba40ec4b52285107e202841e903312cc7f448078966201a407c18f208115a637f8568901b0b647fb47eb87d61faa0cdc51d03351c9628587249013061c40c47c58a2a1f120e6c1cd20351ff60c2902c82eb12e40ba41a7830e069a265c4b3099508ce0c582328357061c0d541af830e06ba0f2c18903c90c5e183831686330c1c18c431b860e0c6a0ccc18503310f2625a83c88837100c20d44178806105a264c4b309911b5625b86d482f312e40bc4171897205c20bbc4b902ed1b5e25b86d68da712dc36946db896e1b6a1e7c4b5079d0f3625a83cc878f12d41e343cb896a0f2a0cbc185032d1fc640487f08e472114391474b908a1d2a3cfc8450f3d1fd642587f48c53212c31447c190961f023b2c84b0ec91fbe42588208fb720f43ed4745907a1d123e9c8470fa51f5642887d48fb321443ec47b190b21fba3d2c8590f491cae3d8872a8ff71ec441947f98f6220723e4c7b10f910e063fe83808e6b1ff439a47a190621e823a6c8310e9913ae42484ea8c7b212431e47f7909220aa275c80d09d51fd640784ea88e31fe423847f38fee11c23f8c7fb08e11fbe3f984708fab1fd4238443f8fe210fa3e9c7ef087d0e063e983808fa31f441c0472b8faa0e02005c72b00151c8e391800aa16f1a540a290b6a1cf14e40d6c1870359131625984c4a14f044c0b9c4b902e5129625290a68db312dc36c4fed89723fb2719c4bf1c6543860be90d48b4310142d044e1806a1382420c18910810cb6186832c86670c341994637881218da06ec40b01b9068e0c681a28373063c0dc44d589761352269c4bb09a5134625d84d0884310142104425880a10921c6c31107190cbe186832e86630c3419843db897a0f6a1a4c30f069107ae0c881ea87bb12f41ee43d9897a0f621efc4bd07bd0f8625e83e08deb12fc37a46ed897e1bb2378c4bf0de108e60c98238a077046409e46ef897e1bba379c4bf0de5307e34b90e08dfb0b7c37e49a3832240ea3eec025208e045409b44c7898e128c25d89a302be213c38990cd14de134456e8adb010e0fb4505807308be307c56f810d06720dec05f83c90fba21643e5874f06ae07740954ae5807e0eda4c6c56f0d0d1d5e34f869d0bc615a484c868a898f268c0af8ae3098e0a1c5648671109e108c5708feb0ffe21644c687571415263637f8ae9131a282a3a9c593062602941ca90e715b9131e4d1815f00e62b8c22e84b3109e2b9473c80870ade1a2434586711592043c209812b15c21d4c329884715ce200c24a84c695cb2b8c42789a302be01cc22e84b30e122b9c24a84c71006211c3a9812b021a282a427c15f04562b921aac55306a91d5e3ab898d028a2ba489384bf058e213a8a7c4af0caa0b0c342868b0d9219bc2b69122884712a420281070845453611b8506a2970cfc2295149862a0d428a3c5971d394516039815ea28705c423683c88847196c2115141821e))) (q (q (ReplayFast.packedGroup 6 0x4172134c66904d22172717cea3019e38ba91bc325020a168291ac68b089a19641ba8aff95fe0dba919c65f01d548c6396859ca45f16d47fe4e639cc61b52916c671244d215e42b87fea45712ac2da83b4a45315bc1b747578cda1bbc3ab86f29ff33fe48f052258d661d623e0c7c10f39449604f8024a1bf165c1ce412d813a05fc09645f58cf221b2262d1c1079904b68ec809d098a04b415e85f505ba437a2fac70d04b24492096c5f5243204b44728b0d11ce1b3a096c12d135625dc4d09223136504b60968a0f15a21e6458552239fd62b2e8d687fe825b2b2c0968a12959704b4565521f87ce0f728b5c05b227904b638682bd0caa1a2c075856f0c32057c043812d22852b2e58a8acb23392bfe01f904295d30c44247486d8bd61bca262c09d0bea13144d589ad12ee12444369207136521b64368acba03e1ffc90f44c5813a17d48ec916b15fe13145658ae914252b2e8b58acb16122c145859081892a481a565c09d23b217d48b58aff098a2b2c58682b5210144ce18983b6a1030274577c71511b52b2e5658ae98e2a2b8616e92169597124491144c5898a28445078a0909222b82262d081021a13145698aef162201d48ce875b217e2ba2262c10d09222b2c26287ff2266481c56c4affa2d602748ec8aff0ce2489c5838b0d244a284a913c715210d48963388491244a421c91152258e2a488e9038b1495ff45ac2fa8aff142228545048a170cd20b5c2e54affa2d617d457f908196122c145688b0b0cd20b6c2e54aff821a12e48b5809d0bea47642019081161a2c3c5698b110e2a15bc24c868f0cd20b6c843868b233a051422686390eb21d6c39885610faa1f4c43084170db60c4c1e1836f07d62bfa840d1d9210215bc04e87150922043490f90870d161ffc400880b089a18e42b086b30e8e105c189837306de01ac1f583f122662b5c56c8acf159a1a3c05f86ab072a0342840cb151626420456a522188f212341d6816ca2d745ac04e521f892244a290ec5e907b12ba6574812aa43742447f5521985c2307a8b5c70324312bce8b58fe2959728345658af321022bd290cc2e1242f0ad417d521585c217ec379520f8d121bbc90786f2a4271504856521183620092436c86f10da1c0c33691e113420b7c37786f323fa1a24907c69f0d3a48362a085210a0d46868d08fe2a41708ac1465157a15a1bb23ccc10d0cd2455a3cbc7990f2e1cc4878c85d21e148262489207828a0b6434a9024a40b149c901c57f0a0d47f638190fca30f0b7c17d516b8ffe407c8f0516782263fac3ff9133a03e05148b35103801e12b4055903e95c32b84574c28702bd2b86570815e95cf03440b880a5028205b2570c073227e21640868a0895bf431c5044a0b817e034246ec0bf02e1236e16e82fa8beb17d44d5845d160917d622c8455135917be0398858898f1f243b6432b8bea17bc28341678a520cc204ec4c7141603ec0b38a0b013a131c8fe849d084242a4296832b0662212409f432b893a10843528369027d059e46e88db098e02748fe8a0b093a1a9421083a90656059c08b8138941747f404e9023141647f4813809c9593044c8ab4a0b9592282a56ec0bf230d2b265648ae695b700340634ac995c244cc56e8497080647f4263809d094643840a284d31592440c22b8adb07d21c0456f8ae906f645aa881d1fd098e027425184d321c22b2424b920315be0fa456d831523fa02743808ae9219e216c42e85610f9e440a901c37b092e100c263809d21c20514564916b2405480634987b0a2d712e4347916b219d44ce8fe809d204e2b8457391fd013a44cc56d84c7093e134c1f28adf067212d422b840321c22b24505920124071c0457452018226433c33487d310b947fe18983bca3fb02740be84c6a3cf479c0b851fb8a5a0cb28fcc70121f947de7359128a3eb045c04251f3889a0dd28f8c33d07b147be73584c8813b108c04e51a3808a0cba889c451027143e624583ba980b02fc0ba4ae38922115418a916e94e30ccc29483ba909f12b48068168813b213c04e8adb15c62b8424884551fd61ffc4008803203e41ec2b087cf222629c48d18313062a43e456e85b51ffa2b7c19c8c0506ad47ae09d84510d113ff61f38ffca3470d64602c07702bd29c638488db11ba154c8878ac923460c5456e85b5141629c457486971d2230128d1d10f1592105c31c86830cda468c5055113a2262b9a8f1c5770f61463637f91838cda1a22410c66d1041444e5718ae1109e282c22a918d0922236c46e882115d21a3c0a29112a2ff424489451778dee1a5c89bc66d0dd9440e2638419082e037c31c9136a1ef113c09d4fe78cd245a2428c5fb07c11d4e2989042813b213c5718ae1098e45fc03f807d0ea6027407c88db11ba478a04ec8db11ba131c03f807d201a01ac2488455026a282c87b8add22521ffc405901f21de1d1c8c18fe7095e45dc05280b701a2027404b8850a1ef282c87b84af09221154894880b0e8e034405291768ea72b8c427917f15c247ac56e8ae7092211548948a0b0ffe43bc8c18455092244a4405874710021acc2b0806b0ade463484386870dfe18e457484170d1e0c4c355836f0ea60fac88180d0a3d747ac57351ed822a04e28f5c56f141643dc035849108aa463484386870dfe18e48948ae91002202c34785610d661d1c35584170ea6) (ReplayFast.packedGroup 6 0x317c6788a0b80a614e40d548899a1e181c117878b0d8e142c2ac84bd097e14d429b85fd1a2510462088cf1041a08246898d030c063464684861d05b2280a208c8890822317a444c09b097a083c1098d031a260ba4301853b045e1e2c3b981ab009e031a208c4bd097603345f58d0906da0ff430e8d1881830a8c61581f5018212fc50340c19a1e12f425f8ab30822344c2ba8603018233c410580bf18bd104622484bf089608441068a0b1a050a8e22484bf08960a8c0f881ef0822281c4448c51042208346208a0b85aa0a045424889897e12f45598a07189e15d430180c1185a082c44440c1897e12f45598a070a76175c41787730356412c060900488230a8c0f781f1189e07b461e841103d2282c62b8c49186a313461886070c2a280a61ac4bd097e1874501860321d63142618cc51141631342858c3118820b3414a8ea3186a1a9c1218c5498630bd43a289f69417111c224844b05b230fc10782090422308c6168c5100a614ec0d585750c061de43fd80bf0bb1222605f8c228e8b0bb461c42a3857e0a8c44482410e892226240847302d91d1661e8c31053630d2212c09718510a8e4448c6703ee07ec208818d097a11fc23e84bb08960a8c0a2842505b21a540ba875d0ec21d144318ce711922ab436b85cf0ba2164455e917f0e2a060c07c813b00d6282a8bfc4491aef1a2434285632131339e0a282d902ea407c3ff8ce7101910960a284bf0896401454284250ffe202c80f874702ea05c40688297054204340358d77133e090409d4425897e12ec5608feb1576132c22e899f0cb61092802c4bf09762b040a2844b05aa47843ae901f0e8a1ffc068806b1fd62aec8bf845d200a267a8bfc4bf09762b0425e92b51565339e21684ca8547222463384bb140212f44fe84bf140e1a5415189f7016a0b344fd849306f613243ff90ef20f60f2421c86d48547104425f8a070d2a12ec50084bd13fa12c40bd80b512ea27ec7f0849306f61ffc877907b079210c421c87b105461b52444c411033e12fc25d80b919ce22248bf8a0714021a540bd80b5010225d44fd805b1fc2088410e87ff0b9e0b1c83d86d6a2ff12f425f84bb017e2acc556817b016a265c551845d20d34674249917e9113319c25e80b5111227dc05f8a8a9113062425e84bf09764b445038889140227f44fd8695059a124c1bd84c90ffe200483d87d90daa1b5c803839d0cca199c2bd88410a2a41a2968c4bd097e12ec05f814505962acc5568aa30d2a124c81252cf8cd211542e54ce78822319c67382e7012207ec25e84bb019a034c608857903ca41143c3822f0bfe02d41fd4ce78976112c0c18ce381f204ea633c41119c607dc6a884bd0976112c0bd80a9016a03e46ad83f71a9a04ec176807d13ee2a2c06380bf18cd338e0fd8d6303ee067c25e84810976055c95280a903060b9c6ad83fb19c62fcc6738ced819a319a673c5ff097a031c030804f1a3a08bc0c3878b0ee606ac0e6853b1abe184c6b34ce3897612f41fb834b07f617fc040905306da013c02d8d571abe347428a85390356156c66ac7f90ef130a602b80c68e93120423982bf02d11c465018711140910460d0847f097e12ec2398c2903de07ec0fb8cc119c6333466482ed0e92339496785ff0c0e337c66d8ced0a8215c4340836719ce1b3466a90970d4e2afc5638a051572104490352cf999a33241768579259d1d262bc8603045e1e243f7829b198a090c67385130e914b3e1178787208a0794048829718b6086c66852cd805e065a965c7ab03c94b269648da303a633ea964c1cf03ba3432963c131248d4b16127841d04994b0e0148fdaa58314dc2889269257f00bc7ed505386d2414a95ec4d909c6167295dc08f03c94ae60bd8164a56f1c3488a52b5817e40b40ba52b38afe170a8d3c0590262469a958c4a70ca6425a2f2c5e506860f62957c5cf07c14a7e1b58523007e0cca212c101209a4a7c21252ad8a3e149c34152ab88b649e2954c45b09954a9e215843b225242440b952a5895a02d40b652a38ba24a84369842d087244a48f483c6a543217c43087e31cd60f1c2159128a53f19c408c868702763d4601f852306d60cc27a7cf510c0e3d3a94ec0fb08414a6e94d8f651eba072472e529ba53606f40ea8e64a53739dc0df8f7ca53314a429680ea9cab074c0e381df1ca94a5e12b80d904714a561d683faa52704d404052918a56068a47bc8f723c22282947c0cb22fe05c2946c49d09a94a2e1e5928988c244a2943c6f10de619dc8565285892644a2941c0cd1d9d4a061fb927f8c4e0f5c30f527d808e012c210527b8952425a565cacb225149e624a9128a4ef11ac1e35275819a3b5a939c38b004949c62c1838ca4df0374012526d80820114210416f9c6e1bca0b2c16508f605ba935d0ad20931bbc82486f0a4d3156c933c7f90ed9499634a8856a4c717b41f05261a436429a92fd0911fbd497633485caa4b744d41535259898e0c5a92bc3d707f549561bd83caa4a7165c34986b0a4a3051c1c6848e898b13140bc524f8b9e0b8437947f18fe2215245ac113116a429a926c69f0de9492e817873aa49316dc103524781ae047a922c10d116a449a921c049208549061b08452a47f15142a18452a47748ec1ed523d8922106a91dc21b07b148e60c4819a90af215c894505d862a1062751c5750c06)) (q (ReplayFast.packedGroup 6 0x308e13e8281046e06cc2838c198a4e147c3434c158322067c0d08c11858e112425f844b1822281c44582d7181227d2608c2c7089212fc22582d505b223545428c0984fa08d411b81b697c718141174bdf876632c2420c45b16a11cbe15f8003014a1df4397478b859a12fc16482cb144d1df6240847302da12ec07c81828e8b12fc172472f80060afc2398481014a05aa151c01b0a0d0a7e4fb82d9152907f616582cd140d030602881f280070afc001402781220792001c0c10546000c0138029032e1d8c3b2906d0f1207f414f820718a210443978c4c853f0a8c0608003004e00a40cb876320da1d943c481fd03ea026c14f44b180a206b214fc4bd019a0a7c06382130416083c0278d3f1bca069c12f8daa853f321c638829f045e0bb463641fd830a08040ff84b103fa1d14208877d019a32040e68c628efb086c3be85ff0c1e08bc6ec82e91b7d1df625e8097018e013c2bf84bf097617f429a81ab0f1634ca3a2c4bd097e12ec6e48d3f00a2069c12c8297108237920fec4bd03fa1d140668c868e8b12f425f857f0a9617f430780cd18f912c66b384111abe073468e821919d9009e00180c10546009c10081ff0962359c6e48c15084a321c3be8d3f007212f425f84bb0e8a384428881990eca1e2414d82971b123794136884185ca0b9c11785ff252a380a3a2c05b010a0db47014425897a1092258c4bd082212c46af8c0d0e8a109464047458822370c3be8d37042e0a5c6ee44b18a2206643b2878909622fcc5fe874517be1df45f78297042e2ffa3a2c4bb0e8a17fc0d4878b875a495a3a2c22f05d2086c5ff44b18a2206643b28789097a12c43c584250e891e2e25e84bb075a183c1fd47459ab631f43be8d32896315fc25e84bf0a9617f42ff860f096208ba013c0030182009c0fa8c510822313428881990ec641b4397c72f041a30b2397c5390356014c1098c22804f000c060872f0eca1e2425e84bb004e08bc2ff872f0ec641b414f8c151c32181c7088e0306da0ff214fc5ff097a12fc2c5820d0bfa084c29a8541053e181c641860b1a750a7e69b860b1901009e15282e7097e009c39782ed0ec62f8c6cb906d041e0b941088c8704b2317a013cdc9042236da001c0c1097a1d143c5800303ea026c013829f045e2104063820f00ae2ffc1748bfc908303043a2878b000607d4013829f045e2104152829f045e30241768be2853f180c14f8c109813349c1048db6908321041d9872e97c7365c1048d229083173c25f81a50a7632c482582251906096430182e505ce08ba397c1850336065c0cc872f0066144428b8c26896336fc1768d9e853f12f425d85ff0c06181414f83fd06da3832152c2e905d6364a013c1f50f16009c14f822f019a31f46df82e9041e376214fc6031bfd009e04d878b004e0d2c62280b50052065c3b1906d097a12ec1fd85ff045e033414f8c71018e082c0278c2a853f0ba4176829f0c3a368a14fcc8d041e37aa013c0b5097a12ec1fb400381821d141518201004e1d8c3b5906d208a1e3c001829f054a12f425880cd18fa025c063804f00c207cc69945098af60792152c06b097a111c25d837106e60eb430c83fa853f142401b851d0b260a941a58c45053d0a9615284b1897a12ec1d683f6854b12f46ad8c090af621040f28c7d011630a214fc50906960c6418b8403092e12c45f1857b108207940028095012607cc1ce87d70f620a9414f8db718e208546934be397e6357c1b68d5a8a1330c42bd8d568007009c02283b10a521574198834b0a1231140014027832e009c0cc40038a5201141d88331187a15ec2ae87630ed241143a681e5000630640838be28a130d2c6228c3d0af600a428487ab032d311628886050a6e49a40cc4509869600a40cb87690eda1d343fc85090a22310630285370ab514262848c3d9abe0d9c6ad4509881a14240838cad06ce32a2618cd571b7621040f2829718f200146ea81f3042a34ba60cc04507621574198840d0a122fcc1b58d5e8a13079400480e8804f146c288851d0a12009c0148033186230646dd8ca51bf2091414d8d7c98330ec41988be30e3a38547a88c1897c72f8c1b58cac8f1706143c58787205e41140cd81970332000c01480330a12136c288851b0a2e309c0fa81e51863355c64b8d6b076210749214c27988238323a2c0c10546081c61e8c310bfe1d143c5902f032e309c0cc47458e8a08ba618cc3103321dac3c784bd097631241fe83fb074e0d2c1c78c45006e0c5a618c5110a36313462a868118ad309e28d8c550a22313428e8c45005200cc5ed8c31184d32c602981f298cf016c0124c5f80a6069a620cc11196238746fa8c31883a4a7a615c1f31a4d182e02981aa8823150425e84bf0afe182c2fe41fd812e018406341f38a7606aa060c2a3018233d461584111a1e07f46188cb919fe31040f94c4f8bfe4aca620c2f51a3130fe07c817b0e9130e62d6850698630a8c6158d0f03fa33fc25e84bb089633ec17680a9016a27dc54580bf1972342462f818302ae0fdc063807d0275222604b80c68823164c20882bf19fd1046156820083e70a5c68140c1854630ac0f981f519fe343c060841111120bb467d488983ea343c686850b0c0e07a425e84bb045e1e2c3c486c70ee61fbc4448c311a2618842ba85370b3a156c1c78c3586960fda618c213041a) (q (ReplayFast.packedGroup 6 0xfac7f44c81893a108220ec41d06651ad6380866d241e47e2356c6ad08c61ad263ed02d02ed31b6231846f2161318e3b088630dad315e0bd812c8abb0114294855c98ab179c2f08506985312f425d9294982b12f425d8e091c464a5462b4c0d8e5e000c04e4c098b22141a0e6c18703990ece1d98fda97ff124c9034bfd80864a42223c4471fb52fe62928be78086068a3e0c7ab25991df60e9815e8e5f000c388c22702bd1126292803d0345111e39a876a854707a40f38c79054606e2208c1e700490a962a581b880070afc152800308922fe40c6819f08221a1c121824b0896120406e84490d1232043e0805b088e31f413e81b918f2079c3be8c8303ba0a5c6af444780b6120423e844b05ba0bd41048215037204e463c916b014510462238003054a104416e85470372016c10482bf0efa2fe42248be705ea1a141218c0d1905111e00182a5181210465fc82a508924adc15f800308960bec340844705021df4208871117fa365c0e18d2a882307c4208821e888f0afc15282fb0d022fe40d0818d08924adc23f80030a8e3054223877d0372005c00d80611852090431b850703d2088c2088bff0e5e2ff25ffcd9703b62ffa614c2bf054a0bec38a8bf9090212f425f847304a208e427e85fd1852088a611c37b0d1e4a8a223cc15054a0afc17d871517f206842a38571033e06342408449089611cc0d8827d046a308c120816d088e31541b8830d208602b40124c55897a120425d92a507f530561528bf9033e016c60a4bf9854a0afc00192c918922fac2a3805b03720b7417d82f90d02095c09a90ec97d72fe40ed81cf17d52fe667d81d117f130f61b68084981b076c6104c09981a0bd46d981c31a8d2f9e6648c0d03b6016c5f3471198121c4435381c31b4d2ff625f8bfd16960b5452f4bfd85b20b5c512477d9b2607740ed81c31b862ff46188d26884b1094111472f852e35ac3538d62854b315400182a5187a1cbc3be820904da0afc6668cc50536330262ac2a50e5e334261ec4bf05ca30f463e477d8e5e3034001472f8e5e000c113877c984f07bc110477d80060a9415f8c87187a112c6138ce3097a12ec44b8895057e1204239813522c61df401c92a518c63d44515807d08420fdc62a8dee987b12fc61e4c2780060afc1528c87097e309c61ec2e51b2e070c0ed8c3c984f000c224844b18da064c11a8c271b2e0a040e781db0362340c5ff819f1846090c1208c63253e244c6f38ca3082a3752636c44b19c6112c224827f0362063c15f8481097e12ec2398135049a458c0cf8c631246245c903830d092210844894c63857e0094054877c984f0afc001844b04da312461182430482302409d8c27253e323420a8c6d18c610943be4c8d9b36070c6974c6d897a02fc5b34c6398c6070c6364c87897e31f41728c81041209b464381dd1b86360c14d8d5e990f364c641cd4d053635ca640cc811a46071c6d14c818386077469b4c7d9b2e07746ee4c7989f606d40124c7580b60202638c54703711d2602d805704410a9615f82a50f160b1c15f84810892112c2398c5b050209f40c781b1046a1d2463a816d015e31c263ac2410206055c01281e703fd1d2615f848108e61d240b5810318e302a40124c5f83ce484262dc4bf12460b6444b4c55945e0c545144c4d817e316a3c5c4bf0f16313416b8c5185aa28da626c78b097e286416c8b269893312467881cf1a4531260e181bb19f530fe28a9038853b0a741194c3d9a562ffc618c547185b016c0dc4c2b8af20792614c1ef02d9309e64e81c3192530460779162981b32f40e18cc8981336bc0e18d428f8330243e08c0c9813077c0ed8da297df2fbc0dd81c517d52fbe5f781d119e12fce2ba859c8f8307740ef8bf88e5f12ec0c147119a761a9c6a1400398120afc00180a50e2207fc0d0819f031a0814240847d01961cbc0518c75044615fc608472f857e1cbc6048003014a120438881ff05f2033c0cf84730f822fcc02b929302d91f0600180cf0f82302415f80a50e5e1c440ff819f052e2ffc02b8c15987e02023e0cc09057e000c052872f0e2207fc0cf820505ce12f425d8d9305f20bec06580cf18e22ff46df80570c364a4c040808507f63284090834b06da0da41c7802d1b8636ec28783170f820a4a604c2bf0e5e302460a82f51999305660482bf1ba5302600180a5057e1cbc38881ff18121204239816b02da0bd41208d8e98131cbc388829b1ade0bd46604711982a079c39782bf00061c446148c09184d30a625e80cb18ea033c063805717fd302610782f51811309e17c8cb9041e082410892cd18b632f45ef8ce48e2330540f381e9057e1cbc001819f034207c4388820f18120bd40658c5a9813032c6464711814a120423982fb0e223024120816c9813029422484bf0976112c13e8c09184e30a45609167150930a66f08db7090211fc25d847302da092c3668de70d4e482455f4c2794fa2b2455d4c09814a1204239810702d92b263348ac88e23365c0c884bd097e12ec50089fd140e222c60489f5218e21847358feb13fe308c6bc825d1a5608346f285d1099212543884c2388e6090412190a8981311242258c08982b079c0f482bf000602946118c15040d308e16381e90322112425f844b184e281c44582d7184627d2613c2c703d2064422484bf08960b5416c88d5150a) (ReplayFast.packedGroup 6 0x4366222811721b14dc61a18452a6df0a6c789536d8aa618229b5c2d5163d4da62949042a6cf0b6416a8b26a6cb00a49b1c5171fb54d868798f2aa48b145c0cc441d877a012420e50f385da3ce270cd24521e6119470c535f8ff61de29aec11905c94586210916121514d6e3ff90ef20354d668fb87b88b5316a4366535782260b3c0bb46618cc242f29aac19f03fd4d4e0e280c0a6a334ec796534fa532410a9a6c2c51bc14d2e19c8350a69301840dc53478a52149c84b53458fca1d840b853438d1e1ec29a0c2d521614cfe07c82b525712b96256848b15ca403299ec48b02d54cee0868ffb02e120960318824a16312548584e1d892a387289ad13505514ce602b802494e329c41db5337844e4bba41fc3a9234513ae275883ea66b00e48ed5333828a1ea2998cac9165d4cbe9129094a65b0514602532b81320e32973d2e70bd20fb423b847907b2113437653299cea4bb2993c31d1a1d4c96220848ea647126484a532187ca134a98fc4ad016a05aa98ec5b9016a0eea98dc7fb0ed94c662f592ec87ab0f5422953178bf64bb298ac10d02e14c4e2f6861ea6230b2c1718f2ca61f0ce46fc42c38d2e0b0a986c5eb0bf62eea985c67b229537e605f837b1bf14c261138abca60f07bc8ed5039a03e044c0a282d51b4e05e41bc9038a60b212409d53038a520cb2980c49b21294bfe08c813aa5fb0dec92652fb87d21342884c20103fe164c8844df99bf205da2c7c58f07194be605f837b093612e40a282cb0d2605d46ff8759086a1f5297bc3131a994bd606f816c95bb0dec56e52f3867a0fa41b8473d861e1cf257fc3e9067a2bfc70152f18a52147c1b74b9d845a2e72977c22d15854bb633c82e30de94bae33c82e310d94ba60548830a5cf1c141f684d09bff12e41bd80bf1bfe05c421892e58faa1d62971c67905c61bca970c74d01c94b7e1bd8dae8b47183411042c3858612bc2d152d38d9a46cc7f7525588f24b4a88dc0bf02e2470492a46f98d2e168e37c85a322354b76245816ca5b71ca43bb52d9868e154296bc149091d11c63f18470a5ab0b2c16c8b7ca5a712340b652d1866a06e2929c4ed24a533d628184ff062233d2964c149090e04646dd8ddd108e411a963c3e10c2a0f6a3a9c04b0ea54ade30786eca56b01d472952a3810e394a3f9c7d30fe54a7694c832ca52f4a5c127529b89de13c4350529586d22124198529382a2123a1cfc18d032207fa1cdc39b08c20e7a948c2d905aa2d128a0c36722814a0e0658170a4ef08ac55d52738a52160c2e14319806e147418c878f0ed63f6a934c5850b85494e27b85c2a4a34a0c729524d817e0f22915c057010148a61368238a43714b4908c045208509c608688dc84df09c41378452a41f19e43794da78972369a45ac2db1169476e04d80b6a1e31d6c8785189868a0f828bfc4a9091d0f7e2f683dea2fb0314012516f8c3e17b41fb516ba0f6433a33bc67710d9458e0cf8206a1ff169c28350ed828e458a875c2e110d9317e16e82f88e0f089462f82228beb0b7c38385f49b570fac6d5509b91fa23fc012507186e6476c1bb505d82e240e605c83e0a0570afc04e500b82f64792802c52924853fa602d80849fcb0c5480591289f970f741f0833d07fd3f26959924d0b853c8603a8a9c9d4706341264ae7821a037c0918ae69cab1ffc711d01f233538768798e19a1823f7a70ac10d216d37968d18de5065d384615786c09c070fa453347f58fea20b26ffc37b017e05c46fcd1c1079122d60878129116a1d3c237907b20e135362518d4c9beb3c8478f82971e1537be2f582e30449379e05782bf1bcb040c0b24de1829202a40b54ddd861e101c229401d803a102c9284dd99a1e45845324dd598f206e26e4c1490716028a6ddc193031e09fa6bcc2cb1af136de29190429b67015c01c80849b5f100c24b87d4869f3f941a74dab8bda47c26d3c1452401368e12b824d0c6208e26cfc22902bd366e44888930049365e45588ad0049364e08b807d026d299607d8a728b9b0b0c53280f30b9a05aa6c7c10702d136261f484d29b07128c08390a89afb125c82e4d7985920b345134c4583a631126b9c49b24a535be089917c98f3063c63c438186160e023e8c30b0fa11cae185872a9a8f12fc6a34d37856e34da20ec52d083935ae34790769acf016496347eb895a46220cdc4bf0fd506160c2819a8f8b00c43e24d6388aa12448b74d5f82fa408a6adc5d124ee1b5a660c68f05a640923d4c2a70f521e9c398885b19811bc61ef83dd068a49ca33bc6770ce642b481586f09aaf407c25c8693201e051421a87b090570dec4154d4d820e10826a3c407061e19b42294d438d2a4a8a69fc2af24a534ee174909a9a6f1c34699c65501d534be22e845912ad34ae38a83029a4712bc0b54d1d814a059268cc8e7127e344e25680b50779343e254929c9a1b127484b4d0385660c0a67dc66d0e061a2267ac6a1091d33c607c816499db3f243018fca99cf1b24246816899cb395494d4cc5861a0c3c1b94cc1828a32f616c86d5197310f40b94cad897e101c1878ca18cf23282602c2d9180932a61f3830d062248aa652c30d061e48a2651c407061e19c4650c11908a5327690d8172992f195487f4c9392160c544894949929224e418a895e991b1bfc89b4c87a566170c2c086ec8f7b12643de841a9907))))) (q (q (q (ReplayFast.packedGroup 6 0xca400584c1030621ec43c866d0e061304170879d0dde1bcc244869d1cea4e744d44329801619b426081830e060ca434b91370b9e1312194c00b0982060c381866d15ce1ffc05f8927095a4f3c7f5866d058e1bbc379869d0b9e05146608171085e44a424a89e3110622141948e7499831d7494587e308560f3265ec4c9099611849f04c05892a1322573c0bf203e43bc9d882c723ba1bca570c07701a20d44052831327ae0272559d3b115431ffc9e74927898204840c1800b2432048400584c103061c0c3369215124d0ca632b832893bf40b48cd49b988aa48f24dbc455271d0e8e1d1927292e3115c6be496f894e4662151c18f054525ae22f90ca92d3125466047578dfe1d5a4a9c4572349254622c912e9253126c69f4927924e407c3ff800b0cda13040c1870308ba24a48948feb092a108c5db4929817e493c94549278982060c005870323711e8e211812c8f3b19b438190ea8f37021c0d4462985b2051405f86288e57159c3414629980a4a9c94445e58c4a0e9c30f430b88b60c2a207c4390db50c2e05f93d880171794005840f06161794005840f028a0434211872b1fc61ffc80f8171017e02e48018bb923c225444a984c103060b9c15a862900e62aca395cbcd1fd61ffc80f8171017202fc8018bc0881f13040c18ac9240e0b643b3849509221ffc9e78fe3081e278c4dc84e98e1a445a207c40f063a4ac44ef44a58ca61292005c00b0982060c2f28927061727bc21189e5092208ac9c4407180ee267a005c4c10306117426587ff203e466c163800b0e1a0af417d400b8982060c2f289270846002c0a2810d08ba132c3ff901f02e202f405d91e1100642fc173863d0256049c1858ba112e225bc5e780710f390c2e26081830bca249c211800b05ce04b415c845d099612540868803217e04ac0a287ff203e05c405d80bf23c20b9c1c792770806369c185862909d21cac3d1920a8c7b01d40398aa080170514086845d124e132c3ff901f02e202f405d91e1100642fc3e788010d660b9c1c78bcd173e25a44b5849100ea4104038812701be038431e800b0f360ad41468087035224a45eb870d1a6e1954910908a9253043403a8403028a407c0b880bb017e1a4c6d3872b0aee1aac0ee90ca924f2b249038767092a12443ff92a9234227544db892713b118a622e810d100642fc2568413024e2b9c07080e3017602f431449278e1a194c86845e58982060c57087ff1fd6179465e84cb085e10b422e90b713c9179657087ff25523fac26081830e2a108c4ea8b97124e24a422e82d924f24f3c5ca85e517112b862608183203e1d9c90b91e10e2a2b844e052178e2a46e68cd82c7242d32f638a83f10ade0c748dc836e8f3b0384314c6290f3a482a3b3c14520f6407c34a8cbc8b5317e42f987670b514ee608993b8a79f02fc9e784cb08ca11842158175238249329f0c42f26894f7e23284c8a68b02fc9a283caa7a34f449938bb6a7bb108c5e551e9817e4f3c26482c70ffe1bd480f90ef23bb173c8ee44c58dde0b1c05f91e9085e10ac8e1846d09894f6e8d690a0a7b30ce494453d78b720ef29ead29f007e0ccc2968686a7a705d40bb846f086d4f469548b8ea79f13249d887fea79b17e41f046d9a03e41ec36b86d908de32e29e5c5670d1143068608126836f2ba42478387070a06da9e4c311061a0ef29e3c68f0d614f161a1915c9d53033c7544d5b8db210e46ad53c39cd649e29e0c68f0dad4eee3a790bf203e200c9dd53bf870646229d9c07327654ef6735873127773f7c23291269597117408682db0cd22b2c636846514c14ee63348a60a76f15bc1bb4e1d88ba38728f7d1ef10c14ed603c885880e301c40718126a7670a1c0954ae7821a202c3a38803217e1ffc80f8ae702554ec6877901f017e454e0bb81750876454a9d7c10d02ed4eb622e9278a7571c5417d4e559caa3f82969c69725da475c2fb92d2a753102c11c53a1a3c223ba2b5c56b27414e9e8f08b26a74b010c98353a381923a229d0c5650a0d4e7e1c380a2a73b12b405a85bf07760ef418f83fc90df17044374ae9880e2ba28f3c5e923cd4e6e2be939987021e0c0f2441d858a10729cbcd0f063a2d5a9cac3bd07720e0c1fe52b78c364ada751c1931d454e4e15f92a4980f1a4c24a9279180e1ac29c8d1ff25494e3e2488416a71b102c2048238a64b0e0c99283e0a71704840c1521f855a05b28f3c383243d42ee25e90ba88d702fc877901f08de11ac8f3440f87060f8c207504180ea41028efc0bf23bd45f6061917ca713481c4cf51ff895a47fa88fc4ad0b82447c95251ff891605341de4d63895a037c0ab91ff1ac544ce25680df02ae44cc20c5387817e47729c2c831050143b607990ec95cf2b9c0935383895a02d42df82070a620ef2572cae502d941e603b83569ffb0e0c1f191f0883b0e0c25785c1016a1b2c07583bb07c610722f2c4af0b6a0e0c1f38ffd0bca0eec0ad90792532448a944c75d203e1f8c3ff9289079110762468489083a05b28f4c6ed0dde173c163928b02ea1194236912923d20f2a9c0c49322521ffc80f90ef26f54dfe2329128a6fb19e416f86f2a6f70dec9bcc0bf23cd103e256831d081e055c1db5377817e4dd60b8928b8eba407c3f187ff251548761c183e72439106e256841708360c4c06f92dda5ba0eda9b9c10714e5) (ReplayFast.packedGroup 6 0x93409d827f033e3fa2362c7ff203e0514165900f0216355a2e3c697226e12848bc8c8d0cda475c2f8890d0d8a0b1495685c6a5170a24360528987da45ea748c205048e080a646c6970cda4adc74886c48ad315a434e8c8ca267125422e9359226542160bd933f21a6379c0549084a147478480f90a2a4ef0b8c60f52738e02357a69fcd3f0ffd48f638591168a871b2434586850a86448a816d02d0ece1ffa910c7290f05485e222813a8b6316c4283516190924582908c6590a3e1a2a905c0ad0166009269dd3511a760bac78f51f58cda1bca604c4070812120c2428c088c871464321507d8a460cca013c579004d190e20a873920fa190a8f3cf0f1e5a0a541508f0c81cb048407251dd8a464842787c29505363c3a8ddc54700cf019c0dc806508a52f7e5ef8fdaa3730f841fc4ecf83e2112275acecf01963ad27b4c015001e0202774c60317e53b9e7738033006e3ba2773cee7006a3da28d8c62b0465469600781e7034546860de8fdaa3331de43c28faf835600140f24f3d9f5e3cf42678fbca2670a1435f49f388be27ca897c075254544461c7840d062a3794724418183021352875c103015e05b2865c13923ea04fa85ac1f717f1039606a80e4a0bb41c41ff505b9d020d347ce501d8a5a474a7f9c76503093f661c483e09df718143038fd895c3174469f4a6394c62b826bec6051f99358e0a2811305aa05e266dc4ad07060f9c98e4cd999b2336c2474d578ffe1e9482d4d3fa1de41ec1e54d3385a61a3c36b8ff3224d33062f48697191932f625184d0995b074c95f4c199eca071c7ab4ae19dea077477d4a6383a6073c792490d8d2e128437d86c884d719a413548ed858234ca1e1c43107861f521e5c3cd079610e48d8446f88de1b5442e88610fa61cc4234817888df11bc233901d02f1220e44187ff27be32f21e7c17702ea10ec21e846d08de0f3c53186da8eaf1ffc69f46dd869a0c5a35fc2c9216911ae38084d488c30514165817487bb0b4c660400b85560f74005817b25523fac2308ac90dba29a458f8b51023219c43ab446196b24c9c5bb43dd88c20aac1ee86970dee17ec89b446185561ffc80f83dd0cda11840bd91e108d61afc08c8757195a04643368383095a17ec17192ed121a0a0434e869f01f206cc09d8507010a00e401f8c1907791afe15587ff203e05141ee86bf0cda4784230817b10021acc1c184c1164a17ec24a8ffd013a243458180b523c211ac2568ae10c7223b2581c10b089e4172570d3a101f20afc80c903e921b03149df48ed8d2612b4355859301f2108c48693948d7f19b42f491e70dfe1bcc05c82c702e911ae476841d823219c46dd43dd8ffe407c230817b10161d1c40187cf10021acc2b082ab070612f42568767274e248c49081190ce21d5c5ac845b07ba2b845348b770d7e11ac20e46bf82f6116c34385530d7e1214229833720f22a52570c4c1095a2e0c24a86930e321a1404e8639016a1aac2c980f908460ef4486d3d502750f763ab8b5907060f9c2f6915d07ba0cdc05c8ae11529107620e809c8eaf400c7fe821904360a0235fc17b013a16a625685c1058a1b32235c383097a130425686390c8a1adc35f86bd136e16a46b1831302764e548ff806b014a46ec9924461855613040c1800b06531c0c336921485570ca42358461055630147f584ad27a21a5c53486f715fa170416286ca85570aac230846b071e1ffc80f91e10eae243460f911905c608b459c490d844e2ac23abc14505961ffc80f8175017620043598d5685571184235832902f60e3c3ab82ab0ffe3fac6be42ab828a19b480f87a523c205d40b98b1d0176042c21a82e3183e09f45b68231092a1a4c6d3939b05551d5e336817b09820b1c16a8c1f163a2db408c842304fa0a0424a8b670366100c7f587ff1b4e0de4486890f0eae08dc04e939d15cf42b4994446188c20b2c5594461956611ac194817b058e307c23086dd9fd613249548495272e2dd2230c46b058e0b540a280bf0cda0ca40bd84ad0ffe200480f90ef11062b9c2b081710b9e1bfc085842f08761bd46a383c9090a122424684610dba108c86590eb067e2c0c6dd827d10f242b4343831f048a149c09d836307692c0e24484c111da2c0a875c17b09820ff489993930139432e5b9822b15192c0e856939d013921e62b68567215911ae194817b08d621e45818feb205a2ee4534932717864aac5c8502d828a1a5488884ca9afb2d9c534932716da4aac5a74b03865205ec23588790ffe20043598d7d203e1d9c0a2817501760e3c5818d5717860b1407c8655223d355e0a287a5092a1a4c1578d570d620aa42bb93989afb1d9c5b74cc1a0f6407c9e9487985b20b2c5b7446b865205ec8168879017e0ca40bd84b9095a1ffc401880b203e4ec423587cf0e8e05146be91e1265a0b2c0b8840308aa1244593843b0f6219c41bc8a9515c22d648658cc095c32b8466050cb8e12421a43cc32902f621e4816cfeb279e35f616c82cb08462dda69fc17702ea10bc9bf4879817e0ca40bd87ff1006202c80f93b10f9e1d1c163814523c24cb41658171164e2e0c085842f086a10ec33884951b4e09f4140837903622a5443c8cc184562e0243cc921095a21e45708b58910743bc80f938690f312b41f8856f194a1a1c122813b00d601fc068900d014a08fc0b64329924e)) (q (ReplayFast.packedGroup 6 0x1d9c4aa4ae9895e1c5c4878407061e12fc650869715d2227c47a81411fd940c625d8ddc8e2f108c4a59009129a1c5c4a78c9712aa40c447a9223113d40c638b894f0e1a1954845847f192e2554804894d0846252c651889f10f6051416c810d19391c5e38b889e90af0b5c42b4717a012253415a81450e2e40c447a82d521fe05ec18150ffa16221ea818d009129a42044aa8717056a461a38bc7030e2e25547fcd0811299389e35e85c29693121423f84529683116c88245dd8aea145c2cd90312585176e2ed84e30bb92c5e24f84d0962704349ea4b0f8b6643fa578c7fb0f092b5e06a92e093631c0434149af841e0bea4d4c5792575269e256816a934b032c76b48eb896a0dec3d893e091d3032c71348e19c7e390414d8e4487930ce418a837b2696441c1e448df861a4ac246cd279085a45a20c3c1870a76204a46bc5d120351c3e2e88b4887e72b5c0bf8a0d15ae26c4436809d02fa4f7c46b82cf022623644d7870f134a0fcc4d3917907da4c3c4d448d9813a1c2c46c8af111be23ac47485c715922c5246fc70f11c2237c3674af19ffe2bc41f9c3f322f1236608982851ff227ca46bc8d911ae1b3c47e4b018512057a506cad7136221b45048a0d02fe02745808b09845a284a580c17d12ee01d4142845f021e04ac3a7907b111e223486382c3142d283656b886d141a05fc9ef4ad7a04e21b250ac10d235a0a149f549b1a47a21b24b7d009013919363268b4090db21b44b78b0e90db2b5c04e886d13622854459901f08461ffc7f58b0895af2c4c56b91cd162e19e450a814510da26c4086845d09961ffc80f88dd16021c0c90a51cda39a2852589ca1512de2c3c589842316124b9e0a2926096270b5450a47058e0a4b9a436ca15273625bc5878feb0ffe407c9f6939b12de2c3c2489207162e0b8c9bf809d10da08b458953eda3c22b5a9f5c74f13e51e5e0808b3284d7044c3cb826aa7d31bfc975509d862a42728e6c42324122c224b7d1cd201202740be896ea39b402404e822d239a2c4a9f3c0df02c9356e83d90ef0ba2356a436c6790dfe21b29f2c2d3079d4f8e2cb868f278e174480d884c82f310ec0bc53e18fae0e723f8c7f11ae50f3e2e883cb017e0f3a0bbc3cb02ed4f7e116809ca46b29bc1fa856f210e127491a50c988be43229ecc3392725207605f8339021a20744f94181893e06029eac45f00ea472a506ca130e1e283221fc403087d4f4e00c801f018e4c821a7c457062a0ce41a7522f86da0ffa3abc4ab245d0c0616e8300861702fc18593b10ead3dee337866b27a53d8e9ea8f7b03763d8a9eac1cf03863d6a9e9c627240a18929e8ce610376395a68ec0df1a394f3e29086ee8dbb00ac36e53b38036008c08f8ddca74f19b443c8688a743074c7be521381f20ad475146ef8cda47d490986eea23b01e488e539d916647844d0496f82be26c450a82cb12de4e6e2118b089d2f0c5474b5395821e4eca9bac17b0139254e24b8952a677051499d523387524502810c52323a5335629c855b19aa40828fec7f70bb147b612e904a8e7300d439c51d784b208e28d1c04514e6410a8b0c53927291f1620a906f0f89454e01f8166a13711343414fc18696020a36cc2d30db13a5674a834d1f813fd60be9158886b10d42198a6087971d84431875d0fc602fc2e883ca9fc3216c3ac8695086e403a6f2c7df0eb2454a263c4c7030934fe34a86d6969334fc7f54b478cda1bfc2b4868296831a648d94b3f8cb647f2599c65b20992cb615982f88523044414848ed9fde23b2591c34b062a3acc8d18f4095ab04fc889836d0d112a0691f85709447475c8bb49bd859a1b522c4c5270b850e362c4838c92df043447fc2891ff523f647e8b23044e2a0247ed39b15aa2d2447f82c7144623f44de810d16822d1c0a2919d0eb6407c3e790bf0ffe3f84599896f165a129464e8b3e92df117403a8feb12de2cfa5a0c8fd137a23fc1638a23167305148584ad585c223fe56a8b490cda1c0c37985fb11fd2b5651188fd137a2b540bf8b41124e2ce256ad39b14462b548408b4696732ffc5994ad594461c347fa48ff94462ce405f88fd137a043480491f51682173c22e814526e923f69cd88fd167e4e745998ad5165a0c5426083ff02f63d0447f8de495ab03e40bd8d9311fe059456a80a9015e47b484d48ff85722b5247ed39d02f623f447f80fb09522a049cd84c122c2364c15a9232a2c32cb41ff916100ee392a9cec17b11fa23fc99f82b521a603e40588117109d04f63ee813ca73740245a05399895a4cf41de53978326063c13c46dd8a1e1b727d7c53b0af63eba404d06d208a40842718808a72b06ac66a8558a7270b4c0868df8a71f147c2e15389822a03bc09c53879a8e248a9bfc17b21a94d661158b60a6a31c4404e4099897e1b7c04c931d091d40de81b80a6994312fc6505329822e2112992d32b091d4c860c781910441436608a90d8a63b161c1e8838ca5db19c42294ffb80e611647fd919aa46748dc8069072a0af11448694953862a254a2d7c5af246512c637b913685230a4482b91b0876700a41d984b0a03743bc83d901b257f10e436952b788ba172a951c49f264147de9e18854856f1c5c25082b71a6e195490885428f531a540a282d90f51355e3868302991b16dc38488ec8c7f10b48fb44eb89d618fa486c0f90232) (q (ReplayFast.packedGroup 6 0x124c1bd84b5028a02fc6f2938108521f521e2c0130046008400d8d9b061623c42b78cc4869f054c38b8407061e0d3c4b088fb19420f144b388a5058e0f3a1a7c7170026008c010801b069e0f146cd8ab311060b642e7890509631c0c8fa43c589fe101c187802109f6006c6508ca30bfa031c00181eb04450d3e16387170026008c010801b05ba2acc6cd43018e2a0c0213dc4b5183638d41e28e9e82a7053c38b827b2012225c0a98727123d054e25d8ca311de02fc6b1875d0fc61d640a28693069e242c1bd849b02a50d3e34984bb194623bc05f8d6310ca246c1a79273124509ee0a7827b2012225a13dc14f0e2e09ec2ea900910e60c349588913092e04341bd8145081e4d1434686950b9e12c449147bb828a125c207472f86f6051425a887d110e36bc3ac932c8bab402448f814510e61a4c24d840f821a37fa13dc145029e1c5c0098021003609ec05f80c70baa219480488731236247c086869311ba0d3c49187011ffe020c207427b829e1c5c010801b018e09ec2ead009121509ee385801300363ffc041827b017e1c2c804840f92120f3603a8e34869f1d84431875d0fc6174416c840f079909ee8048872829f053c13d85d5069e1cbc442923d10e11cbe1a785d504f612ec651872712010d3e2ea827b069e053c39792730e4e2b244b9472f84b212ec9d9866d1592221a2eac27b069e053c38b85d525f221dc432822d1101175613d85d50976328c6af87130d8b08b447e45d584f60d3c0a28d5f045a1d7c380871312d909ee13d8435844e23221a7c71704f622940a78867060a22a400d80210026008c25d8ca31b360b2417384ff09f649cc45885fd05ca174479e43058e26357a13dc71704f60c14186834f115a4ac44508feb0ffe41ec21a88a90ba6325c45845d3859a23d221ac0130046008400d8709223222c486391171b350d3e165871704f60c14218834f1a8e042c807901f154110c6165902c869f051416584c1061a25cc958872f11a50c163498495069e10c41658145204a0c14089872f120910c61a780130046008400d8c0511621ffc83d90c70e5e366a1a7cd4702160c3c2038ca1055e004c011802100360c146cd82c9180a202c3dd82ef0506222a182c495201e407c850427b829e219c0a2827b0d260abc24a8969110e19b426487ff060a407c7f68870860b0b8c362427b829e219c0a282cb061a2214958902d10fa221c64e8c1f02260b8c4384153896a1f54218924c829f0d3c18285d3059a053c0a9828904f6051485888c884f7054c144888a82a70b3415786931c220bbc82c88a50f7210b49e1414f880e0c14351834f09761c5c2518cf50282174c1578693024212d4009801b02a60dec24d93e304f622a43899013111602040a7842180e63a0213dc2cd1fc210d43ea4153880e0c14351834f09761c5c2518cf50282174c157830d09fe13ec2ea88bf113a228443284210bfa22a40a5815304f522fe7088d330512174445f88df8846256245fc865117d227e3318e148bab175444e8e11051222fa2eac865044e1752432c713219917562ea822d1151175624c8ff911a1174e4588e1105122352182c89f115a237c1668695113e1c5c1868305256221944508459125222947f587ff100641ec3e790bf0dae1b5447a84370baa174c33288a911fe226c4878079111524a611688a9191a2832487c339168204ac1a8850f0512461247fc70909961ffc83d86d50cc6421a46fc89f069e22c244fc717069e0b2c459901f0ec21ffc4318423113e237c47a89671fd6257a47ac6950ba21b5a46fc8b3203e1ffc211889f1a5e132c4b18961191a239a469c96712be4984482489f85961c5c1a782e70042006c44f89730e16031c88b80bf05ca3b7244fc4bb084622cc3b088630596048434a8ac90dae237c2e893b3113e48f4165810d11fe234a44fc95b12b21c2444f48c1861a230246fc6630ce226f448248c192c64ac44ab489fa22e256a1a7c717096a0c34188889f0d260abc1a782cb116605143ac90b10f4e1acc15488c10846255c20184990faa1ac41bd85931a3123061578717061a008400d8701094611ac8fc80c70c721ab415780bf045a3b7c76b8c3f02b63aaa1a7c89f0e2e230445287010cda108c45091f90d12126431c8553045a22a484390cd11360d3c44e48c1855e1a4c186831108ba125493c88010d66425435886390b26351c87286ff115224a444e8d13111d227e33684bf02424ecc93b87170042006c456810d0596403c80f87ff0846256c7f589630e02031c05f82e31db921ee1868311095a0ed238bc87b12aa237c380866d2062042c38b890f061a227c8078c970eb2253c3598d4d129643f431c932290f7237c43d894f0e16227c564911711e921ee574887b0e2e243c4608e11113d43fe03a90e1862a3a3a460cae910f61c5c487828911813fe61578767028a2134699894d8c064f1a46fc89f21c2255446f8ff9129d237e4a690e112aa237c4a58491240e227a870c94d113e2ba443d8717121e051416590b1192e253a574cae911ea227c87f8ac912a92ba657490e1129943fe574927312992ba61868d0f12961c5c4878407061e2ba44aa8ca111ea227c167c2cf25cd2ba6574894f0e2e243c87f88f50e5f1cbc65150ff861a343c4a584550e2e243c168925c95d3227c1868d0f12963fac3ff901f15d2) (ReplayFast.packedGroup 6 0x15c41b68d589833186c1ff4bfd807e10148c08333071e14a46b0860716834af42ac458d985e13660678bf084bf35746178511005e073c0cb876d0ff2069468d80cb18ca08642c68d64837b120c22084cf07ee4b1c1ff41a5834a09746a4840904b24ea20d2c25f0ec641b40d281bd2096069c29d80531aca086c6324427814a121c23a92f484bf097c0de840509b106960de8405034a1dc43b2842709b3147428b8d551ac215749668c2e884f06943b8876504bf4684019802f192a30bc0d6c157197d06966a9825f037a10140d284270ec62d0487381ad1aba13648d080370052355494f8bf0968306f4202800100a246848a88bf10a3a357494f8d54834b354c12f81bd2096354c12f81bd09ca06946a48233000e069a0d2c443088a0694140938c95d300e4203840b012e4ce2550c53b19624d7c2ec4a0d872a37b24dec40522fd26c622b908e92d30f743ff46eb889a1bac1ec495b899e0ffa1d9c53b076503062bd80c120c207923aac6750ea9256603a8e8e92af475c14647258a1614dc39291a90ab5190e01a864292ab117c820487d806e21f24a7c4930bdd252e38992348db7124c36d401f8042007a478c51d11e124a633689b08e73146439c458f83f62ff2050c0a10b1d243e654813e8e0f4c84383490185824b4a47fc4812591173625785cc91e7117470c401f803e440a162c2c5223d23c601b831a91a73cac0e18f06918305ec17c48bf83660a02440c4ad0952410a43ec51d24b20612437c04507620dd40b3485990de2164778486f838a070c9e8486b90d606ec0e38f7290d73e1c0e98f5a90b3073c77f485790ae21640ee81db1cc9216642b8e6103be3df242bc1c3038a071c73b47f18fe206ec0e18c188fe31fc40e793a08fe33d5c0ee8f5c8f773d3c30186051e990d261a583488ebb124c216843926b644a2397c80b0e8e034238bc49318451bf647e896d20ee246a314c2d524c1175616c81748b6b1a5442b434f821a3fea13dc3fd14e106de34984b506f61fc20a9c28513e5053e256830d062202d49eb413f829e04fc0db8153069e09ec48f849510e622f4039885911de4fa4115891a869f0d3c0db87030cda13ec27986890f3a15c21a7c1b70e0619b425f813f1bba0d3c011801b26fa047a1a7c1b70cda12fc6ee9227027e1c5c0a985cf069e1316440822b10d50d3e085834f087f22a4214c22b11150d3e22e814526ed054e0db813f02a6053c38b89170e0619b425f924f114a21fc0868145017e05c43ae87e32766456c496922d0617258411588c884f706dc33684bf027e054c0a7827b122e1bf49d9427b836e053c38b91770b9e1bdc34b866d2432131444b41b7836e16d421f813f04f6221443b886f1a6d09ee0db85b5087e1c5c1858153027e10a422e84cb0ffe1d9c456889d111e170469b41b782a604fc38b842906161254903843f113a16d415a8153027e1c5c214830b092a481c28184ff0d461a8434a8013080e008c282802109f613cc00d84ad018e219c7ef834f0ffe366c338827b245a17f44548d5b111e0b1c00180b5036e2cb46ee93c9044a088c0a5827303e2093213dc717095a219c7ef88030f9e1ffc00d8021018e0c340098311080e020c44d80751682175438a8e531d3209ec610848e84f7050413d860f23fd175644d8717061a13fc27d85fd11520ff42e88e948b6b1c5c185814f02a604fc21485b5123e125490388968b6b0c2c09f814f10e6117438b815308520c349588913092216d221fc30b0e2e124c09f814f087e21cc0a9842908ba16d63148896887f0c2c38b8153027e10a4249837b1a8610fc440845d0c5222a221fc38f0e2e0c2c0a9813f0852004c00d8715087e1a2c040856f07ee16d4435887500ee3a622dac49308ba18a474c8075113510fe09f87170616124c0a984290d2a18e432d85b50baa10fa36dc4551fc917560a2840f0e5d16d609f830d00260c3c00d856f01020dca21fc49310ce228444d845d1fc90f36442807512690c2e38b814f02a604fc214891710fe0c2c46089631a6e229434a932d0f760f2c49f85b512c10c2e0a9843f027e1c5c185842887873cb47878f1a861704fc0a9887f029e245c38b80130042006c06388a5017e4cb41e1876111f6218c18583cb12c248b404183cd125910fe24c842312ad10a644389670846257c7f587ff203e22c4138c14504e10f160a090b0878719a408682d9028a1a5425a919d0eb21d8443186db0786108c697843f12ad0c2e16c8715240e23d44b0424585c20bea09fc30b056a0c2c12283c501f205ec011850304b208e409f824d04a211243408d02878b0c2c0118503048a096411c801309fe008427d84f3003633ec1e285fd018e03e415a933f049a06e461381a2878b05ec38a90570d110c2e1228153029e1c5c1858896869f47bc863430b922e0b54559424582a6053c38b8407061e008400d8245122e23bc08c8ca119464e1c62d8897018e1a5462684290016242a122c01300360d3c38a830b078a0464338922d21a209f4042824502750f1627d801b117206e438b80130046008400d80c71b360f1416c879d12090f1605f8ed303863b42185c34f0e2a054c38b80130046008400d82c705ba23ec1e28451210e366c18588f0878b0d3c16e815311f60b1c38b80130046008400d8d47120a1a541e28085194a0fc44798d9b0853)))) (q (q (ReplayFast.packedGroup 6 0x327c6da8db9005a03541838729009e190c012462b811e14243c1877f0af6078c0af903303ba076c315844917f63004124806f182d18ae0478189195637046f8802d01aa09243158e12901f110c343477d811e06243be895713c615ec284877f0f061e143968c9b1b2200b406a82491b5a10143158d990ea640cc1c781f91b4a144c301859c8c5718ac3c983070a321ca44088535101d278e1508d95042e36a24abc77d10370a8440d47fb8af6142430285370f0a1fec2eb481b9a0208543e2477d8efa33e23e2c0cb18b91df61508231031a023c22184451b2209fc6908d9504921df461585091b4a36a43c4c25b0d0d1df66c8877f0f0a1dcc3fd8cc705e20b94368877d1b5215ec29d93530bae2fdc30286031b4236940fc84488efb1b9c6d84725819631aa2f0c02f039e065a26ccd251a820924677442783ba2f8a114c2291b8906b605284750626120c1de8405082a26ac57b8123072a36920c3c0a508ea0c4c24183bd080a303c0d28be080df061c18980a50a4a120c202847500de0ef40678c0f072a06b40d18af7008e10545f041ad981e0e5405282051d2208ec5f08bf5082a06b20dec6a717f501be0c3815b031a096c03781bd019e056c5f08bfb0482091e14d8bf4837b091c0fc8c9b17c2076c0af406f80620c1c0478405088a037c20a813b084e08ec0fc89ab02be01bc0ed8289025a2f92037c18917ee35c46d4806f01aa48842844187837a109c26c81bd0a320c1c0ad808f031217842bd85090efe061c64f8dbd04820db46ba87890c5614d4408418782b6023c284877f0f3e00f40c684090816061c1208c9b194e0bb41b687890a8e32440e18956830f056c04780a5090e120c203840b088611140c3805b1862009413e8643842a028a0c3c5090efe1dcc3c2857b0312061c272862b1ae2347c6bf81c306da06ac0278084830f20440c385351a620db43c445e1831a096c0ad8cb31b8e090414d8d8689b306f422480a5040908a614d8d8483ef411461541bd88920c4c0528483080a11d4123823b03f20acc1de81f7037a35c46c28c991a3e0e5420a81c3154906f6221844503ee09fc05284750626120c1de81bd082a326c65783951922070c12e8a7883ef14940c68443088a151c6188c09042e09f20dec0a508ea0c4c24183bd02b610140de8aa516ba06b46578229187d06f62028443088a0e546fe8da506da06f413f8d390386097453e41bd8a4a063420484070a8e141c2b885e1181106b628c906f09c1056e202815b19e606b40de84d908924a7c0fb81f90492091c11d8d55185e35846b48c951a9214643e2458d8f1e209c40d92bd0ab506f60de84d982b633cc0d682958886092434341bd97e206f40678c2e837b056c67990b5035b06f40d6858c837b353c0de82af037a0a540ad8cf30b1a010c6a7818d0906101c20584410b1e3584353809d1ad235b41218d4b188a1a046ae81dd0c0e2a4438980a9016a009402d80611ab2308c96383f6837b0a542c68d4f02b633cc24284750c8635846a582ed013a136436686cb048631143408d5d03ba181c548872518462fc40de8a868e4b3574303815b19e6010c0c68407080a102c220805b004a0214056834b24360dbc39286151ac913660ad8cf3031a2a4c0ee81c303b6357468d8bf115d21364632471b871e1d4a321c58d02b6163c679429582b633cc2c6858f192a056c6798295048635a438d86430efa355420a858d031a12142418409080e1014220844508ea1b344f1886d027606845748a531572319405f822b176e2f2c62a83e08efb056c679858d080a1d4c1d48d588c87352c0ad8cf3080a048c5f886431aaa1df482746438b1a048c5f881211ad2056c6798043090a101423a84150c861b340408ab900b6070c68d464382b633cc2c6812317e2356409081fb075a46541a586428e3735a42c6815b19e6353c353858f1ac10a566a78d49052a1c6a626d22b18ea08822c6c15b19e6163401e8c2f033232fc09a922b0196319238dccbf0e36354a622cd4b1a92110c2228d1b04fe309e0e1825d14e9308e202844106e60dd41d48752984302940cc4c1b8a5e1a1a0adc15b1a952ff601f9368838314440e085390ab520fe1a580868f43184c92b47898a3e18642b8425b8a821e220dec405107d069620a839515ed0666243847502d9056e0ca81a51a36056c0e781bd03321da43d0825a8f131024203851f24051c6e17a8d6c84b732fc26c825b18c9136606580cd185e2fc46ac829380720a2e02d8c3c84b708546a782ed031e10242058d5305260484145825904b608e46a442939a9e0bb4202812d03fe2ba40ab8bf1192a048c1494199839e065c0cc84d90a2e35820dec1cf02b6353c1768d5d0a2206643b28789037a1c6c6b041bd837a32fa26cc405006e00bc6aa855d185d06f626c8bf1039e357428881990eda1fe439681bd17fa1df61b48d58837b13645f8815b1aba06546aa81bd03fe1df20dec1a51a36063c5748157192a306c1a58d59075a06f46b64c1b839e14440cc876b0f1e069468d818f0812101c62287391aca35a42a5920489b335740e7815b032a10140af84d903fe0d342ae8d5484bf464c38c415b997e056c12f483f86960d346aa883f1ab113660d28d1b188a03346b2821918c9097e0e781a51a3630bc12f84d90a8e063c0ca8409080e057c101851f161e) (ReplayFast.packedGroup 6 0x79c8d290330a5e0ef40d68dc51b9606946dc41ad8886111411d827c830f0974003815b03f2080c12481ad17f6305c0f69033030e30020d6c25d0492001c0ad81f9040603a422281db1b2207b48198dad027606b46cc424984922fec0ed8d9084a7101c205803d18cd08fe3538e128467120c20284750ea6413c1b383ba8407064420484070b0a14ac28341f98a8e07e40ed81df1b4107e62a381f9181607745fb41f989da001c0ad8191080e102c01e805b0822068a074c00702b6082c07441f78b0a43d2016c00702b6084c0164163838e282a016c725005a001c0ad8c2103da083410881631a8a34a4175809d05ee32ea0b1c00702b600b461081ed0386057a074c0cb18b100b661082bf000e056c2c58191005a094c106823f01ab1024203920c805b10242058443088a08e410682110501001e24380a508ea05b40fb816301d200b40c9800701aa0294156823b04660a54101823f04b6184c14781f90dce2c5434a9333142508fe3f8815e840708fc11d819303c6110c3c48202852b10242058443088a0b1c1408238846708cc17580cb052a17840e78732852b086462e423381960a520fbc02d000e308411981f6852b08641788c72846708fc22181930f1107de0168163184208ec04781e3014a080c119828f05d6027414a84db05ee17840fb8e20852b0a542f08cb6852b023c3b1904518563382147c08f1a02377c0fb85e08467078c052820303f20bcc9ef41f99a2e38842f087ab1351058e01680a5090e11d40b1816d047633e20b1c02d0326001c2218163184208fc3c48da482c700bc047851703ee0672074c02d184208ec0748d071b3a17843b19045135237f2074c02d184208fc0c9800708861e22037c40508824da4981803f06e900b600380d5014a121c23a8c9902da00b404781e300de33dc0fc876b0e7e032c0538cc318d20e3c6bf80e902c6495a0fcc5e11ae107de0fb876282c7133c6c640e98c2a3632037c4430492362c0748d7b00de1a1a074c405209e033c6bf836917e9001e06a808f02c607e4610823b0492361c64c8d1f1ae2362c28481c30efe1e0c3b9874b0e7e07cc003802d080a029c074838f082a1d4c6bd41f982c603540fc808f1b0e347c67b850903761f020fcc08f0812102c1198d1119f233bc28481c30a761dfc3b981f8846700bc11987630bc2065c0dd8d208467023c204840b20da41142848da91a7a073c95d84e303f3475c825416381aa023c12e8163193e32646598c9b047614241478c8e82c7035412e8163011e07e411984dd047e38946d682951a2913760478dc71b2233f414ac509051f1eac2f04233848608ec6e541f981aa09740b1818f03c61024203840503f208cc11d8dc10a8e14940378c090a0e36e43a985ad206508ce06a825d03f218e40168163011e095c14a85090efe40bc3cf87c3051e08cc67c428f85e2063c0f180a50812102c2f08cb71a16151c68082eb09b6080c8eb828e89b7027417b8d16851f147c2048407080a0a3414781db02422fa4096929f161e34142b8834b0e710bc6204840b24510a560c7808f0812101c6d48d111c1e17842a38763208a07942b985790a0e147c70b41f98c72110c8b24163811e078c6c38d750a121dfc81786c71ae2178467b82491b1607e46c085370a1a058a0fcc2491b16063c2a3852500de30246bd81f92065058e0ee816284bb02942438475243d08ce28d819c81ab02942438475243e035412e81950462023c64d82530bc21d8c83690450a1232cc3c88c91031e152c1788c2b195d035612e802f011e062406a829509b614243bf8783205e1e4c0cb819d03a606ec26e84df04661ca412c804f1a4231c46d044db852a36a415080cb1b2a086c63544278196321214ac25d032a0a84118808f0812101c0e785e1049a094c3b1876d20da41143fc8509052a063c61581e50ae6136c2718427042e385c29386c30a0e151c70785590bfe0afc2e24427831e378c6ef854b05e310242039204852b023c28481e509c6109c69e8d290196086c630425d8efa0a5464780d505e233bc12e87750f2a08cc27384e52576418421342f190360a56065829505e20a843218219042a378a321c2a1190a085c63942f18efa08c4221844504fe0a5417881c304ba190c38d87750f2a46c400380d5034e32bc3b8905f13511dd63ba87810f23109c27192ba8e37190c052848708ea1c6c124816c8e37097465a8e1b01aa26a43bf87930ee608cc27284268c8709740c682310812101c29586430e3615fc2838535084e1dc43c8905f2576139c11980d5193e092465a471b9b8e09247124643831a18e412881f90c86096c2248cb3242e304c09189a08c8718e440742f1831a110c69e84d90c720bc43c48d3885e3078c202851305e2181c6988d3500de34b41b3904e85e3023c61587850e5a15e4202871a852b1df4150808f080a15ec284877f0f0a1e043c987730e5a0a543218c9109b23494694802d01aa46c465d82f10ff634e428986030e3730fc2ce871b1a591fee0fc809d050a2b5a321c1c304ba18ae29d904a884f070c8f64295811e14243c185cf054208c431581a1033e190c2a38295011e1424822878703c602941288dc1040a109c3fd8ccb05ce1b446e78dbd0d7a133c30d87188c87063404781e30312029424384830812101c202840b0a0e30242d681f926d2)) (q (ReplayFast.packedGroup 6 0x3b5c7c18f8b00a6009c3bf87730456069a64dc49b0d261ac46d3884c991f323c16c82cb1701326616c8b82992b0b641658b64991f28cc1668a5c990f2a9c4d74c85a44a35ca553c17f1e7126be4d785931e722a9c5fb8af91d6d2fde06580cf1f4a3b5c74083ff24ae0db47d58bdf8c0a3e9a57cc5c91b9e374c054815d029a419c94d851f091e3e9c3028fab17ee3e92553cbd3175a29545e888f589361d9c47a49af98e237346e88fa915f2108c79c89af18e6055c5238eed17be1d4c7ce8c850456165c5534c8593ce2f4c5d68693233a126c1c88c7f828a4b925efcfa91ede080428b803311b64a447cc82f5041e082410881cf1dae3e0c5ef8faa948f29542cb8a4698e72f441158abe935f3adc10280cb135e3b5a57ccaf910d931c60c18f3898d7083c7cc4c65a0aa1422630c6070a16458257ccb0d0b2e2be2622d0c714491cce34a86cb10b61cca3efc07508be1f3c85f8c44878f12dc3ea87df10b64afc1e34c5d89721f543ac87df26f122fe0e28f5e8cf719ec45f42f59e3e3e4417a8f8e98b70b6c9dc4c558796174446e91df087a1f8c42f91be950f01d40398a86988b465c8644c3f87ca457a2bdc57b00a214ec0d5935f0bad30e60398ac4985f133c1b84c23899e06a2038c07500e109ae16d826a984314ec2ec4bf789062fda378c7250de1306e15f90ea89b3142c26c4427872a109a179c66b05e508ee380823a929721944a54b238a2232b200fc015003d178e02292328bbf178c2ef85e9027e141a37dc40d1645171e37d85c698270d2c8884c0f869644ba237c4b708dd302e22590d897ef11dc98e4bf385b23f82208c537082123a671780cd11d12fc60658e3497db01cc0d446738ce6424a5f4c0cb1db90a4614882a6901b02e44064be5897a19ec9b84be3904e16725eec30f06221e520b7c16f20912ede1af80849757042c09341018cb604025d4c2e51af23e62080d0e502012e9e039828902552e9611693088203196c0808d0f0f2e04ec7a8868a96bb423440c4b2f880a4d1c8334b1587b604fa1e4c45707912bde18a8f9c941b283412740fd81fa067c1264ad7a16635da55cc56f19050b0607e82c1033e095a552c9e307720eec18f91b4948b025c11041f9893e07e2506d0af04991c7e342871f0d11282e19c90ef22a9278e2df8c3893b73e641758f909363127c1f290e293533b8c79784151e6d257e2fd813f1ce92576856913692af037c035813a927b12fc887841d19460b8c9e790d0927719548fc48f5909a4f1a478d1e12122206246cc63922c909f633a827c90372b748e0932c902319b49568c86900f3f2c1fd47fda17e4e52122c7030489191611886448ff704b417e47c58ece1ffc265842f085a42da3e0cd9f160d1ee623c8489076d16c64af895d004916962d285b0816702cc8b147ab8a4a306a3cac3e1027d1e4e05993548f233dec34542b385664eaa3c1c5ad03d208123bec5b90c3d1dee33686f48eeb0ea410342bd857a1dd45ae42bd948a0af40bd82bd0ef64354597477b8ef62b245d542bd8ef62eac16c81450efa2e944ed845d233a0434858875b175242fc38682bd095e1e0c09380df0caa34dc12b86c90b1e49523c1c07315491dee522877b16ba1c0c3c18af68f1305ec79c478385660bec12282dd26622eaa3bec77520122d723bdc77b127624f4410477b845a2e9a3bac227154913ae347849508ba1dec93c85cb0ffe2004332866720f61acc36b93c70a2615d4275473385b223d2263c4c711e11cbe2a393488e531ba410f4725861e0c441ec813e8e37125c4d8464b8a3a2f7a253c4a70d32192c36446e98bda04fc62a46cb896a4b7a361c31507351a4633882808c8b1a540a282d924b64672321c145226a478231fc445088609f231bc0cd1d51180609c81151b450f0e03a89f8852b0f0c8f38295052e3c222f0cf211335171630d8e268ae7122437483e08a43076c0e88f648a1b1a5c37b86ca89cf1a448f186b089cb1cbc7f544e1a37e43a430444dfa0f639ac46c44dd828a0b2c40382ee89b7117c3e790bf23920d4226cc60117e5109e28a8031062d104630091aa85ef392c0678eb285e7191431b42f189560eea156c68f1add0a8609f926b0bf905be34e869f1cea05ba14ad1e71e3109767cc825d1f190a3e0c78191043d09761508f8a8493092432b868284a705149a042498a46148484b423b8cda47e42908688840708647c141f987ca0e0c8db90e283db32e48b441eb8d2a0b3417790590c7e1ee20d2ca0d1bf906561b4918081d3083c37a4007800e308415f815e805b32bc70d84151be5001e01681bb038633e424380a508ea487c01681c7038a070c003815b17ee36440f684491b4100b60d280e9014a120c202847503d600b43a9904f04660eec69a836903be2fb2016c0e903d634e40d28195192200b469e80a5090e11d46968515072a061c41187c309c2487c26c41eb834a001c0ad81ad8b0a07c429581a3001e07aa0d2c0e919de073c69041878c0615d41ca859c81d300b4003815b01d2061c0d2820b0a8e07dc0d681cf03a207e46d28427080a4a7c28b87fd0c0615d43b6872d0b3a0e546cc41f981962f720fbc1910812101c0fb41a5830e001c0ad81a5035b082c3e241a583a6032c1058c7e830f03a4003815b03220294241840508ea07e4101825d030e016c12982090372) (q (ReplayFast.packedGroup 6 0x14dc2abc5090efe1b1c2ab482d8a5600f40f881a2904f23d475b8187069601c42608f6f0a3a10847d48fa506da3e9c59181d30eda1fe4065880998823b5c7d587c98c1e495a3dbd2cb03091d0640487630309109e018882c884300c41a587b7084e1e3c3e488270e82029c047808d1f163b5c7d2836d04263e9c26c8faa830f3adc47a81871f3a460401f8dd90196471c76b418791ea3adc4c981868677032c19d8ed6830f10842ff81871d6e3dbc28e819d0eda1fe47d286190c1e3e9c7d581d3205106767b7851d006206720c3ceb711ea061c4c9c9a5125300f419dc0570109061e2108eb711ea01ac03882071f520e54575845b0bfe3e9428a84c107ee032c95483c11dae200c1eb927f0f9e3eac2a98575030e0d5c40f833b23f924762a0913091eb32a475b482f84163b5a416d037062d108603884c10841203629491d28f6f0e547d287b586d23e72101c2031f551ece1f680c68f3b3a0405b80cd012e3b5a357cfab1f0615d455046a98a921a2231ec53f00aa06aa2f4cba516f208ac54745c789361f52177c07305dd15ce01c922a85eb17a42b986ec836f416c7d34071836e0bd42e384a31abe29bc357879d0d5232f41f680871d0201c403a80730c7a2a5c3d98a9880e3021c74087b500e201dc4cb881b13291ed611389928f67385421c93928d53128c5378d5f010e1aa474087b1938601dc4c8479d894629bc6af8789810e3a04382c3c312fa01dc4ba43c380e60f0a35fcba90f121afa357c5c70ad31c1409f85eb27a615a48c646a9810e2a1c74045c798e21e743d885c721a2443c2b786a9044e2b0438886710f5208c448646a98c722d7c5be86af0ece2dec426849b0d511ec63d88227118e232441047b1922a245c410479d9462190e1138a008b8f2ea43c48a3085eb190c0db879d1e7205ec46d900925220bd42e390870ade198c7d381dd13323854560479da0120c0c0bd89851f220bec16e8a21050e2802321c79d036d171e0438e8103b62664177c075153506de0db864305de31c42e38c970f61171e2e38c97247a1e2617293671f31171e3c485c70f6348f45d445c78f1208b445388a90b8d1e263c4923d0d7d1e2644a88970b8d1afe51b82e514320b5c7cc46af96a62d7c32991fb15ee2dc2177caa705de190c0db84e90d5e2f4c52a8ac911f91abe357929105ea1afc56486c1845629fa35fc9eb168a0a1c56046af914a228c7d2914f07fd1ab616e82fc8c87357c3218789036e1ab496a8f99222e0b92356ca3114b20b347cc82e5023219c46e78fa507fe44ec1fd4643992e06da177d219036f0bbc3c481b685df06dc32182ef1abe295c52386c08c870bbc0db8d5f0da21ab43578b7917a24be4165869317764c347cc8fab226e0b8c2ed848911fa20bc4168fcb14da190c3b9905f042a0a0c7d78f828d5f08b43d88b7a8d5b2d7c1168bac85df06dc6af8f3905de2e945bc42ef97ee08b475b8b5f16f62be489541b7836e0bbc79c817f1f4a19b490a83fa88430ffc7d241b785de3ce463881b70d5e08b452d8a49130e108416388a9114e1ad2210cf99197a1ab414286bf021e1ed43db86b3217e4c044f98639147e24a41b6842114051ec62cb86c190223ea2357c22d0d821abc4f646c185963e6436086ad14da0a0c4cd46c18d820a1435646af8d820b2c1428f990d5b0b8c47e41b798e2128c6e68dd10d5a28cc64e8a2b146a25ec7d4849b0d2635cc7d2884d0d5e05040a681b70f623adc516839307d23e745148529066201d401f8e808d5f28cc64e8fa91b9e374c8329067271e149c49446ad98e22ecc35689cd16fe0514349849b081e2dac357919b058e17ec8fa46af8eb21acc357863921f91ab635682c70f66273c8fa810d028a173c2fd911b16d91ece16385971f5219b49568fc88d5b128c3d9880d16ae1ab44e7480d9f3235cc426901f2336478417189b48f674bec09f87b3123a273c5b6866d021a05141bd80bf23864d1443c8bde8f67373424d81451ae606dc4268e23138d1ab603a80871d010bbe64389af1e720bbc647822d101a3ea41778c8f15f23adc6428c9519321a4c24d86b1109a407c16c89d1028a043494142ef901a1ab447a8c5d05de27bc9458ac485df1d9c3d9884d05de326c65689ed05122b0a64dc227155123d65b08b81146623d45bf46ad9f320b9440686ad045a321611589f68d5b08b464d86ad16ca27445c18c8523351ab635687670f9621346568b57139e19c422f8e1500ea1a2421c91bc995b126c9e346ad96c627143b38e15109a198c89686ac9953033c7404c9b8946373497d8bb3195232b41bd8c9b170532b61e78ca984562a2a5d9d359151120364068c8f176608b464eca2b0b2e28d25d9cc950b2e0b641658b82901b3e641728c9d101a32a46e68dd1195a32c45d989ef17ae466c3ac86710d0a1acc31c93009963021c3b38e810f660bbc0ed85e0995b2d844e68b8116aa2dfc24d845f1c2a466c0a287670d2a01d421c87590f960d441c887d4901b3e6464e82e5101a32a65198c5d844e280a406c4a325f6164c6e78dcd1ba631749a8880d194b089c562480d8d2a04fc3d4814517e608c43d382a903c6081410080a902ae0534057818d10620374985873d004a404422981b10442198c4064c5d96c22e045bf8b6b028a1a5424d837b18b9327617282590c063eac10d82170422) (ReplayFast.packedGroup 6 0x3e74018838f033a1d8c3b5906d0e7e032c0538ed7000a023c7c5820b1f0606ec0f94037806e3e92029c2131f1500de7d480711f4e142c3038037005600241c780531d6e024c0738fab012a3e0c0e3853901223e2c0c3c2131349039e7d48009005600dc03880531d6e024c7d38607071e15d429b84d9103e1cb483690450fee1e3404a8f83038e058c7d7862b0bae08bc76b8f8b05a231aa04ac03d1fd1024e01584210f69014e7d48fa7071e014c2858607071e024c7c181c70a7202447c581ef042202b2049c03d1b9e016c152808501020fc41b18ca1042e3e6446d8c8e80a73ea47d38fab01263e0c0e385370a16181c02984d8812700f47d4805b010a0d2c2bd841080e300dc0c6802b001214942248071040a024c2a080510b160ee4186929f0a0e191c8598684812701c401b802b0a4a00246e78dd30126188c1dc929f06d615c491f91a71665024e0388eb7005600dc01e836d067501c6015803700e21122028c36d00a102462bc92312331014e41186c70ab100de7d28037040e3dbc2ad815e806f3ea47b78517005600241c783a91f3a00dc0298fa70c0e074c9b1876d0e5a1fe45a040539ede00dc7d485171b9a37442a982931f0606ec9b1887d098e1d8c3b6845720da41143968ee91f56014c7c58c2b0c7a00140498f9080a701ac6e68dd104263b5c029860b0c7a069c29e83570f961fb413382111f3100ae0158e811f4a00241d680e680573a040738fa51f5202447408009071e0ea47ce851500563e9c30381df20b6163436e402b9f5200ac7d5818d0a4a184c2a08094815b276c17d809c812b0e841d483ab1b9e374c0668f391dae0f5c09f91ff091e42b480840938af214543b1876b0eda41b4822878f0e5a069c615831b0b3e098c1308093012a126434987f280570ea47ce802b0a2a010c0c6838f1dd2207c411906d208a1f0c9a983170dba3e0c1a58fa70a8e14945fc8571015a07bc1f38f8b027e009c76b80610e5e0854012823504b90246740809101cf033c75b409180e23dbc74081d102bd01c605a800880a3184c48e400980e2061c004858f00a202447d2400183a6144429c81c1102a205c8368765035600047ed40919ede00e42c980a50982039c7d381d30122476c05b8f8b01160fdc7d5860f23aa0ffc2e4929906960e72048c4c101ce3e9c0e98593014a07d47c583f71f56183c92b83ff1dae0d2c1b48091073b3e7491c831910fa1d8c2488feb208a20040f287d90afa0e721fbc0e71f4e14440e983f706960da46208f9d102e1d9491c43f781ce3e9c30281d307ee454c1e08f9d0b764c6c91c40e78c3248ba028c051008607ec3ce40519f4a3a047b781d1005213040288fa70a22039c1a58fdb0a2207443b687f9019a2022073cf6f0a223a040e883ff0c1e3eac4068f9d20b631047f9881680a33dbc2f18f9d0a3a130430c83ff069607442c980a525860c6443e876309223fac8369045100203343ec8ed7073a1f241bf8fab0a124d4c0738f8a8013061c0048fa900e21304028853b1f4a00e49838f8b0abe3e9c2bdc1dd1f21157e2bc836d03120ffc1fb8db300b617fc30983c11dae3e0c7d5802715e2308229dc4c11f4a00e47d490531f3a14549838f8b0abe0d2c1b6853b1f4e3b5c303802719aa1dfc8228f830d8e1e1c620822f1f56085c4ed455f9f520ffc1fb83c112523b5c98985ff0312184c02d86ae80a33dbc028855b839e3e420c4c039187901467d48f6f0012061c03880511f4a0d2c1b4836d1f3a3e9c0c286070eda1fe42af40519f4a3ea47b7803909820ffc1fb83c1262617fc7a886131f3a3eac0c285750ec61fdc6108fe91f0500260c380091d0201c402881db1f21014626080511f4a3a040c4834b24ea14ee7d48fa70a16181c0218097016e07bc7c5857904063e0c10c8fab0c3e310429b83fb102a0f048fe42038a72156c3fc919883133a0493a928107fd01467d48fa51d0249d42608e8104060d2c2f18f9d005614541838043012e1e8405b8fab03de180c7c580511f061674188813f1b562342028c1890aea180c02893530a7615ec3b887770ef241b440987ef0e6a1e1c332859b00f608bc16692b68b3b0634030872f056743b40124203a4ea010c0c6809707fe0fdc3d080b70bfe0f047d5857504063e0c030872f042a43b4159802513b622f2101d35326be3082004ce811f52061c0388f6f0a2e07449b2876d0ff200241a580cd1dae16747d3860718820704101459d9f4a07449b2834b019a3b5c3b19045098237346e885e31f3a21f418c849307223fac3ff87a11f56180c2ee859d1f16142404992008b3b07449b280cd1dae1d8c836935301cf082c7c140099d0201c42608fa5001245bc1ff400980e2061c7b781d11f524d947d287630fee411483684c11b9a37448108f9d001221f418c849307223fac3ff83ff07ee17fc30983c11f564d4c2ee8f83104e3e2c28480932686176a004c18720423e740388f6f005207447d493651f4a1db439687690e9a1d8c8228517098220b47c582010af2009c76b8097016e0ffc02085ff0c263bb42ce8fab062a1424004807501cd20b60e893650ec641b403884c107fe184c7d593531f06209e066882e830f061c4138f9d11ea0da47d24827830e23d41a588271d6e10847d48fa506da3e9c2878071098220b47c5808f01963b5c3e48fab0c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224c84245b5853a27c415c82e7144e16d44e085ef275634ac163800b1caa2cd22f7c8fd1fc61ffc80f885d233516d64818905210916c607180e10e450b5e22c87fc829f0ae438a80b50b72053c3c1839f040e068456b429d8b62108c16b829d0f32293c22c87fd140116c621182d7053a27c45e4845914161d6c85f939515810b5e14e82d711462294842898485af27c414e8ac913d6259c4b29084853b16d422e82d70b6227c452f842314a6124414e45b585ae16c44f882b914be262445588ad02f6269462288611cd63fac3148a5285af16c42f786690b6a0b5c95b45b58cd2108c24a85b502f6484c5969085058e292445045b58cd2260c22a85b48bdf16c44f888af1162421424a85ef140d23d647a90728c5341cc07d88f5219516c64f885b10c52108c5659167179d18a612985b193e218a421189bf267e16c405a89528c53108c24a89f10b624f6c31445b1884605ec4d2933f21a64e2459680a9022e0b1c9ed92e70b61203638d880d15c527c615c82448e671ccc06680cf1d5526fe4f889be949311549324a47897231fc8cd4a0d81ae114a505ca5923c22d1206cc25701b2093a4f9ce5b219127c64f88ac9131127b633793ca93b73ddc7cb81d51d3526be1158bd292a7124c24882bc8e5716ac7f790b30e5518a60a289e50c52254a4d2c2b9015e03dc95c48f581f648dc47a4993a35e4e524a9c9bb12f21f144e048f59b26403242ec2d904562a123fed0c70ffa21721dac48b08f60edc0fd83b4917f23d40e888be92533a240678eba921b3a8474784151c7123d672f81bb1ccd1dd61d3877485b701cc068426982260b6c13490ce8bdf262c2f78a2691db391472886a71c9d21f622e810d1fb9215622e810d21823f7a152c2b50549213e2bf85fc84cb081c10281a104c9211688b8655222a19ac3f9866f21ca205c128813b0472112401188ec908318e4353936d0d0d1e461f587908e532c3c15a81a1033e1ba4283870703d21ca410281b1207920ce15a825710660802028c4f300a120be01e803b04ad1e4638a92270ade1e42416c193031a1e52413c4490c01208e8be870689c3165c27040b3856a02ca40bc193031a093a40ac66f229509f611b827c902718e41188250901b18e406f8256812b071404a480988ae43ea3f9c2b5252d1fbe15a8da28fdb4a540ca47e3856a450a07ec2b501f91e4e15a87928f930ad49d547c3856a4b123dac70d221916be15a85ae84ab0ad412a4251856a094212bc2b504ad093e15a824e849b0ad412647a187622032179c69905e51e7615a8ea28c0320a430042bf857e2432383cbdd0e0d1e5615a8a0c8df719bc88046b1871e1bea1d9c121181d06fe0df83b28c77136c401429da2e6431a088c2cb028a1a4c24a84551fd649843b887ff100218ec80f87a50d66403c23082a9054e1ac4088829d004d137e42684df10a91e3e47288e710410a4611382908f1b004400988208ef311544204771892a1dc2354c6a90eca04fa3bbc64923651dc68fb88428ed7100c24c87d48ed3478458e47658bf64b8a3a6d1e111f91cfe349859c8e77282c3eb4737a3f63fdc345450988ae142239ac6710d121a142a9863912a51cce5f88e2c8dd73a3c71683951d391b763388b348d8f0ce456e8df90fc610f442f91688d7f117c84e46af8ce2046413f46a985c605ba31ed09f162518ae0658ee08a7b35e429e462397062d8c5bf8b7516da167c51a44d9893213622eecdbb18ce07c22edc1e71b91175e02c805d202d172658d82871511167e0a287328b3b0514207453b8aa614ea2c6d0c7136915f60678eb88af73ac40678e468abf390c0678eac8a7b14e46288b268a730b6429e42b5856a14e4815455b85b225ea2acc3cb233914f616b8a188a7718e41df4539857e1c4229bc4f709f21a82284c4971d2d138e25b8669238a35aa26cc49b0579131e24993b4898702a4806815724dd10861d683fe83eb07d499a44119f3e39fc1a68f9a87ef12b496e43f1861e0c4458a43d387a602821d5c4ad15c90e761ec86eb0686455a0cece3703390cee0559047109d0cc603a8e4486370d2c1ff431780b2211217ec47b21f10b461fe93bf07fd0ace125868a854b0b7c17e40518a060c444af805084cf04cc22942638a821aa2130c4230ea509760ae932b005500be0178e7e8127024c764422f8c6a08e20f9c03d18e907c6418827e83cb02d45fc41c1822e4ca409d41ab813e039e06380e70985069e22184850dd906762a89156830f001c61d4181819a033c7524163810a4ca404340e780be031a056cdcb1b72105464f40a7a08a3eba04ad06326a5024e0668e44812306c415940718782014e1a583f880a30c3c3ca403786960cc2018d267188100be0668ed4805705740a6848e801300bc81a40059f4a00dc002852b005600f40c68009075a3adc1d38f9d00620e3c0298fab0c1e01447d3850f00e23e2c04780a7084e1cec39b834b0ee641140f284e3012a3e0c0e3816320963b5c12c83d7238e04fc1fe81810d7e086c0b7407180a63eac01b8009075a061c75b4053806e001400483ad1d6e0e9c7ce8031071e014c7c581f1015a083c4d24053811e31940534005806e00241d68eb7074e3e74002873b205e0672002c0051f5600dc00483ad1d6e0e9c7ce8031071e032c0538ed7011e014a002c03700120eb47b78eb7074e) (ReplayFast.packedGroup 6 0x26b447382dd02be01cc723882f1ed202f21e5c9ad08460b9c09682d9060a19c4086863905ba1ab40af870d00e621b46688ccf1c8e1264423913d27ce25421e1c81310850d5e24a82af09b90c7e03a863b25510c1618f8b0509460d5c583830522f60fb457e4357845a0f0a182ca0f063e2c141e1835716160f2c576830510ca26ac9ec82bc87970c7c4a58b04878b43243b3874e87870c7c4b78b0486af0c7c582896f141e0c7c58283f324e626ac4718e11050a08ec38086a915a10c7e507831f0f8a2c2a18fc31f013a1c0c1ab8ad126fa173c441832915f90d5e18f809d056a325c436825313560d4667d817b01f2209c805431f863e2b4464b90a310d90c7e9f487c085f70bec676430b9afa3f4a17dc6051f9d0aee1c283ba8573212c1df42b783be390a07fc0ff2609091624a868f09be1aaa0fdc4772679053e46b85d1106a1822005c3cb2335000e00182bb00161c3490c84e905f60b1c32a8c8d1a6e1ed487285bd056e12bc0bd84232032422c0a784850d1a07ec15c801b09f604fc04085712276198c39980b906161b5412288610e6223da185c8d5045625b215cc0030caa1c3415d8d37095e16f440b8542856f34dc2de8655102e1ed4646870d09420adc27d813f25f615c2122c6d510c239ac7f588a51ade23ea0bfd27d24da081a0a7d0d70fe502ce2318c5a8017000c15d8d568007000c0a782b902fe317a001c14f05722bbc001800b140a000c005822b14b5002e005814f05722bba005c003001629541158a008017002c0a780030572125422e89f105ba44a43ff80b3087e43b49cb81210ce216c42e580bd002a079c10281ff010206849598707104602e41fd8245140601cc06942458456281c57089fc817b4e5c05e40b38016117424a814f0572317c8948803217e0b744f88003016a1e0c1228a5d11521a3c2118a51140601cc1a8863901660c7c1854351892a44a440086b30ac2105c4dc86ab0626037c2c9939086174e5c33886870ace141c1e2827d01be2eaa122c003001627c40a782b905ba10a48768423016a0c2c0598245045627fa059c0b50f06048404383c3035202cc1fe4245892a117489488010d66201441d9397048a08ac2ca89fc861708ac50340b387064e0c05942458d1e4e5c24a86710e1e174405c840f0b264f1c42086aa8017000c0a782b900160d444c2400b829e19c400182b9092a27c400582dd272e23044c3898b10ce25fc602868f0e2e165c40089810d661aac31c90ed203216d2005c14f06ae261c11589748007000c00582b9029e0b749d58c728007053c00182b905ba4eac12284e70242002c18588c9003613cc27f801312c2259c49f80730102170c2cb82d91d0d0c2e0a790ed00060ae416e93ab272e091433884e7001616c42e5830b0b6b45f40d580bc8617108c26c85b50615172e0cf901903fe081c32c81e90b8516d621184d90d1e16d45dd859d175916c69cb80af01520bbc048828086172ec439f8bbe85df02bc97441ab8152176a001c2b9029e0b749d588db048a139c090800b016a1e0c2d8800303560e0c9c1830b01674e5c33880870166420c2fc90990d0d02ce87680b5272e208c081819f016640640269099074e4f120d5c12107fa0bbc3cd4003a1da02d4256939700060e0c7fe900307c6084c1db8793061a45f2001c31f0d1e108c00180b50f0619c408681210b6a2f145dd8abd08b2467416c8767017e01cc99d87610e9e218c09386d701be4a9400f81dd0b9e121c07381ab1db516d62ac822b155906ae09f90ed00064e5c33886810ace40642838707081208dc0d5922b1cde39a414d8e7a863f19640d0831f0b7e15b429945b1935e2b022cacffd2006084c3c9917c89cf002c0a782b905ba23049d589e7045626621abc671057205ec414903b11fe4c7a005c7c50016053c15c89f105ba4eac5eb822b158d002e24a9207001502f604893848017053c16e93970f9212540058fdf0ffe407c40089f106ae043421184b905ce1a4c0a2827102e202e405e896d179a2f043b583791f9617cc2fc9099078a037c61c8854878b095c12881a1229902f624a8fdf0ffe407c086817110021acc3ec845d084619c412c80bd0b2e1aac115928f019a0e6c42a8415157502f624a8fdf0ffe407c0868171017602e4402883b10021acc25c8947128a0af45d184030ed60de405e87d109ce16541e240bd817602f424a879f0b62387442a807305190f162da86aa801727c40a790ed0ce2125415c82e705ba317c3e488c1272e002c60287ff1002201441d92070d66108c44389dd13de27942cb84030d2605146b986ab1b4e1b2c31c837913c240648be85b486af0ae417385cb078a0d5a2e5c00b263d16d67e585cf1081103e05982050e0e079c106938486af0ae449382f886a305ec62f429d8d8634744b8414fa0120a740a789f1168628943e28b4a829f0a744f88351168a23e451088fb0d1e0d5c4dd85b50e2a05140a78b310936103c59b8791165601d42118b3d0e6e021c87045b5853a0d4436088fc86af0a741a888fb11f242121a8c29d057212542da868f0bde117493c87ff1002200c83d85610f9e42fc314871527560b1c2e586d70cc610f421c85cf210e481c50d807506ae43241a8855301be0c4c345877d0b4218e450e871b143d18a63e288fd045627d21e2c2c7078917be3e289791122)) (q (ReplayFast.packedGroup 6 0x3a72150c897061a04fc979890912464ac464982d91d0648f4172425f845a081210dc68f18c50816186813f0312068c97980030042246c499807511a206a414483e5128208144b688df062a136c3ad919d1151081609f80230036047e336870120621d9408f41a38042004c00d80808313062446f818912c2000c48d8feb0ffe407c45988a88313000c1734009a59a492c0044051856a057a001c00301390086028802102f70ad467840e9856a473a028c17b027e12f465185030046086c09f8311061e0274028872524760622028c17d013a081401082b501f249541868d0f027e12f4651825f034619b40af85030a0a13cc4af80e900a1068e15081a30ffe41ec16182a5112d0b0e0d187ff12a604fc188830f05be23bc48282c30db202e495742a1914a23ec48b8967235a0a8216fd3db1246089c46a425f827e0c3400984ff09e6006c2e18ab90c36186404291ea840b03e415a830d1a1e008409f84bd1946004c18884fb09e6006c25692a519b60edc0a083e3037202142b88857119222f444588b9118a0b2c930415f840a027205bc2e50e3214f479f4021804202d605a809c804304fc009815f0e4a00840be83e901f2432a010c15f17ba02e40108013016e000c1868d0f014a04fc25e8ca304be245c44b88ef1226044c22a84e505aa0b82161c1a30ffe407c83d82a507ba4d5c48242a58026008c010801b1126365c6b588b084bf097c0af8bdd0172008400980b700060c34687813f097a328c01184fb003603e43f781ef0372087c16382e51a8e042c15288931116365c452889d05060abc5ae42a5a2e20a863ff81a30869097e09f84bd1946140c011821b847203e432a825082bf008400980b7027e12f46518503004603e40af83d70436062432a82a4831304fc2f68ff50bf6000c25e8ca30e3214f47d8415f87e203e409f80130622057c800817d2195057e15080f9027e17ec2f68021002602dc001801b07fe057c8f28ad50312097a0afc021002602dc001813f0bda17ec18784bd080e114c2e7830d1a1e328c18881330056331434685530586057c16f81a30ffe41ec37e82e7845a08ac45e42df91f619a44b3415f82be068c4b3893f12c213844b142c381f204fc25e8ca30a06008c88a86b7054b08e412842a181f204fc2fd85ed0b9e008400980b700060c3468784bd19460c442038663222605f4015868d02be068c5d289168347254c264415f8ffe41ec36986fd045a248a096c13f07ce17b439240e3875a2c5a070c48b08f60fbc1db409d856a04b407180e102be027421183051fd61ffc80f81a3273a25da0d1c0e108460c147f587ff203e19b407c879d03d60a84116874d10421e3401181a30fdd0a8607c879d111e208458441eb8cb21eac12b409d81c604b40af809d01c2108c1a8830512ee0fb44d082c725cd057e096815f013a0d4416f83ec82bf038c09680e108460c147f588010d66325c43684c105ce0a94157897703064c42096c0e303d626cc096815e849340740b2415f83d603847f5881925520c1457d932715e904b60f58a1701c626cc3ff8801203e1acc8f08ad90232434c152937481c7038c388809d02be0484124812d0e061ab2124c0e30e2202740af84a90bea19e416f870309620ca41248263272e17c4150415f83d61c4404e8a1701c204840af886d16720b1c211812d05f1057e27480e381c6027416182c901c6057c161809d01c20bfc446888f226621b425786f916110bfe142810f01c211749dd812b05c3033463e42c381c60274070845d058621b493c87ff203e22cc50442c3992e057e07181eb15b20b0c07081eb15f6253c0af42c3813a0a1407082c3226621b2161c1eb01c2043c4aa8af5094a0c148a2841281c7038c16187030605038e07181eb142d038e17080e322ce0382170c2c303d6038456c870305c20c147f587ff203e466c16382fe85c307ac59f8ad88587038422e81eb05860b8456c8145124e2b349c08329159d0b8657980e085870484173812d03d62cfc50b42a989520ad46c741eb81c60aa4161809d01c2115424891290ffe200483d86b3218e07ac1528a0883d70aa40f5897685bb0ad469141eb81c20b0c04e8491240e2234447815f051207ac1578d9f10da1b3c50942c3881a0b9c62b91d905860aa40708455092244a43ff907b06022b7a161c0e10922284c90380e085534824070c0e10e2225ba153c2891cf1050e15a816481c3050c04e80e1045a1e3c58640e1962203845698ac9142103865088b11028602745f986b301c20a9608c80f9084604ec18282a50c721954991886c854b095c22483be8287050c0bd82e70f45050e1528ad3028626b41708b110cd2385450842a58286284416e8b110e060a920a1d33f01f2444c15a86010f562f9a070c0e10286325c4364143935a050c45987590f4e0ad4165814501c20b9c34982af054e0aa40f1818305c6479a0a1c9ad15a60a140a18e1110d9050e07088e511ce0b0c0a140e185ce2c44070886d11ca239c36781439b3e2c32070ca1101c22b2456940e388460c12070ca1103060f2a02ac68f08b2100c142826b09c622d43af8d6f00aa14fc07080e302864b6c30542e186a20b844d64351856a0d42170c2e702420b841f6c09d056a108c38187fa879726b416e809d055e0ad404e8b011e3d0b76211867105ce04b415a82d90796) (ReplayFast.packedGroup 6 0x8fc6e046b59d023a843538e9c893b12748bd402380ae008a356cecd019a392a31bc63701a51aa631b81a88d37040c07980248d1b03cc08180228cef025c03080248cbb2f645ed848e898b3834705848e87a31504262438d87a20e322c3c4bf0b0e44da329c2df0de90fc637f83f087ab12f41ea41df83be148231dceb301963b32314c45d13bd182e06e80248c030ad40b542fb85f6181c67645f587e640522f9c55103c117be0f380a28bd339c44db45df856a05b22eec2b51b79176e15a8f388b9b000c4e68227133516c615a85b08b9702d420f89b08b7f16fc38682008b7f1c9c27985bf170228cc903849109261d9c5b98b610ffe4c9c9548b548b7f1c9c2df45c18cd619bc180829d0d9916fe6528c5d086213ca002c2b5000916f615a90f2840303e4422910c82cf1c2c0b3409d8402027226dc4db013906ae0d5809c85df0bbc04e417f82fe0272261c4c3013912c6258809c876b0ed404e446388c602722dcc775013916de419809c887f10fc04e44298852027207ec0fd0139103e207809c85830b0404e45b58f0602722d9cc1b013916c698f809c87cf0f9c04e45ada212027215fc2bf013916ae748809c8b5316a404e433186620272162c2c50139169e9c1809c8b4b1c1c04e45959bce0272151c2a3013915ae952809c8a87492404e453fa032027214ec29d0139141e2d6809c8a0b16ac04e419f833e02720f7c1ef013902be057809c83d307a404e41e783ce0272054c0a90139140e2d3809c89ff16e404e4207840e0272273c5bf0139129e2de809c894b16cc04e41a1834202720ffc1ff0139107e2e0809c84031a6435d84e682cf20f424e82b5218a194c95884a709fe080407580490d360e9c0b384a5083d13fe15a92990cba3432274c695148d09ae0c9818d01f2093202ac10d08b20a148d6826b00aa1d3c274426584ca027227dc52703c113ce00185e889d3071409544e78b7a129219dc2b502d102c6058833a89c3317426fc0031465137607c81eb04fa112226dc4af2699132e8f2848d00720f2a264c3f30d0d111e25786cc814f41b405341d582c24a4a03dc12303aa111c03d44c58b160782140c67106220a02009c01311e90bbe00982ee8987004c55240bd802602f2258c0130b611296009872a84cb004c132447b802645f2231c013241511260098ae6887f004c394443580261772214c01309850676009819c873b004c1ce433b80260cea1d5c013075502460098090882f004c94341f1802607c2209c01312b9103e00989e2880f004c2d243f3802642ca1f8c0130ced05be009816e87db004c3aa43e780262c3a1f1c013274d0f7600986ee827b004c09e43cd80262d1a1e5c01318150e7e009856a86a3004c43c433180262402195c0130fb90ca600985cc8623004c418430f80261ad2186c01314450c16009832a8607004c41043018026448a17fc0130d9d0be6009909885cf004c823410980260422170c0131c6d0b7e00990ac8587004c81f42a58026403214ec0131fdd07860098506804b004c01241d98fb2158414e41d793b607840eb81d91cf107860f08f6685430d2c2b842059a0e34242474201856a1fa20d1c44d06e60e9c1ba419b8b6e02720c4c2c705b2307c490413f873e0272096c2010139020e6f0809c8047004c0c891248043004c07592110942150a00dc4a125f5004e0c4812d000604fc48b8023040a24b401080130036020c0cd8183055e0ad4198419b804604b409f825f12c504fe011811f027d04b60118205000604b4484818900ea068c24a84c10042004c00d8083027e0c340c188971c92392c42a83e701be1684649412d854a000c26080210026006c0118205010606240cd812d03060a82096c18908ba068c15292790336202c3a38023040a000c010813f06220c3c96380b90982004c00d8083061a060c44d8075025a43740688e49113a186c1ca8e4e854b068c00182c3092a008c1028189027e0c441878939124601d495587ff203e0a9496380b9116221f417593ae854b000c1618023040a24e40c484c10042004c00d808305490b0e0d1849509820084009801b0046081404181890006140c28284f30dfe177c5ee91f501720b1c0c18fdf0ffe407c9d782a1a56a226a0d1c1a30982008c15080210026006c1028083031204fc18682c325623304384894912b224e2161c0210026006c0118205010606240018973126a1bfc152c18325690a8609f830d061e1d5c90e897283470084009801b00460814041813f061a068c3ab83e7079a1c94835887a8347108c01181a304be250a0d1c1a31142062426080210026006c01182050106000c18682a100ea0c540c18e488543008c102893504bf323404e4205827e0c3455c41a38312117401180030336247c48790691215066e22e82d3277a31b443086d70b9e2f7405c8969099506260118021027e0c3408f887f10ce062444292b11982243c4a99207110d06260108867000621cc09f8023023e21fc0c48887013a336c43b88190ffe0f742f680b917b90626010813f0046000c08f887f092a219c0c183110a06141418784f30dfe066c2ef8ce910ea4b8c954887120721ffa08fc4a32511008e01180210989008e010813f0046006c0c4811f040a0c3409f818903464bcc00184ff09e6097c484807503520f9448582a10b86247c2cb8e4f099e))) (q (q (ReplayFast.packedGroup 6 0x101412080478ea6121c2b54035808e203c0d6815b080a00b43a9818d0812103c2ae929f04b6151c01a4047880a00b43a98443016a08cc343402d8dfa0ad4016824b0482023c02380c10b2606840c68487081211d4051808d03ba076c0e1823f098a151c0f0816d01ca07a4604416d837a305a072cc31042e18fa046c0a3008e000c016824b0dfa110c0468a890b2e2634548408d81460d2c37e82b5005a092c120808f008e03042c982ed05d636e46da851501ca16ac3838705084e02341078c6e81471bf415a802d0496090404780470182000c05181ef02b605b40728a9282db07740ed816d053636045fa836d1afd05b64078bfb06da36f2072c2ed02ae332a051c0e505da36e461d8395014503962c98b63152607740ed80e5188637c4600836d034903961ca8c4718960db45ec40c1800636446cc8dad1ae21a9c14d815b03de30dc1ca8b630147089c555408f890a00b415a824b08ea1b340c68409053a159c4074047805a09042218445011e18fc13f80470412056a023c02d04820ad40478047018237142c781e30886111413f863f090e120c2058215014610d407240c1808e0a6c6c2858f03c6110c222827f0c7e121c241840b042a028c21a816c811f00b412082b50182056c047858f045103060d08003005a090402382b5035a37146d28d8505da03046138d388183102420582a2811f063401680470496090404782b5088203043978c3101ca0a6c0b6cbf5019a31a2072cbfb019a31ba060c37301f207ca047c4430d0e078c2d5825b006a078c11080f9245500d615a8035187634945fd8dc7011e07140604035853630cc0678bf4805b00b412182b50696091c0b6815b030e00d41b68dbd02b6090c14d8d7e806b163c0c68ae9006a039414d8d7b1b02361468f850f0af2181c10140e5831a00f4205870e806b327c6dc8dc11aea31bc6e280350c0e142c013857904061dfc692874b01ca07ca0c3c02d048605b40ad800718660a6c0c3416d856a121c23a859102d9091e0038487090a120c22284750276091c2c88c37030e309432e81db05da048c1cfc0031321091e016844106e6091c15a86811b9d091e016824302b6001c123829b1865091e0ad8003005a090c222813b08820dc41b9852f0dfa06342c78565048e144c0ed82ed073e26440918cae8a270a6c6b8439f83b60bb45488bb30caa165c28c402d805a0ad46e58003196a11141cf8c17027636b40ed812305da26421cfc02d033216440ad82b51b96163c70d818d15d2322401390450f0e38141b68e130c0e36b40ee8640805b06642c8815b00860ad40c68485088211d40168db90006163c0d086cd1be6144c35385191fe2207c822802718ee2ba41cf83708a3308b41158a92873f102c2208ae907920dcc6008d2d0aca1c32016c199056a0d2c0168c9f015a1ce43df9045056a36f42c8815b056a063420284410006163c0d08dc50e12009c2b28c6f15d20dca016c519033216440ad8043056a063424284750006163c0d0839f0d9a00b420a86a70af21c445748c59004e1e14396859b0c0e329c1b68caa8e23102c220837306e22f842b280cd18b20f24648870d838a4bbc54945918dfa4e921cfc19900860ad41a5818d080a102c001858f03de06843868ae90e120e7c1b685910e1f016c381c0a9004916460ad8441088616442a88c088b2317fc30a8e210e06322a1cfc48509061024220836f073e16443088e068e1b000c202844106e60dc42b287098e12089c1158b728e132a341168ab6830f0ad40c34199856a0662383c705072a37dc3538db88e0b30ec3538c528acb184c2b28c088e0715e42438475004e1e14396859b098a08fc0e38cd48dfb063424384830812110c23a80b5077a0ad4207856b0496159c34346f9895e339a377c15704ad1b3e18b80808d8f011c02181648cef1114220840b0d9d17661b6867f02c505ae25680b1054a05aa2d7c619040d1666188910b0049161e32b8a648a1318e44a844e3814249c409644c98b2e15d42cc87f50bb111be25786970dee0c3436444678e0244da089c11308cd11a60e38c6088531a7c2c34281a72e0a0220bc81709910626165818880431c2c01043d180061d121e4c18f0ced06ae0c883d08187030c0d5439d832618c40f04203838e080a0bbc2d902ed0c260578428857f0e7420b42698ce20afa048c18f0121062e18a83c9019e033439d900680ab1164271828504d20c240c5805487930f24065850888cf11bc234846718b511be25b86690fa643c2153c46f0e26357c1538227133a21a417f446f8e26357c2518a6f010e0a9c432846f0e0a089c50289fb13f216bc85c832d21c227fa237c22705a6047c36382a70e26128c537846f04be2a7a363c713094629bc15386c7044e27f453d8a1515311b1e113911715610a9e38984a314de357c15a82a70d8e01d404382af1d011b1e38984a314de0a9c37786f905a61b1c08f8d5f044e265a37cc2b50e26357c2518a6f055e1e22271c75f08d2138a377c4a30e2629bc153811f1abe219437c86ef044e265237cc865044e27ea377c2d308de089c551446f88be043431e8339017e198c23746d987ce0992153c8650e26357c08f86d912fa021c4fc8705054d1b661138a9725f22a62367c06900491b0e05a84ff07711b0654387b0898b34e46a086a71a4908fe2428483098a) (ReplayFast.packedGroup 6 0x1d145c5817d13a6010c5c882d30e951d1651c87450e9a2e3a3a2cc97172248243a2474d800612544928b4f240e2e44181822d17191d2e0018b4f11661d643b086b310c61d2c5c5804317220a9c5c68ac91a7e2ca4211923d17122e3c24c82af12991d2e0018b4f1166407c3ff8feb0e8b108c5c445558aaa41e2250c10d24be237204ec4a122f2195412f809d07f1054e08781528853185c30c84288dfb0e940e986fc8c6b18d431782548e7f02a4382473d89fe02d4103470583ce07fa305c2a50c151b16106812c82cf0abc088413784d604da00dc01b14fe059c54287c513e9059e3628c971505006e4fa80030e7a29e40be898f0d8a2a0c53a88b700861c2c54282a711fa059c9f28a7d14f6006c53b80870e0a43fa39ec0030d8a2a0c53a886511fa27d40219179150a0f949f28a7a8d8b000c53a86c500061cf453f8a75054e010c542473d916e1cf4542873f060623f239fc003045a29d239ec495240e27d239dc11501de04ea39cc12f0bbd1cde24585de8a9311e4246860081db03dc07680c308f64624173421d843a087c06285fc882315242fe42b5856a10421fbc2b507ed0a1e15a828682d30ad40b440ab856a02aa082c2b502091cbe15a93608df30ad437c41ad856a06b2395c2b5269d027615a809c81cb0ad40724013856a004a2d7c2b50b5d1ad615a86b489c70ad427146c7856a1b1a36cc2b50db115ae15a856a836f0ad40db4543856a150a2e0c2b50b81020e15a808280430ad401041d9856a076209fc2b5027d07ee15a81fa82ff0ad40bf4265856a09922dcc2b50b711ca615a88ec81270ad404943ab856a0eaa0c0c2b5030100be15a802e8e4f0ad44d440ad856a02b2392c2b5224116d615a85b4852b0ad414a4723856a238238bc2b5134d16b615a85ac8e2b0ad49cc4711856a3b9a387c2b518251c3615a92548b4f0ad42d3441b856a106a383c2b51a751c1615a929c8e030ad46fa41ff856a07fa161c2b505851bf615a8f588de70ad467f46f1856a349a366c2b51a491b2615a8dc28d6f0ad47c046a1856a3e8a34ec2b51cf919ce15a8f2e8cbb0ad47cd4641856a36e2075c2b501d518fe15a8ed48be70ad47d045e1856a3cd22d5c2b519f9164615a8ef68b170ad472c4569856a3d82096c2b50259159615a8d508a830ad46df452f856a3baa28cc2b51995144e15a8dce8a1f0ad4666450d856a3e7a265c2b51efd131615a8eae896b0ad47b54471856a3c02237c2b51c8911ae15a8f1e88cf0ad47c44465856a3c32223c2b51d9110d615a8e7288530ad47d2429f870e4b5a0fec1fd053d109e08a8024880f0ad479840b1856a02c21f1c19304a90d1e1a3845300ca15420b2c2b502ca47fc2b543dd8d3a19ca1d2c2b5038e06ec7b643a182fa17320cbc5bf0e31029e01480a70ec6065a103c2b5040d08a62218228872b0ad47994351856a111a1a7cb71163e2dd44e48253145d007e15a801e842f49b41e541df83be085a046c039012e02321a2cefb1fae180c7ea432b87420e32187c77703c10a1e27a85010b8606b20b4c083021205a213fc4b522aa0dec238425b84261cca124c9cf146a2c945bd8acb1705091e4c889f7152a2a3c5658a74847f025c07340ab854a02ac34d423b8c2e183496c84068467191c53941f383e6181c3018fb483e707cc7d94229888210242f942179cee074c72b4137865604da0f9c6051f7102ce9ed84650165079625680c08397000c647414f8d1e165c0a741bd87f63d2a04ec0eb013a1b220d6c18d032204b20bec17d09460ad407c907502f6434c3ce84ca834f005c1a2873d07f102ae05589a6820b12a4006810502d105ae23d91890049004e53280fb1a1e004c12440b1816205ac07b8164834b193414e416982ca05a493682a4830f060c729416d88f61bc20b1c15d20ca0e9412e415f8d6e1a82071c1cb22c101de03b80d281ab04ec22886868147021c36081a88087128c8fc80a30086192432c895e8087038c15a8043025a081c38084d10cda1bcc10780b508ce122405185690e0219b411d868907c6104c2a291b880871c04336868923f214bc38080a307ba0354268846b01c615a415a865b0c92061c0f08e330a8215144f68489209e010c10783e107f207941de4043a3f2196c38080a30a5e192415a900901c611ac06a824b030e07844f68e3307ba150424684bf247e151c163816d0ad219b40af804302c60694177856b035a1b045d981a71cf2451c47e8a91050e17320d3c519034d06b6071816d201215a40d6822d034d06b638082b5035a39e41768e80835b15a40d582b5055e08b447e85e1050e3de20d5c22d0b99069e47e8bcb14b62b0c2e68b7f05060d3a0d2c117022a29140124187897e13dc34f84290826122c0d5802b02bd03568fc80a30ad21c0415a81a7030e0354072802d1239061e380918282db0ad40b640e3a3f2028c2b48701030e038c1868810830f0ad40d281ff0e02028c187820f030e357c04387010e65061e051830f0cda1c043448351030d06968fc82b5034a092c92a41a5814619b4380868923f2119c719857f05f1061e108846682db128428640e58b1615fc09640c1816a0ef2051c191031a15a438082b5127604fc09680e31021023e15a846e811b015c0124047890e0c5c1524035890e11d4300402d856a00d401684050496011a01ac02d006a)) (q (ReplayFast.packedGroup 6 0x16440e9839482ef10a40bb486d80861d2a271c7191f610ad61bb82b50145123e09684e30d72123a434c34d0145219e2b383728e73045c25782a507961ce416e4863816a107c103485d822e1c0a42bc20724d207fa42ac2af180d1ef607c856b003e1fbc243819f03820092261ce030145094640b853f077e02d43de831320fa10642b380df098608dc12847bd816a1ee41dc87eb076e1ddc2078311090648fa0f6c68f09321ef435580df109a15ac80f907b028207b2423d32f1165001638c8004908b0cf405144dd85c6046433d867909b9210e89d80a29083084c0ff434fa1da1c0a001c003069d065e0018196907b000c9ae424980060922123c003048d1c260018708830f000c0c346c180061b020c4c003031102de00180b68ef3000c3bc476980061da2311c0030c45172600185c88a73000c29c453d800614f22adc0030ab507f600181fc8b1b000c2c6483580063272419c003176520c6001936a9053000c96a478b80061e2a413c0031231208e0018a8e9043000c44a481f800622ea409c0031229060e00181829023000c593480f80062c92402c00316c91ff60018a888ff7000c5ad47f5800628aa3f4c00316351f760018b608fab000c5af47d380062d9a3e8c00316d51f260018b6e8f83000c4e347bf80062a2a3dac00314591ec60018b1c8f57000c5b447a780062dda3d1c00313911e6e0018b1e8f33000c5b84793800624423c8c00316d91e3e0018b7e8f1b000c5bd478980062dd23c3c00316c51e160018a908f07000c4fb477f80062a323bec00315251dd60018a948edf000c4e247578006273a3aac00313951d3600189b48e97000c4e8471980061c623a2c00317051ca60018a308cd3000c50c4667800628ba332c003146917560018a368ba7000c4bd42e580060b922e5c00316e516760018b808a57000c5be44c980062c8225cc64f03c103761ce80dc892306b41d8813e885b0c4413e441b8496177a1ffc003181905a625481688783176c30d840686071ca430d8e4a85ff000c23981830c010b4617c83be859b0ddc05142ab828a1752118c0db01ae09320dbd1f10145069e24f84d282ef06dc30d82b4822301440ff852b0b85028e1ff842d014604441138a9c822305dc88c82ab0222069c15580a3046206044ec42ab82ee06ae13583028223028c16581a704620abc59c8423022227520d3c04302ef05dc0d3842d173e06ac1188865170e24dc051811f05fe1d1497c8ba0835705dc0d380a3055606ac5d0842302222e5a155c177014610b45cf8937055e0bfc5d041ab82ee10b412f8b9e834f05dc5214181821a1dba0bbc1770356060481382308303108c0c08feb0f8a28ea0c0c0a30302069c0bb85ff05561d1416684c103561ffc83d87671a7e431c44c85cf1436165426d90ed08f605b416880248557174c83f8fe2834f069c2118b93241228fa0d3c25f02ed06063e28177035612bc0c0889923ca434c535817b091a195441783ca83031f144be4177855606ac0d384a309a6028c20d818102ee0fe41e0842d125e24c451f8b850ece0abc10d8e1508f321343338665099232b2216c22d014505de051822d02ed060625184bb0356028c95187450eaa06049f281768303028c3aa82d30d1e06ac08680830b6202d40a084870286449c53080df0eb6198c21690bf01ce049c157818088370aac5ce80a2834f08c420d8423034e290220dc0a3055e000c15586d10e3206ac2ed42ab81460a9c211823105562e5424a920714750aae051822701460a9c1188491240e27e20d5c0030356028c153841a8357028c23c82ab035600845ce41ab8356028c7088289045a2a7223cc00308374e2c0d543a1855e00120d5c0a308360e840d5817d086208c20d5c1ab0837028c153823108460ffc20d920913a9106e1ff80a3054e108c118826b05fe42040d343ff8eaa028a1d0c74b014506ae0d580a285571d3405141a7a4122e52010c655102e00820bbc2a70741028e0018a2902ee08c405187c516b1028e0518003120e0c0a051c00302ee08c40d38b57092a28a40a28907180a1ffc80f90ef23c22c6433c80a30e8a47a49bd848d169a0aac2d840a3a62e17ec23c8489091a2c0c05180ed0ad6177c09d8db31f95028e0018183014616c41ff41a78006241c04741778006010c5ac841b169a069c3a2817d138628a4483817708460bfc5a88b57092e1a3c2ce41778006069c3a28a29017e010c0bb8b58834f000c20d8b4d0b962d5c08f8b550b2e010c5ac868f093628a425c817d1386241c0a2919d04361d9c70a8ac90eb2173c426843316321f543558379018618e4876853f08f605b401281a707c1172e001804316b2172c334923d1631172e0018a2902fa270c0218e1516b1106e021800316b228a40be89c30ece38543f3842d0846000c2e58b570eae0e0c1f284a316a2126405a8a71083618e429f47658b9e086e8ce82d90435172e2e5875780061d5c0218b588eaf000c5148745017e21940bbc17d13862d5408681768663195401042f1883e0bc2118c231173624ac18184f284d312bc198423184d228f45648231165509a64eb86d1147a000c3ab8b528463000c5a9892b04d208c43d482af17320bfc5d247579736043470a8767085a1d3c5d38a9a8e0702bc3814755844e27e23a6c22d054e28fa3a5c22d147d1d1651c8003169e) (q (ReplayFast.packedGroup 6 0x28a017c3010956463a016c50b040500560a18015007603e4915814301f20ffc00a803b012e00bc09f81fb010e3ad431d836d012600b401a861b07f61c5c3368046805b050c01780f9002a021c01d813f040e014401681a100de0182049d00323221c64336809281570c141f040938d0e1964125885680c31b3c24082fe806b186c38c40158abe01840a18103006a03cc08383ff002a23a42a4802f027e07ec256829f0b4e083c23d85b500a213fc13d80e705c2068c1f682e480c3050c08180f901e6041c00a88e9005e083c028936901260f041768060813f083c0ff40998ef61c6200ac143020603cc00a802f027e02640558092802b1c1c0a1810701f2005402881ff09fe1d4c030c1ff049602b49db86c10fc500560a1810301f21c1c474802f027e027c3468061002a09041038859094a0fc41408246815b01440ff861b0c320aca04cc17b002a1c1c474805f00c21a4401788e900c2005c04b8143048208bc04c8719117e091a04cc8e910821dea00ac00d006a23a40308017002a04fc13c857b0f1614f423d866d01cd025e017814305ba12340a380990d8e092c2d483510336024c0a180990d8e0b74246824b06a214140cd85a9027e0a9401781fb012d026601782dd028e052409f81fb0286081c0ff854310c616142ca869b0126025e02b8059094e121c09f863b100e0fec1f983d4812704fc474847b07f60bda017d02701d200bc1038093094604fc0a1803b054a015c2698099012e016c0ff858524a64e3c02180ad07d217f416882e5044902b6049817d010d02660be83a701c2021a04bc17d09ae021a049c0e9029204fc0a1869b005e07fc10388e90416083c2bd80930a3e339402181fc812703a40178487029207fc25d88e9018a081c2c2813f00e30fcc073402f81d2121c25d813f0d8e0a940d08071005e23a4031805f08a604fc03740718946134c0748487097604fc36382a5062e13540d0817d010e135c1f4806f0e9201442bf86e3082101be0f483f2805f014436380e9034204fc1528487097623a4031805f00c2408c22983f3090e114c2bf821f0dca4bb417240298d02095a000c029029a055c0ae80010c2e00bc03780710a3e185c05a870b20cd01c630b84050aba024c384406f8052000430b802f02ba055c0a6858f00de178c2d08709015e01c4049c681015901c630b8421075a147c83380dd0d7a1ae492083e30796060a037c0290002185c017851f02ba055c0a680b50bba14bc83386bd2152468c3508709082a1972017cc290a810006000802f13461592017c001005205740ab806f005e025c03880b503ea119a038c3ad08420d8c0fa815b02ed00be037802902ba055c0a684cf012601c401791f31c06078c11f409382fa44f40438341039901be037861b005201c4214802f10de0cf404c406f8052055c2c780390f3a01bc0428fe91b66093412b86310b4607d433e823a80df186c0f181570b1e01bc099824d0126095a0f1c441080a15741b740938a4e05740a69065102a0e72037c61b02ae44f41a0805906de4bc41d8806f0f8e19f48d14001812e024c0f18001010e36cc0be85a30842150404b80390002021402e808702fa00a40ae8157084217740bb4001812e01ac2c78093074a00a40ae8157014a000430d84cf06d20d8c61485a102ee1b3432085ab09e61c243a084e482ef00e42c7817701bb03740e9c66d0e31037635e83e3094e1702000c02902ba055c0a680dd0a82000419e81cda5e20dbc1d8806f23461af48334001816a163c06e85410696025c0f1802902ba0534000817d227a3da41a0836f25e201bc24790668003163c049854103c600a40ae814d0152177428684b50996058c24780010e32181436f85f281bb0d2c049858f0bfe037437986c900021bc206ec097007200a40ae8157029a163c06e836f19061134220833f02c61b3c832863504d613ec12b40dd8c1a025c01c81e3005205740a683b100de2ff4294835f20ca03720bbc2670d9d0376626813304d617d204bc02900e2025c017837514ce02661a08888812f186c614815d02ae05341d6861b099e02648384093831e00a4049803900b63fa489e8133012e186c1b18c290e060c24205827525a1025e049805b227a00a4099818f029a15042ee870318224b42049c02900e205740ab814d0126063c01782b50a82177404b8061015e21bc2ae852920ca0094227833f01ba29ca049c15d02ae05341d6861b1852024c04cc55d165e1af45394093875a186c267905c80e3028c3d08177056a0eb44ad40298b1e164404c8093086a11bc2038029075a186c4d1846503a60e5428891510ec61db483687f70ff2073423882190bc2181462080710b75074e04c8407015e0eb421a80930b1e16448a0867303a60d2c1b083190a1e1464340867f0e4e205c044845301ae1c0a0e9c61b10e242aa04cc50f0a3200e404c85d9080d026604c8087080e05f41d68c188133162c339858f0b220e5428881d3069602d40548319030a1db43fc8c410bc215fc30680990e4e1af42c440998c1a143c28c815102c2101c195809903aa1ae492987191b1240422c5c7a106d2101a2b4c311237510d62c7843503b6073c2c54435886a07442b446fd8ede165c3ab46b781461ff4411877f03b21de44a9916c874b0e9437e86b690e30eb4210870b24a510a60bb82cc83a7) (ReplayFast.packedGroup 6 0x11e20c0ca0301cb089c003c08702fa17340948459081a128c41384df0b3a04343c28073000e1f740c0899311fa19c470a876708721d3c09380df03d6072c3e892fb1b120cf457f86810ace095c14087532002039461741cb839637e20c0c0070fba021c051817d025217340c084de800f1e1404384df0b3a01e43c78129000e05f42e68459132623f4051810d00e61a3c24c840d0ce238543b384390f961d3c426911d2192037c0f5822f0fa207e42c986ab0c7210541aa83be845f028c0ee91ca800f01e43c7808702fa04a42e684df021a1e14039859d104e116425d83ef132623f433887670e861d3c09380df045e1f4405f82db035202940038317075508be3b28ffc8303167422c8e15087242743b387ca82571d7c8d6814108da1f5c1cc85de8253108c384408780f21c64043812900f20e8452d412989e6108c03c8129179642045e6412989e6021c7f587ff203e08bc27980871fd61ffc80f80790e3204a445985cc825303e497f910f023219c41ff80eb08a61bec1b2871e81d736c41768512810f167427980790f1e125490384de80f3021c41380790b7e1a5c257817d032e0c348444079992e01e404381290ffe008407541298b3a467c2e640eb810e13cc7f590b90b9502761a193cc810f021c385809d00f216fc2e6818109e5027637b80878caa03ac20f84af21121a5c2df85cd025213cc0e5923d013a0b9497d80a3010e01d4744409d813a089c46641298caa12bc84486970b7e17340e580790982060c37c80df0b7a23ca03ccc970b7e17342118a5109be04a47f587ff20f6297413480791a7d04a6453833109e501e63ff907b0b9e01e447e90c722ee297203cd23d0b9e09a414f84f308ba193440190bf0ffe41ec25788a722ee195452e8695086e04ac094806b01be095c1628a030342098403c820301460cfc433429f8512280a134c8a703960b2413488fc850704d416141a383463a62140c48907120c3a13dc38117c509e61fa80a2847f0fbc0514197847e13840cb84f30846172c413916709ba23f211fc4e1032e08fc279827511fa0a0c47e8423059e2ada11fc27909e6065c37b823e84f3065c13ac41d09b908fe47e84e106ae08ee16793dc845f429447e42239d764e8c76e40c99db23ae40648e84840b081406680cf1d4d081671480cb1c61080e180829d231d07d6381805083c712042ef41df820e095a0dfc1bf1ea200fc85c90430cbe13c41df87f2839b082c39941bfa1721d4a0dec3a726d1068e7e6834d1f85061e1d4904282df3af47158ebf06ee21a20b2d1ad0f3505861f480a282bb07a4044413788be27cc20c40e580ae00f404040d9855e27a205bce3b019a3b0a056c16f07ba17ac0f082e10686424c17a8489042a0afc30c819c814f02d40b2408983fe140407280a7025a16043a487030816160c044850509ee13f41f380ad005602bc9c48080815b12ec25f8c290f160b9427140a783fe140427b84fd025a103c1f3850509de029c0a88161015a073405b81ff014e055c0b0850109ee13f4096840f02a202bc39f83e70b02160c072816b07f6336205bc0ad025a160c2c081ff014e022405780e50976075420581bc815b13f404480a703fe055c28084f7025a103c1f3858301ca088c17280430159029e0ff850109ee13f4096840f07ce160c07281a30946057405380ad900e1ab2053c1a303fe02bc0ae873f026e07fc0d1815d094613dc28084fd025a0f9c28280890b02039405b80a7042a1dea053c1ff034604b40ae84a309ee140427e83e7015e13bc44084a90e7e103c044858301ca164c05683fb02d6029c06c905c814f061c45f8efd1e2a3d540538f06815b3d2c3f988590d0202b4838822d0d6d068e0ff80af025a02242c0858301ca068c0ef84bb0056102c0de81be83bf04b42c081ff034602bc2808183079604ea0e6c0170816222425e9066834707fc057873f0a0213dc27e812d081e0f9c282858301ca0cec2438481028e05ac0e681a307f61c6433680e70d5907360ff80af011203940e681bd879206f410f41cd811203940dfc223037b010c17241a3815e05ac0de408983fe02d40ff80e50e7e02bc0d1850103fe0224876808c8113077c27781ff025a022428284fd09ee140422482590b02160c07281cd037e005c205802b097a22220dfc0af079205340ae80a50b2606a410281bf09761c6460a41bf829a05740158b2f1a6238042ae81bf0a3a37b20e6c1ff015e022407290ed079206a47888f491df23c0c0e880a6811304b4281812d03fe0eb40728c29039a078c11081f5018a0fe4338808883eb14041a741e383fe02bc39f8090839b14040ff812d0a0a02bc39f84ef039a0eb427e84f70892160c072840b0e0605ac1fd817d03c606c410f82c7045a002e1cf87bf0f06002c3ba41e3955e1e145618aa925f2280a0e6c12d03fe0eb428284fd09ee13bc280844901ca02942c981df0e7e02bc115822710660734048878f0b3a1a5424d84df028a078c205840108f623ac3e841e38a0207fc09681df05de30a43f884f709de15c4338924083bf140c09641cd815e068e04882208337077c0ee8521039e397206cc68101b105de7a386031e91040e16482d50f0503860cf809081bb0abc50240ad89e6173450181810f09025e34d82c281272094084406f8e22197425a84cb0be6192c31f406186e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3fe86b10efe004c1cf883f21b5009e0168f450116456400a840701c202d466b8f2305da1ff4411849310321ffc04386ad1d9a3d443c180271e821e041c887af1b4e0ac2043c08b002a02d4203818d22b23c8c17687fd10462064405874701521b1c05280b9011a03447918087073e048c772869b020e0cca046c08d271215ca016c02d002a03860f78f10805b00542c7855305f600b47818015015208642a586ad01c230b2016c5790059022e04580b7038a076c77f408b822a02dc0458e3d0386390a045c0ef016e022c0ad86170c2201440dd8573044106ee04580ef0c2e01440d68611016e08849c4808c81df03bc0e781c703763bd20e7c0ef038e02dc77f41c7816e070c0e78ef082b702dc46940c1862e3f0205bc08b016e071c01e80c103ea056c10a81d1051618ea0e8c33d1861056e14a81d102b60a5c66740c18a8e00f4618818f03de3b3c10481e7085a03020fac08b016e071c28c81d1052611920e8c3ff0a8e30c4292818f046e08d41368273087e0a840e592ec838f071c10582150e02076c2378e3f052e391a0e3c08b0d5a045430e9250827300e408c8080816f022c2a380b7025a147c0c78139038e1ab404481e11862074411b829283a33c2c0e78ef2838f022c05b812d0a3e151c0c7821526920a54044827304fa078209cc08b016e04b430c81158456001a05bc0150136022c10580af016e024461840b7816e07440e78e428117298c045858f002903be0f780148117298c07781dd056e00f40e38eff00b6331c664833f0c0e142c0408085027213b427c85350a960cd47948119022a3754151808b0aae3c2a09cc0ef03ba298c15b81c71dfe016c01e808121aa06e2077c34d14c606b479281db03863934782805b007a07d40dc8081023204e412080ef1e3a009414d81e71e2507d601e84f909da016c66e8cdf035a020419a8119022a0a8c0fa433f9e4e07747a642fb85f60d2a149c295042a0d040d9833f053611ac223834d03b61c8c1a48293080d0d3623581dd07290d0614a821506820d34223829b1d890d361a0834d019a1c8a1a6cc31069a4dbc1ca434d83ba3c2c14d846a869718840034349819613121a0c295042a3b1c0668e4118623c740ee8f16867f3b1c0668015067a30b4720433d831e06c41a741e388e6078a199c0e900f10cc6132800685ab07b416a432f830607ea196c4770e6d06fe16e81bf01450c6633c84bf0b310a0e1c1805481d712648e8405d89820034023805d00ae005c1ff80f9062e120c0cc822d01d6001c2b592c70631094e23a8199026a1802058c283016103ee07d825283f3116c36d831503f10cae18b8bb708a50ca608a885c864f19b460181cb04cd0526003826502910c96257818306750c8e0c181428203154c08043218bda001a18ec84507bd0c66381807d062e30d42ee82ed1b390c3e88c8006861b03e42b58147016a12b41ff842304d61ef43f784510cd619bc0cf81a10276103c16180a705ee01f2184c0b5006d0ace07c8119027619c40f583ff08a6070418483bf0c921ba407282b305f2140c310430984ca158c1a4414985a6044642282dc817b43b405e85a50292079c2f8939f02210b5607282dc85a3154c16e42538952177a11dc22d000d065e202809282e32114051410186260b3203cc0a31b6e0b6a02ac84507b5001e03c823b0f1e015427984e1000e23f408082530b99001e003823b032e1f442fd84e1028a015427980790f1e12544139317061a122434f85cd08ba04347ef87ff1006407c3e7817101720f8404e8785066e211483c855305a1065e270814500aa13cc03c823b0f1e12540038ab31106128416382d50b9e173447e8197241d040602a84f309c208ec0cb91670202172a11dc05509e601e42708309061e08ec47e430f80aa138427982cb061a18a42e6430989c20b2c184430d80aa001c0cb893c86130154184819707410c2602a84f309c22ce42e64163829a058a023c481008d037606e8782805b181c01640d981b21d520c5c4db065100be20f802e82bf18bc0af4187892e062a082c045030d00460088104810b0d2c042430586960ff217fc34b06590bde1a5833285eb0d2c19740a386ea028a16ec36f01450b6e1b880a285b30c9405142d387d6028a164c36701450b161b480a2857f0c7405142b58642028a159c36301450a7e1af80a285030d74051426986b6028a132c56f0145094619180a2845f0c9c05141ed8ace028a0e5c365014506062b680a2827b0dac051412986da028a03ec07d014501fe03f80a281d30d0405140e5867e028a03dc2d909d100ce019807a818306b4132408784d604f202ac043000f06040e580e5000e021c0be85cd0252128c25d822f0932015447e80c107de03a431c884681d3116420682510ece1f9a060c129010e001c0e5822f01ca05f42e6805511fa028c03a849905a6043420684a3097602d40f68269050218e41df90d1102e14fc83e84cf018203a404184e7090e0c44540428182fa173424c884684d302d424581fb0ad6133c06f850921a107b624c810d08b210340f6848b0ad6037c09389510ea218e42b0825083db02d420683bb14e2164c29f863903d908be03c9337000d072e652800681cb039456280e500f2072c56141f98a760d620e5c08702fa17340c0800701ca2aa446588cf0ece086c70a82af25f2) (ReplayFast.packedGroup 6 0x10142478b2e808303e40c140318afe3f62015c4a901f6060c300401d8336004416482c5001600c40f481e7003a16e401580410a52268c0de800d041e064406382d30b86023c0fe89290b8a105a020c00b00220b24018802b041616e41e9820f042600740f3819b040e038490d804106a2026416983ff018e013c05081d504ad028622186f503fa376c69484691bbd010600e800b040e041427885b924360044018819104d211fc24282070fe60bbc976402b801616e400e803103ce06440cd8011058a01040de9043040e03541fd80a102b6083410886150bd619dc395925103fa4a6c6f5802a82b700c400585b9003a00440cd8041208614b427881e7032209a4162815b041219dc3f983ff04de093a0adc00b00220b14018819b003a16e402081bd040e410c29680d507f6056c0fe86ef0199056e0c883cc81ab002c00e8011033600c42dc8041037a410c29682c904d20b4c06a83e101c212240ad824101310356008801d001616e40cd80310082410c29681bd040e0b2416282110bf607f4066815701aa060a066ce47019a3b2a020c269058a011411782070e66086430d83fb07c208442fd81fd0409007600882bf003a0fec00582c5033600c40f481e704a20b6413981910952051c02085df0e3a4dca020c011058a0b2400582bf003a0fec003819b006207a40f3825105b209cc0c882691346010410780c503e607f4081831900350106008800b058a066c01881e903ce094416c82bf04e6064400e83fb028e12a49b9871d0676060c0058011058a12a40cd803103d2079c12882bf04e6064400e83fb04d20f8424493730e3a085a00ec011057e0b64128803103360b2413482c500160b4c2ff81e903ce09cc0c8801d040e186c0e6819d0e66083c0fe81ce803b01040f4819102be078400e83f30aa1007625481e703d231e41ff801c82bf193c9b94041934603840f4816900821b840af937282d311fc0f381e90322082c0b486350c66065a0b4c1e10cde1542020c47f080a07a40c88225008207840da833502d20ca40c1404188fe18d434c863300824052139c1910422084c1c682730c1e18542f586e9040e49440fe814d02ae37ac31a89bc84e70fec2fc85fb03c207f410282730c5e4dca139c4bd080a07541194261825a15740ff4217842e04ea120c7190dca1a1a10cc48b08ee490c08285de8063002c0ff803102590856081801a839b07340ff419b80220b24162817f8016066a0b5c40524860662056c2070a52085486282fe802308641208011001608d417f84a5040d00460088241186a08640568a6502fe02a411d84f5008a17b40a38a6503060aa20a3c48b028e05aa0bfc0110482002c1038529006e012419140ad895200441208c350432002c296823b006e05fc3f685af03fe04fc281861b0e6602b4107820b125233940fe4241801616e210cc011001616e418d4011843214a411d83a7006e0bfc008803f001e003400582410f6642e442b4241899e1cca11dc045061108d602280b505e9086600585b9040e011401b82f50a5a360a10ac037008a215a07ac5e50616001a00bc01701ea0b0a0fac2e50a7a081208fc2d3000d002e00582608097257c376400b83ea085400580b5047e107c24f82f105fa106c0ad400b83ea0854025811f031a086411a823b0efa010c3c18865000e07f43ba800b0436211461f423b83ea219408a423783da078211ac23f10ca001c3ab85d30d2605144368c5518b61f043a690ed08f60a0a10cc86504750856298804b05ee196c298804b05ee360c0fac0b5002a047c0c141d38d0e074c34541db8d0e0a04229411f80960634256811f03b601f40f7c0b501f20b0a0edc53100961e5c17b413186a610ac1ac411f81f2026e97f830c80f309e4003405981f24bfa020c1ef023e035c2258445032201640ab8041013607541888025016a359c03282250bd64a6c083924300f230d40094079889e01e4309806080b3076c474803b00b204c404041ef823e122c05088650b62076e0978182823f035c0c8811f03b60e2c2f6822500ca0b9c381832e83b7113c93141d197d23aea0d1c1a30599073e75d8f711f7a4b047db41c7809213b42a8834701ca042417b41bb80fe06ea0e2c37b072e20ac3ec8337106e4db405140878e26021a0e1c11f000d06ee03e8024830b118c38241778816120c24385ef004905b630c85470541056e23b8489231d048e108812c81df20c4853879a810f09e413286270c4a15fc2f382f90d06426c04383f281d3039405140e1868a187c003409587f6004a046c5ed02d9021e29482dc805b04b41d881fe804f03a418b80a28027022c00a80b5004e0294016881f002500b620382ed1e45009e013802d010e0234096808b080e3be47a382e9055e145c79d92450eda1cb42cd857504223d22046c08b22b2208c0138015016a1ff440c880b0e8e021c003802d025a02940468ecd01a2084c7a4820b012a3c0a046c0b90f0602fc18e87be810f009c016812d011608b40bb821304223b3479d8783017e07f42fd87be805b022c00a80b5004e45640528593134600b4003822d10461ff440c84931df23c4440087d90b5a0e6c1be837f0f6d00b60458015004e00b4018c4230ab900b677c8f4b1e82185c30681850a3a3d140188f48804f00542c78f47031a022c00a8027014a101c79182ed016a)) (q (ReplayFast.packedGroup 6 0x5426790e4806b092c2738507000a12ec432823f082e00be91f82a0800b01a41358035000a00bc00780f70083067c0264035800a00bc01a811719c500d625681ee805f12b403e807f04d602c2002c06902f60104182806904d60014256800f07060ef4273826b0a0e0b8407c856b0332026c25e8267008e0d0c07e839d0a7d001602084ad001e0c141c183bd083e001401a83d7017201a4003822b070603b420f856b028207f406e8175203e1ffc954802e806b12b40078041060a0e0c1de841f006a001c03881d1045607f2038c4ad001e01041828383077a107c01a806909ce0b9404e841d081e19d4150868880d3060c00a4041801e13fc38a8041014d0196339839508d611c428a80e280c71e0c4118b39073d012623a8483076d00be55f82af104500ae01583b8805b1b0c27f802b8016081a014c019007e035417b4023895a02d428382ba803b31ec0658c468023010c4f0400d801e002c0068017002200fc0508ce480230ffc0058017001a1fc4007801705f600ac008800b031e016c00e84f90366008c968802903fe08c438140298046016c968818f0051007600780110056002c0ae818f07e600b402d81e103721024229801d01060c42016c44f08820caa015c01702fe0032014c9a30546035c01540238016102c20282a304c100760078011006e002c0ae818f03c2102400b844b089e11440328067014609dc09c811b03fe008c2d240178052003c008800b02ba01242488017080a102417b8236802f002c006800f002200a4024806900e222fc3408bef02ba12441f9802d03ce005c17b8a730126018a00bc00f002200a4024849100160574038800d002e01a445f868103da099415f802f0e32032400e4071801e00440068029009201a4005815d09220fcc01681e7027a4a7c202807103c231240608317084e48fa038c4f90e7a0a82034c00b02ba124401681e7001e151c10581e100c6016c09e929f004a3f0407886472099018e05a86a8809300a40078011001a002c0ae8f51208600dc20281ed0092063c1f981e10c8e063c0058beb03b61cfc2b44049801e00340058f6280530034007800b007e01240508029117d005e00780110016057400b917900c60114024820700d20ad404385c280d301a4056849d05fd01a60148b1680c7003c005815d0022005c1f980430976018c01b82f7005a21940d38b17080a079c1508681247e15a418890bd00d204bc412924680c7003c8bc800b02ba004400b81ed010e0784038904310ae1a94323806280e30a04005815d001e0044006801707e612ec0f681e10812114c01681e70ad23d8a034c2250442079c18882e480c7055c85e4017832606443e18260801b002c0ae800f002201a406d828f043e079c00b82fb134600341f98229097e00743bd81c70e190036112828f0022108c0fe8071001a015c03182f7014501c600a80710afa0552038c03f245604d4015401780160574007801101b60a3c00b80b523ba08ec00781ed011e08cc0f0402b91020b0a00bc06901b6087c0f38225051e003c008800b02ba03a4140807109520b6400b802507e6017c2029017104a12040154071801e0a04008800b040e01c4802915d018e017c1f981ed03ee03d61ff845280e3003c00881e303320cb41ec807081d3002c103806901b6087c0f38225001e004421182ff01d213fc2a282a081d30bfc17b915d15b5036e03484230193002c13081e7001e00440ae80db0192011405a904281b7002c1308191001e004401f929f1102410c17d8229016a218c27f80db01c312ec1f98317012d036e17d803f002203d41f98719008e12fc37083ae81ab0fcc2eb40c9801e002c10381ff1346083c3544069801e004400580a100d20824064874900160574104802d001e0284130840503fe063c39f8881054a042438180e1049a0e7406d83ff06690326005800f014201a41048261002200b401b81ff02ba1cfc04791a30192151c07440c9880a063c0f080c90c5a06c41e880668193063c08487030372046c136860a8143011401f808983fe082c354406980d2063c00780110016220404481ff04160284161805b0d51028600581ff0416003c00a80c9026a31d2044c00f0112023e0ab80128113003c00980b5001e00448d19043080a08ec0c7800b02ba12e42a7854d0a8e03a417d8c7513461094133408383ce00b2034c06903660852034c2c7031e003c008800b02ba07f400ec2e10ca50046294852305f5003e00882c9003a09e4003800f00d2133c3dd800b001e048c362801d00d2133c266819b0106004425d8269058a081c0d6812d008a084c33b80cd020607f400d80a1063101a6034800f0022007413c800702c208fc25d82c90016128c26a815d040e0d1412e804502ae053404480430a6e4042044c6610e5501a6008801d081611140078279000e0b2413482c50016081c0d68345025a1c0c109820d00d1003e00e8043011e06f4007801d011200440b0800d018e08fc8028143099e03ec1648269058a002c25d80d504460b94137824c81ab075c0fe408f803a004411f852904f2023c0f490b90b85023e00581ff0113004400e823f01f6128c294816104f212ec005855d134602a406a928d0112023c2e2815114e503ee29484050aba05aa070d1a30bbd03562ae8157029a058c53986bb165d028608e92ec811f) (q (ReplayFast.packedGroup 6 0x14211826b0022028401380f907fe046433892ff21da07ac02e80450e06066438684530eee00d405680090d5e032427b802f17ca039420b8c3504863d8c04f80dd00dd0116876869104fa00d61ff870303320cd406540278022009c39480e9006a4a44264801101d214ac050878d1fce218439891e0807703e48698329028500d621180050022009c074852b01421e3434787d509361ca43cc8403028a20a401a801d0f5602fc365827f0eb205e201ac00500221e64074852b10261f5401a81870f5500d63b387e70e3618e486883bf0a7e43b4028808c803b047c00e40278076009c68786671fd61ffc83d8035104203a42ea90c70cd20464338827d0cf612c40654035800a00ec3fa80271a1e199c7f588030f9e200435987ff20f6124c41082c7014203a433285d5107a0b9434793c10ce2173c07c90ed027601ac0fc804501ee00d40f381ba806b03e42db8749007a1c0c0238252804f00143fa8493004e00343da85cf006a0dec3ae92a122ea175201dc03b000a0284074802b240e201201dc1450926206490387ff1006407c87787cf23c24dec07487c91022009c0a481191a1e1e9c0fc895715c500ae002849509261e1a011c0050022008c01587550ba61d2c5ff876e805700440c1802b007501160138148807700440458998805700440c180230056022c218899e805700440c1808b12e9009e190800c80470c3c008818300e2008c06c85da80470014038809b0046174c3b788f10e99008e038830f0022060c04585db055e2672008c4a300fe05f40e1802301aa009c0088027004603540e1802b00862932015c04300460354013802b00be01e403a81c311661d6c85f842302a62ee439a8b3a80570014013802301aa070c0218ba2804f009c01180d5008600a61138a06804f01e419c8023017e009c97e87e50ec21182013c0050046035403c817d0086017c4ee881d0c7a0a1436e4023800a01e40be81c300461fd43fd876f0672117c58985530086017c402910f02261fa2011c07902fa128c0e180230f6a1f0403a810d0086017c3e484230fa6125c18a813701be028439a879102561ec2011c07900462b7421181870ccd008e0be87e50ec2009c011827110d9008e3f087cf00f20ce40be8022804f1f843e78079067205f440d80238ba6117c03a86bf26964bdc333401d800a046442284bd066205240b88671077e00fc80a918a802f001402282f5006e14b485e4009827e032a003c0630ef90016073817d016a005c00280070016002406980cf02dd002641f8007016a001400583b909ce005c00482cc800f00140738023097602d40828191000e00ec006803f108200ac27383f3008e15ac014829f003a046c0bb8a0c803b00ec01480e7000a02d4082800d0056139c0c8802307e6210425d8017003a009a014c0e7000a00ec003803f016a00ac273802300523f0201dc0e7016a001424f800707ee00ec08283b909ce01240f3819100460382003c007016a005c0028115001a0b34084808910d608b41cf4115816a001442086a8801300140738023097602d4024800907ed041605a81fe81cf02d40028105095a039c0c1812303f60edc00588411d69039e08280b5000a0454005800d1082039a08ac105095a02d400b800503460fdc1db813503f5041600381150032041408e82e3061a048e00680b5000a060c25681fb076d041608a8007003219b405a8123020a01a2091c0b5000a00343dc86f4820b001c08a801904d617dc2f8801705f2041208ec6e70031046e0c28024801300ec00480808213001486e40e79d82001431540178212147c2568005016a008c09f83f3002e07fc00583b50fd601243dc83b707ee42ec23e811d01ce18da00bc123000a12b405a811b076e005c10986a88247001425680b502360edc18981090b26001c2a9806b027a04c43e788390c12173c006411b8212147c05a813f000a008c1f9848308fa0e1c1c1832d02360476004869a823702d400280e70d51001e00280b5000d045620f8109800a02d40154005816a0012016c5ff109d001e0168006820b17fc0e941038bfe0c6a029c5ff00a502f62ff80bc811b023400340fd8bfe0fea04ac5ff012902662ff809881ef0acc00340f18bfe215a076c303000d03a60d5800681c717fc10e40db8bfe0a1a06bc5ff0e110356153800681971b6400340c78bfe188a058c5ff165d02b63748006814f17fc83340a38bfe4e3a050c25f000d026e9758006812f4c6400340938bfe494a047c5ff0745021e6f78006810717fc808407fa2f6001a038c6ff000d017e389800680a31874003404d8c36001a01ac5eb000d00be2b18006803f129400340198bfe1c62004c01907e60c5a002c005047e05f441f800510ca001c0be83e5047e007c0178035022a002403a8975073e265c9f28043133d00261c780431cbe38b40048e6d041e07f449440358e6600be00284cf0029007e0078035014e141c27380050332007c00a84cf031a08fc43284bb095a010c1f9804d02da00bc02f8043031a067c04b90d100a1017e0c68243033e025c0f8805180be07d2026c00f006a029c28384e7031a0fcc0028015099e1a2201ac005002a133c007803503ca0e140268525031a0fcc1258684809b00d40288015000a133c432800704b60d1201ac24b000a0054267804d006a110c342404d800a) (ReplayFast.packedGroup 6 0x7c22e928510021acc425803080b70044090910f049100e60088e5300e633ac090881f048e4bb41778014802f005c0588012802f043425e84a309a600e400b80df0789005e22f8143002e320470a876708721f2c04f877e8073006c03a810d0242103424b83150e1e04dc03f80df19a6050c01c889f0181013e0b091588003409c000801b102620840c48e5480031b4400a8655024200040a887250b1e095a000d027064a03cc0c58013001e409c05880ad0caa12bc00080c509121a6404e8203053a06840c085328003062c02785950caa136c25786a321120d4402d825901220694000853505621eb43b9879f035e022c1468efe80b7268c28283ff05ca14f414a938d0472025c27c80c50136016c066401b804e006a064c26b007500c6343868b0cda004200dc02b003500760189211003902be17180b9015d031e22b801f062a1a4c07540bf8296056403440bd82c206da05dc0390d9d0136294804d006a06da016c845015900260168008800b001407d40b7838a002205ad0df001100de002803681630014081800880a700240028052815f02f400440ad8012001407e40958012001404a40a9800a0bfa04cc0990011029e00281be8147002400280f08143001437e8008813f1554004409b81c6002204bc0052649024e004800501b5023e06b8008811b053c00440898ab20022043c8d70011020e0048005018d01fe002819480f3001441a800880e3167c004406f801200140584069801200140534065800a4012031c3cf0011017e00280a30011017677d800880a300240028092809b023c004404981060022022cd43001100d60048005189d00be0029242805708ac0044027845a0022011c5d10011007e2cb8008803b00143908008803700143fe40198c120022008c0190013007c0028009003a117400d8639004e1dc4011802b0cce1fd436d81210022060c009811f0f6a0dec93c880109661a4c6d782990116018a015c01d0012117401392790ffe407c09080110306008c59c814504e21a4c16393150b2a02e405d802b01de1f4c87683210b4900ae00d8639003a009c24a800908ba49e440086b30d5612cc2f4876b0a2a15dc1c8827a804f002409080110306007400d86390046009c40c801f0ffe004c80f80a10f121b6c08f804c804f001401180a10f0d007e32d801a803b0024011801110460484013401b800a0074004801b00460044411807326e61e643ea8121030600d441f870e803b006c0118011003e0074295401f801204840388049107e0014011801100364dcc3cc87d5062a0024411807301421e3435a801f05fe3a3a00ec0110036008c264882300124dcc16b87988037007400d81de803b006c050802f008a0024011845d005644a4401825701be017a00dc005014200bc022800900ea008c015800b24f6006c89f831f021e01743f4401b800a002422e8023014200ac8948803005e0114005927b00be037c028807501a642fc3e788010ac2172400d84c70efa1dfc18a890d003a1c6a00dc005004600242e4807500361e6c38d81dd12d5017e002800900ea42fc22e80230fbe049c092810f0b92017618a879a80a300bc0048121107d01160288009005e01d40088121107e060c02280ed07650146004802f00ea0044011845d014200ac894880b0e8e048404d809700a2021c0c180b70efa20fc07640518012048400880b901a202940c18548805f0124017404d8046002433282710f210126336807106621a0a017c03500460284015802f1022481c334402f8142002422e8023005644a43ff907b218e00ba022c0a100461d14004845d005644a43ff901f233a199201ac331077d00be0028023001220144a787748053068429940238142108c0028009024200440c1802908ba254c89487ff203e008c04588b3140900a60118011044e2afa011c023001244cc01482af00e2002409080110306176a014c023044e00241428011055e1a4c8288ac08047008c00d800902420044013c1830115008e157800509b2008c013800908b24eb44008561105a43b4090801110aa060c2ed801500261c0c19e800f00a2013c0324027844e00240908011004e060c39740278022231c338800900e22b0401380af015202440f886451401009e0088009024201a2011c009024200440c1846b05122ad400481210022060c2ed807108d60a24009800f0ce60bac18388c309d62aea00ec69d009a1a9c74640098046002400e80e901f2009c0088643000a108c26c80110052089c5604029855e1d9c3d4884d07850076008801d0142295a00ec00501d203e40138011028a02845d78bd508462b243b38bf30d2a2f1c5a187cb0fce1b2c33892ff177a01ac00e83150e3623640984009804603a40028023005e002401384230052059c15e40298046009c004802f092a00a440c87ff1002407c3d286b3028a0b2c1ab900f055e1a4c1489094805f00a4004802701f200bc21180a11032200c3e787ff21de407c24981450596481c807937b254e2d2c5e18bcf085e4bfc00e806b229100be2118005001200bc90482bc805f00140508bb48053009c00488f10846001416782bc801300140748423001200bc01a8029057a292c9678a1c8053002401388190052089c00d40298ffe41ec01780e9004e35ac0144035801203a429e402f8142009c1138a048013)))) (q (q (ReplayFast.packedGroup 6 0x464b84230f12007c24986930f464eb440086b30d5618e43ff901f0cda010c29f8003002a005e17184b0802b108c3d18001192e19b40218667000605140579314800300040158774802302c4016400991e2006a000c01b0da20084000817d001200541728539004612f40148011002e3ec46f4801f003a3eec31c8019242202fc87280348053000410084af000209ac017800f006219fc33e866f0cd6170414e8028806300bc00080092326060413584af02fa1a040f682030602102400682c10e7100be00d802100021b44534802f092e09ac25780090046211425e80150a720b946eb80a70d0219fc0f6818104060bcc7c9826700ce00c411e81c91f09008e00d8001002a14e436882e502fa02b47d8801114d200bc24b802300650056000800902fa1b4408c8671002a00448878037001a382422981cb00b100de70380f9006b04a409d4015803600040048a69005e125c0118033108a0052011c01b000205f403880230e5100ce000817d0f56481c3da4015895e1b440008009006619c408c841d1692005407a84090caa080a019c17d03da0efc8878655002100260008009023200cc2548d0f01fe161c01b4033803600040178497005600c6000817d1046481c3c1400980361b44000817d01620b9429c8fb1002229a401783151f5a08d40044001800200c42e981450ab61a540318c5b0ece1f043a687cb0ce200cc4308731055605cc05c810b085e10ec01a809f073d00d60b0884309060152019c01b000200c42ad85d300c61f040a28695096e1b5436b843d0866173c0b987590066058405e917906f2171c3ab4033887200042e987670fce1f2c0a2869518b61d3401984230f4500ce00d871b0a762022018c01b00021d5424992070ba5008600080c900421d543e285d28043006c064800100621e8c34a855b204e1d5c0508021018e076431c87cd10b6163436a83bf0872154c4044031820e032400085d30f8a1d54352800f190100be0be87990f8a199a011c01b09260dec022402180021d5c027805b0f81007600d868f0936007c3558245109a13248b587288033006c347849b003e1a2c34486390cc6398c35540178f1a1994059880e802b129c3288350801b02c442180ac8013002c0548529040d0006004812103060002004c017024220fc010801500a2164c00b8001094612ec368800d099e05841628129001200bc00e8019007e1ed200cc01b0d1e126c00b806b0046406c7e3802b011e1d3c426878308b21aac08690c2801b005401084a30da213440068033030219fc340805f006a160c0db803100321e440118e008063006c01086d1002a00340198181006a017c2c181b70aa60234018400d80a20134004800c8067005400280390b260444019803f80361a3c24d80890ece2b2442682b90f610016220800505b900e60108665002e0484368889f0071005600a801d8042007201cc4a309761b3c424803f0222020a00ec02b0ef9006600b84bb0242006200ac01b0002007426780170976048400f8dfd002a19fc3408019905e1b3a00ac01b00020074267801f1bf600cc00a80390b9e003400c8fbe8073086c01940158066000400e84cf002e04844228111062600fc02085cf0072006c347849b003e0e5c00a87db0da6214c33191388083006c422801f1bf6126c1ec837900f500e61bc922b07b500ce0158782803b006c00b8021094612ec3688cbd02c204a400e866500f21ed424d868f1c3e38847ea837b00460f1c02e814104c6012200eccbd02c2008401c801b002e32f41628161003e387c7e280198036126c044876700f60e4c04340178002006403a8c230036000400c80750042128c25d84d100a630740078e8f003a0c5400f8e9d005e1e4c0618017242201a401a814d0082051a00bc01b000212ec251802109a2006403a800f003a007c74e802f1d1e0c5460e845f002e043406f80bf024e4ab43a7867102c900be2d0814b00dd007600d8c1d1d1e0c543c485a124f6195c0ab80bf0dd5006600c8001099e00bc0b0801d006300ac3df402f803205840174019804200645f6877c805f008401c80168033006c01084a309a2007c018801900fe06a200cc84509860b6c0c08681009a002c7498fd11eea3e54036851b00663bbc211802e802f0084000866500f21a3c00b801900621ed442282db009a1e0c0398e928063006c24d8023016e04040464019899e058400e87b4802f01e4332845f00ea006c2118667062a03ac31c801701a608f47498e8b00ca095200bc4cf001e3a3a00ac01b10b6217c3ec883b072e006418982d08003005c018800100b61ed400a80a50ece021e00d810d0d1e126c00f874f0fae21341cd86ab062618e468687d308b21054093807f80e61efa02dc01b0d1e126c1bd80870fae02d4052801480030004332803981121e42018c0170129007600d868f0936007c1bd808d010e154c3eb884d072e1aac18986392136018200bc01700361b4400086650d1e0074027807500f2108c3338315018e076431c87cd10b61afc09884390aa645a41df8538803b006c332849b00f21ca422e928510021acc355801b0c72004425e8013001e3d0c93d8667062a211401c81290d15005e00d84bd00021b4400b804f108a004400980390252016c00f868f1ea600c43688011003a1a2405c8671055a1322018c01b0936) (ReplayFast.packedGroup 3 0x6c0018feb1002158422a8493000219b425f827501f207ac0048015001605743ca8257101a4e341ce80e504cd002e0048015026603e40008c970126000c3368043097e067c0058047003201f400f800d0039007e205870304a50076000866d01f207ac0cf8015097e010c0018009192e024c005801905aa0b7c0998feb0ffe0c9c42186490096257c04c802b058e1e0c9d887be8033006c18a80b1010a37b40e04015803603e40008c97012609d40018feb0ffe407c021873b027643dc3f78117033e002c01280c3015a0b6c0c380770ed227f2004c001192e024c01d40038846000400182750cce00243cd40038036)) (q (ReplayFast.packedGroup 2 0xc01e81a10d9e020422084090906015c055800583060252001c009107e1cfc0ae8001192e024c021800b08ea11042058483090e16cc01280570006017c00288510159000e00d80031fd620042b084550926000433682070f2a005c9c6400b8012000464b8093097e19b418b873f0d3607ac05d80a28013) (q (ReplayFast.packedGroup 1 0x208a001c0030012000464b80930086060c002808b002617ec00880b1001e01840f6818105be104c00382c70131000e0048001192e024c3368043097e) (ReplayFast.packedGroup 0 0x4e000402180030056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32514 : (runProg 6 (evenMask 217) (s32514,get4 s32514 0) p32514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h29 h40 h64 h78 h79 h84 h87 h90 h92 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),(R (R Z5203 u79 79) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2102,Z6002,Z2102,Z2102⟩,⟨Z2841,(R Z6662 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4108,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1411 u92 92),(R Z5359 u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2321 109),Z6152,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3089 124),(R Z6855 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u90 Z501 90),Z4508,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5492 u22 22),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u113 Z2517 113),Z6318,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3296 124),(R Z7311 u16 16),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z822,(R Z4930 u79 79),Z822,Z822⟩,⟨Z1913,Z5785,Z1913,Z1913⟩,⟨(R u113 Z2712 113),Z6514,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3522,Z7534,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5253 u79 79),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2203 u108 108),(R Z6028 u64 64),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2889 u88 88),(R Z6698 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4232 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1477 29),(R Z5389 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6200,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3153 u93 93),(R Z6883 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z565,Z4586,Z565,Z565⟩,⟨Z1770,Z5667,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z6362 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,(R (R Z7354 u16 16) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u90 Z927 90),(R Z4954 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1973,Z5816,Z1973,Z1973⟩,⟨(R Z2760 u22 22),(R Z6550 u92 92),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3585,(R Z7784 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1341 90),(R Z5283 u79 79),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2232 107),Z6072,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2971 u26 26),(R Z6768 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z318,(R Z4288 u84 84),Z318,Z318⟩,⟨(R u90 Z1563 90),(R Z5411 u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨Z2435,(R Z6244 u16 16),Z2435,Z2435⟩,⟨Z3199,(R (R Z7026 u40 40) u64 64),Z3199,Z3199⟩⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨(R u107 Z1819 107),Z5698,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6394,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3380,(R (R Z7377 u16 16) u40 40),Z3380,Z3380⟩⟩,⟨⟨Z993,Z5001,Z993,Z993⟩,⟨Z1996,Z5849,Z1996,Z1996⟩,⟨Z2780,Z6582,Z2780,Z2780⟩,⟨Z3633,(R Z7820 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,(R (R Z5315 u22 22) u84 84),Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z6114,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2991 90),(R Z6796 u92 92),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z463,(R Z4336 u22 22),Z463,Z463⟩,⟨(R u87 Z1607 87),(R Z5467 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2494 49),(R Z6278 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3241,(R (R Z7162 u40 40) u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u78 Z715 78),Z4696,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1869,Z5764,Z1869,Z1869⟩,⟨(R Z2654 u60 60),Z6434,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3467,(R Z7444 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z1009,Z5041,Z1009,Z1009⟩,⟨Z2048,Z5962,Z2048,Z2048⟩,⟨(R u87 Z2817 87),Z6616,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1185 87),(R (R Z5210 u22 22) u79 79),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6008 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6672 u40 40) u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4191 u79 79) u84 84),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1430,(R Z5374 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2325 109),Z6162,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6862 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u90 Z505 90),Z4556,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5497 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R Z6328 u40 40),Z2522,Z2522⟩,⟨(R u124 Z3301 124),(R Z7321 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4935 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1930 109),Z5796,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6524,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3546,(R Z7599 u40 40),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1219 24),(R Z5268 u79 79),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u43 Z2210 43),(R Z6040 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2893,Z6723,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z281 78),(R Z4240 u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1490 29),(R Z5393 u84 84),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6212 u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3177,(R Z6895 u40 40),Z3177,Z3177⟩⟩,⟨⟨(R Z588 u16 16),Z4600,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1774,Z5673,Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z6370,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,(R (R Z7359 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z958 u23 23),(R Z4959 u22 22),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1982,Z5826,Z1982,Z1982⟩,⟨Z2768,(R Z6558 u92 92),Z2768,Z2768⟩,⟨Z3595,(R Z7793 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1351 90),(R Z5288 u79 79),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2236 107),(R Z6080 u40 40),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z6772 u16 16),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4296 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1573 29),(R Z5444 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6256 u16 16) u92 92),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3207,(R Z7059 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4648,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1833,Z5704,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6406,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3412,(R (R Z7385 u16 16) u40 40),Z3412,Z3412⟩⟩,⟨⟨Z997,Z5015,Z997,Z997⟩,⟨(R Z2018 u40 40),Z5856,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2784,Z6592,Z2784,Z2784⟩,⟨Z3641,(R Z7833 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R Z4058 u84 84),Z139,Z139⟩,⟨Z1383,(R (R Z5320 u22 22) u84 84),Z1383,Z1383⟩,⟨(R u45 Z2308 45),Z6126,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3018 43),Z6810,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4354 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u24 Z1627 24),(R Z5472 u22 22),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2501 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3252,Z7258,Z3252,Z3252⟩⟩,⟨⟨(R u78 Z720 78),Z4717,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1876,Z5769,Z1876,Z1876⟩,⟨(R u124 Z2665 124),Z6442,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3493,Z7454,Z3493,Z3493⟩⟩,⟨⟨(R u87 Z1072 87),Z5049,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2080,Z5970,Z2080,Z2080⟩,⟨Z2821,(R Z6626 u64 64),Z2821,Z2821⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1189 87),(R (R Z5217 u22 22) u79 79),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2172,Z6016,Z2172,Z2172⟩,⟨Z2871,Z6680,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z206 1),(R Z4206 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5378 u84 84),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u45 Z2330 45),Z6178,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),(R Z6869 u40 40),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z525 43),Z4566,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5502 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z6338,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3305,(R (R Z7326 u16 16) u40 40),Z3305,Z3305⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4942 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1949,Z5801,Z1949,Z1949⟩,⟨Z2731,(R Z6534 u92 92),Z2731,Z2731⟩,⟨Z3555,(R (R Z7740 u64 64) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z5272 u79 79),Z1254,Z1254⟩,⟨(R u43 Z2216 43),Z6052,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),Z6740,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4252 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5401 u84 84),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2382,Z6220,Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R Z6924 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z593,Z4607,Z593,Z593⟩,⟨Z1780,Z5682,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z6378 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R (R Z7364 u16 16) u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u87 Z979 87),(R Z4964 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1988,Z5831,Z1988,Z1988⟩,⟨Z2772,(R (R Z6566 u64 64) u92 92),Z2772,Z2772⟩,⟨Z3613,(R (R Z7807 u40 40) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z5299 u79 79),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2240 107),Z6092,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2983 124),(R Z6777 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4300 u84 84),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1579,(R Z5448 u22 22),Z1579,Z1579⟩,⟨(R Z2482 u108 108),(R Z6264 u16 16),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3211,Z7087,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z702 78),Z4669,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1859 u40 40),Z5755,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2626,Z6416,Z2626,Z2626⟩,⟨Z3433,(R Z7392 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u24 Z1001 24),Z5020,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2025,Z5864,Z2025,Z2025⟩,⟨Z2795,(R Z6599 u64 64),Z2795,Z2795⟩,⟨Z3665,(R Z7838 u40 40),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z156,Z4076,Z156,Z156⟩,⟨Z1399,(R (R Z5325 u22 22) u84 84),Z1399,Z1399⟩,⟨(R u45 Z2312 45),Z6136,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6833 u40 40),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z489,Z4480,Z489,Z489⟩,⟨Z1654,(R Z5477 u22 22),Z1654,Z1654⟩,⟨(R u113 Z2508 113),Z6296,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,(R Z7293 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),Z4731,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1885 u108 108),Z5774,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R Z2677 u84 84),(R Z6494 u92 92),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3500,(R Z7467 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1128,Z5056,Z1128,Z1128⟩,⟨Z2087,Z5978,Z2087,Z2087⟩,⟨(R u87 Z2828 87),Z6634,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1193 87),(R Z5248 u79 79),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,Z6024,Z2177,Z2177⟩,⟨Z2878,Z6692,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z225 65),(R Z4218 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1469 29),(R Z5383 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z6190,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3137 109),(R (R Z6873 u40 40) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z548 107),Z4574,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1755,Z5663,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6348 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3314,(R Z7344 u16 16),Z3314,Z3314⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4947 u84 84),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1965 u40 40),Z5809,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2751,(R Z6542 u92 92),Z2751,Z2751⟩,⟨Z3578,(R Z7775 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1306 u93 93),(R Z5278 u79 79),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2222 43),(R Z6064 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R Z6763 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z300,(R Z4268 u84 84),Z300,Z300⟩,⟨(R u78 Z1559 78),(R Z5406 u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3186,(R Z7010 u40 40),Z3186,Z3186⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4620,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u43 Z1789 43),Z5689,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3373,(R (R Z7369 u16 16) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z986 u84 84),Z4996,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1992,Z5842,Z1992,Z1992⟩,⟨Z2776,Z6574,Z2776,Z2776⟩,⟨Z3618,Z7812,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R Z5306 u79 79),Z1360,Z1360⟩,⟨(R u43 Z2246 43),Z6102,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6784,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4324 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1588 29),(R Z5453 u22 22),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2490 49),(R (R Z6270 u16 16) u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3236 u64 64),(R Z7146 u40 40),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z710 78),Z4680,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1863 u40 40),Z5760,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2650 u60 60),(R Z6426 u40 40),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3462,Z7402,Z3462,Z3462⟩⟩,⟨⟨Z1005,Z5027,Z1005,Z1005⟩,⟨Z2043,Z5954,Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R Z6608 u40 40),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3672,(R Z7850 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,Z4094,Z161,Z161⟩,⟨(R Z1407 u92 92),(R Z5355 u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),Z6144,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3044 107),(R (R Z6847 u64 64) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4494,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5483 u22 22),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2512 113),(R Z6310 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3292,(R (R Z7301 u16 16) u40 40),Z3292,Z3292⟩⟩,⟨⟨Z750,(R Z4925 u79 79),Z750,Z750⟩,⟨Z1890,Z5779,Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6504,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3506,(R Z7522 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z1139,(R (R Z5199 u79 79) u84 84),Z1139,Z1139⟩,⟨(R Z2098 u72 72),(R Z5992 u92 92),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2832 87),Z6648,(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1144 u88 88),(R (R Z5204 u79 79) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6005 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2844 24),(R Z6664 u40 40),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z189 u72 72),Z4114,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1418,(R Z5361 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6856,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4510,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1677 u88 88) u92 92),(R Z5493 u22 22),(R (R Z1677 u88 88) u92 92),(R (R Z1677 u88 88) u92 92)⟩,⟨(R u113 Z2518 113),Z6320,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3297 124),(R (R Z7314 u16 16) u40 40),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z4931 u79 79),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R u109 Z1918 109),Z5788,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z6516,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3524,(R Z7538 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5254 u79 79),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2204 u108 108),Z6032,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z2890 u88 88),(R Z6700 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z244,(R Z4234 u79 79),Z244,Z244⟩,⟨(R u29 Z1480 29),(R Z5390 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6204,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3158,(R Z6885 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z579,Z4588,Z579,Z579⟩,⟨Z1771,Z5668,Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z6364 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3321,(R (R (R Z7356 u16 16) u40 40) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z932 u84 84),(R Z4956 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1975,Z5822,Z1975,Z1975⟩,⟨Z2762,(R Z6552 u92 92),Z2762,Z2762⟩,⟨Z3587,(R Z7785 u40 40),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1342 90),(R Z5284 u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2233 107),Z6074,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R Z6769 u16 16) u92 92),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4289 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5413 u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6250 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3202,(R Z7053 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R u45 Z633 45),Z4644,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1827 107),Z5700,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z6396,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3392,(R (R Z7382 u16 16) u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u24 Z994 24),Z5012,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2008,Z5852,Z2008,Z2008⟩,⟨Z2781,Z6584,Z2781,Z2781⟩,⟨Z3635,(R (R Z7822 u40 40) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z5317 u22 22) u84 84),Z1369,Z1369⟩,⟨(R u45 Z2300 45),Z6116,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z6800 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z474,(R Z4346 u22 22),Z474,Z474⟩,⟨(R u87 Z1616 87),(R Z5468 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2495 49),(R Z6280 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3242,(R Z7179 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z717 78),Z4704,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1870,Z5766,Z1870,Z1870⟩,⟨(R u124 Z2659 124),Z6436,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3488,(R (R Z7447 u40 40) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z1042,Z5045,Z1042,Z1042⟩,⟨Z2076,Z5964,Z2076,Z2076⟩,⟨Z2818,Z6618,Z2818,Z2818⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1186 87),(R (R Z5212 u22 22) u79 79),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6010,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,Z6674,Z2867,Z2867⟩⟩,⟨⟨Z194,(R (R Z4192 u79 79) u84 84),Z194,Z194⟩,⟨(R Z1434 u26 26),(R Z5375 u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2326 109),(R Z6166 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6863 u40 40),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5498 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),Z6330,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3302 124),(R (R Z7322 u16 16) u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4936 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1931 109),Z5797,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6526,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3547,(R Z7604 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5269 u79 79),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u43 Z2212 43),Z6044,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R Z6725 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4246 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1492 29),(R Z5395 u84 84),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2363 109),Z6214,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R Z6900 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4602,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1775,Z5675,Z1775,Z1775⟩,⟨(R u113 Z2555 113),Z6372,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z959 u23 23),(R Z4960 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1984,Z5827,Z1984,Z1984⟩,⟨Z2769,(R Z6560 u92 92),Z2769,Z2769⟩,⟨Z3598,(R Z7795 u64 64),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1353 90),(R Z5291 u79 79),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2237 107),Z6082,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2978,(R (R Z6773 u16 16) u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4297 u84 84),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 Z1575 29),(R Z5445 u22 22),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6258 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3208,(R Z7060 u16 16),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z698 78),Z4652,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1837,Z5707,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z6410 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3415,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z998,Z5016,Z998,Z998⟩,⟨(R Z2020 u40 40),Z5858,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2785,Z6594,Z2785,Z2785⟩,⟨Z3652,(R Z7834 u40 40),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z141,(R Z4060 u84 84),Z141,Z141⟩,⟨Z1385,(R (R Z5321 u22 22) u84 84),Z1385,Z1385⟩,⟨(R u45 Z2309 45),(R Z6130 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6812 u40 40),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4356 u22 22),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u24 Z1630 24),(R Z5473 u22 22),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2505 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,(R Z7259 u40 40),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z721 78),Z4719,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1879,Z5770,Z1879,Z1879⟩,⟨Z2666,Z6444,Z2666,Z2666⟩,⟨Z3495,(R Z7455 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R Z1093 u93 93),Z5050,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2081,Z5972,Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R Z6628 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1190 87),(R (R Z5218 u22 22) u79 79),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2174,Z6018,Z2174,Z2174⟩,⟨Z2872,Z6682,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z211 1),(R Z4208 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z5380 u84 84),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u45 Z2331 45),Z6180,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6870 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u43 Z531 43),Z4568,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1731,(R Z5504 u22 22),Z1731,Z1731⟩,⟨(R u49 Z2527 49),Z6340,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3307 124),(R Z7327 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4943 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1950,Z5803,Z1950,Z1950⟩,⟨Z2734,(R Z6536 u92 92),Z2734,Z2734⟩,⟨Z3557,(R (R Z7742 u40 40) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1278 u26 26),(R Z5273 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2217 43),Z6058,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2930 113),(R Z6742 u40 40),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z292,(R (R Z4254 u22 22) u84 84),Z292,Z292⟩,⟨(R u90 Z1556 90),(R Z5402 u84 84),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6222,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3183,(R (R Z6926 u16 16) u40 40),Z3183,Z3183⟩⟩,⟨⟨Z596,Z4608,Z596,Z596⟩,⟨Z1781,Z5683,Z1781,Z1781⟩,⟨Z2574,(R Z6380 u40 40),Z2574,Z2574⟩,⟨Z3341,(R Z7365 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u87 Z980 87),(R Z4965 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1989,Z5834,Z1989,Z1989⟩,⟨Z2773,(R (R Z6568 u64 64) u92 92),Z2773,Z2773⟩,⟨Z3614,Z7808,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5301 u79 79),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R (R u107 Z2241 107) u108 108),Z6094,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 Z2984 124),(R (R Z6778 u16 16) u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z406,(R Z4308 u84 84),Z406,Z406⟩,⟨Z1582,(R Z5449 u22 22),Z1582,Z1582⟩,⟨(R Z2483 u108 108),(R Z6266 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R Z3232 u64 64),(R Z7129 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4671,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1860 u40 40),Z5756,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2628,Z6418,Z2628,Z2628⟩,⟨Z3434,(R (R Z7394 u16 16) u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u24 Z1002 24),Z5022,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2026,Z5865,Z2026,Z2026⟩,⟨Z2801,(R Z6600 u64 64),Z2801,Z2801⟩,⟨Z3668,(R (R Z7841 u40 40) u64 64),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4084,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1400,(R (R Z5326 u22 22) u84 84),Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6138,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3037 107),(R Z6839 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4484,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1655,(R Z5479 u22 22),Z1655,Z1655⟩,⟨(R u113 Z2509 113),Z6298,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3262,(R Z7294 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R Z747 u16 16),Z4732,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1887 u108 108),Z5775,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2681,(R Z6496 u92 92),Z2681,Z2681⟩,⟨Z3501,(R Z7474 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z1129,(R (R (R Z5193 u22 22) u79 79) u84 84),Z1129,Z1129⟩,⟨Z2089,Z5980,Z2089,Z2089⟩,⟨(R u87 Z2829 87),Z6638,(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1194 87),(R Z5249 u79 79),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,(R Z6025 u64 64),Z2178,Z2178⟩,⟨Z2880,Z6694,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z226 65),(R Z4220 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1471 29),(R Z5385 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R Z6194 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3139 109),(R Z6877 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z554 107),Z4576,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1756,Z5664,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6350,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R Z7345 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z906 u22 22),(R Z4948 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1966 u40 40),Z5810,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2756 u22 22),(R Z6544 u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3581,(R Z7776 u40 40),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1338 90),(R Z5279 u79 79),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2223 43),Z6066,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2952,(R Z6764 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z302 8),(R Z4274 u84 84),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1560,(R Z5407 u84 84),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3189,(R Z7015 u64 64),Z3189,Z3189⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4626,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u43 Z1792 43),Z5692,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),Z6388,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3375,(R (R Z7371 u16 16) u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z990 24),Z4997,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1993,Z5843,Z1993,Z1993⟩,⟨Z2777,Z6576,Z2777,Z2777⟩,⟨Z3619,(R Z7814 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1361,(R Z5308 u79 79),Z1361,Z1361⟩,⟨(R u43 Z2247 43),(R Z6108 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z6787 u40 40),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4330 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1591,(R Z5464 u22 22),Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R (R Z6272 u16 16) u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3237,Z7147,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z711 78),Z4688,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1864,Z5761,Z1864,Z1864⟩,⟨Z2651,(R Z6428 u40 40),Z2651,Z2651⟩,⟨Z3463,(R Z7405 u40 40),Z3463,Z3463⟩⟩,⟨⟨(R u24 Z1006 24),Z5030,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2044,Z5956,Z2044,Z2044⟩,⟨(R Z2811 u23 23),Z6610,(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z3675⟩⟩,⟨⟨⟨Z165,Z4096,Z165,Z165⟩,⟨(R Z1408 u92 92),(R Z5356 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6146 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3045 107),Z6848,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z498 78),Z4496,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5487 u22 22),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2513 113),(R Z6312 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3293,(R Z7302 u16 16),Z3293,Z3293⟩⟩,⟨⟨(R u78 Z815 78),(R Z4927 u79 79),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u45 Z1892 45),Z5781,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6506,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3517,(R (R Z7525 u40 40) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z1140,(R (R Z5200 u79 79) u84 84),Z1140,Z1140⟩,⟨(R Z2099 u72 72),Z5994,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2833 87),(R Z6657 u40 40),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),(R (R Z5206 u79 79) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6006 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2847 24),(R Z6666 u40 40),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4116,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1419,(R Z5362 u84 84),Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z6158,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6857 u40 40),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4512,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1678,(R Z5494 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2520 113),Z6322,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3298,(R Z7315 u16 16),Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4932 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1924 109),Z5792,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z6518,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3525,(R Z7540 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5256 u79 79),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2205 u108 108),Z6034,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z2891 u88 88),Z6702,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z247,(R Z4236 u79 79),Z247,Z247⟩,⟨(R u29 Z1481 29),(R Z5391 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2360 109),Z6208,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3165,Z6892,Z3165,Z3165⟩⟩,⟨⟨(R Z586 u16 16),Z4594,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1772,Z5670,Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z6366,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3322,(R (R Z7357 u16 16) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z936,(R Z4957 u22 22),Z936,Z936⟩,⟨Z1979,Z5823,Z1979,Z1979⟩,⟨Z2763,(R Z6554 u92 92),Z2763,Z2763⟩,⟨Z3589,(R (R Z7786 u40 40) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1343 90),(R Z5286 u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2234 107),Z6076,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2973 124),(R Z6770 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4292 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u78 Z1565 78),(R Z5414 u84 84),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6252 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3205,(R Z7055 u16 16),Z3205,Z3205⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4645,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u107 Z1828 107),Z5701,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z6398 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3395,(R (R Z7383 u16 16) u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u24 Z995 24),Z5013,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2012,Z5853,Z2012,Z2012⟩,⟨Z2782,Z6586,Z2782,Z2782⟩,⟨Z3637,(R Z7829 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3906 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,(R (R Z5318 u22 22) u84 84),Z1371,Z1371⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),Z6801,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4350 u22 22),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5469 u22 22),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u49 Z2496 49),(R Z6284 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3244,(R (R Z7182 u16 16) u40 40),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z718 78),Z4706,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1873,Z5767,Z1873,Z1873⟩,⟨Z2660,Z6438,Z2660,Z2660⟩,⟨Z3489,(R Z7448 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5046,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2077,(R Z5966 u16 16),Z2077,Z2077⟩,⟨Z2819,Z6620,Z2819,Z2819⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1187 87),(R (R Z5213 u22 22) u79 79),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2155,Z6012,Z2155,Z2155⟩,⟨Z2868,Z6676,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4194 u22 22) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5376 u84 84),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u109 Z2327 109),(R Z6168 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,Z6865,Z3105,Z3105⟩⟩,⟨⟨(R u43 Z519 43),Z4562,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5499 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z6332,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3303 124),(R Z7323 u16 16),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4937 u22 22) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1939,Z5798,Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z6530 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3551,(R Z7704 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5270 u79 79),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u43 Z2213 43),Z6048,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R Z6730 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R Z4248 u79 79),Z283,Z283⟩,⟨Z1519,(R Z5398 u84 84),Z1519,Z1519⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6216,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3180 u64 64),(R (R Z6922 u16 16) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4604,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1778,Z5676,Z1778,Z1778⟩,⟨(R u113 Z2556 113),Z6374,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R Z7362 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z960,(R Z4961 u22 22),Z960,Z960⟩,⟨Z1985,Z5828,Z1985,Z1985⟩,⟨Z2770,(R Z6562 u92 92),Z2770,Z2770⟩,⟨Z3601,(R Z7797 u40 40),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z5297 u79 79),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2238 107),Z6084,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2979 90),(R Z6774 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4298 u84 84),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u29 Z1576 29),(R Z5446 u22 22),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2475,(R Z6260 u16 16),Z2475,Z2475⟩,⟨Z3209,(R (R Z7062 u16 16) u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z699 78),Z4656,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1853,Z5753,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6412 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3417,(R Z7388 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z999,Z5017,Z999,Z999⟩,⟨(R Z2021 u40 40),Z5859,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2786,(R Z6597 u64 64),Z2786,Z2786⟩,⟨Z3653,(R (R Z7836 u40 40) u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4062 u22 22),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1397,(R (R Z5322 u22 22) u84 84),Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R Z6132 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6817 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z486 78),Z4474,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u24 Z1636 24),(R Z5475 u22 22),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2506 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,(R Z7264 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z722 78),Z4720,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1882,Z5772,Z1882,Z1882⟩,⟨(R u124 Z2668 124),(R Z6446 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3496,Z7456,Z3496,Z3496⟩⟩,⟨⟨Z1126,Z5052,Z1126,Z1126⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u87 Z2823 87),(R Z6630 u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1191 87),(R (R Z5220 u22 22) u79 79),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨Z2874,Z6684,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z213 1),(R Z4214 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1467 29),(R Z5381 u84 84),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2332 45),Z6182,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6871 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u107 Z542 107),Z4570,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1742,(R Z5505 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2528 49),Z6342,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3308 124),(R (R Z7331 u16 16) u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z883,(R Z4944 u84 84),Z883,Z883⟩,⟨Z1962,Z5805,Z1962,Z1962⟩,⟨Z2736,(R Z6538 u92 92),Z2736,Z2736⟩,⟨Z3559,(R (R Z7755 u40 40) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1283 90),(R Z5275 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2218 43),Z6060,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R Z6747 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4256 u22 22) u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5403 u84 84),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6226,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3184 u64 64),(R (R Z6931 u16 16) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z602,Z4616,Z602,Z602⟩,⟨Z1782,Z5686,Z1782,Z1782⟩,⟨Z2575,Z6382,Z2575,Z2575⟩,⟨Z3357,(R Z7367 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u87 Z981 87),Z4992,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨Z2774,Z6570,Z2774,Z2774⟩,⟨Z3615,Z7809,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1358 90),(R Z5303 u79 79),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2243 43),Z6096,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z6779,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4312 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1584 29),(R Z5450 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R Z2484 u108 108),(R Z6268 u16 16),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R Z3234 u64 64),(R Z7139 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z705 78),Z4672,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1861,Z5757,Z1861,Z1861⟩,⟨Z2647,Z6422,Z2647,Z2647⟩,⟨Z3439,(R (R Z7396 u16 16) u64 64),Z3439,Z3439⟩⟩,⟨⟨Z1003,Z5023,Z1003,Z1003⟩,⟨Z2028,Z5868,Z2028,Z2028⟩,⟨Z2804,Z6604,Z2804,Z2804⟩,⟨Z3670,(R Z7845 u64 64),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4088,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1401,(R Z5353 u84 84),Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6140,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3041 107),(R (R Z6842 u40 40) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z492 78),Z4488,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1661,(R Z5480 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2510 113),Z6300,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R (R Z7297 u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4921 u79 79) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1888 u108 108),Z5777,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u49 Z2682 49),Z6498,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3503,(R Z7475 u40 40),Z3503,Z3503⟩⟩,⟨⟨Z1131,(R (R Z5196 u79 79) u84 84),Z1131,Z1131⟩,⟨Z2092,Z5986,Z2092,Z2092⟩,⟨Z2830,Z6640,Z2830,Z2830⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5250 u79 79),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2201,(R Z6026 u64 64),Z2201,Z2201⟩,⟨Z2883,Z6696,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z227 65),(R Z4224 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1474 29),(R Z5386 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z6196 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),(R Z6880 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4582,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1768,Z5665,Z1768,Z1768⟩,⟨(R u49 Z2532 49),Z6352,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R Z7348 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4950 u84 84),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1967 u40 40),Z5812,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R Z2757 u22 22),(R (R Z6546 u40 40) u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3582,(R Z7781 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1339 90),(R Z5280 u79 79),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2224 43),Z6068,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6765 u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4276 u84 84),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u78 Z1561 78),(R Z5408 u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3195,(R Z7016 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4628,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u107 Z1815 107),Z5693,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2590 49),Z6390,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3376,(R Z7374 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z991,Z4998,Z991,Z991⟩,⟨Z1994,Z5845,Z1994,Z1994⟩,⟨Z2778,(R Z6578 u40 40),Z2778,Z2778⟩,⟨Z3620,(R Z7816 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1362,(R Z5309 u79 79),Z1362,Z1362⟩,⟨(R u43 Z2249 43),Z6110,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2989,Z6788,Z2989,Z2989⟩⟩,⟨⟨Z455,(R Z4332 u22 22),Z455,Z455⟩,⟨(R u87 Z1603 87),(R Z5465 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2492 49),(R Z6274 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3238,(R Z7151 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z712 78),Z4690,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1866,Z5762,Z1866,Z1866⟩,⟨(R Z2652 u60 60),Z6430,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3464,Z7406,Z3464,Z3464⟩⟩,⟨⟨(R u24 Z1007 24),Z5035,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2046,Z5958,Z2046,Z2046⟩,⟨(R Z2812 u23 23),Z6612,(R Z2812 u23 23),(R Z2812 u23 23)⟩,Z3680⟩⟩,⟨⟨⟨Z176,Z4100,Z176,Z176⟩,⟨(R Z1409 u92 92),(R Z5357 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6148 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3079 124),Z6849,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u90 Z499 90),Z4498,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1674 u92 92),(R Z5488 u22 22),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u113 Z2515 113),Z6314,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3294,(R (R Z7306 u16 16) u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u78 Z816 78),(R Z4928 u79 79),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u45 Z1898 45),Z5782,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2700 49),Z6508,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3519,(R Z7526 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z1141,(R (R Z5201 u79 79) u84 84),Z1141,Z1141⟩,⟨(R Z2100 u72 72),Z5996,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2834,(R Z6658 u40 40),Z2834,Z2834⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1147 u88 88),(R (R Z5207 u79 79) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6007 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2853 24),(R (R Z6670 u40 40) u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4120,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1421,(R Z5373 u84 84),Z1421,Z1421⟩,⟨(R u109 Z2324 109),Z6160,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6859,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4554,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5495 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6326 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3299,(R (R Z7319 u16 16) u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4933 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1925 109),Z5795,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z6522,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3545,(R Z7552 u40 40),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5257 u79 79),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2206,Z6036,Z2206,Z2206⟩,⟨(R Z2892 u88 88),(R Z6715 u16 16),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4238 u79 79),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u29 Z1489 29),(R Z5392 u84 84),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2361 109),(R Z6210 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3176,Z6893,Z3176,Z3176⟩⟩,⟨⟨(R Z587 u16 16),Z4598,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3324,(R (R Z7358 u16 16) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z957 u23 23),(R Z4958 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1981,Z5824,Z1981,Z1981⟩,⟨Z2764,(R Z6556 u92 92),Z2764,Z2764⟩,⟨Z3591,(R Z7790 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1350 90),(R Z5287 u79 79),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2235 107),(R Z6078 u40 40),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2975 124),(R Z6771 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4294 u84 84),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1572,(R Z5417 u84 84),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6254 u16 16) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3206,(R Z7057 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4647,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1830 107),Z5703,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R Z6400 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3399,(R (R Z7384 u16 16) u40 40),Z3399,Z3399⟩⟩,⟨⟨(R u24 Z996 24),Z5014,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z2017 u40 40),Z5855,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2783,Z6590,Z2783,Z2783⟩,⟨Z3639,(R Z7831 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4056 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1377,(R (R Z5319 u22 22) u84 84),Z1377,Z1377⟩,⟨(R u45 Z2307 45),Z6120,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3016 43),(R Z6805 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4352 u22 22),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1625,(R Z5471 u22 22),Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z6288 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3246,Z7193,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z719 78),Z4708,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1875,Z5768,Z1875,Z1875⟩,⟨(R u124 Z2662 124),Z6440,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3491,(R (R Z7452 u64 64) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z1071 87),Z5047,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2078,(R Z5968 u16 16),Z2078,Z2078⟩,⟨(R u87 Z2820 87),Z6624,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1188 87),(R (R Z5216 u22 22) u79 79),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z2869,Z6678,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4196 u22 22) u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1436 u26 26) u60 60),(R Z5377 u84 84),(R (R Z1436 u26 26) u60 60),(R (R Z1436 u26 26) u60 60)⟩,⟨(R u109 Z2328 109),Z6174,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R Z6868 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z522 43),Z4564,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5501 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z6336,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3304,(R Z7324 u16 16),Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4940 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,Z5800,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6532 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3553,(R Z7733 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R (R Z1223 u22 22) u23 23) 24),(R Z5271 u79 79),(R u24 (R (R Z1223 u22 22) u23 23) 24),(R u24 (R (R Z1223 u22 22) u23 23) 24)⟩,⟨(R u43 Z2214 43),Z6050,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R Z6732 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4250 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1523 29),(R Z5399 u84 84),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6218,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3181 u64 64),(R Z6923 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z592,Z4605,Z592,Z592⟩,⟨Z1779,Z5681,Z1779,Z1779⟩,⟨(R u113 Z2557 113),Z6376,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,(R Z7363 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R Z962 u23 23),(R Z4962 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1986,Z5830,Z1986,Z1986⟩,⟨Z2771,(R Z6564 u92 92),Z2771,Z2771⟩,⟨Z3602,(R Z7805 u40 40),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z5298 u79 79),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2239 107),Z6088,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2982 90),(R Z6775 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4299 u84 84),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1578,(R Z5447 u22 22),Z1578,Z1578⟩,⟨Z2481,(R Z6262 u16 16),Z2481,Z2481⟩,⟨Z3210,(R (R Z7067 u16 16) u64 64),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z700 78),Z4668,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1858 u40 40),Z5754,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,(R Z7389 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u24 Z1000 24),Z5019,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2022,Z5862,Z2022,Z2022⟩,⟨Z2787,(R Z6598 u64 64),Z2787,Z2787⟩,⟨Z3654,(R Z7837 u40 40),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z149,(R Z4064 u22 22),Z149,Z149⟩,⟨Z1398,(R (R Z5323 u22 22) u84 84),Z1398,Z1398⟩,⟨(R u45 Z2311 45),Z6134,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6831,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u90 Z488 90),Z4476,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5476 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6294,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,(R Z7279 u40 40),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z723 78),Z4729,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1884 u108 108),Z5773,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u124 Z2671 124),(R Z6448 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3498,(R Z7460 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1127,Z5053,Z1127,Z1127⟩,⟨Z2086,Z5976,Z2086,Z2086⟩,⟨Z2827,(R Z6632 u40 40),Z2827,Z2827⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1192 87),(R (R Z5221 u22 22) u79 79),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2176,Z6022,Z2176,Z2176⟩,⟨Z2877,Z6690,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z221 65),(R Z4216 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1468 29),(R Z5382 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6184,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3134 109),(R Z6872 u40 40),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z547 107),Z4572,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,(R Z5508 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6346 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3309 124),(R (R Z7343 u16 16) u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4945 u84 84),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1964 u40 40),Z5806,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2748,(R Z6540 u92 92),Z2748,Z2748⟩,⟨Z3575,(R (R Z7762 u64 64) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1284 90),(R Z5276 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2221 43),(R Z6062 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,(R Z6758 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R Z296 u72 72),(R Z4266 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1558 90),(R Z5404 u84 84),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3185,(R Z7008 u64 64),Z3185,Z3185⟩⟩,⟨⟨(R Z613 u108 108),Z4618,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1784,Z5688,Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6384,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,(R Z7368 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z982,Z4993,Z982,Z982⟩,⟨Z1991,Z5841,Z1991,Z1991⟩,⟨Z2775,Z6572,Z2775,Z2775⟩,⟨Z3616,(R Z7811 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5305 u79 79),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u43 Z2244 43),(R Z6100 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2986 124),(R Z6783 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4322 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1585 29),(R Z5452 u22 22),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2486 u108 108),(R (R Z6269 u16 16) u40 40),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R Z3235 u64 64),(R Z7144 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z708 78),Z4676,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1862 u40 40),Z5759,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2649 u60 60),Z6424,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3460,(R Z7401 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z1004,Z5024,Z1004,Z1004⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,⟨(R Z2809 u23 23),(R Z6606 u40 40),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3671,(R Z7847 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4092,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1403,(R Z5354 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2315 109),Z6142,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),(R Z6843 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z496 78),Z4492,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1667,(R Z5482 u22 22),Z1667,Z1667⟩,⟨(R u113 Z2511 113),Z6306,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3291 124),(R Z7298 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4922 u22 22) u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1889 u108 108),Z5778,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u49 Z2687 49),Z6500,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3505,(R Z7482 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1138,(R (R Z5198 u79 79) u84 84),Z1138,Z1138⟩,⟨(R Z2097 u72 72),(R Z5990 u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2831 87),Z6646,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5252 u79 79),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2202 u108 108),(R Z6027 u64 64),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z2888 u88 88),(R Z6697 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4228 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1475 29),(R Z5388 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),Z6198,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3145 109),(R Z6882 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z559 u79 79),Z4584,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1769,Z5666,Z1769,Z1769⟩,⟨(R u113 Z2549 113),Z6358,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3319,(R (R Z7353 u16 16) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z926 90),(R Z4951 u84 84),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1969 u40 40),Z5813,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2759 u22 22),(R (R Z6548 u40 40) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3583,(R Z7782 u40 40),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1340 90),(R Z5281 u79 79),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2225 43),Z6070,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6766 u16 16),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4284 u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5410 u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3197,(R Z7022 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4632,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u107 Z1818 107),Z5694,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3378,(R (R Z7376 u16 16) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z992,Z5000,Z992,Z992⟩,⟨Z1995,Z5846,Z1995,Z1995⟩,⟨Z2779,(R Z6580 u40 40),Z2779,Z2779⟩,⟨Z3632,(R Z7819 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1365,(R Z5312 u79 79),Z1365,Z1365⟩,⟨(R u43 Z2251 43),Z6112,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2990 90),(R Z6792 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z459,(R Z4334 u22 22),Z459,Z459⟩,⟨Z1605,(R Z5466 u22 22),Z1605,Z1605⟩,⟨(R u49 Z2493 49),(R Z6276 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3239,(R Z7157 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u78 Z713 78),Z4692,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1867,Z5763,Z1867,Z1867⟩,⟨(R Z2653 u60 60),Z6432,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3465,(R Z7410 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u24 Z1008 24),Z5040,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2047,Z5960,Z2047,Z2047⟩,⟨Z2815,Z6614,Z2815,Z2815⟩,Z3682⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,⟨(R Z1410 u92 92),(R Z5358 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2320 109),Z6150,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3083 124),(R Z6850 u40 40),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z500,Z4500,Z500,Z500⟩,⟨(R Z1675 u88 88),(R Z5489 u22 22),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u113 Z2516 113),Z6316,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3295 124),(R (R Z7310 u16 16) u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4929 u79 79),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u45 Z1899 45),Z5784,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R Z6510 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3521,(R Z7533 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5202 u79 79) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2101 u72 72),Z6000,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2840,(R Z6660 u40 40),Z2840,Z2840⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32514 ok32514)
