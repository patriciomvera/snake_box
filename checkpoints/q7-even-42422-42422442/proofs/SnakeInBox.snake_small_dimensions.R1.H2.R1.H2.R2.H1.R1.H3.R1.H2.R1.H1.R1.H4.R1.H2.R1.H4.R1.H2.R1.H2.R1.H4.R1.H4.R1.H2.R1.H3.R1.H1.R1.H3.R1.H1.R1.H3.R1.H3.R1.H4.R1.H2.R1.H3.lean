import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s21352 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7822257235954015617040) (lf 90119) (lf 90119)) (node (lf 26941055115281) (lf 9372080995515052818484) (lf 26941055115281) (lf 26941055115281)) (node (lf 2056415) (lf 129753781469226) (lf 2056415) (lf 2056415)) (lf 3195205)) (node (node (lf 42333143932939) (lf 7600896311467144855576) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550758555) (lf 14965735472) (lf 12550758555) (lf 12550758555)) (node (lf 7047274535) (lf 130857722298476) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 954862087049461892) (lf 113256140750876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8560262142083443753096) (lf 76969572433932) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1657385142991847472) (lf 918841536971112478)) (node (node (lf 6641602578041397330052) (lf 837761896110571560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912656949392) (lf 91270471270436) (lf 114912656949392) (lf 114912656949392)) (lf 140204511772894) (lf 1135017070347386952))) (node (node (node (lf 1409392645) (lf 1143993478645809168) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579221) (lf 9372080998813587701818) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832804045) (lf 507952) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 43432789811215) (lf 9371900836136794882072) (lf 43432789811215) (lf 43432789811215)) (node (lf 1432213954964701214) (lf 14161576004) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 128108608430249) (lf 1135014318145765392)) (node (node (lf 10330573028832560988180) (lf 6862963501421172195358) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 130306155323595) (lf 107761535320076) (lf 130306155323595) (lf 130306155323595)) (lf 68727329169461) (lf 810742494416699427)) (node (node (lf 57727649128487) (lf 9297969755648862617644) (lf 57727649128487) (lf 57727649128487)) (node (lf 9003002018649834406036) (lf 7674647265562168016932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211535) (lf 5829855753602429288464))) (node (node (node (lf 2617319431) (lf 6641539518842936737816) (lf 2617319431) (lf 2617319431)) (node (lf 12148056213) (lf 1135020364117311566) (lf 12148056213) (lf 12148056213)) (node (lf 106994141370981130044981282) (lf 1062947375842525234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539297)) (node (node (lf 26939175837705) (lf 918826688060915740) (lf 26939175837705) (lf 26939175837705)) (node (lf 125908377247941) (lf 801715503818473480) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187) (lf 927848735823216664)) (node (node (lf 1279038238836817932) (lf 7822257243650597011486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100949364644900102929432590) (lf 765693303735009300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 206715166064696) (lf 1144021519279570988)) (node (node (lf 127554691580068) (lf 9298086849239174463532) (lf 127554691580068) (lf 127554691580068)) (node (lf 2023623) (lf 129753378816036) (lf 2023623) (lf 2023623)) (lf 3359007) (lf 954842291477118992))) (node (node (node (lf 6198790635083801870468) (lf 7379472332187444281368) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 466997) (lf 14966423564) (lf 466997) (lf 466997)) (node (lf 7852597349) (lf 15570108472) (lf 7852597349) (lf 7852597349)) (lf 3424633)) (node (node (lf 46731190509587) (lf 98962489376796) (lf 46731190509587) (lf 46731190509587)) (node (lf 57729259987013) (lf 6272631652368769122316) (lf 57729259987013) (lf 57729259987013)) (lf 17114718443) (lf 112163272884252)) (node (node (lf 303139) (lf 6641602578033813061672) (lf 303139) (lf 303139)) (node (lf 5436448841) (lf 97866467393556) (lf 5436448841) (lf 5436448841)) (lf 14020088513050675347548) (lf 1144013269854748707)) (node (node (lf 59926672416781) (lf 900818887963639860) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564368537) (lf 93462649503786) (lf 14564368537) (lf 14564368537)) (lf 3424565) (lf 6862963493724590800912)))) (node (node (node (node (lf 1335429) (lf 7527172381168909221904) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 9371846811632964010042) (lf 1466419) (lf 1466419)) (node (lf 9224371956932425629850) (lf 97860696031280) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3342663)) (node (node (lf 42334217805837) (lf 9371783742546483036184) (lf 42334217805837) (lf 42334217805837)) (node (lf 1532077) (lf 1728560) (lf 1532077) (lf 1532077)) (lf 15638257863) (lf 3539327)) (node (node (lf 204823) (lf 138546787385372) (lf 204823) (lf 204823)) (node (lf 5167996939) (lf 9395634188) (lf 5167996939) (lf 5167996939)) (lf 16577896691) (lf 86867861594142)) (node (node (lf 8412526040113556504708) (lf 918826689403387944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1745107) (lf 765702100767555620) (lf 1745107) (lf 1745107)) (lf 3195139) (lf 1135019269370642508))) (node (node (node (lf 9463472261) (lf 774702701744455704) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412501) (lf 9371900862525073948744) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 1071971067906097200) (lf 794719) (lf 794719)) (lf 3424599)) (node (node (lf 9731956875) (lf 756691601501437980) (lf 9731956875) (lf 9731956875)) (node (lf 1614019) (lf 16376291444) (lf 1614019) (lf 1614019)) (lf 1049465172316979368) (lf 878294296514854936)) (node (node (lf 10268876937) (lf 9297933719155262193694) (lf 10268876937) (lf 10268876937)) (node (lf 130305886822541) (lf 129751768203276) (lf 130305886822541) (lf 130305886822541)) (lf 134705544077493) (lf 837764093187670060)) (node (node (lf 26940786647049) (lf 7600896322462261133356) (lf 26940786647049) (lf 26940786647049)) (node (lf 778329) (lf 90164114685988) (lf 778329) (lf 778329)) (lf 3293461) (lf 7379382255796850196496))) (node (node (node (lf 1122313) (lf 7600770210677578252312) (lf 1122313) (lf 1122313)) (node (lf 1098977826827436180) (lf 1144052852273938528) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876163) (lf 11945885746) (lf 1876163) (lf 1876163)) (lf 3342691)) (node (node (lf 9731956877) (lf 810742494416699420) (lf 9731956877) (lf 9731956877)) (node (lf 8412670172895966150788) (lf 9127198728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389501005) (lf 1134990677302861848)) (node (node (lf 10478164980977407000588) (lf 900806793335734302) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092016033906830) (lf 93468420816916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615723) (lf 918841538447507508)) (node (node (lf 10994736873683535806474) (lf 1135001672419639340) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1777753) (lf 91263626248230) (lf 1777753) (lf 1777753)) (lf 3490079) (lf 6641539514444890226704))) (node (node (node (lf 5033287691) (lf 9297933715856727310360) (lf 5033287691) (lf 5033287691)) (node (lf 31339638497305) (lf 950357388916310052) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564549) (lf 15838576702) (lf 7852564549) (lf 7852564549)) (lf 3539321)) (node (node (lf 46732801155093) (lf 918836583665713180) (lf 46732801155093) (lf 46732801155093)) (node (lf 99135754527527676485877828) (lf 738667308863750156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976937) (lf 6442737692)) (node (node (lf 1351843) (lf 7600833269868454576168) (lf 1351843) (lf 1351843)) (node (lf 5436448785) (lf 1098959680723943444) (lf 5436448785) (lf 5436448785)) (lf 14020088513050675347548) (lf 918836583665713187)) (node (node (lf 130303739125925) (lf 918833286473154612) (lf 130303739125925) (lf 130303739125925)) (node (lf 761939) (lf 8707664936990316838954) (lf 761939) (lf 761939)) (lf 3408183) (lf 774698307187736592)))) (node (node (node (node (lf 1204363) (lf 7600977371862391160848) (lf 1204363) (lf 1204363)) (node (lf 7718002739) (lf 9371864826031473524794) (lf 7718002739) (lf 7718002739)) (node (lf 8389402717) (lf 4161208368) (lf 8389402717) (lf 8389402717)) (lf 3391821)) (node (node (lf 112709673787525) (lf 7822338305145354944536) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482925) (lf 5570543672) (lf 1482925) (lf 1482925)) (lf 15503777959) (lf 107212047613968)) (node (node (lf 10671546503) (lf 6641584558137745408030) (lf 10671546503) (lf 10671546503)) (node (lf 13758980235) (lf 9002812825677532119052) (lf 13758980235) (lf 13758980235)) (lf 16846315699) (lf 1144021518340046878)) (node (node (lf 15503532199) (lf 1134999473396383784) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 801730896981262372) (lf 1744981) (lf 1744981)) (lf 3285391) (lf 1144027568137027662))) (node (node (node (lf 10000375941) (lf 918817891967795224) (lf 10000375941) (lf 10000375941)) (node (lf 64324987297813) (lf 954875277631717452) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827023) (lf 15570108464) (lf 1827023) (lf 1827023)) (lf 3490139)) (node (node (lf 10671480971) (lf 954849988058529820) (lf 10671480971) (lf 10671480971)) (node (lf 46734412161093) (lf 666607514862911496) (lf 46734412161093) (lf 46734412161093)) (lf 16040960235) (lf 810737553325326360)) (node (node (lf 1946378259) (lf 7527082316872943042590) (lf 1946378259) (lf 1946378259)) (node (lf 8707800064226900869260) (lf 6567779561946705330196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1103514964915290292) (lf 954857684640227372)) (node (node (lf 57727112224777) (lf 9371783753541599313964) (lf 57727112224777) (lf 57727112224777)) (node (lf 581655) (lf 1098968476816965668) (lf 581655) (lf 581655)) (lf 3473689) (lf 684626314640162832))) (node (node (node (lf 22541666230281) (lf 9371657641756916432920) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228325415) (lf 122604673761288) (lf 4228325415) (lf 4228325415)) (node (lf 1892547) (lf 129754318340146) (lf 1892547) (lf 1892547)) (lf 3457393)) (node (node (lf 936828446616682632) (lf 954857684640038940) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6912860231) (lf 6051198665889813790732) (lf 6912860231) (lf 6912860231)) (lf 130307497500845) (lf 107212987154460)) (node (node (lf 10551960982613777399830) (lf 9298077834343338311710) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535523155985) (lf 1062930883168043028) (lf 44535523155985) (lf 44535523155985)) (lf 16980599027) (lf 954862082686738484)) (node (node (lf 26941055131685) (lf 7527109350565335220276) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973385241) (lf 1044926379994841126) (lf 5973385241) (lf 5973385241)) (lf 3211559) (lf 9297870661063897497616))) (node (node (node (lf 13624254603) (lf 7527082313574408159256) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 1098994318561935396) (lf 1531963) (lf 1531963)) (node (lf 15638241445) (lf 8781695128555888640080) (lf 15638241445) (lf 15638241445)) (lf 3391869)) (node (node (lf 83418980840616371454885892) (lf 1144016568389681180) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 114912455614661) (lf 747674507715854348) (lf 114912455614661) (lf 114912455614661)) (lf 7449944113) (lf 138551552344092)) (node (node (lf 1351717) (lf 6862999535715749363752) (lf 1351717) (lf 1351717)) (node (lf 6510223377) (lf 9932619796) (lf 6510223377) (lf 6510223377)) (lf 16980549869) (lf 954865381221548067)) (node (node (lf 11611185293) (lf 927840485727911988) (lf 11611185293) (lf 11611185293)) (node (lf 680011) (lf 1098971775351849002) (lf 680011) (lf 680011)) (lf 3359035) (lf 7379508356586416799760)))) (node (node (node (node (lf 1597587) (lf 954842292282884112) (lf 1597587) (lf 1597587)) (node (lf 1089970077883973778) (lf 9298113878533520130106) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6241820701) (lf 458800) (lf 6241820701) (lf 6241820701)) (lf 3457359)) (node (node (lf 918828891648401546) (lf 927825092565123096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228341791) (lf 129749620514878) (lf 4228341791) (lf 4228341791)) (lf 7047274569) (lf 878304191582781456)) (node (node (lf 31337759301641) (lf 756691605259616286) (lf 31337759301641) (lf 31337759301641)) (node (lf 100344237589254090412032012) (lf 1098955282677432332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8389566565) (lf 92365419511843)) (node (node (lf 22542605918217) (lf 7527082324569524437036) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307415701) (lf 1098968476816900132) (lf 119311307415701) (lf 119311307415701)) (lf 3350935) (lf 138549404860512))) (node (node (node (lf 13221666949) (lf 1134990677302804504) (lf 13221666949) (lf 13221666949)) (node (lf 11363716797751741415444) (lf 1144026463994642508) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12986944728738600517712) (lf 16375513136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440993)) (node (node (lf 1187857) (lf 774711497837576220) (lf 1187857) (lf 1187857)) (node (lf 125907840344261) (lf 90169080578056) (lf 125907840344261) (lf 125907840344261)) (lf 16846282987) (lf 837759151089598488)) (node (node (lf 10671579283) (lf 9371756724247253647390) (lf 10671579283) (lf 10671579283)) (node (lf 61028197556295) (lf 8707601874500905631764) (lf 61028197556295) (lf 61028197556295)) (lf 7852597305) (lf 1135001672419213347)) (node (node (lf 92919941079177) (lf 918828888426643500) (lf 92919941079177) (lf 92919941079177)) (node (lf 1777863) (lf 107763145932836) (lf 1777863) (lf 1777863)) (lf 3440925) (lf 756683904920027152))) (node (node (node (lf 110511187370119) (lf 756688306724732952) (lf 110511187370119) (lf 110511187370119)) (node (lf 1396146674166186006) (lf 116007872479244) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1925283) (lf 134148203724856) (lf 1925283) (lf 1925283)) (lf 3277173)) (node (node (lf 12013707411) (lf 837768490630152220) (lf 12013707411) (lf 12013707411)) (node (lf 15503843527) (lf 666609714825691148) (lf 15503843527) (lf 15503843527)) (lf 9298226494919463764140) (lf 102258473984028)) (node (node (lf 1302681) (lf 9371900839435329765406) (lf 1302681) (lf 1302681)) (node (lf 6510223439) (lf 801722101693562900) (lf 6510223439) (lf 6510223439)) (lf 17114816747) (lf 1135006070465789987)) (node (node (lf 59926403964965) (lf 9297996781644673400884) (lf 59926403964965) (lf 59926403964965)) (node (lf 729161) (lf 11140579366) (lf 729161) (lf 729161)) (lf 3326251) (lf 6862945479326081286160))) (node (node (node (lf 7453250302387237781643) (lf 9297969744653746339864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104749883086422042) (lf 122606955462698) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16443547845) (lf 130855843250256) (lf 16443547845) (lf 16443547845)) (lf 3506557)) (node (node (lf 117110136316053) (lf 1144024264971190300) (lf 117110136316053) (lf 117110136316053)) (node (lf 8560262142083443769540) (lf 8707628891700623392780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315529777) (lf 878296495940796446)) (node (node (lf 88255274414891845003001860) (lf 810740298346299432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724066449) (lf 134150351650836) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884832075870) (lf 107214866743354)) (node (node (lf 11476983951) (lf 9298113875234985246772) (lf 11476983951) (lf 11476983951)) (node (lf 1007643) (lf 107763548586026) (lf 1007643) (lf 1007643)) (lf 3522875) (lf 9297969740255699828752))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837748701971038224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288703017) (lf 7600959380553625829434) (lf 3288703017) (lf 3288703017)) (node (lf 2056403) (lf 130853293113386) (lf 2056403) (lf 2056403)) (lf 3260741)) (node (node (lf 24740957921293) (lf 7822257240352062128152) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845856939) (lf 14160478256) (lf 16845856939) (lf 16845856939)) (node (lf 6912794663) (lf 134156257230956) (lf 6912794663) (lf 6912794663)) (lf 3441023)) (node (node (lf 954862087250813060) (lf 116554675683356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1663051) (lf 76969975087116) (lf 1663051) (lf 1663051)) (lf 1657384043480219696) (lf 927848736225869854)) (node (node (lf 8412526040113757855906) (lf 9297996775047603634216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 696403) (lf 765702099828031524) (lf 696403) (lf 696403)) (lf 140204511707358) (lf 927853686511222860))) (node (node (node (lf 2483134469) (lf 9372080975723843518480) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864371) (lf 7600977402648716738632) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980353237) (lf 13153894448) (lf 16980353237) (lf 16980353237)) (lf 3539285)) (node (node (lf 43432789794827) (lf 1134990677303361560) (lf 43432789794827) (lf 43432789794827)) (node (lf 1597507) (lf 1071984262045827155) (lf 1597507) (lf 1597507)) (lf 128108474212521) (lf 1144021517400522768)) (node (node (lf 10330573028832560988168) (lf 7527046288075924013086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 130305886871693) (lf 114358605185036) (lf 130305886871693) (lf 130305886871693)) (lf 112434676543674628493180980) (lf 810742495423397932)) (node (node (lf 57728185999399) (lf 9371756731943835041836) (lf 57728185999399) (lf 57728185999399)) (node (lf 9002984002601856041108) (lf 8707664933691781955620) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3457297) (lf 6346364587667236257808))) (node (node (node (lf 4764803079) (lf 6862900447727854010392) (lf 4764803079) (lf 4764803079)) (node (lf 16443154597) (lf 9372081009808703979598) (lf 16443154597) (lf 16443154597)) (node (lf 1892581) (lf 1098976173398360114) (lf 1892581) (lf 1892581)) (lf 3162467)) (node (node (lf 44533509398541) (lf 954855485616750620) (lf 44533509398541) (lf 44533509398541)) (node (lf 117111747289221) (lf 74770951831560) (lf 117111747289221) (lf 117111747289221)) (lf 1941613) (lf 954870333587488792)) (node (node (lf 10478164980977407000588) (lf 837756398552432670) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092566125297862) (lf 765693304271880212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056315) (lf 837768497676632116)) (node (node (lf 127554691580040) (lf 954857685445673004) (lf 127554691580040) (lf 127554691580040)) (node (lf 1630359) (lf 134151425392676) (lf 1630359) (lf 1630359)) (lf 3408159) (lf 79171279880208))) (node (node (node (lf 7379382255801213173892) (lf 7527046284777389129752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541145) (lf 14161182740) (lf 3825541145) (lf 3825541145)) (node (lf 7047258181) (lf 1099008059235991608) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 15944596496389) (lf 1135006070465789980) (lf 15944596496389) (lf 15944596496389)) (node (lf 57729259986953) (lf 738667307924226060) (lf 57729259986953) (lf 57729259986953)) (lf 17114718439) (lf 113262784528412)) (node (node (lf 319523) (lf 6862963506918730334248) (lf 319523) (lf 319523)) (node (lf 44535388905489) (lf 81368021663764) (lf 44535388905489) (lf 44535388905489)) (lf 1711436586065756268) (lf 1144013269854871604)) (node (node (lf 59926403915789) (lf 9298059832039456702516) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270233) (lf 1098971775351783466) (lf 14564270233) (lf 14564270233)) (lf 3506485) (lf 7379472327789397770256)))) (node (node (node (node (lf 1597573) (lf 7600959357463881646096) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 7822338323837052616762) (lf 3959857203) (lf 3959857203)) (node (lf 1810525) (lf 1062947375842476080) (lf 1810525) (lf 1810525)) (lf 3424585)) (node (node (lf 81000834017446539126980612) (lf 900803494800850968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2072763) (lf 1826864) (lf 2072763) (lf 2072763)) (lf 15638257831) (lf 13086515228)) (node (node (lf 253975) (lf 139646433230876) (lf 253975) (lf 253975)) (node (lf 99740291179273090748661770) (lf 801717703244398604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846332147) (lf 107212987695134)) (node (node (lf 1368103) (lf 9371864816135868874792) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8707628904894762926116) (lf 1728707) (lf 1728707)) (lf 3227907) (lf 954876383787122766))) (node (node (node (lf 10000343173) (lf 810731499300290584) (lf 10000343173) (lf 10000343173)) (node (lf 31339638464533) (lf 1135017065582428232) (lf 31339638464533) (lf 31339638464533)) (node (lf 778319) (lf 13959299120) (lf 778319) (lf 778319)) (lf 3490135)) (node (node (lf 9731956871) (lf 774706000279355420) (lf 9731956871) (lf 9731956871)) (node (lf 1630403) (lf 16376389748) (lf 1630403) (lf 1630403)) (lf 7315742763) (lf 774708756306296856)) (node (node (lf 972861642219094152) (lf 9371720695450234617886) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 130306960629901) (lf 134149814779916) (lf 130306960629901) (lf 130306960629901)) (lf 1135041812513980628) (lf 878304193461829676)) (node (node (lf 57727649128485) (lf 7822257251347178405932) (lf 57727649128485) (lf 57727649128485)) (node (lf 729159) (lf 936838887815708708) (lf 729159) (lf 729159)) (lf 3375385) (lf 7526956208386795044880))) (node (node (node (lf 13745036271623) (lf 7822131139562495524888) (lf 13745036271623) (lf 13745036271623)) (node (lf 4228325427) (lf 1004379691844468744) (lf 4228325427) (lf 4228325427)) (node (lf 1876131) (lf 114361155321906) (lf 1876131) (lf 1876131)) (lf 3285391)) (node (node (lf 9731940489) (lf 837764092583575580) (lf 9731940489) (lf 9731940489)) (node (lf 1630279) (lf 9127264264) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 1134990677303123992)) (node (node (lf 1279072873654419468) (lf 9298059819944828796958) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1712209) (lf 801722100888240148) (lf 1712209) (lf 1712209)) (lf 8389615675) (lf 927848737702264884)) (node (node (lf 12550774955) (lf 1144008871808598060) (lf 12550774955) (lf 12550774955)) (node (lf 6510288981) (lf 1044926379994775590) (lf 6510288981) (lf 6510288981)) (lf 3522847) (lf 6862900443329807499280))) (node (node (node (lf 9597722763) (lf 9371720692151699734552) (lf 9597722763) (lf 9597722763)) (node (lf 3825639465) (lf 122606552809508) (lf 3825639465) (lf 3825639465)) (node (lf 6778560549) (lf 16375513150) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 46731190509573) (lf 954865381221548060) (lf 46731190509573) (lf 46731190509573)) (node (lf 99135164195684672269221896) (lf 8707601870102859120652) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449976913) (lf 10939531292)) (node (node (lf 1368227) (lf 7822194198753371848744) (lf 1368227) (lf 1368227)) (node (lf 6510223433) (lf 9932570644) (lf 6510223433) (lf 6510223433)) (lf 1711436585663037532) (lf 918836583665786938)) (node (node (lf 11611234445) (lf 9298077846437966217268) (lf 11611234445) (lf 11611234445)) (node (lf 1007709) (lf 97867943788586) (lf 1007709) (lf 1007709)) (lf 3424567) (lf 9297933711458680799248)))) (node (node (node (node (lf 1335435) (lf 918813495263854608) (lf 1335435) (lf 1335435)) (node (lf 92487031319405306755432466) (lf 927843784262795322) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510321693) (lf 127550328602672) (lf 6510321693) (lf 6510321693)) (lf 3457357)) (node (node (lf 112711552868493) (lf 918817893310365720) (lf 112711552868493) (lf 112711552868493)) (node (lf 2072757) (lf 127550328823864) (lf 2072757) (lf 2072757)) (lf 9076870068535266164902) (lf 878294295977984016)) (node (node (lf 711652314142883974) (lf 6862945487022662680606) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1679437) (lf 97865930522636) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 837761893560287267)) (node (node (lf 1384489) (lf 1144006672785342504) (lf 1384489) (lf 1384489)) (node (lf 64327135043605) (lf 90163711967268) (lf 64327135043605) (lf 64327135043605)) (lf 3293443) (lf 116561319559252))) (node (node (node (lf 11074117765) (lf 927825091356753944) (lf 11074117765) (lf 11074117765)) (node (lf 11363446580124630417428) (lf 9298113888429124780108) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2089183) (lf 1071986461069115440) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 10671480967) (lf 86867861291036) (lf 10671480967) (lf 10671480967)) (node (lf 97926681079912863791333380) (lf 6125057697579801018376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846266603) (lf 810731500307120152)) (node (node (lf 1946378251) (lf 7822230222052832739358) (lf 1946378251) (lf 1946378251)) (node (lf 8707854109071898132620) (lf 738671706507608084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135041811574325428) (lf 954870334929666092)) (node (node (lf 31339370061833) (lf 900814489917128748) (lf 31339370061833) (lf 31339370061833)) (node (lf 12617996333166321254422) (lf 11006312484) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3490073) (lf 9297843639466133225488))) (node (node (node (lf 40133852274697) (lf 6346436649659320827928) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228276263) (lf 1004380791624548364) (lf 4228276263) (lf 4228276263)) (node (lf 1892515) (lf 134152364916786) (lf 1892515) (lf 1892515)) (lf 3482023)) (node (node (lf 3422724115) (lf 94564442800156) (lf 3422724115) (lf 3422724115)) (node (lf 98531217785703672605851654) (lf 666609713886167052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135037413930598604) (lf 92361661374492)) (node (node (lf 86441664369572064459407374) (lf 9298086841542593069086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 53331750412361) (lf 1098959680723877908) (lf 53331750412361) (lf 53331750412361)) (lf 16980599019) (lf 954870335466537012)) (node (node (lf 26941055131661) (lf 7600896326860307644468) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288969) (lf 1062940778772758566) (lf 6510288969) (lf 6510288969)) (lf 3309863) (lf 9371657637358869921808))) (node (node (node (lf 11476787339) (lf 7600869289869380583448) (lf 11476787339) (lf 11476787339)) (node (lf 34638576115755) (lf 14161313828) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443613413) (lf 127557308317776) (lf 16443613413) (lf 16443613413)) (lf 3416479)) (node (node (lf 117108257235091) (lf 954873077803057180) (lf 117108257235091) (lf 117108257235091)) (node (lf 119311039013061) (lf 765688905688498188) (lf 119311039013061) (lf 119311039013061)) (lf 7449747505) (lf 139651063988252)) (node (node (lf 29140078370853) (lf 7527082322370501181480) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912858317001) (lf 114359142055956) (lf 114912858317001) (lf 114912858317001)) (lf 16980549853) (lf 954865381221621818)) (node (node (lf 15906218149) (lf 9298086853637220974644) (lf 15906218149) (lf 15906218149)) (node (lf 1007699) (lf 11408965674) (lf 1007699) (lf 1007699)) (lf 3391803) (lf 7527082309176361648144)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298113855443775946768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061900174174208146) (lf 9371900854828492554298) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8389369933) (lf 107756703432752) (lf 8389369933) (lf 8389369933)) (lf 3490127)) (node (node (lf 918828891447050372) (lf 9298086838244058185752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341883) (lf 129757338239038) (lf 8523341883) (lf 8523341883)) (lf 860261) (lf 900827137522073616)) (node (node (lf 31337759285257) (lf 9297915704756752678942) (lf 31337759285257) (lf 31337759285257)) (node (lf 100344827939109294114947084) (lf 9395699724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389566549) (lf 92369916264488)) (node (node (lf 57727112241189) (lf 7600869300864496861228) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704470204565) (lf 11006246948) (lf 134704470204565) (lf 134704470204565)) (lf 3514795) (lf 138551552344160))) (node (node (node (lf 13221798021) (lf 1143997876691763224) (lf 13221798021) (lf 13221798021)) (node (lf 12148170917) (lf 9372081008709192351820) (lf 12148170917) (lf 12148170917)) (node (lf 1585320401457348696) (lf 97860696080434) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473761)) (node (node (lf 9346855575561) (lf 810740295393411100) (lf 9346855575561) (lf 9346855575561)) (node (lf 112713432342661) (lf 747672308155727880) (lf 112713432342661) (lf 112713432342661)) (lf 16040943819) (lf 837753098071392280)) (node (node (lf 10671579275) (lf 7379535385880762466334) (lf 10671579275) (lf 10671579275)) (node (lf 100949364644900102929465414) (lf 9002749779680795328532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 206715971502168) (lf 1135001675037114412)) (node (node (lf 128104447402149) (lf 9298077842039919706156) (lf 128104447402149) (lf 128104447402149)) (node (lf 2023641) (lf 114360215797796) (lf 2023641) (lf 2023641)) (lf 3473693) (lf 774698303697944592))) (node (node (node (lf 110511187435657) (lf 9371702677753190219800) (lf 110511187435657) (lf 110511187435657)) (node (lf 1396149973103722518) (lf 122604942245900) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1990851) (lf 507960) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 900818886352863260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893165191) (lf 8707529812508821061644) (lf 13893165191) (lf 13893165191)) (lf 1135037413527748780) (lf 102259078152220)) (node (node (lf 1302673) (lf 1134993975838244894) (lf 1302673) (lf 1302673)) (node (lf 53331750412305) (lf 7674647256766074994708) (lf 53331750412305) (lf 53331750412305)) (lf 17114816699) (lf 1135006073083625524)) (node (node (lf 59926403964941) (lf 9371783757939645825076) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973286937) (lf 129753513033766) (lf 5973286937) (lf 5973286937)) (lf 3227955) (lf 756683908678221840))) (node (node (node (lf 1155085) (lf 9371756720948718764056) (lf 1155085) (lf 1155085)) (node (lf 12550824107) (lf 122606955511850) (lf 12550824107) (lf 12550824107)) (node (lf 16443547813) (lf 8781713156148537688168) (lf 16443547813) (lf 16443547813)) (lf 3539325)) (node (node (lf 117110136283269) (lf 954875276826345500) (lf 117110136283269) (lf 117110136283269)) (node (lf 7969930299079227113608) (lf 9002776796880513089548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7047094321) (lf 878300893987373086)) (node (node (lf 99517413531813) (lf 9297969753449839362088) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912791199944) (lf 747687701318516772) (lf 114912791199944) (lf 114912791199944)) (lf 1720444884831944766) (lf 918844288233209928)) (node (node (lf 16040419495) (lf 9371900851529957670964) (lf 16040419495) (lf 16040419495)) (node (lf 104576584825608356753915930) (lf 114360618450986) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244351) (lf 9371756716550672252944))))) (node (node (node (node (node (lf 1138821) (lf 9297996761853464100880) (lf 1138821) (lf 1138821)) (node (lf 3288702993) (lf 900822186498523194) (lf 3288702993) (lf 3288702993)) (node (lf 2056395) (lf 134151828045866) (lf 2056395) (lf 2056395)) (lf 3342661)) (node (node (lf 42333143965709) (lf 837753100017549336) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126002723126591642) (lf 14965784624) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040927463) (lf 134156391448686) (lf 16040927463) (lf 16040927463)) (lf 3473791)) (node (node (lf 1237015) (lf 1135023662652096540) (lf 1237015) (lf 1237015)) (node (lf 5302231115) (lf 1062926485121531916) (lf 5302231115) (lf 5302231115)) (lf 7852679219) (lf 954870333990141982)) (node (node (lf 8412490009117514285188) (lf 9371783751342576058408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 942163) (lf 6567806592340562624548) (lf 942163) (lf 942163)) (lf 140204243271902) (lf 954875284275494988))) (node (node (node (lf 4630683653) (lf 711652306021744664) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 9298077857433082495048) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353229) (lf 1044949469739221040) (lf 16980353229) (lf 16980353229)) (lf 3359063)) (node (node (lf 43432789794823) (lf 1143997876692320280) (lf 43432789794823) (lf 43432789794823)) (node (lf 565315) (lf 15570108499) (lf 565315) (lf 565315)) (lf 128108541542600) (lf 107212584484888)) (node (node (lf 10330573028832560971784) (lf 7822194193255813709854) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 114912724033677) (lf 127552744914956) (lf 114912724033677) (lf 114912724033677)) (lf 139104664461525) (lf 837764092583575587)) (node (node (lf 57727112241161) (lf 7379535393577343860780) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002017000365523092) (lf 9002812838871671652388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522833) (lf 6641512492847125954576))) (node (node (node (lf 4764852231) (lf 7379409281792660979736) (lf 4764852231) (lf 4764852231)) (node (lf 16443154581) (lf 1135023662652194900) (lf 16443154581) (lf 16443154581)) (node (lf 1925349) (lf 11945836594) (lf 1925349) (lf 1925349)) (lf 3228003)) (node (node (lf 10035389090457605750796) (lf 92365419511836) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 125908377182341) (lf 882780298319101960) (lf 125908377182341) (lf 125908377182341)) (lf 8389501035) (lf 89620398997528)) (node (node (lf 1279072873654468628) (lf 9297996769550045495326) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8191291231262545068174) (lf 8707628896098669903892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523849851) (lf 878304193998700596)) (node (node (lf 127554691563656) (lf 9298113870836938735660) (lf 127554691563656) (lf 127554691563656)) (node (lf 2023575) (lf 765703199876530214) (lf 2023575) (lf 2023575)) (lf 3440927) (lf 1134986279256293392))) (node (node (node (lf 1006739467) (lf 7822194189957278826520) (lf 1006739467) (lf 1006739467)) (node (lf 466985) (lf 1004396186398179364) (lf 466985) (lf 466985)) (node (lf 7047258149) (lf 15838576696) (lf 7047258149) (lf 7047258149)) (lf 3473785)) (node (node (lf 29139004497941) (lf 1144013269854748700) (lf 29139004497941) (lf 29139004497941)) (node (lf 57729796874309) (lf 6567779557548658819084) (lf 57729796874309) (lf 57729796874309)) (lf 17114718415) (lf 116559171977244)) (node (node (lf 352291) (lf 7379472340983537303592) (lf 352291) (lf 352291)) (node (lf 6510223437) (lf 936830091722686484) (lf 6510223437) (lf 6510223437)) (lf 1711436586065756252) (lf 1144021519816441908)) (node (node (lf 11611234469) (lf 9371846808334429126708) (lf 11611234469) (lf 11611234469)) (node (lf 119311240331416) (lf 11408900138) (lf 119311240331416) (lf 119311240331416)) (lf 3522869) (lf 7527046280379342618640)))) (node (node (node (node (lf 1204359) (lf 900799096754339856) (lf 1204359) (lf 1204359)) (node (lf 7717953587) (lf 918836585008037946) (lf 7717953587) (lf 7717953587)) (node (lf 6510321749) (lf 1098976173398310960) (lf 6510321749) (lf 6510321749)) (lf 3457353)) (node (node (lf 112709673787531) (lf 9298059816646293913624) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550840493) (lf 14161428530) (lf 12550840493) (lf 12550840493)) (lf 16040911015) (lf 113262784528419)) (node (node (lf 10268893331) (lf 1144052852273938460) (lf 10268893331) (lf 10268893331)) (node (lf 13893214411) (lf 801717703647051788) (lf 13893214411) (lf 13893214411)) (lf 16443662515) (lf 1134996726899245086)) (node (node (lf 10847144904496058220550) (lf 954855486422417448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1990867) (lf 9002776810074652622884) (lf 1990867) (lf 1990867)) (lf 3252619) (lf 113262784675918))) (node (node (node (lf 11074084997) (lf 837753097467166744) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864357) (lf 9372081006510169096264) (lf 64325255864357) (lf 64325255864357)) (node (lf 1040479) (lf 1062977062656868400) (lf 1040479) (lf 1040479)) (lf 3359067)) (node (node (lf 113810124972175) (lf 810734797835190300) (lf 113810124972175) (lf 113810124972175)) (node (lf 1663171) (lf 6051162634893771505672) (lf 1663171) (lf 1663171)) (lf 8255266859) (lf 878296495538143256)) (node (node (lf 1269787) (lf 6862999530218191224862) (lf 1269787) (lf 1269787)) (node (lf 8707854109071898132676) (lf 6272631656766815633428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135041812513980596) (lf 918841537910636588)) (node (node (lf 31338833158153) (lf 837764095133827116) (lf 31338833158153) (lf 31338833158153)) (node (lf 729111) (lf 1044925280483213348) (lf 729111) (lf 729111)) (lf 3408153) (lf 7600743184681767469072))) (node (node (node (lf 40133852209159) (lf 711652310450946072) (lf 40133852209159) (lf 40133852209159)) (node (lf 3825623079) (lf 1004392885984198664) (lf 3825623079) (lf 3825623079)) (node (lf 1925351) (lf 127555295051826) (lf 1925351) (lf 1925351)) (lf 3408241)) (node (node (lf 14026940557) (lf 900814488306286620) (lf 14026940557) (lf 14026940557)) (node (lf 5302198343) (lf 1062924286098391048) (lf 5302198343) (lf 5302198343)) (lf 7315497005) (lf 1135014318682636312)) (node (node (lf 1302559) (lf 7822338308443889827870) (lf 1302559) (lf 1302559)) (node (lf 53331750412365) (lf 81367618945044) (lf 53331750412365) (lf 53331750412365)) (lf 8523833403) (lf 954862082686615587)) (node (node (lf 8633913990596238000266) (lf 9372080991117006307372) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973385289) (lf 801731996895559718) (lf 5973385289) (lf 5973385289)) (lf 3178789) (lf 7822131135164449013776))) (node (node (node (lf 10403029131) (lf 6862999526919656341528) (lf 10403029131) (lf 10403029131)) (node (lf 3825639449) (lf 116009483092004) (lf 3825639449) (lf 3825639449)) (node (lf 15906709733) (lf 130855037943876) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 46732801187861) (lf 102261024309276) (lf 46732801187861) (lf 46732801187861)) (node (lf 99135754527527676485877768) (lf 9002749775282748817420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449976881) (lf 6442999836)) (node (node (lf 1400995) (lf 774711501327269928) (lf 1400995) (lf 1400995)) (node (lf 53331750363153) (lf 1062930883168157716) (lf 53331750363153) (lf 53331750363153)) (lf 16980599029) (lf 918841538850160698)) (node (node (lf 15906218155) (lf 9371864822732938641460) (lf 15906218155) (lf 15906218155)) (node (lf 761883) (lf 93462649569322) (lf 761883) (lf 761883)) (lf 3506487) (lf 9371720687753653223440)))) (node (node (node (node (lf 1597579) (lf 9298077826646756917264) (lf 1597579) (lf 1597579)) (node (lf 837768498751226002) (lf 9298086856935755857978) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6241820749) (lf 129749620293680) (lf 6241820749) (lf 6241820749)) (lf 3490125)) (node (node (lf 112711552835717) (lf 9298077831044803428376) (lf 112711552835717) (lf 112711552835717)) (node (lf 2072749) (lf 1728568) (lf 2072749) (lf 2072749)) (lf 1908841) (lf 810727101253836816)) (node (node (lf 1253401) (lf 7527028273677414498334) (lf 1253401) (lf 1253401)) (node (lf 59928551710789) (lf 76969975152652) (lf 59928551710789) (lf 59928551710789)) (lf 8389566579) (lf 837761894164414504)) (node (node (lf 26940786663461) (lf 6862999537914772619308) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632900) (lf 90164114620452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3318163) (lf 1135023667417153620))) (node (node (node (lf 13221601413) (lf 954846689523630104) (lf 13221601413) (lf 13221601413)) (node (lf 11363716797751741530148) (lf 9371900864724097204300) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826975) (lf 1099008059235991600) (lf 1826975) (lf 1826975)) (lf 3375457)) (node (node (lf 13892706439) (lf 1134993975837704220) (lf 13892706439) (lf 13892706439)) (node (lf 97926681115943859833552900) (lf 738665108900970504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726091) (lf 878300893584719896)) (node (node (lf 3959660571) (lf 810734800788160542) (lf 3959660571) (lf 3959660571)) (node (lf 8707854107422429315212) (lf 738671706910261268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114783987) (lf 94568939520044)) (node (node (lf 57728186064937) (lf 9298059827641410191404) (lf 57728186064937) (lf 57728186064937)) (node (lf 1777875) (lf 1062939679261179940) (lf 1777875) (lf 1777875)) (lf 3375389) (lf 9371630615761105649680))) (node (node (node (lf 40134926082057) (lf 6641584554839210524696) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228276247) (lf 116007872430092) (lf 4228276247) (lf 4228276247)) (node (lf 1990891) (lf 107756703432760) (lf 1990891) (lf 1990891)) (lf 3506545)) (node (node (lf 10134659219) (lf 1135001672419213340) (lf 10134659219) (lf 10134659219)) (node (lf 13893181639) (lf 6567707499954620760076) (lf 13893181639) (lf 13893181639)) (lf 1135037413930598572) (lf 107213926793244)) (node (node (lf 10671546511) (lf 954849988864278558) (lf 10671546511) (lf 10671546511)) (node (lf 5436465225) (lf 9932505108) (lf 5436465225) (lf 5436465225)) (lf 16980598971) (lf 98966986031156)) (node (node (lf 59926672416811) (lf 7822257255745224917044) (lf 59926672416811) (lf 59926672416811)) (node (lf 794713) (lf 1098969576328593446) (lf 794713) (lf 794713)) (lf 3326247) (lf 6346436645261274316816))) (node (node (node (lf 11476885643) (lf 7822230218754297856024) (lf 11476885643) (lf 11476885643)) (node (lf 11585104751532957909018) (lf 14966620196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676933) (lf 8781713142954398154832) (lf 15906676933) (lf 15906676933)) (lf 3441021)) (node (node (lf 117110136283283) (lf 109957605818396) (lf 117110136283283) (lf 117110136283283)) (node (lf 128107132035269) (lf 765688906225369100) (lf 128107132035269) (lf 128107132035269)) (lf 7315726417) (lf 878294296917508126)) (node (node (lf 24741763391493) (lf 7600869298665473605672) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912858316945) (lf 129752305074196) (lf 114912858316945) (lf 114912858316945)) (lf 16980484317) (lf 954870335869190202)) (node (node (lf 130303739076749) (lf 9371873829932193398836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1007691) (lf 1062942977796063274) (lf 1007691) (lf 1007691)) (lf 3440955) (lf 7822230214356251344912)))) (node (node (node (node (lf 1409359877) (lf 9371900831738748370960) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 1135009369001033786) (lf 1482805) (lf 1482805)) (node (lf 6241755165) (lf 129749620342832) (lf 6241755165) (lf 6241755165)) (lf 3391829)) (node (node (lf 918828891648401540) (lf 954846690329395224) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 69823216705567) (lf 1728574) (lf 69823216705567) (lf 69823216705567)) (lf 860233) (lf 918841536031588368)) (node (node (lf 10330428896601853558792) (lf 9371702681051725103134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100344827939107644646129676) (lf 1062926485121646604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389566517) (lf 92365419733032)) (node (node (lf 31339370061863) (lf 7822230229749414133804) (lf 31339370061863) (lf 31339370061863)) (node (lf 9003002018649834406084) (lf 801730897383931940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761) (lf 139651063988320))) (node (node (node (lf 7231862348606289805445) (lf 6198817661073102192664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 9298113889528636407886) (lf 134702322573477) (lf 134702322573477)) (node (lf 1585320401457348688) (lf 936846584397103154) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490145)) (node (node (lf 26939175854093) (lf 837761893560287260) (lf 26939175854093) (lf 26939175854093)) (node (lf 125908377215173) (lf 8560036922513145774088) (lf 125908377215173) (lf 125908377215173)) (lf 16040943787) (lf 878304192119652376)) (node (node (lf 12550660251) (lf 7527109338470707314718) (lf 12550660251) (lf 12550660251)) (node (lf 100948774286038799349235726) (lf 90169885884436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 206715971502136) (lf 1135001672419401772)) (node (node (lf 128104447385737) (lf 9371864818334892130348) (lf 128104447385737) (lf 128104447385737)) (node (lf 1777815) (lf 127554355527716) (lf 1777815) (lf 1777815)) (lf 3490077) (lf 810727101253779472))) (node (node (node (lf 110512261177481) (lf 6641602569237720039448) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639465) (lf 1098994316951322636) (lf 3825639465) (lf 3825639465)) (node (lf 8929278100447367282850) (lf 13153894456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375481)) (node (node (lf 1220629) (lf 918833285130780700) (lf 1220629) (lf 1220629)) (node (lf 8486430125394151096454) (lf 9002677717688710758412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999) (lf 107214866432028)) (node (node (lf 1253521) (lf 1144001175227203614) (lf 1253521) (lf 1253521)) (node (lf 5436465169) (lf 8707664924895688933396) (lf 5436465169) (lf 5436465169)) (lf 16846250171) (lf 1135006070465912884)) (node (node (lf 26941055082509) (lf 7527172400960118521908) (lf 26941055082509) (lf 26941055082509)) (node (lf 729113) (lf 801734195516145706) (lf 729113) (lf 729113)) (lf 3277107) (lf 9371702673355143708688))) (node (node (node (lf 15944059559947) (lf 7379535382582227583000) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550824091) (lf 14161362986) (lf 12550824091) (lf 12550824091)) (node (lf 15369543845) (lf 129757942218856) (lf 15369543845) (lf 15369543845)) (lf 3359103)) (node (node (lf 810731505810817156) (lf 112156629106716) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8560226109437932765320) (lf 93467883945996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1657385143260479568) (lf 878304192522305566)) (node (node (lf 125905692598437) (lf 9371756729744811786280) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912791199888) (lf 747687701855387684) (lf 114912791199888) (lf 114912791199888)) (lf 1720444884026638398) (lf 927851487487967304)) (node (node (lf 11409866894) (lf 1135006070466150452) (lf 11409866894) (lf 11409866894)) (node (lf 1810635) (lf 127554758180906) (lf 1810635) (lf 1810635)) (lf 3350935) (lf 7379535378184181071888))))) (node (node (node (node (node (lf 1204357) (lf 9371783738148436525072) (lf 1204357) (lf 1204357)) (node (lf 3288670225) (lf 9298059835337991585850) (lf 3288670225) (lf 3288670225)) (node (lf 2056347) (lf 97860293378096) (lf 2056347) (lf 2056347)) (lf 3293511)) (node (node (lf 42334217707533) (lf 9297996766251510611992) (lf 42334217707533) (lf 42334217707533)) (node (lf 1532085) (lf 134154579509296) (lf 1532085) (lf 1532085)) (lf 16577798375) (lf 3506559)) (node (node (lf 2080579607) (lf 1144030862041055260) (lf 2080579607) (lf 2080579607)) (node (lf 7181279307) (lf 1098955282677366796) (lf 7181279307) (lf 7181279307)) (lf 13651140117478999998514) (lf 86867861331998)) (node (node (lf 8412526037914533249156) (lf 900812290893873192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 679955) (lf 765702100364902436) (lf 679955) (lf 679955)) (lf 1148555360443678942) (lf 112163273048140))) (node (node (node (lf 4630814725) (lf 756688302966538264) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412517) (lf 9298113886230101524552) (lf 64324987412517) (lf 64324987412517)) (node (lf 138553297895628) (lf 1062963868517138480) (lf 138553297895628) (lf 138553297895628)) (lf 3408215)) (node (node (lf 9961593097067773902854) (lf 9372080980121890029592) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 614467) (lf 15838576723) (lf 614467) (lf 614467)) (lf 128108541542568) (lf 878288798956634136)) (node (node (lf 10268893333) (lf 774706003769131038) (lf 10268893333) (lf 10268893333)) (node (lf 130306155323533) (lf 9003074034455920082956) (lf 130306155323533) (lf 130306155323533)) (lf 139104664330421) (lf 837764099630121004)) (node (node (lf 31339370061861) (lf 7527109346167288709164) (lf 31339370061861) (lf 31339370061861)) (node (lf 729171) (lf 97867541135396) (lf 729171) (lf 729171)) (lf 3277077) (lf 6862873421732043227152))) (node (node (node (lf 11208302727) (lf 7526983234382605828120) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 1144030862041153620) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990885) (lf 1062947375842574386) (lf 1990885) (lf 1990885)) (lf 3309923)) (node (node (lf 10035389090457605734408) (lf 1134999473395925020) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8412634141899923931268) (lf 1044909887320358920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792478797) (lf 107212585041944)) (node (node (lf 1279072873654468620) (lf 9371783745845017919518) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092566125297806) (lf 9002776801278559600660) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389615731) (lf 900818892459933748)) (node (node (lf 1400875) (lf 9371900847131911159852) (lf 1400875) (lf 1400875)) (node (lf 9076798002143725928598) (lf 91263223595046) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3473695) (lf 1143993478645252112))) (node (node (node (lf 2885787659) (lf 774702705234247704) (lf 2885787659) (lf 2885787659)) (node (lf 466969) (lf 122606552743972) (lf 466969) (lf 466969)) (node (lf 7315693605) (lf 16375513144) (lf 7315693605) (lf 7315693605)) (lf 3506553)) (node (node (lf 46731190542357) (lf 900822184887795740) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259970569) (lf 738667308461096972) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983758) (lf 116561319460892)) (node (node (lf 417827) (lf 7527046293573482151976) (lf 417827) (lf 417827)) (node (lf 53331750395921) (lf 1062930883168108564) (lf 53331750395921) (lf 53331750395921)) (lf 1711436586065690716) (lf 900827140340645946)) (node (node (lf 95119232770189) (lf 7822338320538517733428) (lf 95119232770189) (lf 95119232770189)) (node (lf 778333) (lf 801734195918815274) (lf 778333) (lf 778333)) (lf 3359031) (lf 7822194185559232315408)))) (node (node (node (node (lf 1597575) (lf 9298059812248247402512) (lf 1597575) (lf 1597575)) (node (lf 3959840787) (lf 9298077849736501100602) (lf 3959840787) (lf 3959840787)) (node (lf 6510321741) (lf 11945787440) (lf 6510321741) (lf 6510321741)) (lf 3244363)) (node (node (lf 112711552835723) (lf 9371846792941266337816) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980074669) (lf 14966734898) (lf 16980074669) (lf 16980074669)) (lf 16577781927) (lf 878285499884830736)) (node (node (lf 10671546515) (lf 6346436652957855711262) (lf 10671546515) (lf 10671546515)) (node (lf 15772262603) (lf 8707664920497642422284) (lf 15772262603) (lf 15772262603)) (lf 16577880243) (lf 1135014319085289502)) (node (node (lf 11342766215) (lf 9371900844932887904296) (lf 11342766215) (lf 11342766215)) (node (lf 1728659) (lf 93469494558756) (lf 1728659) (lf 1728659)) (lf 3260675) (lf 1135020368882270286))) (node (node (node (lf 13221568645) (lf 900803493189877784) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864341) (lf 7822347340931912024140) (lf 64325255864341) (lf 64325255864341)) (node (lf 778271) (lf 1071984262045827120) (lf 778271) (lf 778271)) (lf 3391835)) (node (node (lf 13892722831) (lf 837756396002066460) (lf 13892722831) (lf 13892722831)) (node (lf 1613893) (lf 630578718380752904) (lf 1613893) (lf 1613893)) (lf 7181262891) (lf 810731499300347928)) (node (node (lf 2080612379) (lf 7379508364282998194206) (lf 2080612379) (lf 2080612379)) (node (lf 8117504253868195217548) (lf 738671705970737172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135041812513849524) (lf 954857684640038947)) (node (node (lf 57728185999397) (lf 9297996777246626889772) (lf 57728185999397) (lf 57728185999397)) (node (lf 680007) (lf 1062939679261130788) (lf 680007) (lf 680007)) (lf 3424537) (lf 7822104113566684741648))) (node (node (node (lf 13745036271621) (lf 9297870665461944008728) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825623063) (lf 122604673695752) (lf 3825623063) (lf 3825623063)) (node (lf 1990887) (lf 9003074055346641010738) (lf 1990887) (lf 1990887)) (lf 3441009)) (node (node (lf 14026940553) (lf 918828887084204060) (lf 14026940553) (lf 14026940553)) (node (lf 6912811079) (lf 134149546344456) (lf 6912811079) (lf 6912811079)) (lf 68726792233005) (lf 1144021517937393688)) (node (node (lf 10551960965571011592206) (lf 918821191845249054) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5436465229) (lf 81368021598228) (lf 5436465229) (lf 5436465229)) (lf 17114833147) (lf 954862087988478004)) (node (node (lf 1417261) (lf 7379535397975390371892) (lf 1417261) (lf 1417261)) (node (lf 729173) (lf 97867675353126) (lf 729173) (lf 729173)) (lf 3326245) (lf 711647912404434960))) (node (node (node (lf 11476770955) (lf 7379508360984463310872) (lf 11476770955) (lf 11476770955)) (node (lf 3825541145) (lf 122606552858660) (lf 3825541145) (lf 3825541145)) (node (lf 16443580645) (lf 8707908152260916215888) (lf 16443580645) (lf 16443580645)) (lf 3375485)) (node (node (lf 83418980840614172431630340) (lf 1135009369000722460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99135754527527676485861384) (lf 90169349013516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449944145) (lf 13087014940)) (node (node (lf 1466531) (lf 9371720700947792756776) (lf 1466531) (lf 1466531)) (node (lf 5436416017) (lf 1098959680723992596) (lf 5436416017) (lf 5436416017)) (lf 16980599021) (lf 927848738104918074)) (node (node (lf 130303739125901) (lf 7822347327737772490804) (lf 130303739125901) (lf 130303739125901)) (node (lf 778315) (lf 1062942977796014122) (lf 778315) (lf 778315)) (lf 3522871) (lf 6862999522521609830416)))) (node (node (node (node (lf 1335443) (lf 9371864802941729341456) (lf 1335443) (lf 1335443)) (node (lf 1089973376486105250) (lf 954865382027067450) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 8389369941) (lf 134148203675696) (lf 8389369941) (lf 8389369941)) (lf 3359055)) (node (node (lf 774698310208405636) (lf 9371864807339775852568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 138550948823212) (lf 1826872) (lf 138550948823212) (lf 138550948823212)) (lf 860263) (lf 878300893047848976)) (node (node (lf 31337759301653) (lf 7822176178857304195102) (lf 31337759301653) (lf 31337759301653)) (node (lf 100344827939109294114947140) (lf 1062926485121597452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852679221) (lf 900827139132686376)) (node (node (lf 31338833174565) (lf 7379508371979579588652) (lf 31338833174565) (lf 31338833174565)) (node (lf 102762974726248130400632852) (lf 1044925280483147812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326211) (lf 1144030866671910996))) (node (node (node (lf 11074183301) (lf 83569326391320) (lf 11074183301) (lf 11074183301)) (node (lf 11363716797751741530132) (lf 1135019264605683788) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12986944728738600517712) (lf 15838576688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408225)) (node (node (lf 13892837519) (lf 1144001175226662940) (lf 13892837519) (lf 13892837519)) (node (lf 117111747322053) (lf 8560027915313891016712) (lf 117111747322053) (lf 117111747322053)) (lf 15906726059) (lf 837753097467224088)) (node (node (lf 3959676955) (lf 9297969747952281223198) (lf 3959676955) (lf 3959676955)) (node (lf 8707854109071898083468) (lf 7674584206371291693076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783975) (lf 107213927219244)) (node (node (lf 57727649128457) (lf 7822338316140471222316) (lf 57727649128457) (lf 57727649128457)) (node (lf 1827033) (lf 11006361636) (lf 1827033) (lf 1827033)) (lf 3391773) (lf 711647907975233552))) (node (node (node (lf 79791760605864921497911300) (lf 6862945483724127797272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1396149973103820822) (lf 122604942196748) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1925315) (lf 129749620342840) (lf 1925315) (lf 1925315)) (lf 3359091)) (node (node (lf 10403094675) (lf 1144008871808172060) (lf 10403094675) (lf 10403094675)) (node (lf 13490512007) (lf 666609714423037964) (lf 13490512007) (lf 13490512007)) (lf 1135037413930401964) (lf 107214463729692)) (node (node (lf 999886538786652302) (lf 9298113863140357341214) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535523123217) (lf 801722101290909716) (lf 44535523123217) (lf 44535523123217)) (lf 17114816755) (lf 107214464090164)) (node (node (lf 24741897609229) (lf 837768493180338228) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288921) (lf 11140530214) (lf 6510288921) (lf 6510288921)) (lf 3162411) (lf 6641584550441164013584))) (node (node (node (lf 13624500363) (lf 810731502253277208) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751532957843482) (lf 93464058789930) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676901) (lf 129756331606096) (lf 15906676901) (lf 15906676901)) (lf 3473789)) (node (node (lf 117108257235077) (lf 1135017065582231580) (lf 117108257235077) (lf 117108257235077)) (node (lf 128106595131529) (lf 765688906628022284) (lf 128106595131529) (lf 128106595131529)) (lf 7315726385) (lf 774708756708950046)) (node (node (lf 88255274378863047984037892) (lf 7822230227550390878248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912858284177) (lf 130851816718356) (lf 114912858284177) (lf 114912858284177)) (lf 1139548161054703836) (lf 102265520914490)) (node (node (lf 15906218125) (lf 954862083492184116) (lf 15906218125) (lf 15906218125)) (node (lf 614427) (lf 11409014826) (lf 614427) (lf 614427)) (lf 3506491) (lf 810727104206766096)))) (node (node (node (node (lf 4630585349) (lf 1134986279256850448) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 1144016568389992506) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369885) (lf 134148203724848) (lf 8389369885) (lf 8389369885)) (lf 3424597)) (node (node (lf 1171471) (lf 9298113859841822457880) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 1826878) (lf 8523341855) (lf 8523341855)) (lf 860201) (lf 107212048171024)) (node (node (lf 10330573011789929414664) (lf 6641602572536254922782) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 100344827939109294114897932) (lf 9395748876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852433461) (lf 107213658783784)) (node (node (lf 26940786663433) (lf 810742497369554988) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117540287063797563540) (lf 801730897786585124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3244301) (lf 684626310076760080))) (node (node (node (lf 1006706695) (lf 6346391613663047041048) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573461) (lf 9371900865823608832078) (lf 134702322573461) (lf 134702322573461)) (node (lf 1585320401457315920) (lf 1044932977064607794) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795)) (node (node (lf 26939175854089) (lf 900812289282998300) (lf 26939175854089) (lf 26939175854089)) (node (lf 117111478853765) (lf 765686707202113544) (lf 117111478853765) (lf 117111478853765)) (lf 16846250155) (lf 918841536568459288)) (node (node (lf 837756402512576650) (lf 7600896314765679738910) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100949364644900102929465358) (lf 747678905762365460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 206715971371064) (lf 1135014320024813612)) (node (node (lf 92919873962120) (lf 927836087681400876) (lf 92919873962120) (lf 92919873962120)) (node (lf 2023635) (lf 9003074047650059616292) (lf 2023635) (lf 2023635)) (lf 3522845) (lf 837748699420655632))) (node (node (node (lf 110512261243017) (lf 6862963498122637312024) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639449) (lf 14161117196) (lf 3825639449) (lf 3825639449)) (node (lf 1876069) (lf 13959299128) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 15944596496403) (lf 954862082686615580) (lf 15944596496403) (lf 15944596496403)) (node (lf 44535120453701) (lf 81373255860236) (lf 44535120453701) (lf 44535120453701)) (lf 8523735119) (lf 109964249595932)) (node (node (lf 10604445840) (lf 9372080983420424912926) (lf 10604445840) (lf 10604445840)) (node (lf 53331750395977) (lf 9002812830075578630164) (lf 53331750395977) (lf 53331750395977)) (lf 2072701) (lf 1135014320561684532)) (node (node (lf 59926672416805) (lf 7822320306140008218676) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564368585) (lf 93462246850602) (lf 14564368585) (lf 14564368585)) (lf 3391797) (lf 6641602564839673528336))) (node (node (node (lf 24740957888523) (lf 7527109335172172431384) (lf 24740957888523) (lf 24740957888523)) (node (lf 16845856947) (lf 14966669354) (lf 16845856947) (lf 16845856947)) (node (lf 7047274567) (lf 134155988795496) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 954862087250813074) (lf 1135019264605519900) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8560262138234951729288) (lf 801717702841729036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1657385143260282928) (lf 900827138461597726)) (node (node (lf 125905692565637) (lf 7822257249148155150376) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912791167120) (lf 8560036937906308562980) (lf 114912791167120) (lf 114912791167120)) (lf 140204578889967) (lf 109964249792584)) (node (node (lf 15973302414) (lf 1144013269855109172) (lf 15973302414) (lf 15973302414)) (node (lf 2056413) (lf 9003074050948594499626) (lf 2056413) (lf 2056413)) (lf 3547567) (lf 7527109330774125920272))))))
set_option maxRecDepth 524288 in
private def p21352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33da30ec0e50832147c30e4d81859a0bb26a6c41d1a9935fe076814499ab03b466a4593800618cc2c94d7d882604bc694c42f1a510e8629383a09af7041c0904d7980a2048a4dec08513793246217829f192135de132853e8b6f18dc33985b7028d35d613285408b6318342d846218c7e18822d2c5ff0b49185e33f8616824b01b40148096823b04941d6811c9ae70fe41f581449ae308a40a24d6f87060f3c076851f08320e5a1cec389073912461c484908ca3194c3284d6d884a15da69cc3d11a710e861c48423074135ae132849f0a8135a62a58d5a9acf039c0a24d6587120e826b1ccc71ac314fc6a1cd430ce1357e20f80e51a62357668181209ab70a74652c42d1949356613680e50a3a35261ee8d489aaf0f7420f838301ce146c1cb896992d214fa6aac5451aa1334e1c180e719a5354e07d80f50035354628e85e89a9f04d46984d4d810a050a6a5c30d0811332e1ea8c930a3e332a6a4c121197e14fa6a3c5b5028d351607684190a3e33526a1c6730cbd35062de863f0cf134fe2a5851d0ac9329665281509a7b10cc69e4ceb8706334e28d839692df107c1ee851b1a0125b606e814492d713a42b049699966197a2f4c42907aa1044669425784ae09d42f485f38ce617ca2f3c67f0bcd259e27088b892c733bc32e490f859a189633f8625076522e629a853708b9214e1fc8cea8fab1a1430cc6530c3116be45c85af121e214c3ea896312d92596073851b0c39258e085812f085e0f54209843b0c6a19fc2e08c91029e0a7c14c80a112de258c4b489618866139465448538b5e243c097842f02ba25b442983d5082610ec31a86370cfe19cc2e085b719220a644b089628b5f056c0ac87d512da214c21483d5082610ec08482670c6e18f431c8d270ce618fc33180dd01ce16dc30886670b5e25ac29f81230712144c029896507be12441d18967055e0214647cc8f07ee051a69ec54f0b0134ee02981229a73039c0904d1f885e0a7c68f4c9984c2326269bc3d5082610ea697c42d1a5d33de214854d053633da1d0c0f9074134d61ec8d33893a150221bc3d306d610da056c0ad195534c6072814492c304bc143814501ca2582697c29b0af534b623881829a3f151468f8c909a570f4c1b6843899d3104c6744d2999d2041c32081510b9717fc2e545eb8cc617aa693c41307ae33a4692c1211a4718e4690c6630b5d33d633f8cf49a3f328c6754d1d8ce619c42b34cf999f2170268dc5590aae117268cc03101fa004404d4d17871210841d04d1587120e821cec2b70739344e23684d49a2301ec0a34d0f899215aa686c3890739342e31f863c9a13036410a4d07826a0512682c1451a0733342d64cc5825e041c6628150994f329c09044e389c2138c22e4d0181ce33561c18cd499ff152c2b24cfd8852324c31a867f0b82324267dc42d19ed33e633f863499eb10b467a4cf7887618d433f8cf58cfa15ea679c20b194118761e883830c3917be2ff85ee99e318d4677c67f0cf933b633f867d19d5336e0768cda99d710b414f857a99d30f5c21d4ce7826e152c672c42f0216082c14c82750be619cc2e1815099c719cc338461f8cea187c1cb4ce18c6e324a66fc6210c7e19e42b24cdd995a324a30fc6630c3d336e20c8cd987060f2c1cb8cb5192518761cb81210c3a19cc2d64cd7885a151466386710ce61a042bd4cd5872e187c33185b90289334e2b2843b195b32b43384cd18a2615922e4c63f0b91333e6578144999b19cc2db4ccb8a7e332631e863f0ccd331e2a28564998b0514661c5c10cfe16d20bbc02702ed124621082b7073d123e248848f078d3306018809a997f199c2d9c63f0b6507be0b6806f03d6073204ec4b700de07bc0e6407580ea102204cc099000a027211fc16f047d175e23c852c847f036411f8a248b9b175c2e64cbd86460cac2044cb981b200c407e42d785ae006a644c16f191119661ef83c68b131624001464988ee1352322c4bf081117762ba856f00d90b261548329059116a60b4803704820622291c2a5056a148c301864b0cb116660b4864489b705a426d44b58882166432444b3896612d420445918b2217722cac5950b51175e33585d6866f10841964331866e0ff41984a258a1a086a260c169007611f40c24077898201dc0e6464588f6143410d8007031116362c686450881136e10a8217000e111c0c441f783ee135e26b844509b5202e33f85c0901311d42bb436190160dbc1b0880890172894404834f101528961b4835d14452776512851d13b9204665c8c7e901320441aa880899770104240818c9973320c2748c84959f070c0df847109492ade5658539159d1836329860c897706840ca8ab6860312ec27342fd86020ee417e44bb897612e42044cb787c604aa65ac637196719cc30e413b827601e2658c413028610e4657c5b7195b19cc31b461b860a0c622cdc59b0c3532ae21882d5061a0dcc1a241cb839607fa654c55b0b05329e2e0867f0b5532962bd8ca38b9218fc3434ca1826a09d264fc4c1081132761408075039904e6087813902ad326e23784a49933082c12b4c97841608da64ac3dd04ce14fa649c4290796103421d4c9182160542647c40f06ce0c62646c42906e20f5c21f4c8b881e10a41b3807187ae10da036c06d00e2102222cc459088a00dc0c44c8981b20862643c16102ed) (ReplayFast.packedGroup 6 0x332a71bc18b038538d612f81209af309bc6bc4e3390a618d2718c2ad081138be711843a9c5b103421c4ca399f2324a2becca30af938ae2068df51bdd38a64058dee9c4f324c711c299026e18d44058db49c37388c70d44a380660622250c4a1094611722cbc5970005063e0c781be9c47234c4148e2311a238967108c929c47234428f8293119138866648c949c37386c468405180a209bc0384e1b9c3623526f6c0a11bda0cfa70fc14d02bd3876050814e9c3720a44698e19992618e4313866a9c2f056c4554e159c2a21941eb89c29c2b0f441e588668c97147464a460580a2192a2e7c6050b9d384e611839316a93846097815085bb0b741e34e0f8216356a706c54b0bf9382e30486669ad30f646b4433d867a053a227c44f0a5919a6085814e8bf309d42fc867a8b97172c3344e09995e10ea285c50b0a5901ae03580969c0f156c2c3434385aa0d0a702c2610a7d14ce31b8ccd19c614ca701cd170a2614ea700c3f5063537fe33c8dfd9a1610f2680cd01072d37ee0ab80b10166006a6fcc6391bef189c29d4df599f210e26f9c4c3066937c626e8584867b0ec419e4def853204dc6da4ded87ee053a6f5c2d506f937a6691859e9bcf014c6d94de587820d226f1c6391a4232ee0848cba9b7f014c6df4dc189ba15e2163c035058d1f5619d87d50af10bae1ed8513074a0abc1778dc105d5378620283349bbf01ec19a4ddd813e055a6edc31b1bb3184c2dd4dd78a8a37426eac55b0b01374e136853e9ba3137c2bc4dcf8062025a6e6c33b19230fd42bc4853901633bc4298c909b9709b428f80e91a9137261ee8dc899bf151420f851b19be334a6e4c26d1b35371e2a28578997f014c1ed849d1b6632fc6dd4dc5827a055a66ac0e704ce33526e1c01101f937061d88539024536fe24e82ef05da0abc1d8811f0a7603743364dbd8a9a10b26c8c5131b2136ee13385409b730b541a24db7856234c2188c311065d36ce08482670245365e28d8d69893a14ea69bc47309a934c6206851b192632d41ca4d2b8ade1022693c413087604bc31a880b029d340665986370875195631b84388b370cec27e859b0ca933661338120821f043c00d45339ae61592297c533088e14ba66ac3d10a36105c4b4c969072d33162c986289977099c69c4cb185c6189233fc3df1a2919ce13386271b2d19c620f8cfe8cdb144c1d2466b8a363252331c03b08fa0622330ccc90391196e182833a8caf333425d459f882634222c5c31707ea159a045c08b0b16167a329c0dd1a2d192e1318db28c8f144c2b0402f805600bc1cf46438a2603741d1463f882219c2319c41919a918c62148d268c5f10bc662452388323402234c4690a4518b62148cb08c5704dc6b445ff881a33622bdc3d519ed12ee20f8d30887f10a4695417788d605da159c4291a6d067e0cf84ba8427069465d41c9885210fa0b3c167042506360b1818c82cb05940e442a5854a0aca15ac2a505690cf6215833c872f0e0c1cb439587060e5221ec429087910b6216857a82a710bc0a9414f885e053a2bcc42d0af10d062158340867710ac19d433f88560cfa0bcc16102f117e62ff85f88bcb17fc2f243fb8c7e0fea304c63f0c1116f631f85bc8b17196c2c545898cda1622300c66d0c01184e32986128b47194c2d143b38cc60eca313c6630cc1178633185e08c1f19cc30746118ce618422efc6730bbd141e33f85068bfb19fc31345f18cfe17c22cbc5fd0b2d18162fe860485a718cc16945a78c96169a220c66b0881141e32b85068883190c22046298c8e11021fdc63107f5189e31683fa8c1f18bc1fd43b38c520eca304c62b0765181e31383b28617183c18542d38c0e0b4a2cbc60905a5000e2cb80028b1f163c001458b8b16000a6adc54d026e356a21bc429086d36d60858151885e0542684c3d7087310a421c439d87be10841ce457d885a15f2512c16f1a1116660b78a24847b08f42cc4ca9886632a20c4c1690311061e0b48186993b05b464e40db871e036a0c1c169030506160b48184830305a40c043a587120e921cfc389073d0e8e1c483a2858f0aa4163434588620d1216ec2ab05b907360b681cc868f10c41a3434388620d0a1a4c4310691161e21985868b0710cc2c1421b82de086a10cc16f043108560b78214842f05bc10b4581886616022c2c4330b0902760b6809c80ef05b403b4139886a04e20abc43502ad36ce084807187ae10a40918d2300e136c618683329b5f042412d4d478be6170a30fc5210c3d17062e0867f1a8d36b620f8d069b4314846d04dab825e347a6d4c6790c2b18fc30a461f8706107c30f4da78c4219e26d2c12f0289368e2a2841f0ac9187e2b280ed0c3d33a62148ce899a70f7420f8cd29b43107c66a463d87aa127c31e843b885210ea338c3d50ce1367e2a585e89b3b341408e4d69820e35a26cdc545083e1474338c53f0cbe19cc33885649b33197c29d4d9787ba15026cac42f020e05426c9c41901ce341a1a9c3531b0114061b585009a5b05a46964d9181ba34526c7c5530aa211726c6c3750659182e331860a9b17348c08e45bf8bfe16fa6c4c12f1921176e32d85da9b0f10a467486350cfb19fc33e8d2f8a9a34ba67dc4130a9a04d414e8cfb075a32926bac54d053633ca31ec63d0c7e199c6ba43a187c20e82048c091003536161ea8d838826)) (q (ReplayFast.packedGroup 6 0x7440ea81d3173a31040fa8b0a9d67153c2c18433097a07bc75c81fb084615d42c68eb31d5b31040f08b0a9d470a4c145850f052a153c2c18d3d1d5a3b0c6038c111d46094c0fd8bc69d870a4c145850f181f30841258c0e9d5b3ab41308ec184ce21b2756c50f0a9e160c6038c1104a609545e3816b1d5a07ec5ef4ead9d623b043a288d910da138475680ff13aa039c5a64ec19d8220b436e84e11d5a03fc47580e916993b0676086bd09c23ab407f888301da2d32758c58d0e563ac2760c3dd01ca04845a685ad01fe333475b814103ae2e4a75fc06d1b9d20266078c190446088410f8c3916aa39bc5cd4525884614944048d0c9d47301c608827317bd357675680151d4518ce09a8632977f0f5413681071ab9195666686548bcb35bc07686230bca08e25c6cb8d177e07545cc4aed95da2efc0f08b989d7b2e6c57781e117813aee5f9821f171d3ae603b84bd193a102275bc423077605a401d8189088a11247564bf797ee3ad661081d103aa074c5db8c6903ea2c7a72fce5f0a813ace62d825317ad3ac62708ead8846153c45c85251d5a15da0d2c1a516f53abe6078ba703be31425f4c29918912f761eb8d5c970b2e145ee8c0b03a22e8a5eec1d503b22e425c2cbe917ba077c5c24d9d882603946ce4ea387763a9c75588b9001e3a8a742c3d51d092e960368629012d2cc67578eb1174a08bc5984eb1845a08ac5af4eaf98862d5c1188b9c989b3114629853918993ab61dd80391a1a11d4755c017003222e2754c03102013a9e004800b1171052e4d68083100505060a083ed02953a961b883650f553a8e07e801b05520e7a750c4111d3f0f5421d4d1b8b06161429b8d1a9d3b103c21c4e9b881e0d9421c4c8f8c6e18446668413191d3a661eb836d00a607246918db2807700dc01d839e9d2f19844e7468982160f5414f86891bd338cc21d4d338c4e34846f4466187aa0dac3308d3289230f7c1ce84910a26037472e44998932132c2648998893327ac26689a0809b12640264e9589ca072a749c3dd093a014c09185b105dd3a461ee81209bd30f746f48c949cd7189c69a4de99b22048269cc4730a5900e668680391a29143e10b85110a1e160223cc52d08f20e7a01cc03901f915f614f857d1b11259e1bf837d0c8b0f7c2484629806200d41cf4595839a01dc32240ab91721612054c0a90156006a0fac03303e9131e6f48d38860f16044b3858285c70db473542d387e20c1418386250c52010c16940f187ae10ea026c35f08220f5c214807102420074171804d05ce18941f8838706320c5c26386290b2a03c2651c10b025e0a7c65181509d1f0ef41e182fe999332546648ce89d1b077c5c4459788fe165a745cd2f12b1148629085fe9a0310346804e898b9e0a92743c53f1a8615aa742c1091ab9178e6b780ed0bc539ee31b8ce89c9b04247264d5d81ca104c6ae8d4e9a93144c6a44c99993239ec6f74111880a160a087c111021d3a0e07684190a3e25a26bacd750be61a046974e819a5e22824b4c3cf12d1382e7058540921f10ac4874e7d899239f273fc085083a051a73ec54b0acd379e1ee8de69933042c64c4e7b8b9217b273cc51d1b3d326614c8c989cef10446b043fb87f619e257dcafb160e075c5f14e75965630e40ee8bc2992f133c2b345e38bc6325a6b0c51d1ac139ce28e851b13ed39c614c893895f707440ee8afa9cdf00dc736c47b031112261ea8488994f041c6538d949cd7014c0384cf199e210e2244c3cf07ba2272243c489090e0f1a734c40d072d14c623d853099eb33d421c41f588ee07d40c44e6782123262692cd251915399628f87f89cc7342c21c4e618a7e397e66484389ca70f74729468987da0fac65245ef8bde1a2272ec1091a91178e31085e29cb7147c28e889e92c7258c697467d8cfa19ba6b0cd611a7d03c607880810b25396609a841f028d395e1b8843c9cab104c704c3d51c1136962098da49ca7104428e8e219c4210ea728c25f1abd393e2e08d889c9b03943184e4b853e35f271ac0e51c6933d667a86349a8b04d46a24e49996a35ba723cccd19c1040e0738b6a81ff040c00380fe9c8b0d9c042862c9c87039c3184e399016362270dc4191c72324a70ac6711a0b338c2e1472f825e039c20c8d051975163670d872f0b1a38526e5c0e51b9538564e188650212099c31880e5052626726f1ce290b69372e12f86309a1f00cc04b458d8e5e386c2c68867192618dc6598d6f052621722c6c7310212372c149899e8617163418547319bc6324a397ce1b1a1e390c3978924800712d402580028e5f270c0ad87e71c2a271420f843b0c723484313863719c63334398872f10ca04241338c951b7636cc6ac81210a2a146424b801d0096267406f8287135604d42a581470ace01f42628cc49c87390c4338cd51391390e64986391a42390c65d88689c87324c31b8ce31966390428d8d6f0ce22174143885e9c83324c31b8cb319a538ee264831a9a1f385470d814d02be343c43289c5025e270c6748637199a12ec4ce8d7d05320a1c4d54d0f883238ec43388690a3634c464982af0c6e18e467186271aee14ec2d78495093a218402e82fd06f2343c4314e3b825e38ec4b789c88c9312dc3244ccf81ce10646674e3f9b5a38f66578ce89c77039c20c8ce91c7318dc6668da4999f333c6744ccb84da) (q (ReplayFast.packedGroup 6 0x3aaa759c369010e133418d460f875e183a2d8c5b1023d1296157831688db11b4252465b860a185c2fe83af0cb5113e221844e8bf317e467f4eb18892116c29644538896114c2524ead889211442524eab8a3627ea753c44b08a605ac0b484a503813a8e02e81c29cfb036410d4e6f80ee1022250c4b70399122e0e284a10915326e14c829f143d172e64a85cb1bdd122e0e281bf0916326a675c3cf19d5398e130826710f538d61338c649c67111422a852c84270a7c1094e2d888a11542954b5d843e2d72715c3b70811383623984750749321e2178c869c03339c4c04df78a3a34c21a6c34d1d39348e0858d4304ce348c7484deb88ee0622090c29f02410b6e16d83488f530d7c1b387a89b7b32b467f4dbb853a36f26dcc4cf010e0c6a692c1091a4934c61ea843b0c72189c6e942ff84ce397217ec2ff1bd60bf218acce31966106c1e7851b072a0c54698438188f614b216ac34706920b541c04db780a60baa6d9c4cf0ac50c5618a856082470f740918541009212540e14d43881e03c269ecd430a7933b60838d5a824304240908ca70b560fe46764c358ace2ffe1f58e0097c714742648562971b2e3456dcadb03be07445ff4adb986a07645f1410d821a036a568cadb15a2077c5694c1b8726306a13ac6810be609d2698c383082a183a372c6e50dce006a672c51d19ad321e09b8e0c86ef02bc1bb8db88fab153426f87d498e3104c6f44c6f883639f261ec13719c930ee0848e3497e30f4c6db4525805614925f7c3cb1a61141e1ee8dba870b0f746d941b1870a141a0bbc06f036105860b08176848f091c7374965883e25925ecc3cf0c3d2f560768e1a96cb10dc1b5863b0ca2140a32cc3890cb10c7e1b3831f16ca2bc230fcda107f2187a5e9c13d086a15542128408979f2f3c3a9851b0ebd129e2288449094d2f3e28f851d0f292f36731867896b70de45ad4bc58552116c22483e1073e343407c852c9677369c2b14abd80be2f120d2cc6f184a13b4638419f96622da410f8b3a833306940cc819f16fe06a455e4bc585520aac1f182fe97572e845f781df17bd2e860e881d918292d96309863a96b70aa4155805b07c60bea563cb01162e075457a4199834a2b1c5cb81991795103620685b715e12d0e0748b568a4702240a0417b82f6071225cc3d10a45121624284b908b915ae1028b428ac7158c1f5856a9687132c27f4b3f853235f2334c0a10cd12cde31a880b0cd12a06719843c94cf0fac1fc8d2892c70f744b18dba859300d423a82c884270a64403416382c6084a528c50502cd123609b8d94837b11c40de802d030907f624681fc949f23ac14d8906949b29445268a67035a293a526c1b3034e2932528ca8114d606a45284569826a25ba256c4ad095e0fec2b44b158172057a246c48d09cd050e097841302852bc61e58e2c957716dc21e45cd8b9a0592011c023190d2ad607282690c612ace28682188e4f1c9c5b28bab044a30f2511c22b04422e42393c72716b608ac5d04727843e088459b46858d0a08ac1108ba28d0b2ebc1128c408c330d941ac836b14451796160832c87570f4c0e4433b87b212746fb41b786b2137c2bc86850d0e1864685833b075610e20d8c1e70066026a067c3c107760bfc17c80cf06f906960d281ab034206dc55941a5834a06c40cd8aba834b069455a4531893a1dfa292c12900c112f61df836b06ca1dea1dfc77f06aa1e3217bc5a50c81094604280c6830711ec0c141038a3e1792061c033030102f6149828b0a1e0a5469e83bf078a0eec2a785830866040c0ac815d05ee094460c80bd0e4e12f458a81dd03c2030a25ec2530a4a12f457a81d103aa2b9c5a18b168a4b074c0ee81e1167e2d0c5d940c397522d0c62b40bd81862c6c2928c3b0416232448f87df133e04d408583d5082602f2292c299123e082c62240c3919624843f089ad021604bc1ea8413163602f605e80c31bea053a128c50f181e098412889951192247c3ef899f026a37bc1ea84130b86202c6668635028e030c21c42518a1e153c2c1852503f60944624824d17b109461258251179d14965fb824b17d6074c58942f7813210940368097005200c4095410385160a541498d3d0a9e160c751810304c2099c436885d0d62139427088730a4a081443a87a5079e056c43b884106b238aa081cea305260a2c28782951a7a153c2c182f718b614c43a188d910da138429280ff0206275225ec4bd03de07ec5784b3f97de07ec5e947279d862f9c25e81ef1d722c2c2ba8bcc8a6314c459f8ec30e4e3ac259fc253167e3ac40e881d503a62f145d784b10ae214945d880ff04522cca5e2ceb701fe2d0c58b8b67006608a40c4847b18c52d0e25884771d4e062259fc16b02d21c9c0e88b7c8a6314c40b5816d178a094c5f345318a6a2cfc5f38eb10a623adc2928b870962077c5f7453181fe2d0c114822517e214c45c34b3f877e153c21984bd03de3ae429281fb0aea15cc2c680ff167e094c7564bcd83c2310259fcbcd17aa08a459f42f785ee316a5f6cba903a22fb26aecba90a6f315c0fa8b1485ef3a8c149828b0a1e0a5469e83bf0a9e160c75982f704e62fca292c3bb0a9e108c2928d5c85ef0eec2a78be71d86163421185251d6e14dc1dd84e11d563a9c07e8039073e0aa445c816b173a2f340ca85af038206fc17b8c9a9d87) (ReplayFast.packedGroup 6 0x13662b88e3309b10bb61218e6c841b0bb416b41b18a2e08340d84cd18a863342260c4c1074538b669f8d411b5934ce0848d329577104c09a85cf81062aea0b0c5cf02c1000e02780029b730c146dc4df782561fc264bc41f192d36a628d8d009b4f36a42b34d8b9dae0fe475c4d7f84d22f7269dc41f1bed33ae71e8da48c371394088c1111e350bae0978e7e823f1074042861a823b0bac06e811d023e14e479a41499a8205222c1c4e50b0533666c5843a92d3147c136896880eb01dc25b8075039932861eb8ce90c72348461d4c4f86fa0e741bf45cd843e313a011c4ab0046019c2e6481d970620721c6c38d0435207640e89369707147428f8956903b146c499481b83b62e0a226c443089920667168d36900320042ec41f7864e07da400c51b1cc91fd628d86711b4e33aa2e0cd89010617023e6c0970f830264212806c8f5f10646bf402388ce078c01145d98bb21fd43d7881d017a206c28e82610a5e319a3d7c7c110320f5440087af02b231c43e648018f8217643fa811504da039407f8b6a8bb30a1c2ec47e7883e3c1a2ecc8191002328440e80bd103610442ec87e7195b3b8478445d985221762650c8011a5e1a1c68587c119f633a43e681590f5d17e66568e9c8bb31fd440087c1026a20641308e77103602f440e82758a9a0a6c10582751a5d17562098e2e8b4f152c650442d8be61a0421645058a9617e2232c10919b10b1e6668ed6831b0f5c61d41799a160aca077ce0d074a345419483df058d009601280ee82cb11940bc40018baa17640c6800102c90b5e1ed8d3a80b30f8c16b801b00b20bea02dc617101604bc77e402f80b60f8c21082b70c8a0de401782fb01e60b5c046831081df03bc2d382b488d30e4c282846896c32d84115822518892d865b5821f16c13d1e237852c9e8b13c427b8c80827f035c09f433f89be0cfa59bc413025e2cda48ac91b0992245259bcb3708793d063bc879b0eae339c38546fb8e1e1bec1308f409e87107420f8a369cbf0f5472f4f4187aa104472f4f3f8826050c79ecccd0c6e10f2764c51d1d913bce1ea8ef29e770f5469342f785ee031279cc97d12f222ec2098f389dab32bc6d64df987aa12746fc8436830f05a476a81869e7315ec4b84f37871e0e240804d2b8aea34aa32acc310a7230e2300c601186213bc615460189e613c4639450d8a1a085a0a9c13702160a640a945d18836021432a8e58854b118c0b182a50c021742311cd6f01da188c2df814085db0eb41d882ec9e6b0f6c1d8811905d935961f08d649e6716fc33d8cc6897f12fc0e64bad87aa072219fc61719de0cfa23cc3e1084211e468b41a197262eb40d08b7c96672ccc1148bb09e6303943174f2f881e0d9c21e4f2d96f2319c1158bc29923035c07e433f99220cfa795c007000a09ec0f281cd08aa086a73bc3d51ced3ca60838dca99f337bc67c8ea09e4f104c21d4f2581ba3c8e08d82ea85b7039c31740b5816a0b6a790c61710160d0278fc41108793c7631b8ce31cd3104478443ef879639a2169c3ef05a5380e1ec8e029a67099c69944ad895612b25d2c38917493a4e1b78e929ba70f746e94809843a2022248c267092139460848e509e3737942c24dbd882236f47654dc1859637041a44f198822180a78bccef1b7532960858ca487570db41d54f1589ba0d1a789ccf9087900de01b81889da339b476881889e230ab415483349e1f15142b34f0d89ca0d1a6cac5ab1a42202c31c8d9485b70c3416d4e8f9a1617246cac0f107da3652533c3d7020e0a7c6f48a6707da32926fecdfd0d0d04ae02f812a996f017c65b412b87c63a3c0954d7b87aa35ea785c4111a7d38c61c58e3086eb0dc40e44331866a0cc4186837e868f02bc1ba830d068d180e65685668b4f169c3014f098a963c1e26585669a9710c46a5433d8c2e202c1fc83f506793c1618687ac9a9319141ce80dd1a913c0e1ce888c868302841a04ded809205ea1a0cded07620d02281c4cb040a140a4b5c96b0a753c062728eff861a0dcc1a14d7b84da35ea77ec30501420cf2653c29904ce329a779c4131de610e25b2c49d16c939267248c929df7144c702461d87aa31c200bc10704da1872004c009002e03f277cc6271d6d19fe289867e9def0dac0e44501943e32644ff435f893a1402158c35f056100be1f180f7005d329e06e8ca68cff108c33f4ef580f6050a779c637199a3692778c47508e63432777c51d1c093bb66d68eeb9a0635ea6eccee91dae37645ff4ee9883e133c76b8ee79a82159a772c513074534a614c8d28889b113426a4a0386d60d645014edf9dbe199a771c4b719393b8633c8edf9a163a82563c4c3158e076c0f08bde9dbb146c6cf4d29882234a276dc5070a2a14640264d479a8e09da76cc1ab0a813b5e20e8089028d3b56224801a9da714a4768c2c107490afe0418146807b132c2b1402f857e00bc314803b00793b3e264841f010a0da40a38c358b7616fc309867b186933ae20b8cea8a1714bc20283ff0a160b04239832c9d9b150c2f44ecb882210ea764c4111cc30f547304ec7993223ba2ebc39f0bae34522c5c41b0b153b160428ddb1cfd32de0828cb6882b105473989fc9d73106c64b4415843a39cc28f8a4485630f6420a82b1072a14e4174461b86a2186a18ecda906393ade24e850685af0aac16b4eab8a3a)))) (q (q (ReplayFast.packedGroup 6 0xbec08c8413009a0f541ac84390c6e338c666815d06fa0be409a8341178a0efc73f87891dba1e121dfc6a118de1a721a0c42707c2104c09a82a9028a03741d185131b3e37e43c042fb817a0574026811908260f541ac84390c6a33bc19c86a315760a543a042f987c60aa415582f905f6017c25343398a9a374207bcce901ee18da19bc3d50ba90cbe06e8513135d0466026842b0dde04d408c83370f36152c20f832f06821e4c1c183cf0a361fd433880dd0cde19d467185fd0c4e0ce46bb878b0c0e1c7c65b853086831e6c22b84490f1e1e1c26983fb0992056454c82990e150cbe37783370f36107c2a58119026a0134215832f0f261e3c3c3834f0cb61f52197c6ef066e1e6c20f8119026a013422d844907060e4428d83fb0a5619c43c3866f1016185c1978ead0a6231fa19bc1190dde02f43ce83370f260e846ba8756866f1bbc026879d0a9a37443408cb31ade0cda197cb5b0d3e0d741a081590e1504663778457009a1144363832f017a139c3ce854d09be3744341811912d21e4c1d5833785261d5a08cc60b0c4e0f74026842b1d5a14c41df877f154636042a082cd02320eca197c04d0c1e1b1c37782a9055a1e6c2a585690f26108433983370cf216f472c8dad00f603744b3832e866f1bbc20f854b0aca0cdc2898c4e8ce71e6c15482ad08ae1124339832d065e024c26a4673883e0de429880cd05520ab419a84c30ace19cc33a40f7883e0aa41568ccd19c6051c07b85668c1f1bbc09a845708921e1c182834f083a183c3ce80bd0f36134c2648749954e0fea307c42b0a9a183a396c0dd01ce19143ca4117882618dc6668d4f19c618d41ea827108560aa422b80150f121d242a58d9f1dba39646d685130ace1e1403d80dd07460f7c3bd82cd0522073439681e1158e076c53b81170c4926f620983d5087218dc6718ccd05520ab42a585d11cb21afc2b3807b084237ca4b4c3df08460aa4005801912d20e7a380c7010e1e1e3c76e87049377125455e49b59c7a364a4d7c41f1b5a26862df867b19fd25a6686852701f90fee2a5842b060a0fea46ac0a10d451e465e08b2903ae300219bc41f0a960aa415686710ace146c26183370f251e3e2108bc48f1b01ec72c478b8aca338c6cc4783826a104c2cf877d810616da3b7c25f041631020cfc19f1662088c1138b328e9723545ca8b8903a62ba2381cdfd1a5d1b8e6fa8e108d83144c33845558aaa19b621a813d1c6101363b7878f009a1d2c33684230f1a1b8c724878a8cdb01343a582a90cda1b040ac87030f1a0f5437184131c9204bc793878b0c6e0f84666896d073d19b602681150f1a1d2c154800b00321b8c07e8413075634c4336878a8edf1dbc02682610e950136143804c8edf1df431c8627009a1dbc28e82870e951df637182b30f191dbe3c683d50a7d1a361ea8da8809b1dbc4b4878f009a1c0c67c878c809b01340ac86c0809b25a43c7876f0dc6152c3c8826702120134318878c809b355c3c583dd0d1a0aa415180dd0f1a18fc67485130a32145431a86370c720e941d186110c4e348421083df0a821e0c026877c92d31e44149874a92530f8474347918ede116c00c821d04360874130820b0f221e3c758851d18851e4605e89290f2125861058c42833f2cc40cf8221044a2ec2494cd750dc50bae66682ea8803100c20083c686a70f4c1a948d591aa07740eb8be091ab2c0c0e88af690d304b46ee481782e62e4a3f5c3dd04da357a39fceeb02811cf6135826d10b51cee2118d0c8e7302240418816858f0b1c31b453399d20394299430b86e22aea167c2cd059e0c2a1e6c3cd1b2d19965808ae703a22bd2306c68516cd17be6858ce886330a6c18c8d2e8b6703040a045978fda26f446b43f1859a0d5426f8dcc841b014c24e836f1a6a1994333860d0b6608321d5c0e5083225a21b9c197182501660728da48097012c494805910d227244d089af053235f218cc5ef1ccd012e0ad804a809f04242838cb10709012e02c886913920f5c21487eb02121cf439c82671d3226d41b989c509220f7c4dd840f19160d9c69286350c6e397c0388e6101ba1844027804b0a260e8c15788d5010a047c06f831907e20c242cb862486e7016443489c904ce042472188d480b3016477e40f78986377a02cc8d5025e01644e4815d0fd6324c31a880b12c101664e4815d0fd601644dd8f2f0c6e333407b8e7f11a903de0ac8929025e235202cc159125227141d589b511aa04bc4e484130c8a03cc07b80dd08420adc0ae87eb0e7e1cec657843d1e7e18d403d880b00b20dcc33489c0995f05743f5837113910c4675c8f2e80b30c4402c49cd810a3cbc6578140875705743f589c90756273477ec15912513a1e07c83a2939b235431a880b025e05743f58961821636246f78e1d139a26bc4b089c0934324a44e48e87050e2682743c869020e372c46a4d7d9afa2352307c4df0c1e15e21fdc3fb18dd1f563378c6e8c1f1f54307868099871474743403b807639b20a8c12f1b4a330c0a84eb9995e39fa74ecd891d3a170a64fcc9f0509060e12181829d0b177c2d64bd184be3a122f1c51f04c2178a5e3cbd103562f1a74ecccd1cfd35e61eb81091af117262e48dee85b7106416d4d5f825e041c6af4e6587c23432152c2e7003e13341524a5182362152069c0d314a1145e3de851d0f89) (q (ReplayFast.packedGroup 6 0x37ba12bc4130dc507e620e81f907ee0fd47738e7e83f31074042831b1d8a184c1fc86770acd06d609782be8347042c0a841a1830613020cece131871066e0f08ae68333066c0cc81a1033a068c5cb419b83362f1c0d381af1795066e5be8b7b036a2dfa0ccc19503360dca08cc425052d044e00281cc82231ea43d883631115029656b8add04462b52045c83110fe35d444b40639aea1ed202dc3511b710166199837f05760cd2027c4e5016e0442026c065014a022a00bc20b053204dc085825f1e620fac12b400f809e018c007812f00b60134085801702261a2446a8f3a802f057400b404f802e0574007804f056618e4313863510160f5400b8063025e016c02681190332016477786a0833319a434b4119856618e431386351016104c097866907aa0aa4350863d0d2604646fc853b13761a6a08cc5130a3624a42ec404f802e0574031804f021632a426e805b0f36003c097804d0d3e38742e3865106ba15ac144873682271e6c68f879c802f018c007805b009e044c1438489179e046400b87930f2a1d4c2098532802f0f8c00b875682331b1c3618e490d69044e0278287009e044c02d84a707763752089c45700b60aa4005801908a2112427381131d6203f425383a507be1084756837b097a134c6398c7709d231e2089c287009d003e377805b001e1b8408986a5009a013c378811907aa0d3431b8ce31b660a2436a41198552144c28e851b0dae24a43734113809a003c02d80630dc2046436f83d50de20d3431c8d210c4e18dc67184c90ac60aa428d86e707be044a08cc10707aa1bc41a686391a42189c31b86110c6a1a2c1518bf11ca6099c76d8c94801f016c37886ef001e3a8431c8d210d4a0f5415481190a26146c3738421077d046602d86f10dde003c75086390c4e0be2007c05b0f1e057402d86f1001e005400c800b0dca146c3778063009a1a4475080a106b618d419e85e881ef0b1c1a640cf8106031202dc28b009d0166050835b166d013e07b86dd00c6013c06e80f7009a1de41ac8ef2809f03dc031814d009a1de41ea83590dba04bc793863510160164027805b16b619a434c405b8c8a1dd436e86bd02be039c1bc8b72809f03dc3bc83d50dba3c9c31c8d210c4e18d4026835908561d9c756849d154a31cc1bf815d009e1af202cc3d50dba3c9c31b8ccd0c6a04bc1ac876d00b61a640ae86bd00b21d143b68ed705221caa031c0f7019e018c3bc40cf80c6046406781990dde1b1c1be879301ce0ab41c58bd30f0e0f7423285ad199a0a3c29187368333018c08c86c702121e6c37782871ab21d5a0c2cc85055631b208cc159019d018e067815901ee046403186bd0ece3a640ad8698827b0424312406380c604f414384c6827b018c24f83f080c70df414480631b8a0ef414384a680c70df408c800b001e056c031813d089206640fc8185050e06240df4199850e0aa4005845b00323ac410c80fd050a0ffc1d241858016003c0318451089212a40c281990e2e1aa474c869285ff3ac407e83a482330bfc08c8341084e131e1458bce884f0df41ef84a686830a1c08c42ff82320f54026842706fa0f7c25382ff0d4a104c0ad868f06b6072431b861119c60d0414686ac86830df43668db906821afa17fc3df07aa0aa417f84c7073d0bfe06e82fe898f102c71044a78552002c00c80fd1d620e8a213c427093f389466486e6884f04641f8c2ad0716109c5e986cd0d4a1b0c1ea861f07e1109e1ea804d0d7e0d3431b86a50d8632cc6b783f1850e1ad21f1c0e71a01046607b86bd07c61dd408c80f70eea324c31c8d210d7a0f5423243e38d7a0f5415483df0dba33a431c86271a42044a1dfc3a501ba11921bec4230aa90aae1c98b76822732543218464819f1c2c026835905561a9c06781130dfe1b442cf86350c2e33bc1f880bd0e21044e06782ab009a1c2c1ac86a70da225a41338109098e1c12067c2ab0d4e0134385835907aa0aa43878411087218d431c8cef0c4e375c38884330cd6141c64a8eb70e0a125428986ff02260e7406742ab809a1c2c1ac83d501ee1bf4155871105161c3c2088cf11bad0aae1be83d50da2104c21c86390c4e02f41df41138d4e0064155800f0226196475b86fe86fb12741be86fe877f1c3c1ea82a90df614ec289851b12521c121bec495093e2af437a4341855210846868cd10cd9046607386dc822f195c31b40f7809a04641ea80f706b2045c3788411087218dc6718f091e161b5414886d685f33254352411786b2045c31a8bac822f33bc19c80bd0de503de026811907aa04d42098359087218d431b8cef199a0ce417c80f70682353c1a0841305520bec0a2811701ba108c05e83a50a4e1d921a0c0bd0d9d0bee2098d66822f02f43cb40f785f20464209804d07aa0d6421c863719c6333407b81171e123c2c338851b0e660a443a94117882604d43668d670f2903de026811905f2104c1ea8359087218dc67180f705f631bc08b86be85f703dc20983d506b210e431b8ccd026a1b343c48d4f0ebe3b5c148804a81ef104c1ea8359087218dc666813501ee1b340a2841307aa0d6421c86390c161cb43c0849d06a6046c33040f78842104c1ea84390c6e338c09a854b1e1203dc4de85670d5a1a3c26180931e210be617d8119082601341ea8359087218d440582f9062637bc0ac870085f3) (ReplayFast.packedGroup 6 0x101c10b80db00b205b6228849e80b3153c203840507fe013c0ad8dfb00b21fcc30c8db713b90026047801b007a005c2ab854f07fe00240b686b10ad21d3c2eb83df0eaa1d1c133866082db005c00d8e79011e1b1400b801b011e002401e816d089605bc2ab854f01ca14b428e845e85e70bcc1f244a990ee15a44fb44a781ba1fc41b58f230cc1127e09a841f0a860ffc49a83dd0ad20ed42f48ea1126624c428986370c720e74666860b1a4224bc0a2846f86d63c94330446984e63aea232c9e712de21c217fcdad055311942dc401999ce39e4426400b8032002c15482fe88cb348417c445f96de2d1c1398b5e881f21dc76e887487e333344b643ef9a7a19c218ac37106290f8e5d98221174d0ed61b285f918dd023e00b803d0036150c1da8d51011d0ed61da815d02b2023c1b88cf90f910ed61f1808f82b2155c2a783ff011e0ed45ec83f119ce2552047c1350a9e24d41f783e1011d0fbe2978e73053231aa1f1c3ff02b204d420f85570a9e10f431a863710163334671814519fe03741f88def10390ed620f80dd1c590c5620f843d07c618da168ce570bb10ad61e58da0821b0f8c73d40b5800a370a04ac9a10289024e20f8e7f0992021461a408f87c60a642e18db48037005c01e841f0aae156c20384050a860ffc15a87430e8a275c21483d505a20564496812f1e4e18d431b86391966338c31387e7132a0ed44ea851b07de0e5418a856101ba0abc4e884c3065a0cd41a58093012a023c3f7840f13a6139405a801b042e0432207c96b1e410ed61ea855b02b224b47938637025e103a168c55b056a005c4eb83d5007a0ffc4368ce90c6e18e465986270c16348466989d505a224b41da83df139e056c1b58dbf0fdd0ed61ff8d3285a3156c15a803d002e275c436812f19d218dc6598cd313aa18e4690860b19c633341ea841f0a860ffc0a283e30aca0f7c4e7866106d6046c08e42b5802e00f420f85570a9e156c2a183ff056a0b440ac89430a3a04bc2b286790b7a18846b78a1712da0fc2168c2b5083e156c2a1851d0aca19d43138dd3110900f600b855b007a236447681ab87aa147476f8e0481d3180c21c403d81d2238401e8cf9002d03a601e8ce7002d00f601e8159002e22b473c88b2807b00f400b882b1cf220da01ec03d01d2238201ec0e9002e155c2ad88ed0a3a09b401e821712c100f62ab854f0a5a117c2378381002e03a42ad83b511da09b41ee851d0dd21bb42a1804f120210ac10b8109041606ac0c98eef1ac2197432f83ed07d2179c2f881b1027a338c13c8259007a0b442b184ab08af12d400041ab918a2e7461f81ab180d0ed607480170ab622cc67388ec81d3005c1da855b11b203a420883ff0212099c22888ad02b63a843de863905c634cc1ef88da88a304dc69443b5802e0ad628e8ecc83930ef401c40e9822a005c2ab854f0ab603fc29782170392147413680e91886082c47541c9802e150c46f82670a3618fa074c26d01d2147c5b44017856a153c2ad801711de082c1da883904be155c10b83ff1212114422b8c99116a056c0e483710f89115e1ef866111ed114641c825f01fe2d0c48241c987ba332c0e489051a6618e21e8cc9911690ed62a7801702b222d42ad88ef08a20ad200bc01702b20ed41e882b488a3150c61e43d18a9e156c2a18456876b0ad42a7855b076a25142ab8217077f082c23243b5802e0ad472a85570a9e156c2a183ff025e36943d780dd07e20efa00bc01707a20ed415a825f0a9e156c20980e519d218c431b8107199a353c4a2401787a20ad41da854f0ab6005c50e43d1856a0ed465083d1017211421e8c54f056a32842ad8a1d07a2291409a80e5103e0be465f85ad145633342488e7f146d0ed615a854f1146104c1da86370a9e3a7c45143b58a9e156c44383b5109e178c44f826111460f542098135199a056c02787b3113639fc1ad8145112a10e406e86450c7239ac44643b58a9e156c443854305320ed4679446584c2311222dc22b173d115e50e8c3d12b511462a7843e85bb110c20183ff0072343400680d5057a0b7200bc01712b511261368e9087a30f446a2443f82b6207a15ac54f11c6112449b84510a9e1fe40ac887913fa104c2ab83ff02120ad4133843f05c634844f18639191634244f5835b1dfe27ca21fcde705f232ec21f89e2856b153c3fc815910f227f4209855b13b204d43ad875f0aae10142a183ff09ba013c27189f306b6167c3c186350c6e012c15a8ccd13d613440a2814705f6037403d89f912ce0cca228c54f0892056c49b44498a9e156c4ec88e3066e27f221fc9f901ba0f7c2eb4427882610fa207c3e107c50fc61f085d68293107c09a81490ce10f8e20f854307fe333467181451b2215921dfcc3d14310ed62e485f6871b0e3c1c6438b8992248a1bec8d7053e22aa1bdc5711a6d0dce0188f3686c70ed4715435186a207740f081d317150d461a88aeb03a22be21a8c1d503be2b821a6c22d0b990d0678c81c8867b199419e8b9303a62e1a19ec1dd03ae2f7a067c205019d08a61148468863f0d9c2e842f987ba119202dc41b00b50a3e235828e83d307a432440d38452034a169c4b11a2508ee11d8f2a858f14247a342bb88263d0a0f6c1ed1dc50a9e15382d2856b10ac32d42ad881e0c7a155c4211da10a8e1e98ef6851f009c15a42859c2a))) (q (ReplayFast.packedGroup 6 0x7840528b0b045e2c42002c8e511e200140cf818908e2082c626419f83e6239205fc07305160a5414980bd11ca23c425080051bd607ca039c28b052a01dc1078293017a239446b8171033e02540ee81df04ae02740f684a1000a01cc05a8f3702ba04a469587c7149602fc5294257869a31041138c62841f0a4c05e88e5051623c414a88d70ae2083c12b81df0a1a079212bc8e511e214340f8423d83b22d42108cba117bd083e1498295051602f42b888e511e2235c2868261041607940f881f303c239b40198b0a83e3082c60481f1180d07961058c470ede07920f9c20b173a2e7c0f8c25f03cb0a6441d8159116d06865a28b4103be2cb20c8cb55101208ac1178b9b047a30e20c3c51f079e061c6b786331966338440141878106188a0bfc26d01ca0f7439f417d8132058a0b7c20504061f5a0b6cb1d03be2ba20b1cebd03be07745944155820e0f5c12b415386e20bdc64641498cf216f40a040eb87aa3812070cf0b06e22f32033c2611b35010602080671231034e076839680cf244c45484110a96157c033883d02923b747508d9f122e18dc28983e101f2338c68b89150acd01a62088c6f06ca37fa033cbd112223a8431b8ce3052239a42d740418abe05340208981117a05240978ea10c6a18e469086270c6e33342f3810b1e76104438987151b4a051c0108065008a215c14885af036a05743ec40459992099c28380df070a00fc2c785930b22174c069816304b101062af814d19f223140a4841f0e321c7414c8045131a0104317885901f20a142898def00d2170c10485f30b4d010638e8719008a263420f8299026e152c08580dd050a144c28a851901c219742d585b50cde159c6f785c30b8a17cc2f585a704ee082410784ab00d2216413383850a0e038c72c825b00ce01042408cc481c3202c2f8848d0b4e2164104806987c20552022c41f053204dc2a5810b085e0e0c1e7851b0fea19c43c5850501d6038433786790422202c2f88c870c4a18840a98277095e01a4022847f072a118c662415584920a440d0414982aa05244bc415582aa06ac4c18c9912350556488897b19f225c20a4c9911c02246209dc36909920062087c30d1b19029e05385890b41043631b8f2e820b0e4c2b040db96262e9c0eb8bea81ab087c1118bc28167327473740b180da330204ac0950162303410f8b98816308b41118b90812b305c5c98227180d023e2108d4a807b11dc0f985a88037104c79e814080330fdc1fc8da70635005e09a8ece801714a468a4009802e00f400d800b0072005c00d808f0016002402780188013002c047801b007a005c00480190073107c1ee826d1ac100260078039012a156c2ab82170a9e34e40058009011e0ffc055858508ee11d41dd819f1a1a03fa04ac03902b6003c0058009011e00f400b801b0a9e156c055858507760f1404a80b1052d025609a841f07fe037407f81450b7e19ec67f8513189e343404a847d057a0d8462f822d177502c62ad8557042e0024055800b0a9e101c1ff85d701b614bc6fd817f033d025620283ff0bc900e62ad80390aae002400784e30afe101c0ad800b011e006c01e80170a9e10141ff8433052e02540aa82170162175c4b38e0d01b60f7c6fd82c502fe0cb41b08726816304d420f84050a860ffc06e81450b7e19ec36082dd189e0f7c1cc856709860cb41b0826118bd02562a7852f011e03fc2ad8297016202cc0058557080e055410b819f01b605fc0be81868073155c004800f09c6101c005808f003600f400b854f0ab610141ff813902ae086c14b803901fe14bc0cf81e503e205fc09d810e80730ef409a841f0bae00e406e8513012901660728b7880a304d425c867113ee17bc33c400b811e006c00b800b081e005c01e801b011e002c02c800901ce0142055c5570ab2138c055405187ba1d4c09a841f0aae1564202854307fe12a467483b50c6e11946668ce3028e159c03d84c306660cd41a582f301aa013c0ad85d906fe0ae417a82f111721174271840109260644082805112ed03560b684a880b3016471f84a880b31fd443a400b821a016401e80170036155c2a783ff0016035463786790cea16f43138dad01ba175c1ef8eb713c1035602c89e88017005c01e801b0aae153c20283ff001619141ce82b701ba144c29684730291002e00b810d00b20ffc2a7808f0016002400d803d0aae156c06a83bd13c212740b782cb074a0b0c203821701b6141c6fd865d1c52127a165c01707ba006c01e80dd04ce3bb449a815b197e1fda0b7c51304ce0fba06ac017007a006c2ab854f080a0ffc2eb80dd01aa144c2968473073605266ef814881ab155c1ff854f0bae04341ee8059011e002c0048559080610cc01c8d0d01aa0b0445c845d078e121c16582d913e22784215810904ce12745498e0a821b0164047887680b3023c01e8017003604d42a7805907aa0ed4438810d10de0e741ef850b062a0de43d2410d811e005c00d803d07aa0ed443886b30d5e10a409a841f080a150c1ff8437093a0dac31a86370c723334671860b19fe159c28c8515098613143c68335055e0ba41d883af059a17f443982cf009e01a479d884080b30ffc2a7808f0016002401e80170036150c20f8ce90c6e338c2b384c3026a33340a3807b1b5a037467f86391a42182c08683df077a0f5c1da85570ab6) (q (ReplayFast.packedGroup 6 0x41c39e8bdc816702cc0ae80c502b624ac0b6c851123a09a440b40c5816605740628125011204fc0bf885a827f05cc39e8b92824b272c43585af020e2ad2062c897131628e40838d7e8167026404e87390b2d02765718b01043e08b41158aff160e08fc56940778052001409a80bd052a0a4c4d1897d00da24e403b815d13fe1fec2098083028e16ec66685a30c6e109c4f2809d013227b45718b0106ce06b4128409d813a0dc4062409d813e028465589f480ef0a4c01480bd000a0a544d1806d127227fc7118ce910f501b60ac815b10f61fec05989fe80c329bc536828b052a2ba43a582f3059500a6014829b176d00a60368295052600a446485af133e33ec48f815910ba0f5c674863904de189c76c8c18805301b42a68293005215d42b8806100ee22ec09f8911053a02740e88a83183e2a1405880ef169e25dc1648c1a813b0a4c45d81350516027403d85710aea09dc53e8a7b0bee02c42de80ef028e10644bb407780520a2c030809d0ade15d414a8077034e07440d48a7914fa049455f40778052018410781ad151615bc2ba829505362a0c0928ac280c300a42b7857505160a540308077067a069c04acbe503ae2c2203bc07700eb2a24545807480ef069c0ee8a5714aa01d2030c06d0a9a0a4c45d813f12220a743a581c7058900a6036828b052a0a4c0308077053a0af40148095117624440ac815b10aa1f5c4bc878306960d9c1ad897312ea04646d84095834e00d661b81e3161100a6036806100ee0af414e8293012a05b40d681750052032c564402980ee0a2c14a82930abe02641898d6d0aa2154c0f78adb0052025c008821b170a09cc5f24029800e00c4014803504362b045588229158905b645d8911027f05640ad88550fae25e4059c3710f0502560d3891102b605ba03bc295052606ec03b8d6d012a05f404c815d0196346405981df034e2b345288b6c81672b0c5a781ad14a1025616581e3183901de14582950aa601dc0ee809502da01bc25f4077983a078c0ec817d03de2f82030c06d017a0a2c14a82930ae615b415e813f041202cc14d807700c207cc0d381ad1506307456181e302fa0496065812483e7244467d8978832f2e941f0815e82fb05b4581406182b2056c79c81a7032e06b460e8bc91586078c023806100522c0a09fc29305161434757409583be07ca03bca9b03be2a12036c54d05160b6406e82dd012a15c411f80b300da0af410f8b85038e04d413c85f70b7a05040ee81e3181501b614582d9012a08fc2b8856d0ae60b7414a80771d7a29cc53a8ba700da11a409f8e6e80ef06ec5368076812b02545cd82d905ba0a541498257084a15d421180ff02ba05f212bc09505b20b74107828b05260c542bb85510aa639f412b822317462e140f081ef15c9095e5c681ef15d9025616c82dd041e0a4c1168aab04ae02540ef81dd065a0c6c1b98a5c865b0a542128575171a2c9c089c06f1981025612b828b052a0a4c04a8a871cfa036422a831b0aea108c5c6811302010c6e18d857684af0a2c149855104ae39f40ef809486370a2c14a856f00ea02c457d431585ba083c1458293063629d418a431b94e20e341118a68862b15bc16e82d905160a5403a80b105ef2bbc5cd81d3171d02c62b7828b052a02c217ac56f05e9095e14582930aa215bc73e825685eb0a2c14a8075067a02c62ee80b1027e32f2107c28b052a2a545d98c19152e07441078bf305e715d42b7807485bb0b6414a82930b5e0b741798c671766306411381a9188a2b2c06c802a85e703541788b9b174e06cc06c8ab9005704a401580fc85e308b40d38c3885bb0b64145823f1aea02ca16cc29b059f316c5b8822b176d0b0e5688ebd0456083c58042bd841e3062118cf2d042f085c116822f1679085e5b58231176508561348bb2833f0a4c14580b3042a001c008829500e6136c512850d000a067c46488d905360af45f68c10833f09840cf829b053e232c457833d02b6025a0cfcc5916c608c45d440b3800a085c14d82c30ae215b42b98005042e0a2c14a829318b60b3c05982bd150601dc123819e859f23241058c4881670b0c2b8856d0ae60a2c14a8293153a2fdc54f8c69016607840ef8445163e128c5db42cb83ba07845da42c3800a085c14d82c318b50b1609b8d471bdd0b0e1498217000a0a6c15b82bd84ce20ac0ac88e10d1222b215cc4710b510ade6358c5b0446312210bc28b052623641308c5b052a0a2c4658005053e22bc0ad87bf03e3081460c419f969e08846044077833e085c5ca8a6f176a07840f8816d00ee01bc09f8408842f087c60481df188d04fe75f815b027d083e63281df176507ce0e88bf483e3075474641e588f6128a0ddcc1118ae077c5d4419f833e116c5ac419f843e088459a40bf90122fcc0e881d503a62ecc63281f5163502960dd8d2c800b02f414582950526235c4788005014a02fc0cf883a839b07440ea8ec303a609cc6ae419f91ca082c0f8825f1d862f9a05fc293017a239414588f102b2326445b40a585260a2c51280bd0526239410780a5017e108c68a890b07c20f7c41d88f904da198205fc9070a3e3cb2052c29305160a5426d400585260a54145800500e7085c10a845500220732002c20f052602f4472828b11e20a5403980bf000a12fc0e68d6d03e6239447888d708b205dc10581f103ca) (ReplayFast.packedGroup 6 0xae015800505160a4c092c26710da05644eb868912590466149828b017a00140cf80c500560a6c14f892d02b23b02058c1d103aa2f0204ac1d103ba2bf203ac095173501ce544819f00ea01cc2b88575000a02f4145829317ee2a2c5cd8be5018a075c58480b101de0b240ce829b13a901d6039856f0aea0a2c14a807482031e4408081e31035040657181d915e501ce03980db97362f940ec8c3680e70a2c14a802b052601cc60740239756008a062c9db00da39c2015c005017a0a2c14a8293041e316c4ca829b13450016002828b052628941458293000a14341184023970e07545d7400d8342075459c4005800a00ac00680d702022e145468a8f01b615d40584005805600340028193052a202406b8101151e2e9c6228beb045a314c2b880c5151a15b427c8c4b00462c4c01880cd0f9904062348bb708d2087c62d40f383be1a145ae860c81af2d841f18b3c818b319410f8c50813b077c587821f162d011e495820b17d100ae006828b052a0a4c03983be802b104c15f400d833e0a2c00a80470056003404e815d1caa02ce6d2814101061f2a04ec28b008e00ac0068413002a3a7c107863704da33346d28842812f22244a38da51a0635ea006c02b0826011c00a828b052a0374072800d02ba210c0978e9f041e08c40c886370ae2058c6668d10801b003406e8047002a108c14582950526057c1f08d150ada15c404b820f02c6064204bc0dd1a2a05fc5d286290b32025c0d6868500de07540ef8a6480570054006842305160a54149802b01ba0394442815d07c2200c0a58d15073e15b42b882c302fe02645d285990c8a0c942188a050e4e0d5c509402b808e02f41458295013a287c442894302ba052c0158140813b09b41078014808f00541458159008e027444240478526056c00a828b052a011c05980dd041e08c4115822115de2e9c0bf85988167104c7048140808f05640ad80150516020c04e87a6802b0a2c14a89ad082600540ac815b10be1f840728ce907ae18dc1368ccd183216cc66c401585160a544d68921017a26c400a8da501ba0a7c167401590a616d2006c28b052a00342c689ad13562f54009c1591241003605e828b001a004c0768a1b110605640ae8a171282011c2ec401385160a4c00a80ff02b205740c38a17128217641ea801280ef251c4038013825e020c1b8862c801b0a4c08a80e500ed001605e828b052a0a4c002800d117a16bc4b889850026215c04ec25f041d01de07f801596aa08c459e857103be2dd2009c15902ba260448980470fb10036002828b052a0a4c0068013132a236400a815902ba275c49687ef008f104c014c12f0b810056002801305260a2c4368295132a098c107401385160a540b7826b052a0a2c002800d0052056c00a8047041e004a023c1a7035205cc465885f135a24840978d9c80530054002828b052a00a40d38195035205cc465885f01ca2f5c5658b6b008e1492014c28b052a00a410a885e80530a2c10087a704d2083a00ac00d000a0a2c14a815902ba05d400a8029002608043df87cb100604bc2098e4e805738e42da402982e6081c3f0401582ea0564006800505160a5400a81dd034e248414f8c5a802b0a2c14a82030027248414f8bb6801b001405e828b052a0a4c4ed89b1001a0574403820102e900361458293017a00144ed82951362080c09f4005817a0a54149802900ee00144d1820312f9001603b8029000a02f414a800d0026216c072809d02b6264c675891c802704d40ac815d1326247406284131bc6051a006c00d00ee00a400280bd0516004c0ac815d002a08040b987d3005617640768213166900ae0b9815d02b20a5421183e11a2a09ac2b6857114d62ebc0cb819a802b004c0ac800d005202f414a892b05320b3a009c00d00ee00a400280bd052a080c4e5886b042e104c698400d80ee00a400280bd05160a54149801300220e3c06c80d7005609ac05980ff084600340ad812502e607345358595170d003614a80bd005201dc009802b016600340bf8525002a049c08087ec81670574094817f02320052015c0130052001405e8293016603cc39e802a816704d44c780ff03de1eba015c2950b5e004c1c780770052001405e842301e6216c015817f018a02ca015c15b132605b448e401380ee00a400280bd052a0a4c015801302ba056c07e8031024a049c42d8993177e24720b6c10717b9049e14980ff002a29341358423071205cc0f082f5175d004e149802b00ee00a400280bd052a004c06281198202080c3f6410181822ae40d38aca818b1f7404185ae81672b9c52b82f503be2c5a009c029017a01dc00982930056005414a809c802b005457381a9155d00560d381b31559004e03b8029017a0a2c14a829301320dcc0188119012e040407e8013002a0f840948127013a29343e0856d1a1a0b046c7848f090e066204ec7dd040a16ba03bc029000a02f41458295052601dc0598119018a05b40ba87dd010602740bf81bb01ba00c40a080fd03df16d40ac880b1bde24720ddc1ad04361664288857701de263c0768b2f169a08b45a941ad835a06ec5a68225180d06ee115821f169506b65c98a23165d05fe0088007012d05d614a828b02df05b40b9825d172505b62d78b9b101230640c8823f05e103160ae815b018a0496092892a818b05b409f885b1326))))) (q (q (q (ReplayFast.packedGroup 6 0x28f41308cab0cc2289a091c9fb147e098465586611451046618684e51bca381a081c1590c3a0f54145895700ce0a1c49940c5999a18dc79340a399d2104c05180e50c7234846bd40a392ae2e0c2994091818a040c051408d811a0242081c103043a0a1c50c88eb021233a431a86390bce189c690814b1282053c4bf81531992099c17c85150246037c08c415399d218dc67185450fce054614889aa829f35e4080414b99d218e469086270c6e333431a85e7021210443b9877107ae04bc69382f901c601140328146827f0d24092c3c31b8901f615f83f90fcd000e674863b0ca20dc40a984ff00fa13140014103850e220a080c15b0bb1028e06280a311be06ac48240a38202031403b8ce90c7234840c689f919d218e4690818d13aa042431386350bce104c0818cc904ce3adc31e8507070a0be428a89df12ee125402480df0146070c08cc18b04b6096415081670bb617ea051cce90c72348417c80e3031a1d343a881090c4e18d42f383d71a4e027c0228cab014627ba081cce90c7234840c6863719c618d46778a670a8a37446e389330fce27bc26e899d016e072a080c0c501ab21d40d5889e818b0a4c14588eb110632844ea40b381060502058ca1911d6220c69d89d480ef01dc51a8a3111f602c46c28a0a816323ec03b8a3514620a2c5198dab129a05644488ce90c7234840c680b080ef02cc4a680d5112202f45198077018a0a1c50540d5946202cc4a680c5141602f451984111d4218d431b880b199a23ec09781470216053c04f815d0bb2020c70e89b71d2a28ba062c0bd146628c40598cf9129902ce47d80b3141602f45198a3102b22244674863719c628c473c89e708223c2414889b6816702cc0ac8890816723ec51880bd146634ec058c28713cd026e1028083160901de47d87eb13cd01b602f81c480c305841474047808e31145d3822d18a5011e06a8bb3044e319a008c6891049001e0088007013500360068b2e80572e3c0588b9a8047008c1088b9280530f840ba401586a20402002c28b052a0a4c05e819f00c201b40ac815d000a00ac00a89db13aa24b43f78419005100561498295051602f40368159000a00ac0ae8061033e04d400a89330f9224d40418371081900560cf813505260a5414580bd00da0564002802b02ba37bc2e18ccd1c1e27fc00a87fa8057268c4ca8e0f123d0016062806d02b2067c14a82930516001426d80bd0056011c62d8c491aea093c11089ad02a22482015c0c500da05740ac8061033e0a5405e828b005601dc08180b31b1204bc2e18ccd0f5e051c2098a168207020c0a585d90f9603b40d1402b818a0a54149828b000a136c1058c09056e079401581e116190316036815d02b201840cf829505260a2c00284db017a0314081811900ee0a642f1895880ef286c50f80ed079601da08cc295051602f4149800509b601b40ac819f018a040c0ae806105360a7c059c941128603b472380b28207011c14d829f1241011e02389b0818b040c06289a282070a6c14f892c80db01840cf828b052a0a4c2c6806d02060464092829b053e275449680e702b61fbc041812785520502092c119020601b4149806101fe0a542c6819f000a0a2c0928b63024e039c4ea854d026a0b1413b89330bee056c2de85d9002a27da092c2670233040c036829500c216340cf8293051621b443a854d0536106475a8135058a09dc42085f702b616f415f87a4820701b40cf8d7505260a54002828b09b6067c030858d01fe025c44180ed02062d8c5a78b5904462dbc0f2802b03c22b62081c19f00c20a2c1498295000a136c2c680ff00da025c44180ed053e210c0ad87a70106081408c409784be03945b5406d8526018414a858d033e0a2c0028171017a01b404b88891436097c0814097817a067c030829305160a542c6806d02da03fc00284db041605bc5ab406d90f6276c4fd80c500da0b6c49c4061833e0a5414980050cc605c405e828b02ea0f241f083df00c2025c4ff887b13ca276c4d182670852042403680c512722a4462a8def02aa171416f83b2812f04944448a1f1412097c07281090826025c171815b100d04961058125114a097c0728c3b1d0a08ca092c13517a2104c435888f193221440ad87b5010616dc213406185260a54002817507be0f841e4819f051601846ba8125110a039461d85ab0b5a202c6668d890282250c0ad814a824b104c26d866304c23a7c6228c5d18b618e412a82530c4e372c5eb853f0a8221f409f851305ce2ada030c17507be0f84030886d139e275c72581090826049449682e302b61fba030c4db00c2153409a829b1b0a21dc4f0810904ce049c1628277126a17d40ad8d2105ae1fda0bac4230cc600ec39d406182ea01844ca41759aea26b4130868918b63114490825502b2372c42f416f84da22841e788a11a8a22220b6c0ed01ca228209fc02d03720602093cc1103aa074c29b4119969a2d2c569822303ca2d4a039c03b1a1900ae00282950ae2316c1238b6d0442311a002c0bd05160a541498005005626544d188c900c3267c67d891f02b2361c42e402b80e60464030807b000a02f41458293033e00ac4ed806d026a24e46f785c3199a051c1f58eb50589018603081dd024d00ae0cf802b026a0464149854d17ee071c2168276824f046414582950e9629640be8a5b05e5) (ReplayFast.packedGroup 6 0x53c50e41799e5e273418881790c6e03741fc82af19c63b942b24179810a323c797413b810a04ec767416f910a35d443b416d8c8a0cbc1ce413389661352098c0891025029e1fb83f9026604c40db80a68293020c0a487e6829f35d44fe410382d605a40df409788821672049cd410ac5021e020899080ef03b42904071940628145018355142501661f582be80a301dc028805902b222c202cc07700b202f4483868912050166049808700ee01641448070812701dc47580870bb2054c4814077812e0144049815900b201dc08180870bb2054431b8ccd0c22052c14489248297107415f83f71d65040e02c8097010e01dc2ec8f2f05d618da04bc05102b2016403b8097017a2554523812f010e040a080c3d900cd0356266804a812f014402c807702b205744aa8a4502021762049c05102b2016403b80870bb2025c0498311142d024e02c8077010e176404b809306222552049ce0f012602f402c8a1b017a291c03b8365083a3c4c06a409380b2021c2ec8093148a255c0a98a188127176403b8097002e285c1b28092810f057402840718bb2241403b88d1010e01c2081ce9d0bb104061b4812f012503566f78958812f04bc09a894080e301dc26b809909922ca2028c051051601c448288351206014402c807707ae3a6c31c86271dde052a038c0510516025c03880d5113901c604b8071148a32844fc407180e2016403b815b0bb20206264836903f101c602880710102227c0d5828710e9028e6718ccd1b1502060388ce90c72348431386370c2218d42f3805900ee107402882710146025c0a789f902121d443a68d231e76038c022808106120d9471d4097850e0142038c05112aa291444e812f091239440804051812e0144475888319d218e46908071031a2752038c05100e20a4c50c4051812e01c40288103120a237c05e816f120d040e0b680bd020505b644f8bd113f1014604b80710912016403b8051120a3a6c31a8cef017a34bc4834051812e01c4244805900ee014444f8e9b0c6a33bc05e8e8080a3025c02c807719d218dc6668051016304d476b409780e2285c522829313ee02f40b64071812e122403888eb00b20ed403b4071812e122402c8077083605e405883b5110633a4084826706ca18f431b80711cbe25fc6668049092a3b5c0bd89aa8163157c1da80b082f30fe41b284c90681025e50b890300b204d403b8c6f0cde19e42de8e7f0bb238a40ad89548123107c0da851d1e6501661898091012e285c481805902f2060404b831301220a2c50b418182b22554097815d0bb227dc52282891386132c0b88083040a30dc2a18b0910122a24545827d197905e61898091012e0a1c50b40598626024404b8a1700b2291c44e890305160a1c1448a4501fe27dc4e1854501ca1f9c5aa8679040a16f42ec84bb02b604bc4aa40598626024404b8a17017a2274481828701fe27dc297841500b1040614389f6812f0c4c04880970202270c14a829113ee2914673815912a904061898091120605e404bc3130122240c04b89c3113a099c0808a470536316a080c18112aa02f4522854b083e1f9c33c85bd02aa04020c0cdef0b8602f46718a4502fb107c7844097913a240c14880ff012e27da0bcc15902ba25542ec8e0f1bde020c52385c3199a396405e8a4482eb152c0b8c41f0fce350415f416f863220d20b6c89d0632291a0a9c3d502cd03a6208854b01d10246048800302a6056445883d502ce05742ec41679c460dd20a9c83502ce22c40a98451017a24120b3c153017a24140808e7911be099c208810906e232343028e5f00e218dc46184950092338c0bd8f0911a1054e0b3883502b2054a0b3c3d7120e09c45278d2f0d0e342c64685d91a5e1a0c2f586270212099c4b18eb71ad6096c24a88f31186062c75141619e2e18d41ba83ad1ab5054e4588e0f120d05462098e5681bf37bc2a58d050fcd000e00181590122037c05e815102c20a440a9416182f219e420982b30c6a202c784816682a7012c67c892482a30cdc0a740df8122000c0ac8d85066e256205dc3710e05000e048815319d218dc6668151017a104c0b085d902aa000c028c2910b19000e67486391a42189c31b8ce3199a2f4409a84130ea21d344fc80510a0e0be41c281470a96159c28c8515092e13a427b80df0176000a0b0c09102a633a431a880b02a202f40ad816082cf37bc4ab41619bde059a0a9c151017a227c20981530bb20c2c1b8843d10ca18e431384891dde0a4443a41538912056c0a9415182c233a431c8d210c4e18dc66683d70826040c0a8815b0bb205546c389c70a0e35e41c284951bda263a0b3cce90c6e338c5e884131266255c7848291124905864508cfb1096104c69786871a16056c1684155826a0afa0a9c4131c5e212a081c10313f62f444504151882610ec31a880b19de37bc74541039b0e35d443a40918122040c475815911621a2448380bd120a06ac0a5c28711bd040e048810302a6286c0ae85d90296104c1ea83750c6e333405e8a19035627540da815082a71a240a5c1591281040e048810300ed048e1b885ce8207056420981030246256405e8957029605742ec8ea10c6e3334671828d00fa24920a7c957029706ac4994123850e042c209815d0bb20acc79d8637013e02846668123017a052c0d581b513de3a544ce414b93f2)) (q (ReplayFast.packedGroup 6 0x18dc0518ce3199a18d42f38cd500a20f5c20f8287025e041c6938da5028e0374071807f0236159c2b185430a2616041dd8d170ed61da4022411b80f60a4426181e103c63af4121811a82d33a8431b8ce3199a18d42f8841f052204d46cf854b1cb236b4289856703b603740f082790412092408dcc190caa046c0de8ac880e30a440388313099e135c71a4071883e026c1438169141a132c0f38051050e0644502849d09960a1c0c88a0508421ddc786816b00e2284c1608529059a34340bd83bb1be105a604d8225026a25bc02881910a961f9c33c85bd1b5a037410a816902d506660e98c0082d73c3400780aa82d305ac0b484531d4e066438d42258522135c06a8e3481370a44143809b044a012c113886710be1e8c1ea831e844f089c674863719c6020463787e0844f1fa400b89ac844b0a4404d831309ae022404c84cd1651086e31b8ccd028a0bec06e8051042b1084769421383220852100c36f00a6189c3058d21044901f60a88637199a338c03e40e9850e084a04dc09b05220804074858c842f3a846cf836d00a618e43058d21023903a621081910522012c143821710ce218442f87a30d561ab41b883d506ea12746cf80e90c6e18e428984c3199a182c72c8dad00f603741988d15055e0b041dd82ef1a3616040608557090a30c210bc1910522012c14382170fd21f843f1836b0435085e148804b042e0a4467486391a42182c313837108420644143821b134a014c112c11d1ad1086e67486390c4e0f5c0e680e8842f06441488215997e26ca100c09b04020a1c10a88a30f660c2c4434215850e0244109c81f100a33a409a86370c72333417d805103223be44074201813608041438215042608140fb8c2b06de0d741b8888b1e02226210ac291089a0244261841f050e33540288191084211b410a8ea10c6e18e46668ce30c16348478487e70ac61ff42378d72842b203424e826718c1083658d8c1903c23192100c287041a0804109c7b104221e9a106c4cb1c69026e148828701360832108cee11cd10836106804a81370a44143809b0fca26e443189a707aa3a841b880e9041f18e431381cd84ce0734283409b8522135c04c84cb013638d43d5420d946e20541858a0e8403132c10042038f8a1efc3de8ce70f6d08061028c3683ff146c73a41fd87b616c46c041f7810608142658b0903ee30da0fcca43142a33b44a94175825e05d20f9c1fd03fd079e28d81e683e3099c130887883df19f406441eb863220e20f3cb3b19a506a678a857883430abc3088ce30b1504062648100832f0d7419f41878482063c6a94181882e146c1e78d6282e7041c1eb8d2682df14241c04033806605fc07e82aa829f01bc0f38d0e8263099c43b412787fe3782020c041118d048628d805082231ee44138053117d040620d8f0e81ab040406a8a368203132c26489b8816b211c6dd887e80b3111c22a84d4801b00340d081d104790066002812700b200640c0893502b61fdc048c26703e101b613d880880b3001400c80e504be016403681bf07ba04844ad406d92ba1fac52440598032097c0ad8127039e0064072811500b201b40418b6b163602d46e7406d9b92207a02cc1bf149100ee0e78005052d006601d801902ba21da01dc01902ba05bc145814f003200ec0ae80188077228c0d4829f02b6213200cc005029e049c01d80910032016402dc15912b50166093803b0262073c04c801902b2073c49a894f0a3a133c1308b19032e2c5a01dc14f00b21fdc40f81a9053e006402c87f70076207a02cc019029e049c02d815900b2256a02dc1270032053c02d803b02b224d201dc14f024e073c0ac81b300a2108401d851d00ce09846d183d90cea25242f086270c8a14f406e8495047205cc0368918812304c415d812f1c9d00ee1f086630076399202dc091030100660028101112621dc0a7812711461ec42a28c970cf2185402d88990c4219bc67780831b8e35bc26e8051192e19e42de84cf083a061c7748141055e006406e834b02220d0c1ef83fd073d04063d88101000a228a080c14f024e020c43b851d1b4619e43108d6f00a214746d186790b7a050406e86450202222a0ecc4cb099a22520cfc21f15fd0166097885303b216d402c414f829e229400289ff14921474093815d012620820a7c8a502b22572093c127029e272c0cf899f053e06a4145804a829f049c1448295193614040c081a9029d06060c089fc83b30a7c6524127824e0a54145819e837313bc28341278372049c4ff899f0512275c0ebc29b04ce316a093c1b9024e256c6e4895c824f049c21f81271b9207160ad8820824f03940df826d041a071409341cd89ee30620e2ca2b075612440284127946e021409341bf84be039428e8e5c833f067c4e541b98372219c0ddc159124d067e4d68135033d06e614481b9126a25746ba8942837305640b7c16f114906d620f8cd68367098474141a9883e33920d3c5130a36359402841a3943a32644fe419f933e09d44d64131810604c20cdc09908422e92064c5450fcd024e2658093032901ae064806a822707ac089411d87b20472081c103091504f61ee813c832f11cc26c4195883e06d20c8c645048a0e72055c0ab060d06362898652830f133c0448ee9192e0fdc18e41819b5627fa0bdc4fd0b3619341fa8d1c824b02dc0928344829f) (q (ReplayFast.packedGroup 6 0xc2c3e8884f19d218d431b8cef199a0ce42bc80b103f213741a3895080ab002c038829100960a1c048890d114e288415986370c72333431380b1147601540c88eb714590246148804b050e02ac443815b01222012055c0ab03ae20e2055c29100960c2c0558ce90c6e3334058815b01d22052055c04b02b602aa056c205184102ae41c830b0f65024e0738088800704bc00140899daa3b2a038c09300e2002c14380ad052202ac34488af1242210c0ae8088815b0a4414388f1136202ac02b888902ba201a038c093001610442bd82910a9610440388cf91255024e005809305220a1c20880ab015a1514038815910bd02b60ac8888815702ac2a283d705220a1c20882670302014405684cb1e1e19bc33c867519de342c3138579037210e2056c4110152198426489a50322269a055c291050e23c44d882671aae33a433080510c6e282405181911421024e049800b0522152c20880ab053634bc3408ce3198e39a4637815b07aa33d41b887a300861f92055c3d50156056443540ab9e3a3b2a049c3d70a96104476586370c72338c31381cd0acd02263e580571289000e26580890ac633740014089899602241b28dd880ab000c029c13505f5004e029811c801f028c086400b8522003c005804b00260a4446982871196152c1ea83b5119e010c2f4401380aa0a440dd8291050e004c2a5841f1b3e3b7405481a700a210840ac838a80ab05740978291050e024c15980550c6a202c67c87e1021638742c189a881270a4414387e9135a02041428043137101561ff8543034e17a2005c0550016003c04981591169024e14388ef12120f540b3807d82ba1f12005c00f02ba002c02a800f050e024c0ac807c81270cdc02d407d8fa20c2c4a2405b825e104c091880480170154007815d00b6207c0418287143a04d43cd87991bde170c66681470282102c20c80dd00a20f8400580aa80af107c03e405580aa003c1438057012605743df409389960a1c47683d508220dc421c86370c22338c2b3856307ea146c07b805080af003c0ae854b01aa01543e18055040a132c37786eb001e0a4461b84d700ae03e410a80aa80ab003c0ae8055001e0a1c04980df015903ee20f877d1d41037e0ac87cb040a0dc40fb8c2a815b0a1c0ac89428127024c00780550137152c09a815902e21f3a02ac00f02ba04bc20f800f050e01541598637199a338c05182bf01261ffc26580430ac5024e159863719c605f202ac00f050e037c401808101262834021c1a70a361084028400f8522003c021804b10520a4402a88ab0136056c3dd409b8522234c14388cb07ae0ed4467854b191a17a431c851b00a206442108201119901561488287119611444694043801e015402188b51072056c04887c4808701540078043106e2094143882d07aa104473483b50cf220c46858439086e0dc41ac882f0f3e02b44194043801e026c14384cb11da104421486d90db63a8405486350c6e18e41f983f50a8e15243088ce30c4e34842b1851b0a32014402180f7850e23b41028eb316ca23a40c888e68137152c02a800f013603562088070813722cc04b815b0f85025e2658291040a30dc26b80570322108447a849d06de0804327850280af014440c851b18710156007828700aa20dc41c8211105901560078055050e23bc71189091a860a8c64988ff11ee064402840559c3e02e40078055050e23b475086391a42189c31b8ce30c6a104436c86db085e132c054856307e6151c2a48519008718f42838eb7070a0be409e8497003a010c04b805680ab387c007845109961bbc37583dd026e0a440b480ab12020154481809b194e085204dc4d711fa2a9c20d83fa80ab146c2e5400f8522026c007804b00aa0a4406a815b107d03561488867050e33e442f40558136003c148804b00aa0a4406a8291050e03dc0ad892081ef33540288ce90c6e333420f854b1b5a02a406e829102b61be437b84c90156085449140d582b6249a02ac00f0136041c09782910096107c143805507ae33a469386350c6e18e42f38ccd0c4e34846d2814701c6019422887290e4a011202ac2910096335402883dd05221cdc14389ad0e6a04bc025841f02d202ac4df8055042a03741338eec80ab012c26b80d50e9226e2007c055001e026c07b815b109d03de02a800f11460a1c19b888681eb04bc14c8cfc801f107c02a809b050e056c007884d195a210a038c4cb0151003e097805501360a1c0b4800f00e203d435c888109960f5475080ab01ee0d6431b887f1de6338c06e8563042a048207ac05519f201c2054c6031d4101c614380df1109015604d807100a9023675b894a80ab05a4007805507ae104c143815b011a25143868953026a02ac07b8ce904362542046c12f02d201541eb8287011a2854133866101ee0d645038a0f06f2317a046c26700f30a6462d405582d229041438a1d052201e40ad895b020e1cbc02a805080f30aec06a8a37011202c41a783051bb501563cc879b015614a42218169148206442108215058228ac06e80f5048203ec686849d06aa07f402a80a9077601244c885810b0a063c0c38acf080a101c04681fb00f101c604d811b00e105a6057861a823705a466a8051050e046c0ad8ea10c72348430586370146338c666893d09961f9c0c884210ac635cc237893a82373a8431c8d210c4e) (ReplayFast.packedGroup 6 0x33bc00980530a9a0ce42bc884909ba0ddc1a380af108a02d46e082b11a6901c6048805080cf26d44274063882605e202ac0dd1df6345a027c1ab1441004e0ac8012807f13a46144013807e3284031807d002600fc67486391a42189c31b8611017a056c03380550212141c65d838504ce125402880491a920f7c17e89eb055e047c02789f280cf00fc67486371966334c02880630c7234840ad837105f2099c06e806712ce317a033c04f0025018e03e8013007e33a431c8d210c4e18dc3088635017a056c20987f9192a0e144008049192a14542838461092a042434a83d71d6e125c3f8849107be1fcc17e84c906ca0a9c25240559d32278a00ec3bb0a6a175a009c01d0516004a00ec03f07ae33a431c8d211876104c03e815b007e0f5c02a8ce90c723484009801d00ce018a00ecce90c72348474c8cbb003a2792033c41300e200fa031ce991976273c00ec07500a1004e01f83d719d218e46908c3b00c6004c01f815b00fa1fe46748a010eba1d6432085a50c6e33340a6801c80c700fc67486391a420f5c61d801300c601f4144806700ae268a033c07d051200fc6748637199a18d467786390a8a15e426e8067016e371409f80b3077a0ff4699406799d218d4677854500ae37444cd4063807e33a431c8d2107ae30ec01f8ce90c6e338c0ad807d0ff6032414487de802700fc03e801319d218e469083d718760f5c20989d919ee280202ac7ef19ee1fea009c03f19d218e469083d71876015401f8ce90c6e338c31c83d700fa018c4ed831f0ce20dc44f680131d55018e01f841319d218dc671820f1e1d015601f8ce90c7234841eb815b00fa30ec67486391a42182c31b8ce307ae1fbc044867118de01543f9805102da10842534013884234843058513073a004c4f2403f80fa019c0318289017a056c209803f02a20dc431b86390c820f5466686110c4e169405f80d30176015c041814b011638140a08895077a063205fc87900ae217201fc7b30f4a00fc1308ec8811f0e2404740bb8356012a033c063051602ec03381ab114d019e05d8067017d02ee03e80bb10f102fe0ad87b30d961b244538063029a054431b8641199a169400ec28900960dc40418205019e007406340bb80fa056c3d2806300ae0256144885c80c7018c05e80bb012a06ac4434095826a02ec0ad8063017a02fc18880950826030444a826106e2398433085131e05030673c80ba817f39e43d9409580a203b405f85fe80c7018c06088890176056c3d381510c72189c03e841307aa019c04a80e91c0a221c09c81010a26108c0e44101825a0fdc1fc8157036e02dc44040e9856618dc66684130622051443f80dd0202191443e408b857e21a40674063818202ec0ad807d082604d40318311011609841ea82b30c6e18e466686271a0e150406e8645093a03a2080cdf9045e1982060c0bb1c92014205dc15b00fa21b43d2810100a202ec00480bd10f2367c75083d50a2618dc31c863b01120c7c666860b0ca203744388e591a2e10840b683bb074a21bc2c382af06da13741af849d01820bba05dc15b00fa1e94436887b082602ea080c07d10da04041e5886d082633dc43d4101817a3b7443c40d380a2034c65a8af080cf0f5403340d38826014424480bf01a503de1b5849d1cbd03a6437888f1aea21f2059c0510b1a039c05940df8c7a215a054c411015102fe1c88e5a8163099c6d7403b80fa00ea056c07d003100a61d08028814f01f414b40a180fa0dca022c04505f10136050804c8137073c05f40978aba327a04ac1510c6a027c05b81971b0a220201fc3591d4a3c141a58359024a1eb200ec03f082605040a3801d014d024e153831681230f2c6c1407d8526002a03ac42307be34ca038c3d719ed00d60b180351d79016e03a809505ed01561e580928017015402d800b050e2872005c05500b6242403888a30016292414d815912b604d42a68ca480e3015402d800b149201c4676895a80e30154005805b14920a6c148804b02b602b440f405b80aa002c02d8071050e287a038c0710016015402d82911396242c048817502ba2082038c05b00160154452854b04e20a444e5890b00e225743f3866f1016326c246407180b6002c02a890b083e0a444e5854b0fce19e42de81550389016e148828700b6015403e807111da26b44a180c90cf216f40ca815d100501c614880711166234c2658dbb0d02338c0808563008623f2038c29103de249c14e8dbb036a1a040218ce300e102460ae809a80fb0a44143805b0a8a015403e88ed135a250c064812f1dd205c43378a0d100633bc6e38dd709ba0d1c509407d8522016c02a807d03de20dc31588b280fb219c315892680e304044dc405b82b20a4414384350a8a015402d888511da26b420f84cb02b6200c1028149027605c461b80dd01ce2834096805108420e24706813280b70a44143805500b6219c4698cdf00a2056c3f48227042626e202dc05502b607bc41b80970f850156038800b050e0a44025805500b62434510830b02ba208a02dc09100aa01c4148804b050e01f4477894502ba016a03ec291009602c445a816100f902c667d830b015705743e8409182b20156038828700160154048890d114e288459f895e812301c402a828701221a244a2409180e20154005829100960a1c048883919da22d2048c54d19f6)))) (q (q (ReplayFast.packedGroup 6 0x11242d68ccd0bbe050404280ab04160bfc11b8233146e144c030839d1d2628aa055c0751439025640f8803083e3582049c8c1055e1324049408b8f8a1f0c73b87be81130fbc6b0866f092e126c1d483ad074e179c2f881b104b209e4256845680ef000c00c4075910a06fc4eb407187aa1044070882a80d324340f588e280bf23bc02ec1ab11b10156459890911da339c470404f9006207c3fb8ce70f9d013648688b514ce20e2021c1ab11c900be4288e4d127100964bc8859118a06fc4c8401f805e04d4012801f0026010c4a8804d062202aa026c025008602cc0174043866e00be012807d13b20f540098945025e104c1598f290c6a18dc31c88870bce33343138261021618f470286610a82260c6b88a07092a096402f8e36804b010c017854b004a007c0098e79015213244984043805e009400f80690026152c05484cb0522248a017c02500fa004c017402599f201f4097801f0006104c01283e11d4218dc6668ce3009e05741b284c9009a02140218d4c809f06ac4e8404d97c61fba012c07d025e007c0018025056618dc1b284c919c62f8c43682671992348c0268e968087338c3088bff0c8e010a026c51307be010e06e81a1074500964e8807710fd007e021804f00fa0134012812f003e0acc31a86391016276408582611c3a39ac50a8f01140d013e0268043004a01f400f81ab001204bc0a886351016042c79d8e1d013e274c18684e506920f042c3404d809a010c02a404d808601346aa804e80ab2884012801f082631c4540857d07a60d6c26e8a071dfe2852026c043004a01f46d589da808700940a9801e804b01f40098025128a00be0d5892c804b01f40098025126e000c209807507c20f5415986370c72333431380551a0d00960178025000500be03e801f00061084009816d1cf224bc10b8840803f007c017804302ba2012021c3d51e4e18e4313802f003e000c0ae80431dde1fba021c04301f2191419d87fc805f0f542ea8003003e004c209804d0fa21c34017894b07c201c424e86391cd6189c70180f904c224da026c003003e00961f083d5015d007e0018089056618e4313801f110e124475b8a06803f02d40978089056618e4313801f00fa009475b808a804b1244001401f816a022404a87a7003e06ac436401f8d6e1aec15986390c1618dc6718ccd0c6a0c4c00183910826087406f810b1e76027c7868881003e21f4322837900ba037477a80d0803f0d6479d83d5082612746fc82cd121e0d4c28c82e907e60e1c012801f0fce01340a140b58026022415986390c4e000c42184911d6e24ea04ac01301120acc31a8cef012a02d444381071b9601f44ec40b5811202d44038d5500fa1fba05ac07d056618d467780b51a76276c2a285791ba213741a389d2816b22246aa886c812b251c3e58095128902261ea85d5011202ce03e80748113152c1ea80030842004c03e82b31cf217a40b680890c722104497860b1a4211ba057cdbd031a0222045c08b139d02562a28dd1035224fa045c87d140e01de08b8ce88007014c145807700a20f2c2098003087618dc6598d6f0c6a014c05e807d10a6059c4ed407780a60a2c03e80510796104c21d8637196635bc0098053017a24b467b893880a701440098053043a03b45ea881d0bfd019e6f489a280a701f40298003017201441e58013082610ec31a8637101618440338937025e01dc0858d271c3a027c4f9811909ca27ac16a81cb06063acc025407780fa019c009893700a20f2c2098de91401019e029807d00ee022c02883cb0826000c21d8637199a065409786390c4e019c04a828913320f347808996812b0f2c21d863510160a24048c6691335022e02883cb0826000c029807d087618dc6668077032a328c14489a280ef014c001807d0026015c144891e80cf0dc41e58413087618dc308808509922ffc1e58413087618dc671808509920ab40828e4480a701441e58013082610ec31a880b00fa014c4ec8def126d014e03e80510796104c21d86390c4e014c033868d0a362fbc6b580dd0a7637e41578971092a04ac4e7406780ce01f402883cb082610ec31b8ce30026022c40e867080cf03d4028405380262c54001c05100fa000c0338bd500a201f40018053017a019c34487fa80cf004c72487c880a7000c03e80511002336c028807d00062004029806707960e0c21487f917de3a8434682af0c6a18e406e8627021635dc312853b0fae12541708df680a7004c3e480770fa1000e048805117aa05740288091192618e4690807d0796104c00180bd1bd232ec43d400380a2024470d8051012201f402980e710f2146c0018094812301f4028815d1c92004c398884080e310dc4a540678026057a029c053017a0144033807d00a60244038812f015e0ad40ae87ee80e3004c0384091817a022c0978091015f39244ec4091856a3904436408b802624b403b894480eb004c4278bd1126d019e03a8053017a019c028801302ba3b743e8406780ea014c05e805100263b74033405380a6014404588070e620574444408b80a2328c0298051002601f4038c1b31259014e0288e2700a6004c038815d0fa5014e02980759c4e0142029c13500a2004c0298ccf10a1014e09a80510026014c66787a080a704d4209854d085201441c18c930c6a17f418186390c16189c31b8cb3199a) (q (ReplayFast.packedGroup 6 0x36404b8dd500d60d140f9403d800201f475480ff02ba05fa01ac0010032071c02d80ef00a206740e88bc317720e4c59e402d80020164003801900fa198c0f481f5007a00b4028819d006a074c5958b2107262b7a01acc0516920e4c5fc402788d6009c0d782e51d120592016c4211a720e92003c02d006a010403e8001000a001c61b8c65014e01245ba82470b52320c223822319123142024c07d000200641178221190631440f2827b03322ca2003c005000200b401a807d0032029c02a8049094602640038177088e057410c81d904be026a024c04b00910156000801903b607840368be480972c2458f81d504962bf413d8b1280932c6c0f08c18805b012c000807d0032001424c8035008201240c182ed005a017c5948c6503a6300402a8c7d038607ec7a2405f800201f40028499186d012602080350096000403e8019000a126461b8b291906074c6008c650092015603e8471014a06245ed823b049a3142025c07d008200040028499006a0794251847118ca320c024c53918f900d602080350092000403e80050932000400c8005178230dc0e88c01014e09ec757824b18d1012601a8041000201f4002849918c900d601a80010096057404c4035808a0104024807d0002006401a8d1901ae09ec006c02b04560032024c0450082000400c8023176609ec024404b8082008200ac001002a0062024c0490226012c02a81e3033e2c0202acc0b043e3052025c1dd0139012607981ac808b000400280a68083000400284d68053038c0a3807f0089008600080350033012403e802100320084014804100fa012c4cf8ce7135a267c130804b0a3a375465484e118ce30641bd82c718ca13dc6304041817a012401080ac8053012403e8021133e06cc0288041124d008603e80490026008448f80bb017a24ac6ba828b1241008602483d51e4e18e43138637199a18d42f3812f0826000c03e810b0d12008405e89a31e520984075886b0a8235c4014849504b2062c31e81c10b5d0086024807d08260f5479386390c4e012c77780670e461c8400f810b1e76027c31a880b1bde348431b8ccd0bce04bc0a2814700420194022885d02ba1f7c188809102322662020c15b0081012602f8e17009205341be80bd00960154469404980be05740ad88d3105222ac1eb8e8f1b2a199c2f683851ad6141c05880490b5e125471b405f91a6017c455868900c2235a02fc04100bd018605e804b00ab06ac02a405f82b2163202ac07d1191010603e805511a60f543dd88c90082233c79786390c4e34840ac882905f206ac74c8e0501ba012c33f88cc808301543dd88d302b220a474c804080ab004c0ac886700fa267c0df80af0095010624888cc806700cc01c403f807e309461684eb185d00fe01f84f509de30ca01fc03f184d00e60d284f309f231ea019c4f109f631d200bc0330131002e331807280030a54005815b0001002e005828900fa017a005c00b0002056c0208289010e01f400b805504ca01d401c807912690106144807d002e010402a4017851201f400f8085051201f400b405d88423992012c8a3114e187442740178002007c47188ad11b211440ae882a80170574000c2950016000403480170512017200bc017051201a40008193039e01c42878081004a287445185e303e20182040c3bf11dd01a6144806880e30004471802513f901a6000815900bf017c01281a312b5017e4718ec71169017602e801f00d223ba02ec0191211013e471805313f900265548aa10726298a000c07d000200241448094801300040128289001202ac027805d009e02ac0df8bd90a3a0984028808107de224c24e816d1115017643b84a90262042465f808113c235244f4404f817e1ec2020c193039e017403a8039026201e201cc039016500260ac8289000200940048017009e160429a8f41083e064c0e7804100ba04bc02f89d7010237bc4f485c307e211e202fcce70a3a09840408c67141a38cc0b78103025211e202ec41f12861c2438389350a3a04d42a58d3f04160984044404180a22f6449a89d71ce60a12000c07d002e01041448193039e056402e86e90dda23b447088370a960984105851d07ba04243258d610cba197c33383e707da0fa42f385f10362177c67180010c11017602e805f00e20f740848e791c323a64133805111b635241da88dc80bb1efc73c87bc808301f4144805504060dc405c8f1f0c6a202c6f7805c802f022c00b88c713220096144801e802f0104049811502be042404580130fb600941338cbf12ca261c0288d491312005c14689808127010404588c50f720dc478f86391a42189c31b86110c6a10441eb81090da6045470c8267070a0be464a8e990a0e014408880dd0a26146428a84971a920f7c04983a28083022c02080b501160a2404340b582b2004c42c40418116209c0ac82890081022e03e8289016a022c00f80b7040e02fe3fb81bf103d022e05a807d04de30641448207011502e645988b5115a39e445740b5816a081c05bc265183102d614480b502b21ec400f879e816b0a2403e820300fa007c027406180c20142045c08b0f79021e043801f0081000612c8279046a158c24184ab0002119c25a40b3910a228c673884c810b01540428e7907a102be05e8018812b007c00c4085835623ba030c10901ca0e4408a83dd012a) (ReplayFast.packedGroup 5 0x4c00780110866156c0018039000a0024210800100fa0084016800b07be0cc201cc12f082601ec024814707920312018c013001e000c0228011000a33a431b8ccd1b4a0374003801d80fa108400e8dd480230014008800500fa00e401888e28073004c007800500fa04bc01c87fb1a3e1fe201cc013001e04bc2098001000a01f404181470b6a202c6c48057140100c600d87bc802701f40098159105600144718ea10c72189c64a815b0a2e006e0008005040a132c0048c36801f01f400289370072000403e8935000a057449b87c9001e24e42a2803b07c222b40318083006200fc289839d1a2e24bc06e836d003500fe03e85e9126900ee03e80771159003e03e8935001e000c456400f801e10cc03e815d0f9200040028937126a0f84210800b007624b42ad88ad009203ec01083f9098602a201dc00104e200ea007c00100fa24c449a8005126e22b401f800f0f9100fe03e815d0073210449a841104ce01f44208109126a22b4001800701ee35244974033807e00cc27b80388033073c061400b839e002a000c0010031005e0e78016806f073c01b404b839e373a024c1cf0335010e0e782b8807b073c0f24035839e05fa017c1cf06f500b60e78662804b073c251401f839e2022008c15b003e05740008019005a004401780248023057400f8011005b001c00f8001003200b4017c54501a900b60ae801f009a099c15986390c4e014c1ea853f0a260e74533808c803f007c524890d0026257c0ae88a71e5201f4500401f803e02b4485402989960024632401f82ba007c03e81ab10f5007e00f807d02ba000400c8e63005200b44724029802600ba00fc4110002006408380f10c6a18dc31c85e7199a189c690807d0086007c69d8173025e369413887610ec600a2018c8dd002624c2016c3d504c2132c2088cc2804f2a5c53a821f151d0026000805900fa34e40038001005a00c40208035064e009c00482d31a2612dc5f28bfb09e6300a013c047046209f413f827b014229fc65e4009800e00d41948327008200c40168313000211343008027096e002426a402797e62e3c5fc8bfb004e2ff2004c00706520c8c19581ed05060d8c7788051007a00240c284091a9610cc2734035808200b40038001003201f402d84b703da0a0c13d8d1309aa011c23a8035084201440ff804e806b00d41898049009630645448c231862102401383211855012e0ee8a5f164a102427d8321164501265398b9b177a102427d83211775010600080a6806b29d453081dd151500c6003802d000200640e3805b06520c8c193832b00fa029c01a8031014200f402e8d0d192203f41db83b90776))) (q (ReplayFast.packedGroup 4 0x87c632400f801e113c180400d8022002c004801300fa0054011800d02ba00d4559400d802a000c03e8cb90019005e00b800b0012010413d80da802f007c001401384f60102008c00b0006010400d800b0012000c5c68023045a00aa005c009002e004c00580110082000c01480551905002e00b801300fa00b40048007024e0044001842100160cd41d283bb061a0c3c01b80430b02110c02084e700aa30dc7a28c7c802f001c03e802d00220024012804108861114238801900520174210800b002e043c1dd80cd1baa139c01940298006147c028400b8842002a00cc07d004a00640088471001220440178029190500be0a781fb0196070a014c011187207546024013801200a40098b0880530044001804104f62cac58d8223162500765de8bb917022ae41528bc0803709ec023401180220984001401395fa0754594401180fa00f4106807d0ae238cc017400f801e13cc27c8c80801f31dc2768c78800b035c001c00300fa0004002800f10ee099c01489fc801f01f4001815d0fee001400d89fc800701f4002800311c63a8431c8627001e1ef40ae882b1c32237c0038eb70922236a007c07d000a000c00d88e28007004c0078003008a0044000800500fa00c401c815d10f23a8431b8ccd0146369443880dd003900e60038001008a) (q (ReplayFast.packedGroup 1 0x1e004800b0022005c006802100de01041418281000e000c03e80a10096057406680cb01fe009c757839b0842023c0078dd519520b1c0fd801d03be) (ReplayFast.packedGroup 0 0x20114145800d001600240018005000e008c5c2821f0055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21352 : (runProg 6 (evenMask 217) (s21352,get4 s21352 0) p21352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h78 h80 h87 h91 h94 h96 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u96 (R u94 (R u80 Z1654 80) 94) 96)
  have u92 := (R u96 (R u94 (R u80 Z1663 80) 94) 96)
  have u88 := (R u96 (R u94 (R u80 Z1665 80) 94) 96)
  have u128 := (R u96 (R u94 (R u80 Z1667 80) 94) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s21352 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4853,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1213,Z5652,Z1213,Z1213⟩,⟨(R u109 Z2320 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3633⟩,⟨⟨Z256,Z5005,Z256,Z256⟩,⟨(R u94 Z1500 94),(R (R Z6456 u88 88) u92 92),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u49 Z2579 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3882⟩,⟨⟨(R Z510 u78 78),(R (R Z5173 u78 78) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1889,(R (R Z6972 u88 88) u92 92),Z1889,Z1889⟩,(R (R u56 Z2865 56) u64 64),Z4224⟩,⟨⟨Z930,(R Z5368 u112 112),Z930,Z930⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z7410 u64 64) u128 128),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R (R Z3260 u95 95) u128 128),Z4616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4897 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1310,Z5752,Z1310,Z1310⟩,⟨(R u109 Z2360 109),(R (R (R (R Z7666 u64 64) u88 88) u95 95) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3713⟩,⟨⟨Z309,Z5046,Z309,Z309⟩,⟨(R (R Z1596 u23 23) u32 32),(R (R Z6650 u64 64) u128 128),(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,Z2664,Z4044⟩,⟨⟨(R Z588 u16 16),Z5211,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1972,(R (R Z7021 u64 64) u128 128),Z1972,Z1972⟩,Z2965,Z4317⟩,⟨⟨Z996,Z5441,Z996,Z996⟩,⟨Z2204,Z7438,Z2204,Z2204⟩,Z3384,Z4734⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4924,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1350 94),(R Z5845 u112 112),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u49 Z2505 49),(R Z7693 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3764⟩,⟨⟨Z365,(R Z5080 u78 78),Z365,Z365⟩,⟨Z1774,(R Z6818 u88 88),Z1774,Z1774⟩,(R u113 Z2726 113),Z4096⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5262,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2021,(R Z7215 u88 88),Z2021,Z2021⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64),Z4368⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5492,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u107 Z2238 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3460,(R Z4762 u78 78)⟩⟩,⟨⟨⟨Z188,Z4957,Z188,Z188⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z6100 u64 64) u128 128),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u49 Z2524 49),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3860⟩,⟨⟨Z466,(R (R Z5122 u78 78) u112 112),Z466,Z466⟩,⟨Z1840,Z6933,Z1840,Z1840⟩,(R u87 Z2828 87),(R Z4160 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u56 Z2061 56),(R (R Z7247 u64 64) u128 128),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R Z3179 u64 64),Z4465⟩,⟨⟨Z1111,(R Z5620 u112 112),Z1111,Z1111⟩,⟨(R u107 Z2272 107),(R (R Z7570 u88 88) u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3566,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z5724,Z1254,Z1254⟩,⟨(R u109 Z2328 109),(R (R Z7635 u88 88) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3651⟩,⟨⟨Z267,Z5011,Z267,Z267⟩,⟨(R u96 (R u94 Z1547 94) 96),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u96 (R u94 Z1547 94) 96),(R u96 (R u94 Z1547 94) 96)⟩,(R u113 Z2604 113),Z3886⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z5185 u78 78) u112 112),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u45 Z1899 45),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2921 113),(R Z4235 u112 112)⟩,⟨⟨Z934,(R Z5392 u112 112),Z934,Z934⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7415 u95 95),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3319,Z4644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4906 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1317,Z5806,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7675 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3719⟩,⟨⟨(R u87 Z329 87),(R Z5057 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6710 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2678 u124 124),Z4060⟩,⟨⟨(R u80 Z602 80),Z5220,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1988,(R (R Z7033 u64 64) u128 128),Z1988,Z1988⟩,Z2992,Z4327⟩,⟨⟨Z1001,Z5457,Z1001,Z1001⟩,⟨(R u43 Z2211 43),(R (R Z7445 u92 92) u95 95),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3418,Z4742⟩⟩,⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨(R Z1357 u92 92),(R Z5868 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2509 113),(R (R (R Z7711 u64 64) u95 95) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3774⟩,⟨⟨(R u80 Z381 80),(R Z5089 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1782,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1782,Z1782⟩,(R u56 Z2748 56),Z4113⟩,⟨⟨(R Z696 u30 30),(R Z5280 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2048,(R (R Z7226 u64 64) u128 128),Z2048,Z2048⟩,(R u45 Z3113 45),Z4440⟩,⟨⟨(R Z1065 u23 23),(R Z5501 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2242,(R (R Z7504 u88 88) u95 95),Z2242,Z2242⟩,Z3465,Z4771⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4964,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1427,Z6306,Z1427,Z1427⟩,⟨(R u49 Z2530 49),(R (R (R Z7814 u64 64) u95 95) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3864⟩,⟨⟨Z475,(R Z5140 u78 78),Z475,Z475⟩,⟨Z1858,(R Z6938 u95 95),Z1858,Z1858⟩,(R u56 Z2841 56),(R (R Z4169 u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5320,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 Z2065 56),(R Z7255 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R Z3183 u30 30),Z4521⟩,⟨⟨Z1128,(R Z5627 u112 112),Z1128,Z1128⟩,⟨(R u45 Z2298 45),Z7584,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3574,(R Z4808 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1267 27),Z5731,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 Z2332 45),(R (R (R Z7644 u88 88) u92 92) u95 95),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3672⟩,⟨⟨Z286,Z5030,Z286,Z286⟩,⟨(R u96 (R u94 Z1556 94) 96),(R (R Z6537 u92 92) u95 95),(R u96 (R u94 Z1556 94) 96),(R u96 (R u94 Z1556 94) 96)⟩,(R u113 Z2617 113),(R Z3980 u78 78)⟩,⟨⟨(R u107 Z556 107),Z5195,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 Z1925 109),Z6990,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2937 113),Z4252⟩,⟨⟨(R u87 Z969 87),(R Z5410 u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2155,(R Z7423 u88 88),Z2155,Z2155⟩,Z3324,Z4672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4913 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1327,(R Z5823 u112 112),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3739⟩,⟨⟨(R u87 Z340 87),(R Z5067 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1742,(R Z6752 u88 88),Z1742,Z1742⟩,(R u113 Z2708 113),Z4070⟩,⟨⟨(R u45 Z625 45),Z5239,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1992,Z7191,Z1992,Z1992⟩,(R Z2996 u124 124),Z4347⟩,⟨⟨Z1005,Z5463,Z1005,Z1005⟩,⟨(R u43 Z2223 43),(R Z7451 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3436,(R Z4746 u112 112)⟩⟩,⟨⟨⟨Z158,Z4936,Z158,Z158⟩,⟨(R u27 Z1365 27),(R Z5992 u92 92),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u113 Z2513 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3829⟩,⟨⟨(R Z402 u88 88),(R Z5096 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u43 Z1801 43),Z6902,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2779,(R Z4124 u78 78)⟩,⟨⟨(R Z747 u16 16),Z5290,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2053,(R Z7234 u88 88),Z2053,Z2053⟩,(R u109 Z3137 109),Z4447⟩,⟨⟨Z1096,Z5600,Z1096,Z1096⟩,⟨(R u43 Z2246 43),(R Z7526 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3500,Z4782⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4983,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1466,Z6342,Z1466,Z1466⟩,⟨(R u113 Z2552 113),Z7834,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3874⟩,⟨⟨Z484,(R Z5147 u78 78),Z484,Z484⟩,⟨Z1864,(R Z6949 u92 92),Z1864,Z1864⟩,(R u56 Z2847 56),(R Z4184 u78 78)⟩,⟨⟨Z883,Z5341,Z883,Z883⟩,⟨(R u56 Z2069 56),(R (R (R Z7271 u64 64) u95 95) u128 128),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u94 Z3202 94),Z4529⟩,⟨⟨(R u94 Z1138 94),(R Z5633 u112 112),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u45 Z2306 45),(R Z7595 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3589,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4889 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1304 u91 91),Z5741,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2336 45),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3684⟩,⟨⟨(R Z297 u78 78),(R Z5037 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u27 Z1584 27),(R Z6613 u95 95),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u60 Z2636 60),Z4008⟩,⟨⟨Z573,(R Z5203 u112 112),Z573,Z573⟩,⟨Z1965,(R Z6999 u92 92),Z1965,Z1965⟩,(R u60 Z2957 60),(R Z4293 u112 112)⟩,⟨⟨Z992,Z5435,Z992,Z992⟩,⟨Z2196,(R Z7432 u88 88),Z2196,Z2196⟩,Z3328,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4919 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1333 u30 30),(R Z5831 u112 112),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R Z2457 u16 16),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3760⟩,⟨⟨Z353,(R Z5073 u78 78),Z353,Z353⟩,⟨Z1769,(R (R Z6792 u64 64) u128 128),Z1769,Z1769⟩,(R u113 Z2718 113),Z4078⟩,⟨⟨(R u109 Z657 109),Z5246,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2008,Z7198,Z2008,Z2008⟩,(R u60 Z3067 60),Z4361⟩,⟨⟨Z1018,(R Z5483 u112 112),Z1018,Z1018⟩,⟨(R u107 Z2228 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3454,(R Z4752 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z4947 u112 112),Z176,Z176⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z6070 u95 95),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u113 Z2517 113),(R (R Z7746 u92 92) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3847⟩,⟨⟨(R u65 Z440 65),(R Z5116 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1827 107),(R Z6909 u95 95),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2785,(R Z4145 u78 78)⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z5302,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨(R u56 Z2057 56),(R Z7240 u95 95),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u109 Z3145 109),Z4461⟩,⟨⟨Z1102,Z5606,Z1102,Z1102⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7545 u64 64) u95 95) u128 128),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3525,Z4788⟩⟩,⟨⟨⟨Z244,Z4989,Z244,Z244⟩,⟨(R Z1491 u30 30),(R Z6412 u92 92),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2556 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3878⟩,⟨⟨Z501,(R Z5164 u78 78),Z501,Z501⟩,⟨Z1884,Z6967,Z1884,Z1884⟩,(R u56 Z2856 56),Z4196⟩,⟨⟨Z907,(R Z5347 u112 112),Z907,Z907⟩,⟨Z2088,(R (R Z7292 u64 64) u128 128),Z2088,Z2088⟩,(R (R Z3232 u59 59) u64 64),(R Z4536 u112 112)⟩,⟨⟨(R u87 Z1186 87),Z5641,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z2311 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3596,Z4836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4854 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 Z1214 56),Z5718,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z2323 109),(R (R Z7631 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3637⟩,⟨⟨Z261,Z5006,Z261,Z261⟩,⟨(R u94 Z1501 94),(R (R Z6462 u88 88) u95 95),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u49 Z2591 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3883⟩,⟨⟨(R Z511 u78 78),(R (R Z5178 u78 78) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1890,(R (R Z6974 u88 88) u95 95),Z1890,Z1890⟩,(R (R u56 Z2866 56) u64 64),Z4228⟩,⟨⟨Z931,Z5371,Z931,Z931⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7411 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3261 u95 95) u128 128),Z4624⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4903,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1311,Z5789,Z1311,Z1311⟩,⟨(R u109 Z2361 109),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3715⟩,⟨⟨Z315,(R Z5049 u112 112),Z315,Z315⟩,⟨Z1678,Z6677,Z1678,Z1678⟩,Z2670,Z4048⟩,⟨⟨(R Z590 u16 16),Z5214,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1979,(R (R Z7026 u64 64) u128 128),Z1979,Z1979⟩,Z2971,Z4319⟩,⟨⟨Z998,Z5442,Z998,Z998⟩,⟨Z2205,Z7440,Z2205,Z2205⟩,Z3395,Z4736⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4926,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1351 94),Z5852,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u113 Z2506 113),(R Z7695 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3765⟩,⟨⟨Z369,(R Z5082 u78 78),Z369,Z369⟩,⟨Z1775,(R (R Z6821 u88 88) u95 95),Z1775,Z1775⟩,Z2734,Z4100⟩,⟨⟨(R Z693 u16 16),(R Z5263 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2043,(R Z7217 u92 92),Z2043,Z2043⟩,Z3105,Z4426⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5494 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u107 Z2239 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3462,(R (R Z4763 u78 78) u112 112)⟩⟩,⟨⟨⟨Z189,Z4958,Z189,Z189⟩,⟨(R u27 Z1421 27),(R (R Z6230 u64 64) u128 128),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u49 Z2525 49),(R Z7764 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3861⟩,⟨⟨Z470,(R Z5125 u78 78),Z470,Z470⟩,⟨Z1847,(R Z6934 u88 88),Z1847,Z1847⟩,(R u87 Z2831 87),(R Z4164 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5316,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2062,(R (R Z7249 u92 92) u95 95),Z2062,Z2062⟩,(R (R Z3180 u30 30) u64 64),Z4467⟩,⟨⟨Z1114,Z5623,Z1114,Z1114⟩,⟨(R u107 Z2277 107),(R Z7576 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3569,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1255 27),Z5726,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2329,(R Z7639 u88 88),Z2329,Z2329⟩,Z3654⟩,⟨⟨Z270,(R Z5024 u112 112),Z270,Z270⟩,⟨(R u96 (R u94 Z1549 94) 96),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u96 (R u94 Z1549 94) 96),(R u96 (R u94 Z1549 94) 96)⟩,(R u113 Z2605 113),(R Z3902 u78 78)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5186 u78 78) u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1913,(R Z6982 u92 92),Z1913,Z1913⟩,(R u113 Z2924 113),(R Z4236 u112 112)⟩,⟨⟨Z936,Z5396,Z936,Z936⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7419,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3321,Z4652⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4908 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1321,(R Z5809 u112 112),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3722⟩,⟨⟨(R u87 Z332 87),(R Z5058 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6712 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2688 49),Z4062⟩,⟨⟨(R Z615 u92 92),Z5221,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1989,(R (R Z7036 u64 64) u128 128),Z1989,Z1989⟩,(R Z2993 u124 124),Z4328⟩,⟨⟨Z1002,Z5458,Z1002,Z1002⟩,⟨(R u43 Z2212 43),(R Z7447 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3432,Z4743⟩⟩,⟨⟨⟨Z146,Z4931,Z146,Z146⟩,⟨(R u27 Z1361 27),Z5956,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u113 Z2510 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3823⟩,⟨⟨(R u80 Z390 80),(R Z5091 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1784,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1784,Z1784⟩,(R u56 Z2749 56),Z4115⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5283,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2049,(R Z7227 u88 88),Z2049,Z2049⟩,(R u45 Z3115 45),Z4444⟩,⟨⟨(R u87 Z1070 87),(R Z5502 u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z2243 43),(R Z7507 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3467,Z4773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4965,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1428 60),(R Z6312 u92 92),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2532 49),(R (R (R Z7817 u64 64) u95 95) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3866⟩,⟨⟨Z477,(R Z5142 u78 78),Z477,Z477⟩,⟨Z1859,Z6942,Z1859,Z1859⟩,(R u56 Z2843 56),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5321,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u56 Z2066 56),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3184 u30 30) u64 64),Z4523⟩,⟨⟨(R u94 Z1129 94),Z5630,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u45 Z2300 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3575,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4878 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1279,(R Z5733 u112 112),Z1279,Z1279⟩,⟨(R u45 Z2333 45),(R (R Z7647 u88 88) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3675⟩,⟨⟨Z289,(R Z5031 u112 112),Z289,Z289⟩,⟨(R u96 (R u94 Z1558 94) 96),(R Z6549 u92 92),(R u96 (R u94 Z1558 94) 96),(R u96 (R u94 Z1558 94) 96)⟩,Z2626,Z3988⟩,⟨⟨(R Z559 u91 91),Z5197,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1943,(R (R Z6991 u64 64) u128 128),Z1943,Z1943⟩,Z2946,Z4269⟩,⟨⟨Z989,(R Z5411 u112 112),Z989,Z989⟩,⟨Z2175,(R (R Z7424 u88 88) u92 92),Z2175,Z2175⟩,Z3325,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4914 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1328 u30 30),Z5826,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7682 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3756⟩,⟨⟨(R u87 Z343 87),(R (R Z5068 u78 78) u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1754,Z6779,Z1754,Z1754⟩,(R u113 Z2712 113),Z4071⟩,⟨⟨(R u45 Z627 45),Z5241,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1993,(R Z7192 u92 92),Z1993,Z1993⟩,(R Z2998 u124 124),Z4348⟩,⟨⟨Z1006,(R Z5476 u112 112),Z1006,Z1006⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R (R Z7452 u64 64) u92 92) u128 128),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3437,Z4749⟩⟩,⟨⟨⟨Z159,Z4937,Z159,Z159⟩,⟨(R u27 Z1371 27),Z6032,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u113 Z2514 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3830⟩,⟨⟨(R u1 Z414 1),(R (R Z5097 u78 78) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1807,(R Z6905 u88 88),Z1807,Z1807⟩,(R Z2781 u120 120),(R Z4125 u78 78)⟩,⟨⟨Z750,Z5296,Z750,Z750⟩,⟨Z2054,(R Z7236 u88 88),Z2054,Z2054⟩,(R u109 Z3139 109),Z4448⟩,⟨⟨Z1098,Z5601,Z1098,Z1098⟩,⟨(R u43 Z2247 43),(R Z7527 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3505,Z4783⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4984,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1477,(R (R Z6346 u64 64) u128 128),Z1477,Z1477⟩,⟨(R u113 Z2553 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3875⟩,⟨⟨Z489,(R Z5159 u78 78),Z489,Z489⟩,⟨Z1874,(R Z6959 u88 88),Z1874,Z1874⟩,(R u56 Z2850 56),(R Z4188 u78 78)⟩,⟨⟨Z894,Z5344,Z894,Z894⟩,⟨Z2076,(R (R Z7282 u64 64) u128 128),Z2076,Z2076⟩,(R u94 Z3203 94),Z4531⟩,⟨⟨(R u94 Z1139 94),Z5636,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u45 Z2307 45),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3591,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4892,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1305,Z5742,Z1305,Z1305⟩,⟨(R u45 Z2337 45),(R (R Z7660 u88 88) u95 95),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3686⟩,⟨⟨(R Z298 u78 78),Z5040,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1585 27),(R Z6616 u95 95),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u60 (R u56 Z2639 56) 60),Z4016⟩,⟨⟨Z579,Z5206,Z579,Z579⟩,⟨Z1967,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1967,Z1967⟩,(R u60 Z2958 60),(R Z4294 u112 112)⟩,⟨⟨Z993,Z5436,Z993,Z993⟩,⟨Z2201,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2201,Z2201⟩,Z3337,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4920 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1338 94),Z5837,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7689 u92 92) u95 95),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3761⟩,⟨⟨Z354,(R Z5075 u78 78),Z354,Z354⟩,⟨Z1770,(R Z6794 u88 88),Z1770,Z1770⟩,(R u113 Z2719 113),Z4079⟩,⟨⟨(R u109 Z659 109),Z5259,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2017,Z7200,Z2017,Z2017⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4362⟩,⟨⟨Z1019,Z5486,Z1019,Z1019⟩,⟨(R u107 Z2229 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3455,(R Z4753 u78 78)⟩⟩,⟨⟨⟨Z185,Z4951,Z185,Z185⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z6072 u95 95),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7747 u64 64) u92 92) u95 95) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3854⟩,⟨⟨Z455,(R Z5118 u78 78),Z455,Z455⟩,⟨(R u107 Z1828 107),Z6913,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2786 u120 120),(R Z4147 u78 78)⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R Z5305 u112 112),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z2058,Z7242,Z2058,Z2058⟩,(R u109 Z3147 109),Z4462⟩,⟨⟨Z1105,Z5607,Z1105,Z1105⟩,⟨(R u43 Z2251 43),(R (R Z7563 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3557,(R Z4794 u112 112)⟩⟩,⟨⟨⟨Z247,Z4990,Z247,Z247⟩,⟨(R u94 Z1497 94),(R Z6420 u95 95),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u113 Z2557 113),Z7843,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3879⟩,⟨⟨Z505,(R Z5166 u78 78),Z505,Z505⟩,⟨Z1885,Z6969,Z1885,Z1885⟩,(R u56 Z2859 56),Z4204⟩,⟨⟨Z920,Z5350,Z920,Z920⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7399 u88 88),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R (R Z3234 u59 59) u64 64),Z4592⟩,⟨⟨(R u87 Z1187 87),Z5642,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z2312 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3609,Z4837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4857,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u56 Z1217 56),(R Z5720 u112 112),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2325 109),(R (R Z7632 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3641⟩,⟨⟨Z262,(R Z5007 u112 112),Z262,Z262⟩,⟨(R Z1518 u95 95),(R (R Z6464 u88 88) u95 95),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u113 Z2602 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩,⟨⟨Z512,(R Z5181 u78 78),Z512,Z512⟩,⟨(R u45 Z1892 45),(R Z6978 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2902 49),Z4232⟩,⟨⟨Z932,Z5372,Z932,Z932⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7412,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z3262 u95 95) u128 128),Z4628⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4904 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1315,Z5794,Z1315,Z1315⟩,⟨(R u109 Z2363 109),(R Z7673 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3716⟩,⟨⟨Z318,(R Z5050 u112 112),Z318,Z318⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6685 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2675 u120 120) u124 124),(R Z4052 u78 78)⟩,⟨⟨(R Z591 u16 16),Z5216,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1982,(R (R Z7030 u64 64) u128 128),Z1982,Z1982⟩,Z2989,Z4325⟩,⟨⟨Z999,Z5455,Z999,Z999⟩,⟨Z2206,Z7442,Z2206,Z2206⟩,Z3399,Z4738⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4928,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1352 94),(R Z5855 u112 112),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u113 Z2507 113),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3769⟩,⟨⟨(R Z377 u16 16),(R (R Z5083 u78 78) u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1777,(R Z6822 u88 88),Z1777,Z1777⟩,(R u56 Z2736 56),(R Z4102 u112 112)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5266,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2044,Z7223,Z2044,Z2044⟩,(R u45 Z3108 45),Z4428⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5497,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u107 Z2240 107),(R Z7491 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3463,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4960,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z6300,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u49 Z2526 49),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3862⟩,⟨⟨Z471,(R Z5126 u78 78),Z471,Z471⟩,⟨Z1849,Z6935,Z1849,Z1849⟩,(R u87 Z2833 87),(R Z4166 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u56 Z2063 56),(R Z7251 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3181 u30 30) u64 64),Z4468⟩,⟨⟨(R u94 Z1126 94),Z5624,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R Z7577 u64 64) u88 88) u128 128),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3570,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4871 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1258 27),(R Z5727 u112 112),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u45 Z2330 45),(R Z7641 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3656⟩,⟨⟨Z277,Z5027,Z277,Z277⟩,⟨(R u94 Z1550 94),(R (R Z6530 u64 64) u128 128),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2614 113),Z3946⟩,⟨⟨(R u107 Z542 107),(R Z5192 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u109 Z1918 109),(R Z6984 u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2928 113),Z4246⟩,⟨⟨(R Z959 u23 23),(R Z5403 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7421,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3322,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4910 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1322,Z5816,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7678 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3733⟩,⟨⟨Z335,(R Z5060 u78 78),Z335,Z335⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6716,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2699 49),Z4064⟩,⟨⟨Z618,Z5236,Z618,Z618⟩,⟨Z1990,Z7189,Z1990,Z1990⟩,(R Z2994 u124 124),Z4340⟩,⟨⟨Z1003,(R Z5459 u112 112),Z1003,Z1003⟩,⟨(R u43 Z2214 43),(R Z7448 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3433,Z4744⟩⟩,⟨⟨⟨Z150,(R Z4932 u112 112),Z150,Z150⟩,⟨(R u27 Z1362 27),Z5972,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u113 Z2511 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3827⟩,⟨⟨(R u80 Z394 80),(R Z5093 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u43 Z1789 43),(R Z6859 u95 95),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2750 56),Z4116⟩,⟨⟨Z724,Z5286,Z724,Z724⟩,⟨Z2051,(R (R Z7228 u88 88) u92 92),Z2051,Z2051⟩,(R u45 Z3121 45),Z4445⟩,⟨⟨Z1093,Z5508,Z1093,Z1093⟩,⟨(R u43 Z2244 43),(R Z7512 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3488,Z4778⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4980,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u60 Z1429 60),(R Z6318 u95 95),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2549 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3868⟩,⟨⟨Z478,(R (R Z5143 u78 78) u112 112),Z478,Z478⟩,⟨Z1862,Z6944,Z1862,Z1862⟩,(R u56 Z2844 56),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5322 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2067,(R Z7268 u95 95),Z2067,Z2067⟩,(R u94 Z3191 94),Z4524⟩,⟨⟨(R u94 Z1130 94),Z5631,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u45 Z2301 45),(R (R Z7589 u92 92) u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3578,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1301 u91 91),Z5736,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 Z2334 45),(R (R Z7648 u88 88) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3677⟩,⟨⟨Z292,Z5034,Z292,Z292⟩,⟨(R u96 (R u94 Z1560 94) 96),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u96 (R u94 Z1560 94) 96),(R u96 (R u94 Z1560 94) 96)⟩,Z2628,Z3997⟩,⟨⟨Z565,Z5200,Z565,Z565⟩,⟨Z1949,(R (R Z6993 u92 92) u95 95),Z1949,Z1949⟩,(R u60 Z2947 60),Z4271⟩,⟨⟨Z990,Z5432,Z990,Z990⟩,⟨Z2176,(R (R Z7426 u88 88) u95 95),Z2176,Z2176⟩,Z3326,Z4688⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4915 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1329 u30 30),Z5827,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7683 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3758⟩,⟨⟨(R u87 Z345 87),(R Z5071 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1756,(R Z6781 u88 88),Z1756,Z1756⟩,(R u113 Z2713 113),Z4072⟩,⟨⟨(R u45 Z628 45),(R Z5242 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1994,(R Z7194 u95 95),Z1994,Z1994⟩,(R u107 Z3037 107),(R Z4350 u112 112)⟩,⟨⟨Z1007,Z5479,Z1007,Z1007⟩,⟨(R u107 Z2226 107),(R Z7464 u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3451,Z4750⟩⟩,⟨⟨⟨Z161,Z4939,Z161,Z161⟩,⟨(R u27 Z1372 27),(R Z6062 u92 92),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u113 Z2515 113),(R (R Z7741 u92 92) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3831⟩,⟨⟨(R u65 Z434 65),(R Z5100 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u107 Z1815 107),Z6906,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2782 u120 120),(R Z4132 u78 78)⟩,⟨⟨(R u80 Z755 80),(R Z5298 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u56 Z2055 56),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u109 Z3141 109),(R Z4450 u112 112)⟩,⟨⟨Z1099,Z5602,Z1099,Z1099⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7529 u92 92),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3506,Z4784⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4985,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1489 u30 30),(R (R Z6348 u64 64) u128 128),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2554 113),Z7837,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3876⟩,⟨⟨Z495,(R (R Z5160 u78 78) u112 112),Z495,Z495⟩,⟨Z1875,(R Z6961 u92 92),Z1875,Z1875⟩,(R u56 Z2852 56),Z4192⟩,⟨⟨Z895,Z5345,Z895,Z895⟩,⟨Z2079,(R (R Z7289 u64 64) u128 128),Z2079,Z2079⟩,(R u94 Z3204 94),Z4532⟩,⟨⟨Z1140,Z5637,Z1140,Z1140⟩,⟨(R u45 Z2309 45),(R Z7608 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3593,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4893,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,(R Z5745 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2338 45),(R (R Z7663 u88 88) u95 95),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3708⟩,⟨⟨(R Z299 u78 78),(R Z5042 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1588,(R (R (R Z6626 u64 64) u95 95) u128 128),Z1588,Z1588⟩,(R u60 (R u56 Z2645 56) 60),Z4020⟩,⟨⟨(R Z586 u16 16),Z5207,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1968,(R Z7012 u95 95),Z1968,Z1968⟩,(R u60 Z2959 60),(R Z4295 u112 112)⟩,⟨⟨Z994,Z5437,Z994,Z994⟩,⟨Z2202,(R Z7434 u92 92),Z2202,Z2202⟩,Z3351,(R Z4708 u112 112)⟩⟩,⟨⟨⟨Z87,Z4921,Z87,Z87⟩,⟨Z1342,Z5841,Z1342,Z1342⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7691 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3762⟩,⟨⟨Z356,(R Z5077 u78 78),Z356,Z356⟩,⟨Z1771,Z6801,Z1771,Z1771⟩,(R u113 Z2720 113),Z4080⟩,⟨⟨(R u109 Z660 109),Z5260,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2018,(R (R Z7201 u64 64) u128 128),Z2018,Z2018⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64),Z4363⟩,⟨⟨Z1031,Z5487,Z1031,Z1031⟩,⟨(R u107 Z2230 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3456,(R Z4755 u78 78)⟩⟩,⟨⟨⟨Z186,Z4953,Z186,Z186⟩,⟨(R u27 Z1415 27),Z6094,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u113 Z2521 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3858⟩,⟨⟨Z459,(R Z5119 u78 78),Z459,Z459⟩,⟨Z1833,Z6915,Z1833,Z1833⟩,Z2787,(R Z4148 u78 78)⟩,⟨⟨(R u96 (R u80 Z820 80) 96),(R Z5306 u112 112),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨(R u56 Z2059 56),Z7244,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3151 109),Z4463⟩,⟨⟨Z1107,Z5617,Z1107,Z1107⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7567 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3559,Z4798⟩⟩,⟨⟨⟨Z249,Z5003,Z249,Z249⟩,⟨(R u94 Z1498 94),(R (R Z6446 u64 64) u128 128),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u113 Z2558 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3880⟩,⟨⟨(R Z506 u78 78),(R (R Z5167 u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1886,(R (R Z6970 u64 64) u128 128),Z1886,Z1886⟩,(R (R u56 Z2861 56) u64 64),Z4212⟩,⟨⟨Z922,Z5351,Z922,Z922⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z7401 u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R (R Z3236 u59 59) u64 64),Z4596⟩,⟨⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z5645 u112 112),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨(R u109 Z2315 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1220 56),Z5723,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2327 109),(R (R Z7633 u88 88) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3649⟩,⟨⟨Z263,Z5010,Z263,Z263⟩,⟨(R u96 (R u94 Z1546 94) 96),(R Z6486 u88 88),(R u96 (R u94 Z1546 94) 96),(R u96 (R u94 Z1546 94) 96)⟩,(R u113 Z2603 113),Z3885⟩,⟨⟨(R u43 Z519 43),(R Z5182 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u45 Z1898 45),(R Z6980 u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2916 u59 59),(R Z4233 u112 112)⟩,⟨⟨Z933,(R Z5385 u112 112),Z933,Z933⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7413 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3263 u95 95),(R Z4632 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4905 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1316,Z5805,Z1316,Z1316⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7674 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3718⟩,⟨⟨(R Z326 u23 23),Z5056,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6697 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R (R Z2676 u120 120) u124 124),Z4056⟩,⟨⟨(R u80 Z592 80),(R Z5217 u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1985,Z7032,Z1985,Z1985⟩,Z2991,Z4326⟩,⟨⟨Z1000,Z5456,Z1000,Z1000⟩,⟨(R u43 Z2210 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3417,Z4740⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4929,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R Z5856 u112 112),Z1353,Z1353⟩,⟨(R u113 Z2508 113),(R Z7708 u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3773⟩,⟨⟨(R Z379 u16 16),(R Z5086 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1780,(R Z6824 u88 88),Z1780,Z1780⟩,Z2742,(R Z4104 u112 112)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5267,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2046,Z7225,Z2046,Z2046⟩,(R u45 Z3111 45),Z4434⟩,⟨⟨Z1042,Z5498,Z1042,Z1042⟩,⟨(R u107 Z2241 107),(R (R Z7502 u88 88) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3464,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4961 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6304 u88 88),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u49 Z2529 49),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3863⟩,⟨⟨Z472,(R Z5139 u78 78),Z472,Z472⟩,⟨Z1853,(R Z6936 u92 92),Z1853,Z1853⟩,(R Z2834 u120 120),(R Z4168 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5319,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2064,(R Z7253 u92 92),Z2064,Z2064⟩,(R (R Z3182 u30 30) u64 64),Z4520⟩,⟨⟨Z1127,Z5626,Z1127,Z1127⟩,⟨(R u45 Z2297 45),(R Z7578 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3572,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1266 27),Z5730,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u45 Z2331 45),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3665⟩,⟨⟨Z283,Z5028,Z283,Z283⟩,⟨(R u94 Z1554 94),(R (R Z6532 u64 64) u128 128),(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u113 Z2616 113),Z3976⟩,⟨⟨(R u107 Z551 107),Z5193,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1924 109),Z6988,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2934 113),Z4248⟩,⟨⟨(R u87 Z968 87),Z5407,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7422 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3323,Z4668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4912 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1323,Z5817,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7679 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3735⟩,⟨⟨(R u87 Z336 87),(R Z5062 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1731,(R Z6721 u92 92),Z1731,Z1731⟩,(R u49 Z2700 49),Z4069⟩,⟨⟨(R u45 Z622 45),Z5238,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1991,(R Z7190 u88 88),Z1991,Z1991⟩,(R Z2995 u124 124),Z4345⟩,⟨⟨Z1004,Z5462,Z1004,Z1004⟩,⟨(R u43 Z2216 43),(R Z7449 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3434,Z4745⟩⟩,⟨⟨⟨Z152,Z4935,Z152,Z152⟩,⟨(R u27 Z1363 27),(R Z5984 u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u113 Z2512 113),Z7728,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3828⟩,⟨⟨(R u80 Z397 80),(R Z5094 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u43 Z1792 43),(R (R Z6883 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2754,Z4120⟩,⟨⟨(R Z746 u16 16),(R Z5287 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u56 Z2052 56),(R (R Z7230 u88 88) u95 95),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u109 Z3134 109),Z4446⟩,⟨⟨Z1095,Z5599,Z1095,Z1095⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7521 u64 64) u128 128),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3496,(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4982,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u60 Z1433 60),(R Z6320 u95 95),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2550 113),Z7833,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3873⟩,⟨⟨Z483,(R Z5146 u78 78),Z483,Z483⟩,⟨Z1863,(R (R Z6945 u64 64) u128 128),Z1863,Z1863⟩,(R u56 Z2846 56),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5326,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u56 Z2068 56),(R Z7270 u95 95),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u94 Z3193 94),Z4528⟩,⟨⟨Z1131,Z5632,Z1131,Z1131⟩,⟨(R u45 Z2303 45),(R Z7593 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3579,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1302 u91 91),(R Z5738 u112 112),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 Z2335 45),(R (R Z7650 u88 88) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3680⟩,⟨⟨(R Z294 u78 78),Z5035,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 (R Z1570 u78 78) 94),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,(R u60 (R u56 Z2633 56) 60),Z4000⟩,⟨⟨Z568,Z5202,Z568,Z568⟩,⟨Z1964,(R Z6997 u92 92),Z1964,Z1964⟩,(R u60 Z2950 60),Z4280⟩,⟨⟨Z991,Z5434,Z991,Z991⟩,⟨Z2178,(R Z7429 u88 88),Z2178,Z2178⟩,Z3327,Z4692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4916 u78 78) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1330 u30 30),(R Z5830 u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2456 u64 64),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3759⟩,⟨⟨(R u87 Z346 87),(R Z5072 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1768,Z6788,Z1768,Z1768⟩,(R u113 Z2714 113),Z4077⟩,⟨⟨(R u45 Z634 45),Z5245,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1995,Z7196,Z1995,Z1995⟩,(R u107 Z3042 107),(R Z4352 u112 112)⟩,⟨⟨Z1008,Z5482,Z1008,Z1008⟩,⟨(R u107 Z2227 107),(R (R (R Z7467 u64 64) u95 95) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3452,(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z164,Z4941,Z164,Z164⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z6064 u92 92),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u113 Z2516 113),(R (R Z7744 u92 92) u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3833⟩,⟨⟨(R u65 Z437 65),(R Z5101 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1819 107),(R Z6907 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2784 u120 120),(R Z4140 u78 78)⟩,⟨⟨(R Z776 u95 95),Z5301,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z2056,(R Z7238 u92 92),Z2056,Z2056⟩,(R u109 Z3143 109),(R Z4452 u112 112)⟩,⟨⟨Z1101,(R Z5603 u112 112),Z1101,Z1101⟩,⟨(R u43 Z2249 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3517,Z4786⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4986 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1490 u30 30),(R Z6401 u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2555 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3877⟩,⟨⟨Z500,(R Z5163 u78 78),Z500,Z500⟩,⟨Z1879,(R Z6963 u95 95),Z1879,Z1879⟩,(R u56 Z2853 56),Z4194⟩,⟨⟨Z906,Z5346,Z906,Z906⟩,⟨Z2082,(R (R Z7291 u64 64) u128 128),Z2082,Z2082⟩,(R Z3205 u128 128),(R Z4534 u112 112)⟩,⟨⟨(R u94 Z1141 94),(R Z5638 u112 112),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u45 Z2310 45),(R (R (R Z7611 u64 64) u95 95) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3595,(R Z4833 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4896 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1309,(R Z5746 u112 112),Z1309,Z1309⟩,⟨(R u45 Z2339 45),(R (R Z7665 u88 88) u95 95),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3710⟩,⟨⟨Z300,Z5045,Z300,Z300⟩,⟨(R u27 Z1591 27),(R (R (R Z6628 u64 64) u95 95) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u60 (R u56 Z2646 56) 60),(R Z4032 u112 112)⟩,⟨⟨(R Z587 u16 16),Z5209,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1969,(R (R (R Z7015 u64 64) u95 95) u128 128),Z1969,Z1969⟩,(R u60 Z2962 60),(R Z4296 u112 112)⟩,⟨⟨Z995,(R Z5438 u112 112),Z995,Z995⟩,⟨Z2203,(R Z7436 u95 95),Z2203,Z2203⟩,Z3375,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4922,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,Z5842,Z1343,Z1343⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7692 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3763⟩,⟨⟨Z359,(R Z5079 u78 78),Z359,Z359⟩,⟨Z1772,(R Z6808 u92 92),Z1772,Z1772⟩,(R u113 Z2725 113),Z4092⟩,⟨⟨(R Z665 u78 78),Z5261,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2020,(R Z7205 u92 92),Z2020,Z2020⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64),Z4364⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5489 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u107 Z2233 107),Z7484,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3458,(R Z4757 u78 78)⟩⟩,⟨⟨⟨Z187,Z4955,Z187,Z187⟩,⟨(R u27 Z1416 27),(R (R Z6098 u64 64) u128 128),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2522,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2522,Z2522⟩,Z3859⟩,⟨⟨Z460,(R Z5121 u78 78),Z460,Z460⟩,⟨Z1838,(R (R Z6916 u64 64) u128 128),Z1838,Z1838⟩,(R u56 Z2795 56),(R Z4156 u78 78)⟩,⟨⟨(R (R u80 (R Z825 u78 78) 80) u112 112),Z5312,(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨Z2060,Z7246,Z2060,Z2060⟩,Z3158,Z4464⟩,⟨⟨Z1108,Z5619,Z1108,Z1108⟩,⟨(R u107 Z2270 107),(R (R Z7568 u88 88) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3564,Z4800⟩⟩,⟨⟨⟨Z255,Z5004,Z255,Z255⟩,⟨(R u94 Z1499 94),(R (R Z6448 u64 64) u128 128),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u49 Z2578 49),(R (R Z7848 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3881⟩,⟨⟨(R Z508 u78 78),(R Z5170 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1887,(R Z6971 u88 88),Z1887,Z1887⟩,(R (R u56 Z2864 56) u64 64),Z4220⟩,⟨⟨Z928,Z5367,Z928,Z928⟩,⟨(R (R Z2100 u112 112) u120 120),Z7406,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3248,(R Z4604 u112 112)⟩,⟨⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R Z5646 u112 112),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u109 Z2316 109),Z7628,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3620,Z4851⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21352 ok21352)
