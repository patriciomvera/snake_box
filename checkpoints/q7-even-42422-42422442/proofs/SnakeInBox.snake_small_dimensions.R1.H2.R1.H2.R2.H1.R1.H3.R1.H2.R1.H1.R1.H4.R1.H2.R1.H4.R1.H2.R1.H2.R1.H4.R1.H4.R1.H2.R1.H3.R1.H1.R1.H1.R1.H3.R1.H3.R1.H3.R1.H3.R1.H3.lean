import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s36557 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 792723699739787300) (lf 155653)) (node (lf 303139) (lf 9298023783451228373008) (lf 303139) (lf 303139)) (node (lf 972888033719779464) (lf 131954818023496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642343) (lf 91268592222216) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92918464454789) (lf 3375485) (lf 129753781469226) (lf 92918464454789)) (node (lf 3288686605) (lf 7527136356769936703512) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192783) (lf 9298077857433082495048) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324303) (lf 6493992581253686394892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 1378164161560985618) (lf 918839882200645660) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288921) (lf 950360685840629772) (lf 6510288921) (lf 6510288921)) (node (lf 16980549875) (lf 10738581518) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 1080980471888609364) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592313) (lf 9150449838557864919070) (lf 4362592313) (lf 4362592313)) (node (lf 1826975) (lf 1044957720908464176) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703836) (lf 11007164452) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1089541) (lf 3440975) (lf 1062939679261327396) (lf 1089541)) (node (lf 1035920284480454790) (lf 8855364976076177129488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 138552693194836) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 101164197019656) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 9663963152) (lf 8707908134668730171440) (lf 9597722763)) (node (lf 892941) (lf 9371864807339775852568) (lf 892941) (lf 892941)) (node (lf 1745107) (lf 8855365009061525962828) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374734) (lf 765688907835981836) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97316511015053) (lf 13087801408) (lf 97316511015053) (lf 97316511015053)) (node (lf 134152365310100) (lf 927853678659469340) (lf 134152365310100) (lf 134152365310100)) (node (lf 1007709) (lf 1004407180038225934) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 8560117990604973473806) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161576596) (lf 7600743184681767469072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 614467) (lf 9372062969021915398174) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1099008065611399276) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 11409817642) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8560118003799113007142) (lf 13221666949)) (node (lf 31338833158153) (lf 927825091356753944) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629957) (lf 9150485886046581620800) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 720654015100207116) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 864780748853870616) (lf 9003074058645175894072) (lf 5167521805)) (node (lf 7449600015) (lf 864777994168942620) (lf 7449600015) (lf 7449600015)) (node (lf 9003002017000365523092) (lf 9372026966613175435342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 8707691942095406694412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184553) (lf 1135023662652096540) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728715) (lf 116011228725310) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 792721505279934484) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 1134986279256293392) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9298023796645367906344) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 1044942876427747396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 96768432144426) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 7084306412609045069848) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929432590) (lf 8855392024062220468288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 81373255860236) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301854223) (lf 109964249595932) (lf 1071984262045827152) (lf 5301854223)) (node (lf 4362477585) (lf 1008898681950502940) (lf 4362477585) (lf 4362477585)) (node (lf 2023635) (lf 1004392885984198664) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 1135012670153392192) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372394033306) (lf 105563719991326) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241755165) (lf 1062972118612672548) (lf 6241755165) (lf 6241755165)) (node (lf 16980599019) (lf 107762072190996) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 105562780467216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503777927) (lf 9298167911833444024360) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1062937482117349384) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 16375873652) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 96768029491236) (lf 1204357)) (node (lf 1368227) (lf 7822320286348798918672) (lf 1368227) (lf 1368227)) (node (lf 1044953874296242312) (lf 116561923440716) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500509225) (lf 765686708812726280) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187435657) (lf 3506557) (lf 8560118009296671146032) (lf 110511187435657)) (node (lf 352269) (lf 9150449835259330035736) (lf 352269) (lf 352269)) (node (lf 62127843418185) (lf 8265096218100487585864) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 738667310071709708) (lf 7449927759) (lf 7449927759))) (node (node (lf 44533509398543) (lf 900827138461597726) (lf 44533509398543) (lf 44533509398543)) (node (lf 12416606357) (lf 1080969471201902620) (lf 12416606357) (lf 12416606357)) (node (lf 15101272277) (lf 116007872626700) (lf 15101272277) (lf 15101272277)) (node (lf 16980582645) (lf 765690007347609614) (lf 16980582645) (lf 16980582645))) (node (node (lf 84628054252196339615170568) (lf 1117015865977405536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115691389105) (lf 8855337962174994251806) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 14161412144) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 1044926383753330726) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 127554355527716) (lf 4630618117)) (node (lf 26940786663461) (lf 8855446040869469945872) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 139653010145376) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 882780299124572168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 878307490117713936) (lf 9003074054247129382960) (lf 10403045515)) (node (lf 7449485351) (lf 8265096191712208519192) (lf 7449485351) (lf 7449485351)) (node (lf 1744981) (lf 9150666036628746534988) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 93467883945996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 14227767331) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023593) (lf 1117004865827602460) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007691) (lf 116009215361044) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 1044913185855504398) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 9297843639466133225488) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 116559507521576) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 16376291444) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1044931881311469616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1044926379995037734) (lf 1006706695)) (node (lf 57728186064937) (lf 1134990677302804504) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472097464516) (lf 8265060184905422045248) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846282987) (lf 6493893502061884063756) (lf 16846282987) (lf 16846282987))) (node (node (lf 79174300680324) (lf 954870333587488792) (lf 107764890763326) (lf 79174300680324)) (node (lf 532529) (lf 954849988058529820) (lf 532529) (lf 532529)) (node (lf 729111) (lf 9150593983432754987092) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 8707718963693170966540) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074131) (lf 900827140743299136) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819259563) (lf 1144037459110920220) (lf 12819259563) (lf 12819259563)) (node (lf 1663131) (lf 130856850292846) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 1098966279941685268) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399822) (lf 7526983229984559317008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 8265042157312772997160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 639585919246123016) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 13154648132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 101166478721066) (lf 22541666230281)) (node (lf 128104984289417) (lf 9150341748868272947224) (lf 128104984289417) (lf 128104984289417)) (node (lf 1071978770998051014) (lf 8855446067257749012544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091597) (lf 792721504743063564) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113809185431687) (lf 116561319460892) (lf 15838576720) (lf 113809185431687)) (node (lf 62126769446929) (lf 1144006672784883740) (lf 62126769446929) (lf 62126769446929)) (node (lf 1826967) (lf 1062965519663857672) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 927851487487967304) (lf 2080579607) (lf 2080579607)) (node (lf 1024029) (lf 116558836432926) (lf 1024029) (lf 1024029)) (node (lf 16980386013) (lf 1044957720237375526) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 129752305074196) (lf 2089211) (lf 2089211))) (node (node (lf 106113677910161) (lf 116557896908816) (lf 106113677910161) (lf 106113677910161)) (node (lf 40136939708425) (lf 9298275998224501112872) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 6493992579054663139336) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 747687703466000420) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 8707691955289546227748) (lf 1204359)) (node (lf 10773348921001831055364) (lf 9298059812248247402512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5167996939) (lf 139651667968076) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487591464) (lf 7231916385199915925512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 882802289357127728) (lf 7379382255801213173892)) (node (lf 3288637453) (lf 7822320290746845429784) (lf 3288637453) (lf 3288637453)) (node (lf 62127843418129) (lf 9150593976835685220424) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 90169349013516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398537) (lf 1134996726899245086) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443138197) (lf 918844280247222300) (lf 16443138197) (lf 16443138197)) (node (lf 15101272265) (lf 1071972719187050508) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 6789194530728616263694) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520954929289) (lf 1144046259834699888) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194036617376) (lf 9371864810638310735902) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958095064) (lf 14966784056) (lf 123709958095064) (lf 123709958095064)) (node (lf 1148555360443678942) (lf 792727003643379754) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 6494019617145101828134) (lf 9463472261)) (node (lf 31339370061863) (lf 9298275985030361579536) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344237589254090412032012) (lf 138555109113976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789159081) (lf 1062924286098538504) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 1080971122617221136) (lf 855785089639366712) (lf 13624500363)) (node (lf 2886000655) (lf 9371900836136794882072) (lf 2886000655) (lf 2886000655)) (node (lf 102762974726248130400632852) (lf 9372062994310682837068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 8560081960708442816524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6493974569610265067656) (lf 16107044899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11511308769138242289688) (lf 1008919572671741980) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827037) (lf 14161182740) (lf 1827037) (lf 1827037)) (node (lf 66528440393785) (lf 8707908115977032499214) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2080595979) (lf 9663905808) (lf 2080595979) (lf 2080595979)) (node (lf 97926681079912863791333380) (lf 138549740404776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 6051162634893771505672) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 11946688562) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 129753513033766) (lf 10134560903)) (node (lf 101716168335525) (lf 7084261376612771282968) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854107422429315212) (lf 9371864829330008408128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 8781289767206029213708) (lf 15772246187) (lf 15772246187))) (node (node (lf 112159649513604) (lf 1144021517937393688) (lf 1062957271447371844) (lf 112159649513604)) (node (lf 3288670225) (lf 1134993975837704220) (lf 3288670225) (lf 3288670225)) (node (lf 974871) (lf 9298276029010826690656) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 8707745985290935238668) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182728842672787832836) (lf 954868685058244672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16845889707) (lf 1135043453861691420) (lf 16845889707) (lf 16845889707)) (node (lf 6510321749) (lf 950352990869733412) (lf 6510321749) (lf 6510321749)) (node (lf 1121531562716496056) (lf 765693305882492948) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88521357615247) (lf 7379454313390888255504) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 8855355982071061905448) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 738678308946083848) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 1062977066146562152) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 8560172049193664806954) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 112160387203096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092016033906830) (lf 9150666030031676768320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 87970326118412) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 711647915559436422) (lf 131954482479132) (lf 129757942218856) (lf 711647915559436422)) (node (lf 132504104607889) (lf 13825064988) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002143725928598) (lf 1004384090159480844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300565) (lf 738678309348737038) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10268893331) (lf 1144024269602144328) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 138549069316126) (lf 69823350956063) (lf 69823350956063)) (node (lf 1135030266232471756) (lf 122606955659306) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8389566573) (lf 792723705108496420) (lf 8389566573) (lf 8389566573))) (node (node (lf 123705863905425) (lf 138548129792016) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 113262583201856) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831)) (node (lf 3178809) (lf 6494019616045590200356) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 882795692287361060) (lf 1597579)) (node (lf 10847144904496058220550) (lf 9150503874056812068880) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 139651802185806) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 8781442887394336833544) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399556) (lf 878285499884830736) (lf 1044931877553176624) (lf 7379454317793767399556)) (node (lf 7315267597) (lf 9298059816646293913624) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192721) (lf 9298276015816687157320) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 8781397853597086302220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389090457605750792) (lf 1135014319756378152) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16443023509) (lf 1080973869248479260) (lf 16443023509) (lf 16443023509)) (node (lf 14564270233) (lf 116009215311886) (lf 14564270233) (lf 14564270233)) (node (lf 9298276040563618513108) (lf 8560081961807954444302) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 101715631349897) (lf 83572547584016) (lf 101715631349897) (lf 101715631349897)) (node (lf 869299194036617376) (lf 9298113863140357341214) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958062240) (lf 1728592) (lf 123709958062240) (lf 123709958062240)) (node (lf 9408965512754617893054) (lf 93469226434602) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 792724799251415078) (lf 10000375941)) (node (lf 57728185999399) (lf 10200776728) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 7600959383852160712768) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 127552476479496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1946263563) (lf 107212584484888) (lf 107764488110136) (lf 1946263563)) (node (lf 7449436175) (lf 9298275989428408090648) (lf 7449436175) (lf 7449436175)) (node (lf 9003002018649834406084) (lf 8855446074954330406990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 97865930522636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 792721505079378056) (lf 16644595832) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12416524441) (lf 1144027563506122780) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 116009618112550) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 134149948997646) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269907) (lf 927820693310242832) (lf 1269907) (lf 1269907)) (node (lf 125907840344261) (lf 7600923341861002149928) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 6789032397843495747592) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 12349341752) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 792726998274670634) (lf 11208351879)) (node (lf 101716705222821) (lf 8264852997332330070040) (lf 101716705222821) (lf 101716705222821)) (node (lf 61028197523471) (lf 9150512907644345892928) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389533805) (lf 6493920523659648335884) (lf 8389533805) (lf 8389533805))) (node (node (lf 43432789811215) (lf 1597468) (lf 129755526299716) (lf 43432789811215)) (node (lf 7583703057) (lf 900812289282998300) (lf 7583703057) (lf 7583703057)) (node (lf 1777863) (lf 9372081032898448162936) (lf 1777863) (lf 1777863)) (node (lf 132506990739632) (lf 1071933684510752780) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14295408787) (lf 1080969474624847936) (lf 14295408787) (lf 14295408787)) (node (lf 137451705614506) (lf 7379454321087469649950) (lf 137451705614506) (lf 137451705614506)) (node (lf 6241820749) (lf 116009483239460) (lf 6241820749) (lf 6241820749)) (node (lf 8523833459) (lf 96766955749396) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191075032088930599054) (lf 8264898028930557345808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 9298086847040151207976) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 828750301493657608) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 1099008062188847212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 11409162282) (lf 92919001325703)) (node (lf 15771984011) (lf 136349643374616) (lf 15771984011) (lf 15771984011)) (node (lf 44535523155985) (lf 9372081002112122585152) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1098966279404814348) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 138551552344092) (lf 134156257230956) (lf 927828394321764486)) (node (lf 131954281685136) (lf 16643981340) (lf 131954281685136) (lf 131954281685136)) (node (lf 8120901717) (lf 1004392886252634124) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 1044923084010487822) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546503) (lf 1080976073842098252) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 7600923336363444011038) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 950360688256548912) (lf 778271) (lf 778271)) (node (lf 1139548161054703836) (lf 1044925284241702948) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1008894837821472912) (lf 7600923328666862616592) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527527676485877768) (lf 136352327729216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 8707628904894762926116) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 319523) (lf 9371810759746200797200) (lf 319523) (lf 319523)) (node (lf 1044945627757707400) (lf 136352864600136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 6494019600652427411464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92919001325701) (lf 3391869) (lf 130853293113386) (lf 92919001325701)) (node (lf 352293) (lf 7600923333064909127704) (lf 352293) (lf 352293)) (node (lf 53331750412305) (lf 7822347338732888768584) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735147) (lf 6789140486433576091660) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361898509) (lf 864780749256523806) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466515) (lf 927847081589604380) (lf 1466515) (lf 1466515)) (node (lf 8120901705) (lf 950363984375562252) (lf 8120901705) (lf 8120901705)) (node (lf 16443662549) (lf 6493992582353198022670) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428896601853558792) (lf 1135023667417153620) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592305) (lf 9298023791147809767454) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1062965522348212272) (lf 1843297) (lf 1843297)) (node (lf 139104597410012) (lf 765703206855852070) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 872488965) (lf 3457359) (lf 11006509092) (lf 872488965)) (node (lf 1035920284480454790) (lf 9150512881256066826256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551710789) (lf 139652204838996) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 855758701360300040) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 9664225296) (lf 8781695110963702595632) (lf 10403029131)) (node (lf 3288686631) (lf 8265069170114444247064) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 9298086866831360507980) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341966) (lf 8560054939110678544396) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520417992841) (lf 13423370312) (lf 88520417992841) (lf 88520417992841)) (node (lf 134152767963284) (lf 954875276826345500) (lf 134152767963284) (lf 134152767963284)) (node (lf 761883) (lf 1062965520066510862) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 855761999895183374) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822186296669536392) (lf 7822104113566684741648) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 9372080983420424912926) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 15839420524) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 828759099197292592) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 8707691956389057855526) (lf 13221798021)) (node (lf 57728185999397) (lf 954846689523630104) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 9298059838636526469184) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 6051171644292049518604) (lf 16846266603) (lf 16846266603))) (node (node (lf 5167620109) (lf 878307490654584856) (lf 129754720993336) (lf 5167620109)) (node (lf 11142328850567661961230) (lf 900806791724777500) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 729171) (lf 9372062995410194464846) (lf 729171) (lf 729171)) (node (lf 13577312605488242360368) (lf 8781478918390379118604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184537) (lf 1144030862041055260) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056403) (lf 14161281104) (lf 2056403) (lf 2056403)) (node (lf 136905775456441) (lf 882793497827508244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696870935) (lf 1143993478645252112) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377182341) (lf 9371810772940340330536) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 1062957274937262148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3457393) (lf 97867943788586) (lf 1122313)) (node (lf 128104447385737) (lf 7379454317788934766616) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644899552838074382) (lf 9150539929242110165056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 738678309214519308) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87420906365067) (lf 112161125400604) (lf 15570108496) (lf 87420906365067)) (node (lf 7583834161) (lf 1080956277062172700) (lf 7583834161) (lf 7583834161)) (node (lf 1728663) (lf 1004393985495842824) (lf 1728663) (lf 1728663)) (node (lf 16846348531) (lf 9003074034455920082956) (lf 16846348531) (lf 16846348531))) (node (node (lf 954846693886673028) (lf 1135014321366990912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 532509) (lf 109961766567966) (lf 532509) (lf 532509)) (node (lf 8389369885) (lf 1071979317867429924) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 1062930883168305172) (lf 2072827) (lf 2072827))) (node (node (lf 88521357598865) (lf 109960827043856) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486430125394151096454) (lf 9371954888128416448552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 10738532360) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 6494001601647080685604) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 7010591500505180471332) (lf 1335429)) (node (lf 1400995) (lf 8265042144118633463824) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 131955086458956) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 8560054936911655288840) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261177481) (lf 3359103) (lf 8707691961886615994416) (lf 110512261177481)) (node (lf 892971) (lf 9298023787849274884120) (lf 892971) (lf 892971)) (node (lf 44535388905489) (lf 8855392028460266979400) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735119) (lf 8560027917512914272268) (lf 8523735119) (lf 8523735119))) (node (node (lf 26939175837705) (lf 918841536971112478) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187379) (lf 1116998268757737500) (lf 16443187379) (lf 16443187379)) (node (lf 14564368585) (lf 122604942393356) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 8560054940210190172174) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988168) (lf 1135030264486920288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691389089) (lf 9298059819944828796958) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348688) (lf 14966718512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 1062940782262845478) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 129753378816036) (lf 2483200005)) (node (lf 31338833174565) (lf 9150593946049359642640) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 136355548954736) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 8707745983091911983112) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 129754184122416) (lf 11476787339)) (node (lf 4228259855) (lf 8855392002071987912728) (lf 4228259855) (lf 4228259855)) (node (lf 64327135043605) (lf 9298239989218691383372) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 6789194529629104635916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316510998665) (lf 14227767363) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524816023577) (lf 1135019264605519900) (lf 66524816023577) (lf 66524816023577)) (node (lf 614427) (lf 950356288330924052) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 1062927584633421838) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 9371630615761105649680) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 123156577386536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 16376389748) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1062946279820984368) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 11140726822) (lf 2617319431)) (node (lf 57727649128457) (lf 1143997876691763224) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 8855355995265201438784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943819) (lf 6789041407241773760524) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 1008913529116033048) (lf 12751339582) (lf 918813498284261508)) (node (lf 401425) (lf 1008893184392282140) (lf 401425) (lf 401425)) (node (lf 778263) (lf 9298239993616737894484) (lf 778263) (lf 778263)) (node (lf 132507192074417) (lf 104463000387596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46731190509587) (lf 918839888039215168) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819259547) (lf 1117024657037197340) (lf 12819259547) (lf 12819259547)) (node (lf 2056347) (lf 1728672) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933496) (lf 10738630676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777367054) (lf 9150296708473952649232) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 9150485872852442087464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 78074452492296) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 127554087092304) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852274697) (lf 3195253) (lf 8707718980185845383210) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 9297915701458217795608) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999912930287337614) (lf 9150593972437638709312) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127590605) (lf 828750301762093068) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113810124972175) (lf 123156241842204) (lf 1099009158747635792) (lf 113810124972175)) (node (lf 106114751733905) (lf 12885426204) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023623) (lf 14161084424) (lf 2023623) (lf 2023623)) (node (lf 66528306159701) (lf 720657313769357326) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677910023) (lf 954873085252239432) (lf 1677910023) (lf 1677910023)) (node (lf 1564735) (lf 123155906297886) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1071979318001647654) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 130851816718356) (lf 2056435) (lf 2056435))) (node (node (lf 123705863954577) (lf 123154966773776) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259986953) (lf 9372062974519473537064) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 6789140484234552836104) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 8560036937906308562980) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 101166076067876) (lf 1597575)) (node (lf 11342749829) (lf 7600977371862391160848) (lf 11342749829) (lf 11342749829)) (node (lf 5302214667) (lf 116562057658446) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205353373736) (lf 792708306576998408) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454313395251101828) (lf 3473791) (lf 8560172052492199690288) (lf 7379454313395251101828)) (node (lf 7315267621) (lf 8265042148516679974936) (lf 7315267621) (lf 7315267621)) (node (lf 62128917192777) (lf 9298167929425630068808) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 6494001588452941152268) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035244958226898321416) (lf 1135014319085289502) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12416491669) (lf 927851479636181020) (lf 12416491669) (lf 12416491669)) (node (lf 16711950553) (lf 1098994316951322636) (lf 16711950553) (lf 16711950553)) (node (lf 16980549861) (lf 7010555459613533536270) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954912905) (lf 1135043458626453624) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624272048) (lf 9150512888952648220702) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714764448) (lf 14966833214) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443547838) (lf 801734202898137130) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 8560054953404329705510) (lf 10000343173)) (node (lf 26940786663433) (lf 9372062961325334003728) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827885064449117683724) (lf 139654620758136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835670185) (lf 1098953083654373384) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 8560145035292481929272) (lf 7453250302387237781643)) (node (lf 7449436199) (lf 9150593950447406153752) (lf 7449436199) (lf 7449436199)) (node (lf 134704738771141) (lf 9372081008709192351820) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856716849) (lf 8707655913298387664908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526441) (lf 1080977167783411740) (lf 12953526441) (lf 12953526441)) (node (lf 1810643) (lf 14966489108) (lf 1810643) (lf 1810643)) (node (lf 66528440295481) (lf 127552879132686) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671579283) (lf 864770297587531792) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 139649252048936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 6124949611188743929864) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 855785095008075832) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 134151559610406) (lf 11208302727)) (node (lf 92919941079177) (lf 7379409281792660979736) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472097415308) (lf 7822347334334842257472) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 78074720927756) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112159850864772) (lf 89620801110044) (lf 1071964470836330564) (lf 112159850864772)) (node (lf 7583703081) (lf 1144001175226662940) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038938879508502) (lf 9298276037806919712880) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 107761535320076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981044251920580612) (lf 954870336271843392) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12013887643) (lf 1144052852273938460) (lf 12013887643) (lf 12013887643)) (node (lf 6510321741) (lf 1004396186398179364) (lf 6510321741) (lf 6510321741)) (node (lf 1121530463204868280) (lf 93468420816916) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 105014166282391) (lf 7527028265980833103888) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912860231) (lf 9298077839840896450600) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 747685508200841224) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 1071984265401319528) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869319544422404) (lf 3375481) (lf 107763548586026) (lf 79791760605869319544422404)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535523156041) (lf 9298239982621621616704) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399416012) (lf 1044923083876270092) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7600770206283894702214) (lf 136350381572124) (lf 130857453863016) (lf 7600770206283894702214)) (node (lf 105564995911824) (lf 14227767324) (lf 105564995911824) (lf 105564995911824)) (node (lf 1777753) (lf 116009215295500) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250681444) (lf 747685508603494414) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671562903) (lf 927853686511222860) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 139648580960286) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 1062965521945559082) (lf 794719) (lf 794719)) (node (lf 14020088513050675347548) (lf 828752502127525924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454617) (lf 139647641436176) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874249) (lf 116561118134336) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527)) (node (lf 3211577) (lf 6789167521225479897124) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335443) (lf 3457357) (lf 8560172045895129923620) (lf 1335443)) (node (lf 127004935774343) (lf 9298077826646756917264) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772278987) (lf 123159530176596) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 96766150443016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 89619861569552) (lf 1062946276331094064) (lf 1138699)) (node (lf 303117) (lf 7600977376260437671960) (lf 303117) (lf 303117)) (node (lf 101553901283135817486237712) (lf 9372062992111659581512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762366017742) (lf 91268860657676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605734408) (lf 12885426211) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101167016476820) (lf 1117002666804314140) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711884953) (lf 950349690858405902) (lf 16711884953) (lf 16711884953)) (node (lf 2023543) (lf 8781442890692871716878) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394313) (lf 7084234350616960499728) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115221553312) (lf 9371900839435329765406) (lf 106115221553312) (lf 106115221553312)) (node (lf 843877) (lf 1062977069569114216) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1044928582776586282) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 8560081975002093977638) (lf 11074117765)) (node (lf 57727112241161) (lf 864774695634042904) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 7822320312737077985344) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 129751499767816) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 15944059559941) (lf 878288798956634136) (lf 1062950674377605176) (lf 15944059559941)) (node (lf 4228177935) (lf 9372062965723380514840) (lf 4228177935) (lf 4228177935)) (node (lf 8117540287063797563540) (lf 9371954909019137376334) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 7010591487311040937996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 792721505079361672) (lf 16912449571) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711622825) (lf 1008922871206674460) (lf 16711622825) (lf 16711622825)) (node (lf 1827019) (lf 122606956314666) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466033208) (lf 738678309751390228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269899) (lf 1008885487810871312) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 7822284270745919422504) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 7231754255613330292744) (lf 1990819) (lf 1990819)) (node (lf 3391763) (lf 1062953976402378814) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 8560081977201117233194) (lf 13355835527)) (node (lf 97318121808009) (lf 9150296712871999160344) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465414) (lf 9298086860234290741312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 6789068428839538032652) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301739535) (lf 107215269134364) (lf 130855037943876) (lf 5301739535)) (node (lf 4362477609) (lf 918826688060915740) (lf 4362477609) (lf 4362477609)) (node (lf 2023641) (lf 950336496316022792) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 1098955282677628940) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876933) (lf 1080971125838446656) (lf 10268876933) (lf 10268876933)) (node (lf 137451705614490) (lf 7600815249972386922526) (lf 137451705614490) (lf 137451705614490)) (node (lf 8389369941) (lf 122606553006116) (lf 8389369941) (lf 8389369941)) (node (lf 8523833451) (lf 8707691946493453205524) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140627843104918) (lf 8855193839290336739344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 9371873823335123632168) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 882793497022201864) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 15839002732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110511187370119) (lf 3506553) (lf 8707908131370195288106) (lf 110511187370119)) (node (lf 128654337392778) (lf 138548666662936) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750412361) (lf 7600977402648716738632) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 10738565132) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394254614662) (lf 139651063988252) (lf 134156391448686) (lf 927828394254614662)) (node (lf 1080969475564830864) (lf 16912449564) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 5973385241) (lf 1004393985764278284) (lf 5973385241) (lf 5973385241)) (node (lf 136905641320661) (lf 1062937482520002574) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 711652314142883974) (lf 1135019269370642508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325151) (lf 7822284265248361283614) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 950367285326413872) (lf 1843423) (lf 1843423)) (node (lf 139105000128748) (lf 1062939682751217700) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1008911880453079192) (lf 8265006115321614434320) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 138551351017536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 7010510420318724866056) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 93469494558756) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 8707655926492527198244) (lf 1106053)) (node (lf 417827) (lf 7527172381168909221904) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 138551887888456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 6789167505832317108232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110511187370117) (lf 3416479) (lf 134151828045866) (lf 110511187370117)) (node (lf 2885984269) (lf 7822284261949826400280) (lf 2885984269) (lf 2885984269)) (node (lf 62127843434513) (lf 8265069196502723313736) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960527) (lf 7010501415318493364236) (lf 7449960527) (lf 7449960527))) (node (node (lf 26939175854089) (lf 878307491057238046) (lf 26939175854089) (lf 26939175854089)) (node (lf 1990835) (lf 954868679756480540) (lf 1990835) (lf 1990835)) (node (lf 5973286937) (lf 1004407179904008204) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028069) (lf 738668409583337486) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573011789929414664) (lf 1144030866671910996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543153) (lf 9371810767442782191646) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 1062972119417978928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 792724804620124198) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 8707908128071660404772) (lf 1409359877)) (node (lf 126455045701766) (lf 9298086833846011674640) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 131956428636256) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388457) (lf 8560145008904202862600) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 13087408144) (lf 127555160834096) (lf 11476770955)) (node (lf 3288686607) (lf 8855364980474223640600) (lf 3288686607) (lf 3288686607)) (node (lf 1990867) (lf 8855446073854818779212) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 8707628891700623392780) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316511015049) (lf 13691805772) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515577) (lf 1008918473160097820) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 1071979316391034894) (lf 680011) (lf 680011)) (node (lf 17114800375) (lf 882783597659455502) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822190145161576584) (lf 8855121781696298680336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 15839518828) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 855780696961564720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 101166210285606) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 1080947480969052184) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 9371846814931498893376) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 6124958620587021942796) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 900827138058944536) (lf 134152767569976) (lf 112709673787531)) (node (lf 1450033) (lf 918821190502694940) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 9372081009808703979598) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 101164465455116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614182553) (lf 1080987063388209180) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728667) (lf 129756533358700) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 1044923084413141012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960965571011592206) (lf 86871082516496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172896167502018) (lf 7527172394363048755240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 6272532570977943535624) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1071964474192019524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 8560118005998136262698) (lf 13745036271623)) (node (lf 101716705222793) (lf 7527028270378879615000) (lf 101716705222793) (lf 101716705222793)) (node (lf 131405532717199) (lf 9298113881832055013440) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 747685508469276684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113809185431691) (lf 112163272884252) (lf 1071986461069115472) (lf 113809185431691)) (node (lf 7583703057) (lf 1116985074618007580) (lf 7583703057) (lf 7583703057)) (node (lf 1827015) (lf 950356287525617672) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 1024065) (lf 112160789856286) (lf 1024065) (lf 1024065)) (node (lf 15101305045) (lf 14161313828) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 9932767252) (lf 17114816755) (lf 17114816755))) (node (node (lf 106113677910169) (lf 112159850332176) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 9298239969427482083368) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 6789149506826970382372) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 828752496758816804) (lf 1597573)) (node (lf 1466531) (lf 8855337954478412857360) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 136353133035596) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 93467615510536) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 3383707) (lf 101166881374256) (lf 110512261243017)) (node (lf 7315218445) (lf 9371810764144247308312) (lf 7315218445) (lf 7315218445)) (node (lf 62128917192781) (lf 9298113886230101524552) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 8707601870102859120652) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 954870333990141982) (lf 44531361882121) (lf 44531361882121)) (node (lf 12013838485) (lf 1135012667535654940) (lf 12013838485) (lf 12013838485)) (node (lf 16711885013) (lf 1044951121422778380) (lf 16711885013) (lf 16711885013)) (node (lf 16712114405) (lf 9002776797980024717326) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330573028832560971784) (lf 1144037463741677664) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691323553) (lf 9371846796239801221150) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315920) (lf 1062965522885083192) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884494345342271550) (lf 1071947981517602854) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 130852890460196) (lf 4630683653)) (node (lf 22542605918217) (lf 9298167898639304491024) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 138554572243056) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 107761266884616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 918841536031588368) (lf 130853695766576) (lf 13624270987)) (node (lf 7449485327) (lf 9150539907251877609496) (lf 7449485327) (lf 7449485327)) (node (lf 102762974726248130400632900) (lf 9372026965513663807564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 7231916387398939181068) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97317584773261) (lf 14228676692) (lf 97317584773261) (lf 97317584773261)) (node (lf 66524279021593) (lf 1144026463994478620) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007643) (lf 1062965520469164052) (lf 1007643) (lf 1007643)) (node (lf 1144050661371822310) (lf 1071934784022380558) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1946378259) (lf 711647907975233552) (lf 1946378259) (lf 1946378259)) (node (lf 55531042086981) (lf 131952670539816) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 5239505895649074839560) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 1071953479075741744) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 57728185999369) (lf 6198817661073102192664) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062962225558880396) (lf 9150503900445091135552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943787) (lf 639588118269378572) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 1080971123154092056) (lf 8781713133058793504830) (lf 918813498284261508)) (node (lf 925745) (lf 1080950779503951900) (lf 925745) (lf 925745)) (node (lf 974919) (lf 9150666047623862812768) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 882782498147827724) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190542357) (lf 918841539252813888) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845889715) (lf 1135039055815114780) (lf 16845889715) (lf 16845889715)) (node (lf 9224371956932425629850) (lf 1826976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521802424) (lf 6493992585651732906004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86441664369572064459407374) (lf 9297870661063897497616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 9298059825442386935848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 6493920521460625080328) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 129753110380624) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 104465013653546) (lf 40134926016521)) (node (lf 8560118009301034123428) (lf 105563317338136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770998050958) (lf 9298167925027583557696) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007368016167116) (lf 855771899526365196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113810124955787) (lf 123158389325852) (lf 15972810832) (lf 113810124955787)) (node (lf 132504104607913) (lf 13422362652) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 1004380791624548364) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 6272559595874242691086) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080563219) (lf 1008916280780783688) (lf 2080563219) (lf 2080563219)) (node (lf 4362592287) (lf 131951999451166) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1004399485335765034) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 747687708834709540) (lf 2056427) (lf 2056427))) (node (node (lf 123708011454623) (lf 131951059927056) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 109964048269376) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 7010501413119470108680) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 8707610890496253411364) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 8560145024297365651492) (lf 1204363)) (node (lf 15369314469) (lf 8265060158517142978576) (lf 15369314469) (lf 15369314469)) (node (lf 13893214411) (lf 131955220676686) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 8560081958509419560968) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793297612932) (lf 3506559) (lf 8707746005082144538672) (lf 7379454317793297612932)) (node (lf 401421) (lf 8855337958876459368472) (lf 401421) (lf 401421)) (node (lf 53331750363153) (lf 9298239987019668127816) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 6789149493632830849036) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389073414974177288) (lf 1144021518340046878) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443187365) (lf 954873077803057180) (lf 16443187365) (lf 16443187365)) (node (lf 15101272217) (lf 14161117196) (lf 15101272217) (lf 15101272217)) (node (lf 16980549845) (lf 7231916388498450808846) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349909) (lf 1144052856904466556) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115624272032) (lf 9298086841542593069086) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976714764448) (lf 1062965523690389572) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555359906676926) (lf 828755800662409258) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 93469628776486) (lf 11074084997)) (node (lf 57727649128487) (lf 711652306021744664) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947084) (lf 139654889193596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 9127460872) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 1144021517400522768) (lf 8707718987882426777656) (lf 1155085)) (node (lf 4228210703) (lf 9298239960631389061144) (lf 4228210703) (lf 4228210703)) (node (lf 134705007206549) (lf 8265096221399022469198) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695761) (lf 9002803818478277361676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 792713258540826760) (lf 16107044931) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953526425) (lf 1117005965339246620) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 116009483894820) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 129751902421006) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671579275) (lf 900799095143366672) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 7379562412976084877352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 6272523563778688778248) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 1044936279357980728) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 6789194546121779052586) (lf 13355786375)) (node (lf 128104447402149) (lf 7600770210677578252312) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 8265069192104676802624) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 720657313635139596) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 107212987154460) (lf 13153992772) (lf 1171471)) (node (lf 4362477585) (lf 11274616860) (lf 4362477585) (lf 4362477585)) (node (lf 1777875) (lf 9372063014101892137072) (lf 1777875) (lf 1777875)) (node (lf 132507124990128) (lf 1044912086343876620) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10268876947) (lf 1008911880586788928) (lf 10268876947) (lf 10268876947)) (node (lf 16845791403) (lf 92369580261406) (lf 16845791403) (lf 16845791403)) (node (lf 8389402717) (lf 950356289404665892) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 792714903646765076) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 7600815242275805528080) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302181895) (lf 9371864816135868874792) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 765699906710355976) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 15570567272) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 1044928579018293290) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 53331750412365) (lf 9298276011418640646208) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598604) (lf 1062937482385784844) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 927820697673220230) (lf 136352529055772) (lf 134155988795496) (lf 927820697673220230)) (node (lf 131954281685160) (lf 15033171996) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510288981) (lf 122606285062156) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 792721504877281294) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893319) (lf 954875284275494988) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 14161362986) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 882795697656070180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 123708011454609) (lf 7379562399781945344016) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877828) (lf 123158187999296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047)) (node (lf 3309881) (lf 765702101975515172) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 107763145932836) (lf 1597587)) (node (lf 92370185240710) (lf 9371864802941729341456) (lf 92370185240710) (lf 92370185240710)) (node (lf 13893197963) (lf 131955623329876) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 8560117987306438590472) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739467) (lf 107212047613968) (lf 1071953475720052784) (lf 1006739467)) (node (lf 892965) (lf 8265060162915189489688) (lf 892965) (lf 892965)) (node (lf 696403) (lf 9372081006510169096264) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 6494019602851450667020) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (node (lf 134152768077988) (lf 1135017065582231580) (lf 134152768077988) (lf 134152768077988)) (node (lf 9150593986187708924056) (lf 1004392886386851854) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523817079) (lf 9002803819577788989454) (lf 8523817079) (lf 8523817079))) (node (node (lf 6789122479188201341064) (lf 7379382255796850196496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 565315) (lf 9298239963929923944478) (lf 565315) (lf 565315)) (node (lf 942183) (lf 15570985064) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 1062942981286101034) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 96768163708966) (lf 13221601413)) (node (lf 26940786647049) (lf 900803493189877784) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 8265042170506912530496) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 130851011411976) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1946296333) (lf 878294296514854936) (lf 12348686392) (lf 1946296333)) (node (lf 7449600039) (lf 756691601501437980) (lf 7449600039) (lf 7449600039)) (node (lf 9003002018649834406036) (lf 9150666037728258162766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 7231952416195958210572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 1080980466318344220) (lf 16711622809) (lf 16711622809)) (node (lf 2056415) (lf 116010289201200) (lf 2056415) (lf 2056415)) (node (lf 113643491687329514818043960) (lf 747685509006147604) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946329101) (lf 1080943082922541072) (lf 1946329101) (lf 1946329101)) (node (lf 117111478853765) (lf 8855301938875533361192) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 630578719991365640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 12751994942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 8707655929791062081578) (lf 11208417415)) (node (lf 128104984289445) (lf 9297870665461944008728) (lf 128104984289445) (lf 128104984289445)) (node (lf 100948774286038799349235726) (lf 9371873836529263165504) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501005) (lf 7231790286609372577804) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080497675) (lf 109955994902556) (lf 134153572876356) (lf 2080497675)) (node (lf 3288670225) (lf 927833887449874460) (lf 3288670225) (lf 3288670225)) (node (lf 1777815) (lf 1004379691844468744) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 9395896332) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 1116998271643877440) (lf 117108257235077) (lf 117108257235077)) (node (lf 137451705548954) (lf 7822176178857304195102) (lf 137451705548954) (lf 137451705548954)) (node (lf 6241820701) (lf 1044957720103157796) (lf 6241820701) (lf 6241820701)) (node (lf 17114833147) (lf 101165002326036) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104910) (lf 9150341744470226436112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 8855446054063609479208) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 87970057682952) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 1099009161700474990) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 8781695107665167712298) (lf 110512261111943)) (node (lf 3288686629) (lf 139648178307096) (lf 3288686629) (lf 3288686629)) (node (lf 62127843434569) (lf 8265060189303468556360) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 6125057699778824273932) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 10603487262) (lf 1187857) (lf 1187857)) (node (lf 168228701880338) (lf 17046683676) (lf 168228701880338) (lf 168228701880338)) (node (lf 6510288969) (lf 950356287794053132) (lf 6510288969) (lf 6510288969)) (node (lf 16712114419) (lf 1071944681774759950) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 1144026468625399884) (lf 1253401) (lf 1253401)) (node (lf 139650863194270) (lf 8265006123018195828766) (lf 139650863194270) (lf 139650863194270)) (node (lf 1827023) (lf 116010288545840) (lf 1827023) (lf 1827023)) (node (lf 139105000128732) (lf 1071946882005975076) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1008911880453079184) (lf 8855301925681393827856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 139650862661696) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 7010555471708161441828) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1138821) (lf 3227973) (lf 9002803831672416895012) (lf 1138821)) (node (lf 1351843) (lf 7600959357463881646096) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258696) (lf 139651399532616) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 7231889363602151653384) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001391241) (lf 3441021) (lf 828759093828583472) (lf 92919001391241)) (node (lf 7315218469) (lf 8265006119719660945432) (lf 7315218469) (lf 7315218469)) (node (lf 53331750395977) (lf 8855365006862502707272) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 7231862344203410636812) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361898505) (lf 900809546275553310) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416606373) (lf 1008911876090232860) (lf 12416606373) (lf 12416606373)) (node (lf 8120901657) (lf 950367282910494732) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028053) (lf 7231889366900686536718) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028832560988180) (lf 1080987068958376032) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 7822320294045380313118) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1098994319367241776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 828753601639153702) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 8781695104366632828964) (lf 4630585349)) (node (lf 1384489) (lf 9298113855443775946768) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 138553498501216) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 104462731952136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 864780748316999696) (lf 8781713125362212110384) (lf 13624254603)) (node (lf 3288653839) (lf 9298086838244058185752) (lf 3288653839) (lf 3288653839)) (node (lf 1728659) (lf 9298167931624653324364) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 9002776796880513089548) (lf 1974385) (lf 1974385))) (node (node (lf 97317584773263) (lf 13826023502) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737953443865) (lf 1080976068271767580) (lf 35737953443865) (lf 35737953443865)) (node (lf 679963) (lf 14966439950) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 107761669537806) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161560200) (lf 9150269686876188377104) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663171) (lf 112161460944936) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 15973638254) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 96767761317936) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3440993) (lf 8560145025396877279270) (lf 1105927)) (node (lf 31339370061833) (lf 1116976278524887064) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629901) (lf 7600977398250670227520) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 6272532573176966791180) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 918841536568459288) (lf 882809985938522174) (lf 112709673787525)) (node (lf 401449) (lf 927828389891653660) (lf 401449) (lf 401449)) (node (lf 974937) (lf 8855446078252865290324) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 855760900383555596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 900825489529700416) (lf 1220629) (lf 1220629)) (node (lf 1116998273120665752) (lf 1117015860944044060) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2056395) (lf 129757338665068) (lf 2056395) (lf 2056395)) (node (lf 136904835801273) (lf 1062937482922655764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613777399830) (lf 7084261372214724771856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7822338331541218279556) (lf 7822320299542938452008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 6493893499862860808200) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 1098986071956291652) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 8707691958588081111082) (lf 13745036271621)) (node (lf 128105521225897) (lf 7822176175558769311768) (lf 128105521225897) (lf 128105521225897)) (node (lf 131405532684431) (lf 9371900858127027437632) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 765699906978791436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365063) (lf 116559171977244) (lf 1099008059235991632) (lf 87420906365063)) (node (lf 62125695639569) (lf 1134999473395925020) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023647) (lf 1044957718224109576) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 130851279847436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 918844288233209928) (lf 1677910035) (lf 1677910035)) (node (lf 8389140509) (lf 113260301500446) (lf 8389140509) (lf 8389140509)) (node (lf 15101305037) (lf 14966620196) (lf 15101305037) (lf 15101305037)) (node (lf 17114816747) (lf 127553281785876) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954585) (lf 113259361976336) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 9372026945722454507560) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 6272631650169745866760) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 7010510435711887654948) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 8560118002699601379364) (lf 1138823)) (node (lf 1351717) (lf 9150485859658302554128) (lf 1351717) (lf 1351717)) (node (lf 7181279307) (lf 138552156323916) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 6789194527430081380360) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6198790635083801870468) (lf 3408255) (lf 104465416306736) (lf 6198790635083801870468)) (node (lf 401445) (lf 7600959361861928157208) (lf 401445) (lf 401445)) (node (lf 53331750395921) (lf 8855446071655795523656) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 9002749775282748817420) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398541) (lf 1080971123556745246) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443138213) (lf 1144019866924613660) (lf 16443138213) (lf 16443138213)) (node (lf 14564368537) (lf 1062972117002059788) (lf 14564368537) (lf 14564368537)) (node (lf 16712114389) (lf 93468018163726) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929301) (lf 1135039060579942512) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288670369) (lf 9298077834343338311710) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961569) (lf 14161477688) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457101795695841518534718) (lf 11141382182) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 134151425392676) (lf 4630814725)) (node (lf 57727112241189) (lf 9371954874934276915216) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 139654083887216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 1044909887320621064) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 134152230699056) (lf 11476885643)) (node (lf 4228210727) (lf 9298113859841822457880) (lf 4228210727) (lf 4228210727)) (node (lf 102762089264516544363790356) (lf 9298276018015710412876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 792710505600253964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97317584773257) (lf 15033983072) (lf 97317584773257) (lf 97317584773257)) (node (lf 1405158271937216536) (lf 954876376337989660) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 104576584825608356753915930) (lf 1098994317488193556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 9530114062) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 756683904920027152) (lf 1946378251) (lf 1946378251)) (node (lf 46734412128261) (lf 136350717116456) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 720652915320127496) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 11812470832) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 127554489745446) (lf 9597689991)) (node (lf 97318121824421) (lf 86871619387416) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472097464460) (lf 9298077853035035983936) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846250155) (lf 8559928838321111941132) (lf 16846250155) (lf 16846250155))) (node (node (lf 112159850864778) (lf 1135014318682636312) (lf 134153170223166) (lf 112159850864778)) (node (lf 4362477609) (lf 1116979577059786780) (lf 4362477609) (lf 4362477609)) (node (lf 581655) (lf 9298240000213807661152) (lf 581655) (lf 581655)) (node (lf 132507124990184) (lf 8560172032700990390284) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190509573) (lf 927847087293972544) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819194011) (lf 1144046255204073500) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 1004393987374891044) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 6494019607249497178132) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521357615255) (lf 7084306408210998558736) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 8265060171711282511912) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 1310800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 882798990822244394) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 109961363914776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1071978770998018190) (lf 9371954901322555981888) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135039063399416036) (lf 882793497290637324) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113810124955783) (lf 131952334995484) (lf 8781713156148537688168) (lf 113810124955783)) (node (lf 132503030800529) (lf 13690830876) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023575) (lf 950340894631034892) (lf 2023575) (lf 2023575)) (node (lf 66528306045013) (lf 6493920524759159963662) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080563207) (lf 1135017070347386952) (lf 2080563207) (lf 2080563207)) (node (lf 8523358271) (lf 136350046027806) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 116009885892650) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 765702107344224292) (lf 2072701) (lf 2072701))) (node (node (lf 106113677861009) (lf 136349106503696) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 112163071557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 7231862342004387381256) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 91270471270436) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 8707718976887310499876) (lf 1335435)) (node (lf 1026913085091496068) (lf 8855355968876922372112) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 138552290541646) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 8707655911099364409352) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 3539327) (lf 107763951239216) (lf 7379454317793767399558)) (node (lf 892977) (lf 9150485864056349065240) (lf 892977) (lf 892977)) (node (lf 62127843385361) (lf 9372026963314640552008) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485263) (lf 8560036924712169029644) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389090457605750796) (lf 900827139132686376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16443187349) (lf 1008916274136809500) (lf 16443187349) (lf 16443187349)) (node (lf 16711885001) (lf 14966423564) (lf 16711885001) (lf 16711885001)) (node (lf 16443547861) (lf 792711605111881742) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307817394325) (lf 684626310076760080) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115624206496) (lf 8855392005370522796062) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958095008) (lf 14161576004) (lf 123709958095008) (lf 123709958095008)) (node (lf 1148553160883421374) (lf 882798996190953514) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 6789194543922755797030) (lf 13221568645)) (node (lf 31338833174537) (lf 756688302966538264) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939107644646129676) (lf 7527172407557188288576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063144) (lf 8707908112678497615880) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 15944059559947) (lf 89620398440472) (lf 8707746009480191049784) (lf 15944059559947)) (node (lf 7449600043) (lf 9372026936926361485336) (lf 7449600043) (lf 7449600043)) (node (lf 134704470204565) (lf 8855392031758801862734) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 96766418878476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 792721505079378060) (lf 16107724912) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16711688377) (lf 1135020364117164060) (lf 16711688377) (lf 16711688377)) (node (lf 2056413) (lf 122606553661476) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 130851414065166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302683) (lf 918813493921284112) (lf 1302683) (lf 1302683)) (node (lf 117111747322053) (lf 7527136365566029725736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 6493884492663606050824) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 1062950677867495480) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 7231916403891613597738) (lf 10134610055)) (node (lf 128104984289447) (lf 7822131139562495524888) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 8855365002464456196160) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 6051198665889813790732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080514063) (lf 1335324) (lf 8707908145663846449220) (lf 2080514063)) (node (lf 7583834161) (lf 864783491727163420) (lf 7583834161) (lf 7583834161)) (node (lf 1827033) (lf 9372081028500401651824) (lf 1827033) (lf 1827033)) (node (lf 132507124957360) (lf 1062926485121794060) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 117108257235091) (lf 1008913531800387648) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465551409306) (lf 7084306415907579953182) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321693) (lf 1004399484933111844) (lf 6510321693) (lf 6510321693)) (node (lf 8523849851) (lf 8707655917696434176020) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 7822176171160722800656) (lf 87421577519247) (lf 87421577519247)) (node (lf 13893181639) (lf 8855364989270316662824) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 792721504474628104) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1071986464424575084) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 1062942977796210730) (lf 92918464454791)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 9372062987713613070400) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399366860) (lf 1071944681640542220) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 927828394321764490) (lf 138549404860444) (lf 130857722298476) (lf 927828394321764490)) (node (lf 131953274978448) (lf 16107044892) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973385289) (lf 950349690724188172) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250566740) (lf 87970460336142) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10671546515) (lf 1008918479804039244) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 7527136360068471586846) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 14966669354) (lf 1040479) (lf 1040479)) (node (lf 139104664527069) (lf 90170691551268) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 864779649745617040) (lf 7527136352371890192400) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135164195684672269221896) (lf 131954281152576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 6494001586253917896712) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 1044925280483409956) (lf 7158066364012550996100)) (node (lf 126455112851618) (lf 8265069165716397735952) (lf 126455112851618) (lf 126455112851618)) (node (lf 8634004080183119200394) (lf 136353669906516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 8707691939896383438856) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1812062219) (lf 878294295977984016) (lf 11811815472) (lf 1812062219)) (node (lf 7315169293) (lf 9298077831044803428376) (lf 7315169293) (lf 7315169293)) (node (lf 679955) (lf 8265069198701746569292) (lf 679955) (lf 679955)) (node (lf 1080995317913796814) (lf 7010528436916257636364) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520417992845) (lf 12885450816) (lf 88520417992845) (lf 88520417992845)) (node (lf 134152768077972) (lf 1144024264971190300) (lf 134152768077972) (lf 134152768077972)) (node (lf 761931) (lf 1004393985898496014) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 96766553096206) (lf 8523800691) (lf 8523800691))) (node (node (lf 7969714099905612644488) (lf 7526956208386795044880) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 581699) (lf 9372026940224896368670) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 15571083368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 1098971778305130538) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 7010591501604692099110) (lf 11074183301)) (node (lf 57727649128485) (lf 918817891967795224) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 8855337980866691924032) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052578913616040) (lf 134149546344456) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 42333143965709) (lf 13087473688) (lf 127555697705016) (lf 42333143965709)) (node (lf 7449403407) (lf 10603446300) (lf 7449403407) (lf 7449403407)) (node (lf 9002984002601856041108) (lf 9298239990318203011150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992432) (lf 828739302619283468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 82814444134824463330082835) (lf 16913031292) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288604825) (lf 1117009263874179100) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 122607358967856) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 765699907515662356) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10478164980977407000588) (lf 1116971880478375952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 9150449844055423057960) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 8707493781512778776584) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 107762877595716) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 9002803834970951778346) (lf 13356032135)) (node (lf 101716168319113) (lf 92369177608216) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 8265096213702441074752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 8707529812508821061644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080497671) (lf 109962102112284) (lf 1062977062656868432) (lf 2080497671)) (node (lf 7583703081) (lf 954855485616750620) (lf 7583703081) (lf 7583703081)) (node (lf 1728711) (lf 116009215262728) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 8707908114877520871436) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295441557) (lf 1116999922857476160) (lf 14295441557) (lf 14295441557)) (node (lf 137450900242586) (lf 9297915704756752678942) (lf 137450900242586) (lf 137450900242586)) (node (lf 8389369933) (lf 1062965521542905892) (lf 8389369933) (lf 8389369933)) (node (lf 16980599027) (lf 9002893894868871446548) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627843072142) (lf 9297915697060171284496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 9150593959243499175976) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 1044923083607834632) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 15973220462) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 127554758180906) (lf 84122371432581)) (node (lf 401451) (lf 7379562404179991855128) (lf 401451) (lf 401451)) (node (lf 44535523123217) (lf 8855355999663247949896) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211023) (lf 6272631652368769122316) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 168232929878050) (lf 900825483422728220) (lf 168232929878050) (lf 168232929878050)) (node (lf 8120967257) (lf 1004399483322499084) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576213) (lf 1098966279539032078) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 8855301933377975222302) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1044951123838697520) (lf 2089183) (lf 2089183)) (node (lf 139105000063196) (lf 1098968479770247204) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1008911880453030032) (lf 9150449830861283524624) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1044953874296258756) (lf 116561655005256) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 8707610875103090622472) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 7231916400593078714404) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffa941c8931047219441152818eba1e4a93fc06b031549f638a856d0ef949ee0a68186a4f302fc73d5277866a067293ac335073549ce27f85570b1149c63c492050b1149be2c0837b221149b60af84bca4d7140c301873ea3ef15dc1b991f68b0b13f42498584a4d312942a65267a1fe007a932c4cd07f149762c0925ca4c706cc00f526189fa12542c3525f89ce13bc92ec3752211496e2b684bca4b3155c8fc52198ff21ff4446884d0faa212c90c81c6a4af19f436151ad894246b292ad1f902d2213c0e387df90021f7a929c5670b2549462a5877ca49f155c28091f9249b061c925c847249321e43e252478cae43e2922c7270e4616f2921c56924831d8c3be523f8ff21ff4446884d0faa212c0e385230b1147368e6888aa47b1a54234523b8afe0de40ed854b0f25483690687d48ecf1d9c3b285bca47300540685237894a1d9437352358ba618e28b6c4a122d948ce2bf876906f61e62918c0eb08d548be250856b097948b625084bc89730edc25c522b882a112a7d9c5d30cdd3e967d983851f4948a625084b8a44f2134425522587a213f423d85750aaa1624825909f10860a9c446881d08c1488e2b792218c821b1c8d9521f8f9a1f0a88ad115030d02660bc83db09e1025e04b8005013148762b4877ca3b318848ec51398bd6174c89c521b8af2035c0e552198992162290bc06b07ed485637e870d0b79484e16b8386a4231a3434885bca41f146c0d051e58aee4792906c88d108547962c48843111a1f5444591e4a41706d407181d8a3d313ec24e91e8a413212c42687fca40f145c3168750a3d747ac41652059086480e446888aa40318b436c51ff81fe06fa8fec76323f715bc334877ea3f314042c451f78cfa1e2a8eec57b23b947d61eb8406a3e7221444151f187f647be4168885102120be43c882ea3db184c88351eb910a223a8f4c4b1030e479e41688850f8547960e384d10f11478e3b4872523c315fc1bb8792a3bf20b444287d6a3bb144c8ea51db8bd61e428ecc7250afe18542de87670d1a1e428ebc6f90e0a16f23eec84d0fb91f3644287cca3ab15a42ca51d389de1d328e8c84b109a21ea8e7c7d5239b22343fc51cb8afe1c943c951c985ae3eba8e3c7d5111a1f2a8e2c173221119de2bd8676a38714343a651c187a20fda8dfc56b076e12ea8dec32b0a0e062a8ddc0a522bd1f9e03887e710fa1e9a2fdc5fb0bf213c28dcc64d0d39088e10485fb044546de01c80d08fc31f243f051b58ba618da8d9c5d30ce1034e09080c8819f033c00380d2a36313bc0d151af8d9a174c2f882570c6d452e26c84db22951fce2f5869c8fc71f8c43f87f2a35b159425e51ab8a2e18cc3a751a9815609ea8d3c54d21fe10f406851a5800a03c2405c8411015468e21f84470a9946861ec8406a33f0e2417d519d87b6007a8cdc39d09560eca152c2a51c11466628584f0a32f175431c51398d8e18e2111c05f04451d4e02091388e971d2c26d8752a32b19043375193837606e400f51918ade1df28c7c5b30d391e6e3cd80028f3b1e74001518d8bbe19ba1e6c3a3088a0f328c5c39d0b9a12ac1da51898a1612f28c3c441087615323f7c7bd0f9321f43f747a58f4a1f228c2c547089d1dee3bd85370f05460e1d183cca30317ac31c486d8bd618da42ec85d10d945fe02c8220a2fb21f43f3517b8c8619142a64453849e081c8bc82170b42168c2295179800a001c11085ab04f545de323827aa2eb04f417e51738746010c2f283c8a2e31df4337516f8746010c2f283caa2db143425f516b8c8e19c2229c221001e09ea226c4530a6a11328b4c419089d21c628c8406900f21c44035167840e010c2f28216a2bf193413d46778aca14242c946738ce6168c33b515d8f5e03e644687d481ef03dc00780f8940f281c8af915d091211cc5104a07a2ce45745068477140d459e8b38c7f08f2321a8b3c491090a31ea52fc3290656297a8b2c32d14d9458e85e91618702432a8afc497091611fc650515ba2b643d28aeca13142e11f4502515ba1f21aa487d515984e609ac2ec8634a2af02c42a651558b7a1a4c33851538bee454632086a4a29f1c7439f914d870e21dc43c87faa29715ec3c8854708d120564328814a29315ec28885928c7f004c00285e1079518f631f85a10c79451e11a82291be145162bd85130b29449e2bd9126a24b15f48925143814a0322682c64d0d3d340e6818d0509e14506327827aa27f0d7c89ec76d0ed616f289dd10f03c210260da801e8807102426c8402a2730e8c25b85e10799295606b8a548c97192c324854ca26f14640d14a5581b6295289ac5190349184e4228611910a20b22cdc6130b361842899c55d095e06fc898c82f10f21f3a897c557037e161c896c7cd110a2112412c40d08611e8e3d18824a2570ce40af81a2899713442658788a25315f41eb9127882a11aa892c3d708dd448e1eb91218af611aa88fc7690f2944762bd85670b21446e3b18780a233105422446a39bee383c11c8e148d431a8c2d586a0a22f062c88ac7d5111a1f02889c51b034944463c483598fba213444a41a78ca215320cec1a709ba06721abc3590a960d5a887c17703660782886c663221719ac2de5109836e076a883c57309ea15442c451058aa6123c21851038aa615cc24791018a02161287fc0a3014e153287ec0390195) (ReplayFast.packedGroup 6 0x15cc93048538ae649ca04cc581013121461949164909b08cc8a34205840a45d2420c20b22f11e3e287912a839315e40e4458d8ae6163217fc20505fd0c06102830085fb081417e43b1873a0ec21d9c39d07650ed61ce83b488bb15d422e44b1893a12c2256c49d0959162e2b9858a8f1315dc3c441cd8af207320e2c5790389072e2bc81ca8f1715dc3c547878aee1e1a231c5770f1d11862ba846288bf15d4230445b8aea116a108c57508bd080610082108f6f21343db483990fe20e23cec87f0f3920fe43f886a900b21fc40247bf90fe1efa40dc86510351ed643287b489a721e4269483d90f221da3d0c8850f4104fe442813e9033221440c47bb911a1eea3fbc7f710b520363fb880c8f5721043d5459f90fa167a3cdc87d0f35167e428859e907721542cf483990a6167a297c83f0a5d1eee41d852e8f4320f429744d39072134a09fc7bb027d000e3d08002843317a4101c203043116162b98584838f15e40e353498a02161e2b985868973142c2b584b8a68f05cc0ed478d8aee1e328edc57f23b54c1e28c9306a68b07d441951d58afe47528c5c02d231546a610591a8a2ff08248bf51bb841646ea8a0c20b2281447e2bf911e878b0e8c1e243cb87460f2a373c4a50dcd05162538144842f081c10b4225841208922c9c57b0b2508861048220843f082410f421d84120872260c4a1098112ee25084ba897f128425f441f874e107a1e3c3a3078d0f261d183c888d715f423545998af616621f1c3a507c509ee105827a88db15f423644698afa11a2237c57d08dd11c62be84708f3315fc3cc47918afe1e423cac57f0f29077e2c081de83b316040ec51098b0244220edc58103b507762c081dc8f2715fc3c947978afe1e5a9a1c51123f148de3949236a683144488e510f8b02443a99fc171033d4cf628b862d0e9d07862c081e0a6770f642785339891a195c8745337838a14ac22e51018a0215cc0c5924b22014cd620a844ea667145c3168748a6634a2439d51db8e56476a388c7110dfe4842997c65f250d4cb633287838e261e0a985c57d07ae13c2929c1a1034a055c948520b8b02482a6c3c4ab1b0d47e62bd925285cf0b9c36148618d86204e4308812909747bc1fa47c58ae647e44258847109a21e443d87c5261549662b992588e7b4a4c39e532b81c6039c00f529b8a0e158c94d530b8a0e0cb4037860926154ca60b9926e8b1315cc2c453278112067c992c4ed080d4c8e1a38fb8a643105498fc567089147162bd81e723894c762bc8169038d4c6e24986c2a63347341c35317828e068298ac6090e7d4c4e3b0875f0b794b169629106a62321e440952e7a5ce1d2a987d24b03054c262de91d70e461d22400c66526111f4e40087d2a61b15a42cb530ba5f2062a984c65f0b794c1e0b981e30112067a982c5692509222e446857711161e22981c57b23a947468e8873ea3cb479426484c722214c0638492ff867a1d2a2cbc57b03d6165a918c58107ae48c2936c50f24d9203e40e880ea5fb031c00f44af893a12ba2c8c57b0b214bee2ae814d23d14a662bc92988ff7150427847d58af20e1c3fc87fb111a21e43ea8877038e4be6268873ea5ef190494352f587a20fe2979c81d0f5d4aae2b092aa90c321e4430525b8a1a496a911d2230ef54bc6384874ca5df081c18e52ed8e4a1d32970c3ab07e94ae618e92e1063d4a9e1b8871d065215e40b4850725724a9a3cfc00310821e7a975c557035649562bc9254a4db1c54936515f8416457a25ec4a10ada12f2974c1bb08321532973c6c70ef54b961268df4a5c712740a384b0a5c300fc10b523d87ae48f296fc519011204ec09c80a101a200f401c840125bb13b40cf47c7902a1f1a96dc1bd1ce54b6631e8fd48f7320043dc481d911a207296bc03101914b3e2bb871d259d45de1059176a5ab15a4969c763031b1c243be4183831a13240c152d18ad216562bd81e70b294b3e33e86c30f1a480c42f525b8942496a25cc4a1097146fe25091bea59b00f4064486390ca218a8e9c4dd23a54b2e2b786690ef14b2639386150e9148262b99208a31312842b6871523114b16425884d0ffa4b12963c3831f794b16167836f070d4afe19e87090ef64afc3a6525b8e0e496a961c7f9070d49ee27d927aa5830afc78f526d894215b493652bb82e616040f181d9034a068407192ba8d4740ec12686a2a57f199432f9244a57b15bc3bf52bb82aa4a4295cc88d0ff221cc3e083870e7e092c0c55209a41249ca3f6c8650fd94ade2b78780a54b12849364883a54a220a888c57722214ad62838563093a053437684b125674a4c39d52b18dd21df294dc49d029a4a6a957c16102b2007a956c56d0f014aae05f81bea55310542a652718ae615543ab9270a54f1f5444581c70a5a1e22416c55b10594a964428874905b1d5c38e849d09f21bb441652a38aba05340b491e8a4cb499439b5111a222071a950c50f03414a062bf9280a53f14dc29c835aa53b127494dc6ed09614a660e391cf070d4a5e2bd85958a2a165294ac089226920ce2bd8596905b12c44168833110a213443a888f11121cdc3c386a90ee54a4e3088874a52301fc03a801ea51f0bc41cd528d893a0eac256528b90ea1cea944d20310e520de446883709a54a1e394872b0b7948269048386897b143c25e52858af614442c847ff9002)) (q (ReplayFast.packedGroup 6 0xd5aa7fc00704f553f61d59480a56713e4376855b256553ee24c858aa9f3155c0d58295037d53de04b8dc0a9eb18b419b920729e71d2c275870d080e53c6a5983fea9df1e4c3ca8729265e4844a76c7130ef54fa698285690cd24fa48fd54eb817e0eac76954e98cd24462a73c88b1085539620680e127f1538e1968069030553862b786690891537e1ba8392a9bb053443f54db8dda1ceaa6cc5170c5a0ffaa6bc5f104494d7e1b9935ea5ef1d741bb92f7248153560038090a3ff05a40d584fb029a15749ac84b1105620d407c87d323fe07129b2c6e926c9534e05f80b729a30ec44068002a99f00ec064525785b2495aa66c0ab003d532e384874aa993174c3bd54c785d60e4aa62c6472319530e3ab94c186e64792896d12d24b152fe9fb845ea97b14d42c854bb8e120e4ca5cd4b50ef552de052827aa96b1b343a554b3806e460aa58c3a70a9952be2f18718a95b0bb41c954ab81c20712a54d227220d486e1b9921aa94f15442c354a58d2a11a2a51c0f910862152a50c1690eae1c749e3549f8bfe1b0aa4ec5eb0ecd526e32880b104f5526638e873a8c57187c31585bca5ef1dfc2ed928125ee1e52a4bc5db0c8216f241dc83b10160ec2a4ac76906b550a606c94290421524e3198750a92314ac21a548f81b20452a46c0d903891f9640687e4a917425c2558f58a9131a6434b85bca90f17741e4547d8f221e4c33c836b28fa117aa42c1ab038d520e2569393087152062ac8825272612b2a3fc4ad25274a4c39b547d904e1f7c0e4542fa85e0712a3dc0d7039151e60af84baa8ef17841e25475a25a1622a39d2270b1151c605080c8a8df20f439d546d89d6101aa35c3d708d151a62948434a80b195ca02842ea65f1994997546789b613bc0cf54658cd21b62a31c03d078d518627781a0a8bf1524227545d807a516e2f083caa8b30f449a754578a3618bc1a28750a8ab154427a848707564e3aa29c0e9003d4e5e9cb84b0a8a30f2c2ee844ea89f0164112544d8cd2512e2b7911aa4cb01b43049264a893047c2355447a41a161aa22c0870339510e3ae94418e4a1e42a1fc0bf1d9950f626c84ed034550ee31485bca8731054238528b87a24a2aa1bc5e5230550d627781a4a867208c424543182e60692a17c4cf08b950b623a934ea8574d9421a54298a560712a13c6410ce150962888598a8471f340df54218ace45129eec50b0ada19a48df83b727b9492e925934ca83f1c5425c541d817e4f7aa0dc16903565002a0cc62f0e95505e2f5869ea3e30eac2ac91f1095d4ace95984b0a82b1ba42585413807a0f22a08d2491041503e05080cca81b13bc0ed540b8c5e0cec3a5540987a20364a048820a6b34d642585409a6220fe2a03d31107ed50162948772a787141437484c107520fec9e183f6a807036c08a540181ae07129ffc04f01214fb638e93eca7fb0dec9fdc7690f254fe63c9879106d619e40e5821127ef208c3ed53f58ec61532971c6e925c54fce3ab8786a7e3134439d53efa4c210129f6c67b0f0d4fae01b803108994fa62a3844f27cf112401e83caa7cb11249f1c0a125994f862b48590a7bf15843e68819037e14ac21853dd8892113420c93db807203229ecc81d2406116c9ebc5290f0d4f562968788a7a716f49e8c41b0d1e11a29e7d3b721a94f363ab93cb8e3a1e1a9e4c3550a994f1e06b837303960d643c453c58b5a1c628f7d1ef095944ae055915e90431f64410912aa787133c39a818aa7831c743c444658c96119420f53bf87ae11aa9ded2c926261df29ddc41908954ee638e927090730f4422e460b8c1620e442b53b7806e0f1a9dac5db0cdd4ece20b854ca763028406853af8fba072a9d6c5130b214eae1b992eaa75305a40d581c4a74f03e44218588a74b06dc0f053a38eae1dca9d0c5510dda441c309c61309594e7e2ab858903564e7642180f90389471e8e381c4a733022c9cc539b8f0e13440c253998a2e18cc8fa53978c2221142c45395875612bc2179393903620c29c8c45f25061e2a9c7c4af0c224e364228586909715641d5884b095d1e8e3d18866a71705dc00f53898e3a4e1e3ab8788a70b06dc0ec53378a2e18cc99b8404a707134c1f484aea7031c54260537f816a0354099537d882a11a29bdc56910654a2e33f845ea3d313ec376855b096247a430884d125154de62898598a6ef14ac22e53758aa21bb49b9c5870c2612c29b8c17702894dbe8f783f6a6db17dc112536b8e2a48a29b4c4c126cf45cc19153658caa1dea9b1c75d0f2948fe2b0814d24f60eac91f53618f3e20ea9afd31d0fba22549aec67d0f194d6e354845aa5f3492441e850725f249ea9acd1e703094d5e05280d0a6a74d4c39b53558aca14242c85353899a0fd29a8c75d0f211c463888790a69f103422d534d8aae4d229a5c633080e4cde275874ea64f48a49168161079149ce319874aa4c313ac3a8525380820f22927c41508d548fe8f384aea43318cc201479d8bae0f120a4c025029201c43ce87a8a2f30f5c1ff513b8a1a44ea8bad24b24b145562b5850d22a945960198037097545563879228a28f0efc914513b8aca1642899c4770cae44be217845b103a205a895c575266d22362879252910b19048aa487f8ae6493a43ec573247d21e62b9921890ef160489d486b893a44ca432c573225d216e28c932690ab) (q (ReplayFast.packedGroup 6 0x1c1c91456158756122486856138d260f7423456118ad6105433383bf0891523e23c948eac1f12c489892aaac1b022442d819f0c4613b48c18400a90713dca41560b8ba6176c3a4560989fa11ec2c340a9828202a400f5607855a0afc81c560589fa16329ecc4fd07a211ec345858d27b2210ab01c4c5099e161c90681c6ac03224c44a8823244e116c2628586abff143c03f815d033d0ff601b85d707fa0f22afec6470bbe19c2afdc03b01a157e6478860311c157a6094844aa21757a4ab6910b0eba1dfc2da80192ba957a6af4856f2ada442c00685b50032169c3ae87950ce2034436495b304f657de10b9516abeb1b2433855e98eba1df4afa956d221657a449b55f5aada442c2da875d0f2a1b24ab895f386160e4aaf4d56d221657a42da85a70d4e19c2af8d5f1201e3fac11b8df0abe357c411582411bf957c670e822d208157a6ab6910b0b6a006413d95e8abdf0c3c1ab55e98eba55b4885877d001a0064af495ef2bda0e52af7c0c9025a0e4caf6c30b06ad57a6ab6910b074e0e8c22547d38a0e15740a684b1106a1f4c0df80bd114955d627f95750b19578e4318848aaeb55d442455df8ada15bc8c155cd8016005c06455c78bba17843bd54499632181456c538d890e4e327f1cae30c062b6211fcfe3047e08d41258de49fc73f8c122822f1bed442e3ae95cd2bbe168c3ca92810e56442c1c983332bc60e5c27584ef0e261df43bd85350a7215a4997869f066a571ca2491bb2bcb5794af44fe39fc637a2af5c29b045e3a4aaf4d00905363adaaf3d00705363ad2af2c28f052a3a42ae3c1f92b8e0784076827aa34b02948d280caabc70c543bd86412b353fdeaf1827f051e3fdaaf1d0030506416aaf0d5e11d620a3c74555e185360a5480155df8ade19ac3bf55d584f6558aae8c0330129442eae685a325021cac39484eb0eba1e54a76910b265e176c3be85352baa574406755d5a9da176c2d185df2baa5776aed8ffb05363aa2aedc28905063a42aecc28905063a22aebcea105363fd2aeac75d0efa14d4940872b09d61e548d4846b0d3d574e73d829b1f015746ae2869eab9b4a043ae87952b9a4a1aae7d5cf05120a6c7fc55cf9d4a0a0c74655cd8c821934ab1877eab97558c3be55c98bbe1deaae3c0cf05ee545aae2c12108d551261cb94492a2d570e003801502c55706002801102c556fe83f8283205156f636391b4ab77074405480f0a98f0ccca6355b980320034068506ba53e1dfa74fce9f20d60a247644e9f85160a8474f55b78326023aacdc5df2b36085aadac5df042d4dce27a9372ab670bb41998392ab631ee442755af83ca076aad6c0bf023556ae0f99302ab53399c1418e62ab4f26c40608aeeab4b030c05e89e4ab4743fc9ed55a19cf63f6c1468fa0ab3f01e400f4fe384763f8a8e8c4ff0c0a47442c4559da1fe4cac064559b80160034943544f8bee513aaccc5ed0e59565e27f8588ab2b0844ac9c51f0b0d56463ca87970e561d9aac7c4dd2451563631891f4ab17154c2c3558986f21022ac3c553091a161aac2c0ef01da007aac1c03f0981560601f8043097555fe2d785b50d3d55f62d1869eaaf707a492e557981c2072a388c77f0e221df2abbc36b25d555d643186c0aae7542c422557186ae0d6cab7c1bb04f555b6106820b06ad14963ed88230fb215e406c83d109a6149422e5423a8461f5aab5c7d7017e1584a1155698a0e061aab3c52908b555960db81f8aac714dc29c835caac318c420352898eae1cec9448786aabf17ec112510f817e122c08a4877a21e557c0f088770a920f7c235555f89da05e4235955d883a007a8dfc50b237d556e2858406aa8709ec32686470da93e361538f8ca65700e401e84ba8813550c20447118eba4cbc3884409a6560206aa181df03ba05e42044077810201dc00f5559814203d2925d24b24f551a63b980c128d1555e2808588aaab1dc421a51e18ed24782aa9c1e92a894e361d58551104a20649c655518a8e1122aa7c375036e0d6aaa6c1b703b9552e26e84ed08095526423934caa8f05a4a6e40e987be03a4235554586ea0e5a340c75b0d021e1aa8dc08b2a35550e0d9817703b54e5e2a89396a6e306cc9b8554186ea0772885c64122154d9627a855d091e02fc2c38865108a14ac40c8611086a4d9425854d38176534aa9fc7ab10b154f64229258aa7706cc2a65539814a54de01880caaa6b11d4a99c40d0421397605f83ab1cb954c63b1835aaa5f19ec3c6539581ae0b6408b538b82f24e2a9adc489081a4d6c9ca552d89f2140c548552b82d22afaa06c71d15f948eea06859309b6137491d55298c062d8aa06c5390a6e0de4a0683790f25549e33c8790aa4b159c41955238a22101a39ec4f90e7a12c2a90c1ab2639547e1d58fc8aa3b16cc33854bfa97e0732a41c5590756520aa8dc6310805546626e8592aa2f545c147828305363a72a8bd5171d020a247f8551784fe0a5473f505f9d6a0a2482f551189fe544288ac169222a4c72a8ac5210b11544e3c69205a40a161aa88c4f90a0e2aa2a87c5ef0bda13c2a86c5510961332655685011991542e40c8434a727156421a9393096153262ea94c8aa130a0c1479060a9cf539c2c3524da49a440a959c71d256536ae6d287711b55541e1d584aea6631d5c9988788aa0b1c7461155038e3a29f2a80c35b2282) (ReplayFast.packedGroup 6 0x4972394c72b0e521d9c9088794a33312848cc445b88f60f4422d44658a9a02b60568464a25f10348975133881a157c899568d86460c6c3708718a077123c21c903b294d5a0e0db85810ec615bc2a6568183c605cc0d2920b2521588e20696229f4b128c1d2851b0e4a13c21c1cfa507020e0c7d1567f8e121deab2dd65312f6196c4c75659810e18e2b29c65d0cb225e2b28c88f23e61dcab27c5090aca48a2b1ec3a70b6a0e942d7963cac9b0e8c1d3931eac970e8c1d285af0b4e14441ff8401011618dab21c0c31159590644e88e911ca23840609482a8f30e8c870c50f28f11ab686f90990d5a4382b1ec69d08d13fae12d82169b27152c3bf484d8cfe1a2c4c8423f847e364c4268feb047a37f2aecd54b2269575eaec95d6ac731e24b06c4d1038d55ce176862f04e555c60068019241a0342a6cc2ed073550ee107829d2b9d4dd61a7854ca6b71d8c3bf49739b2248344b4c97308ea121c4b4497392e611ec4b3520d87460e9ca7051718aa611d42069573294d40ee40d8848a0070e8c1d280890a3210026d5c5192c19367e1d383a52949364e11f8e15200608b481d4d9187460e94a6c4d8584ba4ae26bbc25d2c8935c60b1831e9ad705ec2784d698e12146c19e92ec9ac725341d589529ac325f44b883ab1309355e19595689027204c3624d5381ca10742354d4dac3219b432187909a8f0f442b0850507560534257884b105620749ad4d3f8aca12ea69dc4b7079534ce30e943a9a4f19643604d2589fe4dd2690cd33037a345a68fc1ab2c9934762c5920d039133ee290852d24a933d63ef88970f15338e671827f051e354a671cd57050635b25e0cbb917810f3601e85dd079914c65dc85312d0e338c6ab8283053a35b46818d8499c72ee42989687051e09fc14b8d531a0635825e0cd67051e362a298c57b0b0214c45e096590a622f04b40967f2c792f065dc8d3f178209fc14b8d3b1a06351a298c531060e592a298cce3177214c410b803b007e00d4b1e8bc19a7e0a5467a45318a7a14c42ef85e30bb21df46d58d91178133e66c5827f1aed33861418d70977314fc29e8bb92c7233825e1c005000e03ea5dccbb91ad2590c323853d2ae20c1413d800700322f0c0528cedad06345a5e1c5df1786097410b4bb99b4a2ee467082a1053a33b25dccd69177215f42c080ab235203dc07d8d270b46531c002821719f133b667d8d1d19da114c8dd8d1f057a349267dc2c1057634848dd8cfa9a43358c2298d6a99c335a46c94bc38c8e082c27284e708a6177c2fe85bc977335345dc82f52ca204bc0968d690a7e14f4298835b2cb658f4186831119f2191c13d800f178609c42e99170978714f429882250b4245c25dcd651025a338c6b482ef177233842298cf90c8e09ec007821c977315f42bf8581024e0bbc5dc8b57178603841b98d2099c335a429f853d044e0bcc096812f19c20d6c183830d2c79338667c86cd19c135a62bf85811a9a0e341be4d0f81ae036c5ca4cf99b3e33e414e8d0e9a4f15f42c0964099c735346718d272ca5357613d835e9a9f0834105835e9a0702948bb4ce78dce16f2671c37f0af6340c19c85812c9d33866718d4f1aba08ec6704ce39ad2338c1178ce69ad308b41228d689a075a34681837f05e604b46a6568f8b5609ea8e6c387239a1e32b46c2c91b155a1600580d0ace300ecada56498b46085ab22c5d91a6f00ec10b4d039a6e340cb294d379a9a349e1bf96512c8a049c6934d03ac8a349cb3896491a0633d414d8d369a070dfcb2881271a060e0cb428cfe9a07139427384e909ae5a146815671ac9214fc29e9670ad17049c07b56898db60c02b43d68519fe0a3c67c568585360a546ab566b801e09eab22c37f2c8a59aab41c29b1acd59ae6c9837f2cd55a06186964a9b2336446c5567f8af61604b3c81fca71b140c9c6567d8bb259f2b1ec57b09d2160426b963cacfb098cb3dc035042d367e14d8d9eacf3021c0fd47bf8f7e1ea2b3bc5ab0ce1367e1508d609b2336441248d9eaceb335c3458cbeace717dc10f5671860e0d6ab37c3050dcd59b62f8821e80b3016410e566b8b0259ac1b7837316c159ae2bf858116e615f42bf836d01c231723f0c7e1040959a60298220accf014c10e56658be208825edc57d0afe2f6ab31c57d0afe2f9c3458bd697b719fc5ed566197660dcc5aa4b5b81b6035c5ad565f866e4bc2b2ec53109ae0c34187922cacb715ec2c09659867207eab2bc4fd1875595636d86f297b719f45ed56539b220e146c556518af616040fe564b8a7e14f42bf85812c95593e0fd8d4cac9b1d5c8f2564b86fa0d6ab19c04b04054f6638e93d899f758cc67d56498afe16041bf837cac8f15f42bf86a0ac8b15fc2c0837cac8715f42bf86c90d41590609080f6ac6715f42bf864d2c6558fe0d58557037d58f60d181faac77210ca53563986d60d72b1bc30f06bd58d63a8874d0c2a4852a53c4f5294d58ce2fb86a4ac631fdc3f5562f8a361d42b16c5170a360252b15c31d096e0c6a02fc05f00b211aab14c6472351589e8b983c9006e09d28c5c02507de462c038880d0f5947e628a81f123f15896345878aac470f4423d845cac431204108561f80620474a07561bac3631fc23d8ca098f7123463d561d88ee11f463e4c7b8902124c63d561b88ea121c64356198c8219b2b0bc50d0ada)))) (q (q (ReplayFast.packedGroup 6 0x1896bc183650c4a4cacbb44aaf8106056c0ce4625af065e0499581ab06ca189453d816906da4a62312c3650c4a0b5c616462586ca0db41bf872f284a19dca928fb92a5a0d1c16a978715322abc54f89a9075618947e497631fb55e1e0d59115029a3082bc1d78306ca309abc1d78306ca5e040d588531086211407c87cd06da072406a978706522ec406b89f1010e5a94bc4c1472c7e02d40995787af02214c42180f903560db40e480d52f060d9490482c5059e035c5d889f1010e04e2bc2c03b014a592413d578386ca5e044ed8a7aaf030d9457d5777818a04cabb7c49502315d0e0b2976eae635d0c0e451bd892a046a4edc36d25d51fbe3e091bc85fb0df47de42e3827a0bf43f7815085b70b6c17082e313b5560619c8fb8a65714542cc46258caa19dca1282ef1f9e1b642138625078a3f228b2c08b02750ef61d5973128b101161de916526565604022514ba2961a5429a853708d213ac3c8545988e65162888c8432eee4442bbfc4ff2ee94a762ad929caefb137c2a64bd1aefa31fc3048bd0aefb18143018bc4aef70cac88a57798ace598c9be43bf877e593aa03d407108d5dde2918588aeeb15542c449a186da0b5c94c499d933a121424b8a8e933b267423e89a0934b2a54552847f13494fc626493f0ac470384b11577386da0722bb8c477166d5dbe1b681c6a6a712249a9514f859e453abb4c32b14f55cc6b989768aedb0eacbb4576b8f7220d29a9c5590756180c9a9576989f21564256558d811a5632bb3c6c90f215d9606b83732d7151be192946eaec717741e253538a064d4aba9c0d52ea55d861eb96acaebf1ba48a647138e261c042de547f89f251fa9a9c4ad1062184440a887526a545368a6873aaebb194420f482588f22092badc2d5022d5d6689e854ca6330b5498c57578cf21e5abaac6ed2ca15d4e1628130a35b14248d65751899a4d3aba7c51107ae10028cec3a523395d36245811aae970db41648386a42f122c90b54f187ae1444a7896beae9317742e983feae8f018cb5f57458922030432d8434ae87457408b514b8d2a452c2c85741a4221e42b9fc6310da55cf62e98634ae770c8c2ed968cae730df41ae573786e64e22b5dc0f924065aeab9ac47701c25b0a0e6c47701c207349fb96c2ae67022c2035731904620c22fbc5f704e55cbe2fd8220ae5b169c2d78636ae5716bc2dc872d2d615ca62d485b10c695c9e2d485b10c6d299e044813a9347299c03689a2ae4b480c3c65437808650dab91d5c707895c862d185ab0c6d5c7e2ed916aae3b196c362571b811609cab8cc0a101e15c5e2d485b70ce1017610e821f00ba17eaa8ec5a52a395c56147902a8873196c7ed44338866147c21c57138c06438a9b4c71526d15c46539832d17514a7627c929cae1f174c31a85ab0cd95c3606c845cae17013c04756518eae59427a3cf471f6d5c262d185b30e315c1e2f18d369e8f3d1c0c08de0ae0b0f5c2385651aca24e22b81c4d70a995c062ed85dd09815bfe27c850319115bf620684750d1658043c643db87b6101ab7dc4752b155be605280cca8a70394a2956f785e20e62211c423111d5bd62ed8718ade741841478ffaade31d743bf51998afa0f5c8cc56ef85da3c7ab76c75727121974b2856eb86ee447ab74c36b072d5b9e602806b13e15b96192873aadc70ddc1ca56e181ae5b7e1658116adbb41e414590e8a7471bb432e93a2adb70ccc1c856d98d2a1d743c8932f0efd5b5e1bb8392adab11d462b56d38e3a30bab68c933126e007ab67c3d71aa547ce1d590d4884747cc308855f09f21bb425684232d55184e24383ab0c26161a8abc57f0ed2455c1ae5369a6d248b2211c4230ee54da62859368a8d347cc40c855f0cba51a2b66c207063528362438a0cad97085419156c98aa6555ab63c5e30f015b1629681c8a6330dbc98c93888f4719fcb6187a30d815b0e33f9532ad83001400380f0ad7f14448fa55278e36549a8a7c371111613248a756bda7ee1172873d0e71ec612ac868488b8e3a0dc41c392990ff214b444556bba78214b498e56b981f2480c0e4852d27815ade283832b0e7d220e4418772ad6b4014141905cad671c745fe56b1874a128c27854498cb61b027f1d4490c123f8a99fc50f02ae4cfab57d1b50ba659da0a2c30302893ad675a84ab1cb151862d185ab0c7505160b881449fff3ffc14e9094a5bb136ca3050c589b24b727aed0c51eba12ac85c56ad880e10042eb9182943f12442468477143d5aae24e85590f41239e47388e9003d5aa646c88d7003d47bea9987a30d851d068f783f48e731ce42638740ad4f4a0ca9956a586725112b51c8ff1202007a488c9111226007ab50c17500f6067ab4fc1dd03be14e4a8c566389b2164ab0ec59309b21374235854903b1541e2ac9506a5131c7494440ad8a6a02b28f8c4f723e1212e27b884aaae70d04ab94bdb97b6598ab0dcc7b2c3556de240961ca97700ccadb53738aa24dca664d51119914e8619b94ba893f13d49d0413f893e04fa7d2c57f1f4934ee2f08d3aab7b17acade55af82e656bab4ec0a52bf554b6283952cad37144c976523d8afe48f2416c57710594e3e27a8551271d5a460b996909a7f142469f55ab8a2a56aa91dc1ed24755a663b1927cad2f0c1491b555d88de11b41ef955cad2b161424996939092218c362569183ca) (ReplayFast.packedGroup 6 0x1334bd3819c934312ac7a2485b859e2fd4991885b13424b2a557c325067247445d249a1859e25dc044851917fa155c27f8589108603e40d5979124da07049b9837306fa5ae46a081c701c205949858bf090b74c8c16792cb17ea216c0d58557270613fc2c4884301f25e444bb80890a3249b41678bef13422e9419c8aaf252a5d840b294ab17e1268624684ff0b122124431860513414e0e1678bf6a3ab05c40aa819e90b725dc04497910eba49b48ea93730f2259ccbc8897724da02248ea875d059e378c42d8f8f046e2e929b9c51909d6519c0ad96aca5970b3c5f64977859e25dc5364c6f8eba47ea4bbd3732a4a5eb4965932303560b3c4bb941518be31bc2ae814d06e61c7424e850702d215e49c15415af5a5e449b9856f26460b3c3b192b124b2211430885570a0e2fcc9bfc14d09614b2e1678bf5059e4c8c4bb97ad0aae496442287cd25962fdc3018bf3029a58fca7c82a12d294b2e9919259108a18442ab97912f5a1d7428393732b024b2c0a6941492ef4c8c167941f17da25dc04582cf2b024dfc92c8bf4ab030b3c5f9537f829a15740b481ab1086211407c87cd038a4dfc0df541fa6e60b3cbc8941f17d94dce9b9937b2f214dce167937314d951ce87f80d0a6e7141c99181ab059e4dccbd694731892317c0a683ab2a3f030c435537392ee4c8c167937317ea4c8ca39c2cf24b221143e694732c7e030c5f75473829a2fca9b9c2cf17ea0b3c5f681ab02d2496442180f9038a21143e6979101160354bc4918892ef0b3c4bb4425884a5aaa4bbc72f068e25dc7dc5369a45a13042859172a6470b3c57547298e521e4a98dc3c109814b8620a80e8a5b35cd462952b78926123461b528188f6315a8a7c5dd2305331e5f692e117e5268616f971c92ef21445d247e1875625da167c363059d1f568a78fb885fb0cac53a42cfaf221f546638af50faa0b3c3f0979103824c6c19289a1256e4a0417e52b78a064b6442488630926180ca2281470eba0b5c362865524da2bcca2a937315de1ba495b49a193422bda98dc2cf2b021f5269dc0411a75472614f8faa8fab26843f0979123920b141b687d5148b0cac51c47d5a6d2140c98d87d50c0629128e4d79113421f84991832b23922912991d32326d30f9457a86772a4a5c8c7e48af307562bba991ca392637140c0b4836d10fa322457b52d9892616324d0c2cf05de2682962c4d908d5453e1c28fae93430b247d742cf93420b3c3f0914f0c062eb28a7c7e107ca1cbc4d092d89b57180c98d49a1859e26843f097910ec60f9493691fb17525c8ca8f8ba6968b0f44b028843103a50b2167c2cf03560ca43f086090a0636aa167d791258a1f849bd83290c120b3c8a78b48859f0db419486090a060b3c3eac7d5168a0e1a962d7910fc218241f2872f0eba3f548ed94c90c7536ae1b682cf0fa9268652f872f26451f86bc887e11342331e28a9302828b05540a249a186c62bd494c87e11b56331c4d0528186e22bf2904c4ff26d12686bc8926d24120c9494a8afd15e605941b89107108603e490189a0a4135e44936958115fa2bcc9628ad49b571f8494c8dab198f4824429884301f206ac192929502ca331a904c853108603e442287cd0356022494081472c7e02d41b692092ea60722940c1ab0a325d0c0cf4dab8fc24a64bc892811b554756a8d863105de04ec1e686d89b5713fc28c80891b560c9494a819d15e613b40a38551220e211430884af075210026d5c4ff1b564a540b2836d10fa5d2a6d5c76310b60ce41b68dab070e1ff491391d49b570b3c16b8ae290b714640448fb91b56056ca3390c510b61e4420086cb007a299a6d5d1fb0a3202246d596ad062e13ac96f97670ef5011628c815d00894da63fc87fd2406489cbb4529986c62bb2940c7e124da5e428ead10715e5331e1c081c6968b1ff429194728fff578c36147e1af221ffc2b4914914de5e4419587ff0e5e1d8c2b491490cee54947dc877d068e5c8c18b830b062a089c7e48f4b1f623e0401685d10fc208024edd1d509b64a023ffc7ff14ea5e443ff832b0a0e05a44ed872f26d20db45a282d7253206ac57a4b45968a06ac88a8147029a462466356c9829e4d823ffc7ff06c628e24d0d3c10a5a071a3ffc9db2f220cac0b4872f26d21ffcaab96c910a6441c29189a12f5d1ffe195884f0ffe32241b692eb15ed5ebe593941f16794da63b196991f7247ec1a382ef2a36022c09d803d2b8e460a956c7152559484e2b6936899130db490949dbaf5e276c6448a93162e0cac0d5814d06da4452644ca6f220e211c9248169065649ec57649dbaf22276cb4c8c8893b75eb454889db16295ebe27f850715255eb6b4c9790af5714dc3c957a9837a39eabd3c3250e7d5e960af91beaf4703a48c957a186e60722bcfc3d108e60fda908c7912d2e4842bcec5dd0bb648a23e3c1890f8e4bd29c1d6bb263a1f0441587d927060612bcdc03902c5209e41387df03895e6640e9734af2f177433757918c4a5e445fd579586e63112b87cfdb2e1e3f52bc9c6030c122ef2bc8c62506d22baabc7c5ab0cdd4a769c491eb25395e362db866ea22f05a488b81c4af170dac1c852558aaa4952a6dc4f929b54d4e3769352a80b157ca02578782d229eabc1cb41163a0eac5954a27944e28441d58a1aaed354549e0414583720512a28d4510895)) (q (ReplayFast.packedGroup 6 0x13c01980a8afc715c42a657e1a14a1cd485757dfafbe4294357909eafbf1acc35890e2afbb012401180ff00e15c36241970cafa3001c07a4e8dafa23a32bedc06d091638d2becc1b70ed248cc1fcd12b06b905fe28284cf02fe0fe2952c50f25495f5e40e920304215e4639387230b7a475cbc85111a406207434591110f0d5f56323864306b95f4e234846d07be03c2129c51b0e99014e029825301295f46147829d05363aca746ce8d052e0a847404e8da00a0a547464f7f9efe3cec2558f74af9f1d7490e57bf82e6079489a561d8aa6123c2c5421188be084426693d6a50703acb0e81eb0a6a14e423584ed03b147362e9863a8a3f1a2c1b782d52399118e241882710865efc28f41cb8396072426784d10a5614b4230928308c55f3624197bd098a268642189a0af971da43c857c987e20ec2be3c0fd2e3a30f424b8c68abef1d8c92085391a9e15bc3bd851b06861d343a584ef0e4e1c8ca6497c703de0e3406797c90b7a19c400c800d0c5e550cafb57c98b6a191c89f95172cfa0c340d157c789de0e6c66386cd04d20bdc94a8638af8b0d0cb1756818ada1c1c92052bb867a4aec0d99680af87053488a54afa95e0c7a9c1c5570b1138be313861b0ecd26860e581c9099238ba413c81d01f24e0a262c7db1342208c262845e8a3f162c2c6851f104d5c362aa858aa28f5e24421970c8e171c2c2869146ad8711dcb61561d83d65872056c5490159543627a950cadfb13d4b7e56ff89fe5bfaa83c4f72a0d5a8628c96a0ac1f1574b07559d89425672a7ac51729e949962819264abd70a3caf5452588fe149291fc4fb247d4d6627d93589a8f11dc6a35797af2e112a949c4fd092a036494957c1882e194abddc70709715b161b996c4af6b03dc797526189b24982a8ac3730cfa5452b1dc4832f7a58eab62c0f92d8a5ed2b86c0d909065eec2c685230a3e13140e493f72e19209e2648826ad8b035cb6257bf8a46162a413c0d9104e0842991c0d909065eec2c5836b10861e6407c881d0cf24c8a949c3d125255ef62419788af77120c2c59789108549a60709268af73199c36c57b7892a01ac71a5515908621f607c92030f161e34296960c8ffb0dc43fc87fd10fa480c913951509955ed690180f906e6132c90d57b38e4e1d42bd8c8430b15275e4eb806b178d5896726810b1e2d2f2e1b9962493bb27740358bcaaf5f038460a575981c25d62b12c7572c4a4ebc44a84c9244e5dd29d7d625112a03849d7532587ba11aa39cd3250e7230fa992c49326495b2e19996caaf5b143491757a78c5a100abccc5e108915e4e0098019074a03c423557918c421d2abc4c81d01f203640e581c9099e4ddabbec16903955dde19b8392aea30b544f6511188ea5d4267dccfb02d213fc38e96bb2221584619c9610aed317cc39657538c465d4ab7cc03b2df15d661b681ca9e270b5406b8f12aea7185c2de574b883202caa58c4a329615d0e0c98272a95f52bc18d5725ae4a210ab8ed71d13ea126461f4d6f850635bab8ec495092627f2b66c20d2d9944de03d9136adfb154425656e5882a5df423856d58932120c60a56b985f23622b08c08d226d581631883feab2710542365581907a5b941c95049894215f420a961320914aa62be92a887830f0425d54f9a1860a2c83454758afa1054b0991190cce198480f4a2581c22892a37c37326b9519e2758060a82b19ac10b5323a6465052a1ac60d076250be4028856a8531c6c3c9541f882e09eaa0ac48328514e0e06c9382a80f0b94a245383a8524c8e267845ea5971054a3552938fb603e441188432b261172940c57d2c26407a934c7910f2619e41b589a10392148c295858728660842824d6112eb1407e2de913d24d138be2918586974f103406c942e93431f6c07c88231086565242dc3dd08dd1e0e1968ba68e7f2ec43028c2c8e7711eca0396088e73124c940463f9c5e407c1169048859f25dc42d91f9059e2fd44bb863f010e5e4442d873b07ca0b3c39787390c7a5e4c5fb84931f951ce603f926d07ca15bc3348739089a1e0c1e54739a41a03140a2891d252118fe4bb885b23f20b3c5fa89772f2249b439d8503059e18fc99185570b12211442387cd107a4c4439c81472c7e53e4150929317ed1ce628183e50e5e5a940ce863d064a5e4c39f8739099a2fcc5fb849313420fd231fd79112ee216c936873b07ca15bc0e08669259604cc226844f082a106407d863f22354b2e167979112ee216c63796b30cd21cec281856f016a4c8c2ab90c50b12446c0a388470dd251bc0ce52938c065a52862c55728ea58fa557d29309611cee42d897723f20b3c5fa9323035625dc965808910b61cec167872f09fe155c2c48843108a03e43e690c5028e58fc05a813301aa07140b284d1252a2abc5fb50c5811214648ea90032d4a5a840cf90c502ca101c20081c52e4e0eec06a9777003d4c962408c388e7725dc965979110b619a48fc82cf264631bc5fa82cf2d6625dc28c80892f22216c2b784ff0aae162488d88470dd220f439d8737064a17fc992929490b725dc42d851526065e42933c4e302ea499a967c2d3259d4dce2a996fca6171234b6a4d41af32210a663c4db2869216e1678bf52646155c42d85030b12211c988883d07ca25dcbc8926d059e2fcc5f794550756121c0a396a5174a18241fd8cc700c6) (q (ReplayFast.packedGroup 6 0x565c423883d2da613fc5d6863d0c121cdca6190c528aa3d1414d82a11816056c7bc94151fa1530e374814709560c8c8b38fc08f435a445b681ef15ee155cbdf8079185e1e84a618c2c8f430d0c1ca87092bed020e04181a289872bdc2ab89ed098630043d08854ad03035cbd053a789de597a261c4c315ee155ca6085870f43210c03c8c2f2d225b145b644c3a74e2bdc2ab97bf00f230bc2bb84c90986131c27e84ff09ea30046158c1d29825a0461687570f42162c20588432d2203e49018b6d291a1e1c60a86792e095a0657b97bb2c2e496c60595af8752051ca0e54c1891e5b548948c0aa74f5a445b688450fae2bdc2ab8079185e1624264931586e652128e3cbf715ee155cbdf8079185e471c61687572d2253045b651c7a38e27b49d38c2b262a5a0460e53a795ee155c03c8c2f09fe16249d38842a62b0cd498a53a7aeca56ba98acaf72f7e13d406a8557274e0dacb48931516d95efe57b81ab2b5f5a445b653a795ee4e9c0d481ab2b5e2db29d3c4f515ee03542ab8079185e0e540f293a716d951ee0a392aaa38f035457b855700f230bc8e3969116da0dcc68e51c781aa2bdc2ab8079185e471c60084fd08f630540758b6d03564e9e1b99315a74e07228e3c1ef01aa01e46178af70a32022498a8c2b06864a540ce97bf27d205942768171028e2db48e38407080218cc02096d11aa6459c60a86a105361a2c7be531583de035457b969116da5f9c0b28335252901e603c85792d222fda3cfc59d0b1501e603c8c250a2a1e7c9f08c2c8f3f1e7c5fb926586ce2bda3fac1f126551e7e03c8c2503e60cd4b71407980f24784c18457986c62bda03cc079183a2bdc93683e786d230b204dc367185901e63928c2b09fe1c6c27784db28f630b4376977f272e211c0a3883d29b60c9496e81a300f227b40f7931517ed01e626d84ef0e4a30ac27f8af716da160ca3d8c2d0dda4e5c0a3871b2efe211c41e94db064a068c96e8737028a4c44421814b093e00b41d4849d0af205f449a893101fa07f41bf98351802125493283e7175a0cbc41b807901061fd40b796d101361e7ac1ac4db0bfe13ac1ff5833817a046aa3dc58316da51ecc1980fd2e8207f2c19d47b13da07bcc18caf7305f0d8c5fb53158112021c6008bad06524c52a3dc725185613fc57b9383108603e4c1789ed15ee06acba08bf706da51eac17d741059d60b61b79372a37b01ac8de488b82d20cac445582b830a12c403586e92356300299bd337175960a6bea8670a49b175c3a44753984a302c4f69103108e49242808147249a0614192806300d601a46008bad235618cc3a98402b04f13ac20058258a9214e41dd80c70895608eb1f97c9aaf62db27f4c517080d3ca62e197c88c7f06dc3b4837b06b9083e1078fe9047618fa107c20f048a18fa6e4cdc91e51608671e90f307e2436ac0fc71d0f1941be27584d9067a1d426e4cdc907e23c92704d06f07e23822825d04b057e3cbac0ec56b076e1122c0dc487294d524605f949110c944d619c808d226921e60b8815510f14c3e9878588b0331ba492142e78c0a0b9ac0bc709281510be07f818485bf10bc35483f485b70b6c16f8bbd05ca273a16fc2dd05be27f2c0ad8151ee15e3e2d0978eb02b3e441428e68b0275c249da526782e2499ac08c12d02420762c07c50d0ada17b2c06c6cb0ec9602e0da81d8b013033c2b790feb00f58a43bd574186ee442aa76c66529d95a2e347946aa97f0f4423f80d9297d4ca60f19328a927079c99550198a360d14a4945d183aa5a2a1d9c0250b820fc425583b3285e183a2e5c5cb2042172480c45cb8ba2172c868554183da5502996c75d0ad25f3c3bf932d0e024cbcba05805903a480c9a784cd0f0d600e1b98cfab00315bc96957ff8a260cdc2b4967f0e1220ec2f657fd86d64f02054c0a903bd5fee99786c926a14afe28d92bea77313fc9dc5799a76616f29eac72527f9483e39297ca8ecb47643b2944090f30cf490747fd8ff21ff443c9203098e4f52b80c67d10f917b63be874b0e9a17b498953e982ea01ec89a51b58cd215a43bf877b27d2151cbcc517f8cce16f239dc4fd07a21cea41dc70d0ba61d2a1cec39d10752826392879693af5c04260922d088a142ca0945f18be245fa4d1c9a313ae01bc0348a089347268c5484fad884e0fbc1d8449b8d56115c24d4f8d8d9a46d27c2cef51f5a3e3477e4ef59dea0ab415f8f849deb3bd41548ef2ab9f0afc77d4f3d801e001c0494f3bab9e3d0479d82291e79573eae781bd1cc5573e0de8e690452399273fc00f000e023a372d5cf05420a2c73f45cf8dba1b941904153827a054a015c5cf00560802bfcc1eb28494a5e0f89296a4ff141493f57f78a32467400f807b08010de61bc910a8f47195c16b87a2afeb06cc0ec56bd83e64a5a5d3c81d01f206ac5d3560381c20db40e496032d795fce0ba81e301ce0762bf8c0890a3215ac1db91bf008a10040ab919d018a4eea961c3712d8a0b5496157ef8d9a18f20a8c13d02a108f6116823d20795fb600c800d01992c8e2a885530aae2c8a9cec1ab273a162abf5c15f0339471e0d591c72c7d5fa62ab963f0f9a21142c557e789fe4e7a68ec1ab1a3949de0f7808924ed5f96b0e859dab62045a180c37b036e4fec88f84ef225607820d0d17d0f9258cc2ce83008153146c1a181a50342) (ReplayFast.packedGroup 6 0x2bdc05f856103563d1453b81692c9e46b41d48147283a4aac3eb87d12382071440d8c1501aa10c4205912287f3019457b800316da06ac7a28a7702d21ba44f683f9183a15e46058561017e1d4cb2791ad0752051ca0e92ab0fae20443e891c1038a206c60a80d50862485c20591208ea727b457b857918161584032800316da06ac7a28a7702d230940fc934d2202210c427832501f21ee498e95ad06d60e04162839117ed15e64f6800316da01941fc8c1d1e8a29dc0b486e915ee12e460085050af206140a391ad2786309498895488af327b40018b6d15ee06ac7a28a7702d21f0407c940087f32bdc0d58f4514ee05a42ae814d09f606143e087c3249203e43e68611108e523401992ab095e4d3460a80b518160ea461284150137159c225406595ee000c5b681ab1e8a29dc0b486e913da019404d8c1d029a13ec0c287c10f8603e43e681c5020600ca04dc9ed0dd25b7c033d3551849019657b81ab1e8a29dc0b4806b021a041c60081c50fae1f340198c1d2dbe12e46128c0b28f646b2019c55d029a06fa001c6e913da3d1453b8003183a026c019806300ce01ac0348065021a30045d683f9185a1bb4615833b0a2e4d2a1fccc0107f24c1461243f99e8a29dc27d8af7029a24d4498848f035a54f20d7c6331fd106b62ae87cd0c2206fc25781ad035e1734a6840338136000c60e875313da00cc5fb8579185a0fe4612856903da20ca1fcc495091e5b546008c0b082a51ac0db83750ec60fe22bccf4514ee13ec57b814d0dd21bb461583370f62309424a8579180230bc28b92ec8f63144c0f685988af31d5c7a28a77092a123cb6a97751802302c20a8843108e51ac90192490cf24e6a019c03324ca30b2209c725235500ce1bf809b15ee3d1453b8003183a05343a989ed303230940ff848f2daa302c07680ef082a5a0c2538d2919be00ccb68409b800630742bc8c2508261ec45fb8af70dd2490c04d47b18dd207b43d88c0130562bdc7a28a77029a1ba43768c2b066e45143a585670bfe47c460547b183da1ba42889541185a1bb4615833723a64972209c579184a000c60e86e913da3d1453b806b00d230045d6851108262fdc1999541185a1bb49398c2a882727b47a28a7700d6300403280630af230940018c1d09f62bdc0a6855d0ea6035437489351262104c9c787af0f621ecc40e8611249212bc43283a90b9a133c0b3974f29a630549bb81be88273d1453b806b18020194033806309f62bdc0a6855d0dd224d449887cb0f9e2074924882f10ca12bc267816708254e3e3a980d5271d104e1d485cd2e9e305422e840d082653429c7c9ed15ee02f44f69751022d21967a28a7700d22eb40358c0115ee05346ab927b18560c9493945799e8a29dc0018c1d09f62bdc0a6875301aa27b449a8931294e4e3c42785cd0f7215e405e811510ca019c0358065035a06bca68457995ee3d1453b89ed00063074a5388451032053427d855d29221dc49b28c2c80071d4c06a86e913da15e461280032dbf1254247983680073d1453b850115ee4d34423884f262249243dc8003181602fcb6f400389521ba457b8f4514ee24d4498842109724f0c600814700d604540c18185017602dc267816702d605fc00183f70b8220341da53c38dd23d1453b84b90ad65eb46008c2b00d64f0a2bcc57917ee5b4e0f68676aa8307b498147538ea65b4c0db954117ee2bdc1b396991859485e7a28a77079e0f5c6008505242d47063e8881b0f9e4c447a28a7715ee60f460584b918021414035847f238160f62b080bf10495b4e3a98c1d2da62fdcc1e8af70ad2026ac1ec753307a4eb4615583d8ea6307437486ed3057490c61656d38dd207b4b69914518561bb4616930309ba1df42a581d8ada707b437485390ad2076461686ed18560cdc8e9475395ee3d1453b89ed184a155c28094c10b0e211c9248753183a05349c783a92da60dd49d284dd02ca13b40c2806300d6100460056d393da3094a608af71e8a29dc0a685570a02161c4239249108a18445fb81ff270a0594277927b1aae0c941938c2b30562eb29e1d3c3028e060c0c2873502fd1d4e2bc8bf706ea4e94277875327fa30ba3a9c9ed0dd23d1453b8c250a02530457b85570b0e211442392490af22fdc1ba93a5307215ac605856d185a05e427684dd036e210c90185810ea630acb698c1530771d5c888583982ca137457b8f4514ee48a491683a9028e0614a0e806b306f302c25c8c00ada724cc49b96d30a6a1074957922cada71e14b6984a108e219e49e68787185a1d54a61c56d0a991d4e27784ed02ca137437494c308d63d143a98a76a98730944f694c115ee3d1453b85570a02161c42194c318291d4e29a84150ea648b2c1ac6a1182a5efe3458fdeaf7706dc0b981e303b55d9605e8116ae0b146c19e81a2abef05cc0f19384a9fb02f486254c1a982125460054c38d16505606d97d6a577146c95d4f4595ee0d8c7a251c787ca0eac2458e7128c63efa7a2cbf700f230940f9932a8f431974a4144c38a061bb4a7e4079a38e2bdc2ab8bf700f230bc26181ef0f4230acacb884324063d1461693cd27720b047804f4589861e8461584ff00f230bc57b85572b2e0cd442180f903de5a445b694151e8a4a540b29314a82b07bc04382eb2d4a04c40a380b521893d166008af724da307403c85571856))))) (q (q (q (ReplayFast.packedGroup 6 0xa94032809fad323072032cf4514ee2bdc8ba8f4514ee2bdc032884724b101967a28a770a022bdc2ab8003105e12bc1d48065182a027c93d818500c602e460083d70802137428b8c2b1aae0cb492c8bf7175a211417587cd304602d4abd813516da03549cf40b995ee155c7a28a770a0212bc1d482a5000624cc49b950707de302c9a6856f082a2114074844b0f9a02d406380c52c7e007c5b684a72d05027e2be8af70aae3d1453b8501095e0ea41528003126624dc0b48b6d01d6027c6009507181615bc20a846d08d603a422584490bea137c06380c50cd64c4c931854c813f000c7a28a7702d22db407584d102ca2bdc89281b70cf207841b5809f06f630ba04fd72524b101967a28a77000601945fb809f02ca05a4be4409f813e30bc3428c01105e543457b85571e8a29dc28084af0b9a0ea4374849d0ae6000c07e8935126249ec0c28063004e02e461586eb0e62565c19684d310860f4c1ea920300e21e9c340859e81730c9428b98270e99019604f8c2f0d0a300457b85571e8a29dc280882f095e0ea4a8686e900ca49ec0c28d57064a0c9c0319337185501967a28a7715ee496442287cd1086480c2ab8501105e12bc032802700524c3c019852d0702132a032cf4514ee05ac0b38845105e543457b85570a0212bc1d486890b9a24d44988065035a0ec440180b90f35027e3428c01105e54343748af70aae3d1453b8501095e0ea41da8843103a0a943ae868908aa173424e87b3181611d41d7806524960c9404f84592a660de45fb832b064e30ac2098bac86f30a941bc83e688b33d1453b8af70aae0a9433c845928864e746158b6d1aae0de45fb409f8ae650b4a9384d280cb11d442287cd108620747a28a7715ee133c0b3816b285a117404f80648f670a943ae91908d133d1453b8af7054a14ac205840d181615bc22580b5225a00ca342caf7105e0a9449989372a0e302c2b7836317ee4bdc9698c2f27b230aa04fc09d013e00ca032c679054a24d449886890d0a4d843758c2b288601923d8c04902d606123d2c6ed272d1cee415881d28b112c639293fa87f31594284870f2c9e493499343f783ea19da1f3d7af16d90ed67a28a7724b22bda152c3e715ed045619b92ec80cb1a2c617400395ee3d1453b806510f6489c92c8c2500060fdc615400380ca21d457b8003185a3d1453b887b244e4964612861125360ed2001cf4514ee2bdc032887b244e496461288750c22000c96a8c2b0a0e0ed4033c55d26fd01960018af71e8a29dc2588c2b0a0e04546128067183a15740a6937f106a1e941fc8bf700ca30b42b482a480cf12c403381159e8a29dc6158507022a000c57b89ed126624dc2ab94c1092a123cb6a92591802302c20a83d725962114308937f183a142c2b583b7237e60748bc8401089656f403e80a1255d12c608a800313da3d1453b8af707ee30942ab850124b22114308937f183a1c3cb6f43f7800627b47a28a7715ee4b54616836707ee2fda1fcc32b27e2355a1fbc7b126aa2db48ff8c1c822b2bdc08a982e876b4d5460e42a5800627b47a28a7715ee4d544198c1d03da47fc5b641838f6a5b8208ac11516da27b457b8f4514ee000c8ff8c1d26aa02ea08bc0bf174e1ebca4741158176000c57b8f4514ee27b40f681b706ea49740ee84dd02ca0354aa08c2d0ac6045460e814d09f64bec2589359064a20c403587b518024d0c60580bf07f2045a08ad6d30177000c7a28a7715ee30942ab8501269a2114308937f183a0a94605856b109e1ee44f68183097202ec6008147037a01ac91684c1022a13641d480d50e76493c60a418380063d1453b8af7184a155c280934d108a18449bf8c1d0e2a0f9a05dd8310f66000c7a28a7715ee30942ab8501269a2114308937f183a0a94605856b108e492498887cd13da24d449884b93072300403581850306133c0b3816b02fe0fdc2e1886501aa02ec0df81a906ea078205dc0bb016e1e6c40183b490cb27b47a28a77180201ac57b8c25269a213c3dc80bd0229204638797ac8f673d1453b8af7184a4d3442180f913da506c5b643f9858a0e42152cf4514ee2bdc612934d108603e44f6941b00063d1453b8af7184a155c280934d108a18449bf8c1d07f227b440c82a529221c5432e8c2c854b0a940018f4514ee2bdc61285570a024d34422861126fe30744f68147231251a461642a596da3d1453b89ed180201ac15287b3006238d23d9cb6d1e8a29dc57b8c25269a213c3dc89ed180201acad6910f017e39c40ff837505563b1a152c9ed15ee02fc2108f4514ee30949a6884f0f723004035910f2b5a0a9406a8933126e032c9c58e7103fe0dd49d242a593da3d1453b8c0100d6003c00380911b7a029415243f993da2bdc05f8421184a000c7a28a7707f230040358edb1c661d4e01880910af3003c06543f980063d1453b8af70aae14049a688450c224dfc60e89ed0a160194616856d245a56bc914406586d22bda001caf71e8a29dc4f686e900062db40b481ab00ca0fe40358c010af230942ab934d1086211407c87cd103252340e28c1501aa03fc8948033037e302c60e81470a1648b425f856d075230b43b884328af327b47a28a7707f201ac600806300ca000c5b686e90af24d04605457995ee06ac7a28a77017e15e460e814d09f621ac01983a90f965d3c5d38c148af3) (ReplayFast.packedGroup 6 0x3f7a405c50d10154ae618a95c9042d4a4e97792b8a4ff0cdc1cd5273806a0252135c26b29ae09d28acc22522b1499617596daa4c715bc9544809836e1d8c1ba81dd072a0d6c404835ca4970ccc1cd523f85de18bc36c5239a952225290fc8931046516205cc763017130b62488c2ca42f1c1c3be5209880e100c1dd919ca3ef0f4423e867b2ace4f2a8f8c3592d0147a61d59096a3cf152422451c185aa56b28d9c15f097d46ae06b939ea34f5f649d2519b82be2042108c4850421045e23c811684230dc433d821101b2072a8c8c0392472058a340c32b0d01147e38e851e905b053441645278aba14149b781668a4b07ac9bc44d38a4a134c293948ca2fb149c26951758a264a1431692070aca53ca896c36d10b9448606c847f07a205a4a08927e90df21bc9db819ca22b05a491f510f8ace5af2880c0bf1c814196282806b28113c868208f2105624192824c209040e09b27f5c4eb0e464f4a3a0c4f7075611cc1e887409fd3053403595072ed656b2616c1ab01ae30b2382c62d0e093ee6253953a8e0b146cb1784eb0e960ffc20387070e0a52ca0d3c1a706c13e4e2b794e89f1314dc3294f6d9f12090c7b649a181b24a4cbde89a09f231c9c30a87509e8b1c9c3918f449f0759f471a4f458db2525c36b4d859b0a0c72794c75f2322547276dc709297138ce3848e329ccf028487e4e33a9720e6a6abc1ef251d34a690f927a839b073423b84cf28f9337e0138f28985f0bacb8d4c2d85b202fcb984301860218fa615c6232f713096009801d02f65ac222fc06b07a2036c23f811925e6117a600c1ef2ded28260e28843099313242c349db8e4a2824a4e879290df01041e3486983e24de242ec1ab09f65f0a41fc56b2091202eb0b87070ada571c9de48098616601a2fcc21f2ce617e43cb47bd80de05348f845d58baa1c642d6863a8313479c0c447118a0201a4168848301b604643d787b5103a2124aca46f7835652fa37ac56d0eba1c42379c6410d924ed236dc6412be90ecebe980f6876300f48d3428783020094039415384b600d4600413d84763e1a000c28b050e19547b7815307ca04f47cb80011f2a568414b8f9104b21bd41898f3e800319541438f6f02a60f9409e8f970b920ecc37b8f9f2b4259143b88f9b0e6a1bd479f830d1f261b6c379886910de1f2440587bd07620004b4447bd827a3e5c2138f988deb59147cd802d0de91bde2f18217007656821d9c13d1f2e054c1f282871ede089c14b8f9104b6093c6ea8f83004e012c42e82871ede0a5c7c8825d1f36093c7c185e9027a3e5c12d8dd5044e0ecc7cf41a1805a466a09ec2871ede179409e8dd514ee30aa09ec6f71f2a0a1c7b79167044e054c1f281a11f3e0c641878f3f1f2600940c08297027a3e441278f83009620fa37bc2871ede459c12c8c2a83430a1c7b7916703423e0c1278c2a8343012c2e382871ede459c113815307ca0a5c7c8825d1f361cd42f489db0431054e1438f6f184a37546158809044e097412782591f363e0c7ca85bf0bd230b47cb85e500860f2c25481531f3e1cd43b886f72c6645f44344153808617941e584a91a760c3c79f8f93004a060409e815303421ef2616cc2b050e3dbc404825d1f36093c7c185e9184a375402582591f2a089c01383f107663e7c42ec319061e3cfc7c98181027a20fe03981a10f4d0ece1f885bf0e6a1dc41d9860f1e7e215c186883f2caa3e4a404c2871ede19544048f9b2c8a5682404cc251baa0a1c7b791671f2e19541f8880906323e7c1898f950ee209343bd8bcc901330946ea82871ede459c7cb83f1004e195479f86f52b41080e02585e90476080a1eac56b07a91bd68b38f970b925c1c7cf84ab2336202442e87710dee1bd439a86db1f2a0c1c7c94c25984a30ae14b8f90984b0a1c7b780350caa096cad08c018256300260ec26505e530560488c0b801e0322600cf3d0191034e05080d2850f0a1c7d0480da2fa58ca3d6c80d0f5a01ca3d4c0730f521eb440287f70762196c3064bf79ede0a2c7bd4bad89563f225b6c29d05063e7257bc6cd236529de01a8fea943310a40868a0493db0a2414d8f6e93b758c4307499f933e03040618996933f267c05e8a3e92ef0a247d0487b90f602f40608b28926b09643a5493385123e6a498cfe11faa1cd47dc487b9432030c4df4865819e39ea41ac8351cce09f4731483585220a047b747b39cf63ebc1408fa08b3750bc2cd473b8b6619d2344c1f1059d1a161b6977a8d0305348f4459fa2ce12fa108c7df112e1f6c41180d90cf60842265d68106b247da22cc511297a51aa209c51727dd0f9e39d950687ab010cac143d383fe07f40b993a482630bac0438130876b0f4423f845e875f1a2c9c84381a4120e1a1bcc4f9054b1bb438e9330838f0b2cc1941adac121a2c421881d24064f5c22d416b8aae02f4170879e82cf053425740b98ada128492d87072c2e1de40209187290d027e0fd897680cb3d1453b8af700ca0a940a6809e80cb0a940018065184a15a405c934517ed02e61528065184a000c05c8c2f02ce2db40f5837b13b5059e1b68af703563d1453b8065184a0a942b480b9185e4a146008505222a5dec1928c2b0e125a6a05ccaf71e8a29dc0328c25054a02e45b6816903560dc40e387d92492355c96a8c2a81731e140328c2500064a0c0f5983480cb)) (q (ReplayFast.packedGroup 6 0x3cc493898f11492686009801901e6249c45284830b6a169c33689a10e4a1da406d8f2b1646243c4bc855326452c8e2418b23228e118c1b597569647242c32b89129343169c2da866d002600640798927090626849ce93391e5e03644874991802600640798927114a120c8f1898f01b2243ca178914931f120c7974789927205ac45289270032004c3c481b727aa2644b4883751646263c07a81e109ba4e9a4c7c483132a25ec467898f0aa64d2433d8ef296471e2449f83752741264649c816b27aa1e2449388a509060e8c00683a5003226444a689630aa6585c4a980cb11b613d405f8587108a213c40c87b9307a358c4a48517164618b4202806328052c8e4b289270b6a16bc34d895b0cf63b624c8c93902d64f5449388a5001a16d400c85af01962c8c34d8991124a120c77594089323003400c80cb090625f44c888fb017e19fc76c4b23927205ac9eb83a32c2e22949ea8789124e120c1d28b2327e225f447d94a7108a213c40c87b9307a358428b862d080a018c8e04b2392724f5c0b583a32c2e2c8c45289270906162c42193ef28294f5e49c816b0f1224fa9cec995285e263a7d2c633011d3bae05f868b1db126864bc942f12f91e2649388a527aa24943c4894492e7145c2024789890615542c5983b10851316070868b06e613140e543b58356580a0b5c93902d625cc452416b927225cc2c18eeb02d61e244d08945076a249c3458462876b160c4b9816b0f1226844938483122a0ed4487867b27ae162c779d415108526868f181fc876b364448484fd0906036c34583b5103a210ca53977512191e26009801902d6003400e878902ca5a8c49380db0906160c006801d0032004c9eb939d2d511e26493816b01b6004c4b9801901e616bc1128ef30b6a3e943528efd0cfe120c34582bd122a26444d08d9112e105ae4b989270032004c0b9816b01ea4e120b5c3a709465a0c49f816b282225120b5d6910906160c9eb858b1086480c2c0851b02e65ac438d87570f120dac1e980d50906003400e801900265aa40b589209dd722fc49c8eeb22aa25cc006801d02c6004c048801912465aa4496806b288d3bae49c8d9100ca140449384831272160c77593d70b0e210c4b981ff23c6251433d94149dd725cc006801d0032004c8aa81631dd65aa4a93c14d12593bae00c801301ea249c06d8eeaa9670daca4252f581c25e8292aca0911a148fe30392f492e725ccc00893e92e748fc4b989271796251291fd527244b003400e801900265a8a8aac3a322a925ce3b483a30b6a16bc0099441044a1a7c4b986c9089a04b400c85b504f60004a5949738b5e16d43b494410d3e48346c880192a4e004c07d867909620dac112858327ae478c493923f1f4a05944b992252a7525ce4b189730592427a912d255244a238292ad48501f2210cb048367129148fe9068d910ed2510433c84b106d6004c2d78725044a478c2bf8583001a128c0fd939b026e04e4b16923f234606a492a88b9119e0d9c4615255a4aa244ca9dd22512114956975925511f1549e49385b50b5e549c9ea86a52f7e2512a93c1e9074e128cb41952711b60da44b15527874e128cb41950d801a007400c80132d5253ce1b3893ea9673e747c582b105463bec0908faaa9571a7ca594a0982d206aca5548278aae06ac24180d9098a209c50454e983ea549243fc32d10fd535e28c83a3074a0ffc200808d2e59534e37681f31fc14dae0708f3691d3142c2b683a326d5045e47489e912d601ac08b4f43829a3d0aa68c9850dda2652a60c6ed12dd52fe37690faa97341641478ff4a96719fc77e54b1ab16529c4ba54a98906120445847e18fc225fa16fc481294e211c98888451032154427e83d1081a0eac16f8b44a93b0e8c38a964ea91f523c981549781b23ce2a48c1eb2a4922f648b88bca91f136cabf9350a91b34fc18c964ea8fb0e8c9aa8d631d9951ee1d183a50a225812a3cc00d074e00642b3911d268214240649450922f01ac0348916a8d303d40f05447829a373a309c4f50c2550ee467806b12dd50be49385b50b5e1a9c33d869b21d950b62da85af2dee1a7aa0ed57f28854fbe34589268dcb50ec3724911a88e5212486c3a3001a007400c8013121a585c48853d7a7ae23b42b1855d27dd4f5e2aa93d6a2030364880541b929a07d445653d78aae15449eb541182e63e924b9c92708f625cc6c8896ea813003400e801900265aa240ac8152f3d5006289911ca7e30e8c4c2961713294fbe1d1898b2c2e25fa9ebc3a3001a007400c801311ce585c47c53d38dd20c94b4d53b587464ed29e1c569277b1d8c9c753b58e1e593a312c1fb0c494e060a3856d27014e6e9fe8c24a7231c3c8d9538f8b0206dca5847a589fe1e929bbc56528f146ce28791b297ef15ec28996b096db2db45fb480983d2202268fc3731a3d4dbe0d5956b29094d362a1853d09e116762ce85869b2714e46c9506b8ec641aa62ec67f18b94d2e2b69228a0cb05a48324a1d818602f450e53378bb616f22e0d17b1f6506862e083f103414cc62898748a61f0f441d5913290ff155c8e884d110fd3d867b081bd1da54bee01f8216a5ef24cc739418989ee0624a8352f3862a1d22407c0052fa111761e883ab081a5e7c407845ca5430cd40af92a09017202c1d196169c670cdc71952edaeea131c9c352cb8cf6) (q (ReplayFast.packedGroup 6 0x11d44564bf7932a000c4938bf7090611d4a5489e9115a483437688b297ef23645fb8995114a496442288190aae1ba40018d61125a1bb449f4d61874e128cb418925124e103405f942a97ef265400184ff124e00341d384a3003a006444c848317ee232437694a7119e2114b418819118e032c0b188b9307a02fc6a0c4ab1cc12fde24186e9122e12e446788b9118e155420696fb017e21143b8950a932b244c2858375036e26461d185b5003226444ca95d509752656188950093230e8c2da80192baa48a248ac31106ae0d6c00c91409227000c45f84ff125a236445ec14d272d1e5691280030b021cbc4938795122a244c4b289951186245c46d92591086480c34588bc92271e5448a89171322244a4cac1730a1e5caa4c8c915122e000c493899110865dfc42988f89323480c37b893e922f15b49de49158f2a000c3978927001a16d42dc801d003216bc2d38013122e1c6448a899517ee23e44c888e697ef1c74429884324062686345836f0f19265649380030f2a245c48a85b90e5e169c38c85b50b5e254c4b189918dda1a9434590fa922f24841d384a32d061e544a2892500061c74c168926922b2594489c99506ce23ea340c965130a265447d868111a1242e2558f6a917b1c749e6878d06de258a44fd4c112d50f4e1e9954c8f2b23643ca94f31241223e1bd81b70032004c0b9932928d11e563b4938f0a9e0dec0db800309fe249c9fe879509de19e40f080d50b12210c40e9535074e128cb4189248def1a2c9e6452f8ace4d14a3c416b8a220e8c00683a500265094a3d840103ea07cc0474003800605ac91242df8cde59320b5c93905be144c2bd892702d614bc44789650e4a12c4be5890b17ee4e6c1b586791b22059443488db12921bdc454488f8a5e24e48f189448a5f05ac16f80031272249c2da80190b5e004c3c289130ace14bc447899101e6227c34d868b01c23cb244fc939122614bc4d089151322003400982df03e6024400c85670196000c079892702d6223c29c85370b5e2d14112838d2ae638d444f88bd11320364b1248bd922e01bc455489f917a227a5a2c5b500322c8e13d835c934300644c88013000603cc3c289270d16249c4d080e11df926862da85af0d49264616f89390a5e263e0fa9378922b0b7c297891512cf07d4a12491585be244c2b485a70b6a159c49c8d910cda1e142d7869b0a5e000c493800d0032004c07980cb122a259c33d88f112f24404458496787463bf47eb8fc51cee036421688ac922b144c1d1800d074a004c0f98914911f144c1d1800d074a004c9bc81f503e6223c48ac3ff1f4a1002447c81f283611fc4b3481f88f211cc455452f85be244c2b3816b1272249c4a6852f08ee11cc4ad8d91129114be0b582df122615944a9849d0a9e236c0d589270aea15a44b187570ace2534206852f105e5aac447881f1272263c4ad8d91122a25244348d6309ee059c461498f8cf64d3c26693f2922b249c0b588a901b2004c001801901e60b7c49c83a3122a50046c889491ac63c9a48ac785124e16d42d7895b0d3619ec79b491392724eb416f490d89f615743eb87d90c2249249bf93d324f508462bd83a7094615a49fa416b92720b7c2898003124e00342da801d003216bc009816b2da2242c4a2869b06e215ec10888bf184a05a438d952f112a1f74a4288d8842319ec7ef821103e22292485c9390b6a16bc392869f2f9505aea0089251b22248c2398d911246500449283a3276a47cc496400382d6000c49743b580023eaa001c3b51272242c48681e7114a4ed41d1800d0032000c45c88cd119250046c880cb118e53ac4624003a8122294006801d276a058c1d18019000624b4a008d91029a032c4928e5d1245243649c890b276a249c2da85af0d4e4f5434d89450cf600340f3801d02c63dac45f952711b1242e1da8939114a451400680190ace032ca04927912490ed649c852505bf24bc0b5c939076a05ac9ea894482d705ac16f83b5124a249c23a85530d16242cc16937306d6243406a890fafae5ec2486d54d03d22482485c4750aa6131c266858728664d3a1dac16b124a0ed4032892708ea154c9128d410b151e2623a84c4876b05ac49c89271b2225a41da87891216483c34589149217249c49c816b1b2225a41da920f1b22243427e890b2df6210c40e9622921713144be47899216243c27e8b45098a1e22487cd91241e243626289709217364448543b59b2225a44938679076a242e4858b4512110ed66c883b512ce13f44b489270b6a16bc3c487850d491e264be87250ed249a21dacd9112d2249c2da85af076a478c35243b58cf22d142a9840d1b221e241da89488f132d1447042df82d624e449388a50f120b7c06d890f0cf2249c241890d0e4a4fec1b597cd1216244ca9994332e19243633c89270906118c4858913122a1d5c486490f8906243c489920f098a2652487c90f241e2512487c483098a1d5c241890b0d1624362a9840d2c0260143c38843098e161a174cedd0202427a16fc2df0026006407988a5124e0e8c2418d9105d203647928ef70746585c2c181fd23c613146b042e98ede0e8c00680191216243448483ab019650fc46a42df924e229424183a3074a26444d0876f131e0364485890f120a2434a0e82e905be529c48a8909109219ec28b83ff10c6527a4c7c0130032) (ReplayFast.packedGroup 6 0x92c8204231846214bc11982351c3914be1188e0f04764222118c231047208dc70a45279c4208b480944c58b02153427181da895f11d451044638416001c00c80ab01010ab67e6842d1f7d0aa676e90e9053e408a152c2a505520a9c72842a59d320ab4722416b9fbe3f3c3558fda822f49bc277923281e70dd4075954c819b431401484ae8007000ca048927054a045c0668853108603e40d5892101c25dca066c003054a0334a048117035603cc0b5846312c6233c19584c5225a260a262c8cf0a0e0e8c69f81470d09118e08b888f124105ae0e0862512ad03ce497892700060a940669409022e070439785b90032169c00993770e321a2407994f312c6254c45486ed292d045e08b892f019a24fc0b58945054a2f2c493416b898a0a9449396eb0cf2118c45296eb06ee05ac0f783352859131608b892e84230dcc9d7416b924e000c1529409022e22fc459892e822f16e406685a700061cbc08b93550e31045e066893f124e000c15280cd022e131400981c100321cbc0b5964b01e6169c37682112dd64d04b0c94971162491c45642118006249c15280cd022e1314376801303820064397816b2c9603cc288857b0b6a16e42d785a70e5a1a6c61281f326863bfc7ee82110cda03647ec8657116113161d1964f1259045e1d1964f125a033449f8003054a0334a04892729a60e8cb27800d003a058c08b88c5113e25ac0a691ff1e9207d445541178746593c08b84c50a5e3582262c37f098a14bc00683a32c9e00740b188c7029a47fca0d8f48898b0e8cb27852f12e9045e1d1964f2a5a045c4968473001a0e8cb27801d02c60eaca408fc71ebe02fc0fa814d1131045e210800d003a058c1d181170dda0eac29388cf03ea3d0a08bc4731192045c0fa8fce842325e433d897c819b08443ca84c5054a070400189270032004c3f080f3019a55c490688b50fa62292066c86b0fc2003400c8421019a227406c80c11ca51f863f0886b11b65d04476878911f521ae90688e48fc34834492957103820e8c00685a701861f84801951b11d2085c43584751ce23a240fd82f1051e3aba435c00d003a058cab8895712fe232c178814d103f39641478e568fc31f8423a847312d91f860619571035648341d1881f05e223342b696ff12f624dc4bf87e110d639bc0a681ef119524de0618561081a5bec4228819126e10d24bdc0c312da25ac8b88937852e3ada466c0c30ac210343b192410efe1ba432a843510322114466896d09fe5bea466c50329065bec93e897e903f255c4a4938d2d32254a108c795098a249c2b4920d260a55c4108934511b625344a480c308e651f2108c2a503821314982920d0ec615a43ca8003124e006400980f304222394920881f0efe527437486552c810846ab8920d116a08443e9c0d91ca5084610881a90ad222a4ad59241293a226437487d313d122d605e9642915f15a441993e10d0314540fb44c580ca2334ba08921119a5d0445a82a50382131400185b5059e004c00c80f3124e16bc34080d929551a061528927115e1a0444e48cd898a16d42d788cc916b13142da85af116a233634d8937124e4b2c4a248b5898a523a426c4db26a11316262879586c62362262c921054a000c493884d098a22d43ca88f0916b13fc0d59383108603e497a44c580060a9442684ff2e82249c47d9383108603e426281ef24a9131642682a52e821314493484d8b6a16bcba0869b0ec60a94466884d131a15a4ad581f511f61df4a4e88d1116a1ba48ff8984919b261c2b495ab03ea1df4a4e88cd11e222c437491ff13012136493867b054a070400c801326d603cc093811f215a0a5477344c5898a22d44268462898b52a426248b382d20384bf3479589021312340c4810aae03841b68d1c854b0a943ca4527919e22cc47c898312f625bca1d847907a20eac29342a5a44a0a94340899589ba1662485d0fb1216436a4b4cd3f062e593a489c4ef27f91a060db82112a1a1a02447c00d003a006400983672d510a96912801900260a941bd926f274a07ac07a42a5a44a0a94340925d12411a060f68920854b000c39792250b025cac2848511054a07ac447800d002602441bf9225036e084400186810b721cbc2d38719124e0e8c2da85af0d4a1a2c71e90fb21da436c1f7889e854b000c39792250b025cac28484f3036e0844447910906d624fc49688bf128a0cac152488fa44a1604001872f02e6223c3ca85152e551e563ca892e911f223c9124795a44a1e54b488912922b0c9498b4913932a000c2c185810e5e249c00c801306ea25a40f489150a3a03d49d28913124613bc9ec8b2300064e6ca684b238b6a00640db87631645244e489891592d207a41ba81b70746006400980f5274a13745a284bb06ea06dc1d1891524522d1629b8b449ac748a418c84ba93230c3418784c092d30dd400c80132a9a03d44ca83752a9a03544c8880924be0e8c1d385b50032169c9fe839702420bc413d866f12d2558c2284969800613fc4938969128a52c44218bf78d165f5a4c8c1b724ba13741ba8990932b000c4ca837503d2497426e8bf70e5e16bc2d392650c6e0bc4aa94d6192ea1bb44bd4bf787460e941ff4995932a1ba400184ff124e0e8c006801d0032004c5fb89170a1612e4914854f1ac2161c4228819114a5aa449f8925081a02fcaaa4d618906)))) (q (q (ReplayFast.packedGroup 6 0x39f25a4c1bd052a2d2456583731ff934861d283a71016000a67dc64d0d491e2667d877b0f1214d410582f1249933ee67d87890eee197c2b682f11a420e4c13d8349002a35c2690cd0324f20bc41c5925f2bc933ee32f94fe8f131d8c3bf8d030ec61dfc32f878904f6001c00a969902c633ec6908fac99f734540de8d3099e3030c53847898f1228e250cc0a523911e26678927b03d249543c48a1890174bd423447898cd2140410582f115de2afc2a987892b2e4c5457c880b15e51e26ba08afd0cd22bbc374865505e2211440c92410ada2bcc3c48af126062bb4bb18487075610cc14a909094334954ba0866924f607a4678850104160bc45778abf0aa633ec57c880b15e64c544228611143253d45765315b0365bec576930315e133ee57e8501281a33ecacb836b2b02211a981d6cf2a854bd689592f1a93611aa976c33729954b2e5778aed15e21d0457952a3959e55e459a528da9fe085a93dc2f124f21b5489591bb026d49e6178865f1a0609ec0558136a4d3085caf2525f8ec6497a678d69924aa197c33482f124f249ec934827b000e00540b1827b015604dc1c580b10692202418f877716ca030c678814d16d133c66788cef100d49a63b19268a4f7340c92a5279a4aa340c93c45cf8ec60c1438085cf0dcd49e63b182f12aee49a61c995e524bf0c54183929f0ef9495610582f126b61dec29a924d8daa489c326912b244a1c4a614c1692546019c192882b072603e4a594a75985229d45b586e915ea05a498a87d70c22019c60d52338ab22862914c68d0da9489e36a85eb0db12216912888508d948961d2846b00054846005801b02c65b32694c1ab02d234a401951df802e5a1282fc06723be548234dc4870d353a9e82f829504fe3a9a752c5472c264c4a591cb2304fe0a5c14a8ea4a39300c40684f918942530a129c51b1f22475cbc8825285230a44052824a852300047ce82911f553e760008f9c852309f47bd424ba392092c7bd82911ce947267b891c91cd1481616e8dd6a3ff03ac23651f38ada13023f9c6410d8e1fca8f7c669019d470600a80090191463e30a91d6a2af0b1408881052c49451e7e88fc307da3f3289bc5a127893e1e1bb83969ee70ddc7de4f6d9ee63db47c34f739ee63ed41158f789ee708bc11c8f72909b2134981512d865a2172880c1690a021a6a5acc06b16b143ee33e8be2a1b712643625089836e0d7282eca2510da1a8451294f0a0972f943018bcca083412c876503b8b5a463a81bc1ef00fe0672807c175226d400e2b5850d24510ebe06d83ae815307940b980a9268d3f966a98adc9fbb0f2425f47298ed21ca27ecc51923e93f1e0f783949f8b0bc409d44c9834606740b981fc838b1ebc3da80f9109213240e24fbfa406489c9764fad84f6526c0dd854c9ebf2b541948af894bf3c9c52f8f5e9f4b43fc8db4f5f864e29e2232c46503c1020e19c80829e8b50641768f450ea13d261ba83949e87146c19e92f092eb0dec4ba4f2d815603d2793cba514be2eba792c6cb080d3bfe1b7836d17193bf62d096769def13c40938d4a9de71be43734eeb8ade113a76cc33b0ea13ad628683ca99cf082c1a48ce69d6715ac95446398bb2097431c46378bb2097431b4e9d8ade112a74cc51708010ab61568e7099933324a8884f509f62aca744d471000a556273bc06b2b590abe1578f8e9cbb019424c89f090ab155c42a4e518bea0f8a3e3c06f0c0e1f1a71ed7970ce537f620a93e726693686b0693869b3f34b46d084ab1b29128e10584a50946191c2ef85bc806f128426f84d5229e5d8c01b84069ae7075409181f69ac306046754d5182465c2a68ec4df09aa101a672c53309aa04b42c94c8d8a6613542c84c7f8c821a7a63ecc7d1abe0a2c6a84c7d853a0a0c6b94c258942129cbcd4bcb9a5606046724b4589aa5c0a24dc107084e126a591cb2305420a2c74e4b239d660a2482e4aaf89163232265c1ab0eae132a512c5a10b461a72510c495093231fa50cc4f72519044eba38112934b2694248848d14152696502849918f9267624591f2930b14d4234442b930a3b4c86a842b21b1261e1f78a18930b261487484291dc92616213842d1db925f605580f08ba30e342e8812703aa25f40fe8981a2960df24bfcc43075631924bec127118f0e3417c48299ea638340c09068900f0d449ba449b918e0fbc4038829093525ee0a1816292f33ad47564835906a60524bac1b7292925ae06b8a24926f0f14a3b924c924f155427f920527992446376976c91d30eac76848cf87e238c2466c2e52ec9232e465895b05b222a2465c2d705aa22c23fec3710ff923260f49588917b13d445e47418ab21d02098c1ef0261059e27d8166918f17247d646138aa6184a462c7252661019e27d80668837106cb454053806a014a3e9c3a70fa522feb1e8002815b150405648b581625d72385c56b0e1522ce6cf8002915b1da490847c78a0a1f1a455c4f9155d22962af93a2913f11dc8f7489d8aa640ea44cc57d2dc9223e248940690d726744d247e18376455a3e9d79300051cb604595608d471b0caf194a68d37155c4884689891e5f92342c03128e11896878902b048a38ea297c03d079a1114aad94868783403c11d8fe484970a4c14c8e62849315ac1e04247a91642ba118c23104961a8c12482471bf9092e1188df9206e) (q (ReplayFast.packedGroup 6 0x30c6045057a3c2136c2cc4d4d981227a405f806b1cf61d4c6f14c218e4a582c6a640bb95e602ec5394689817e1a2205dcc2120ae02ec60d84cb24b2213c3dc8c0901f627a42478375274203ec4f484cb181202fc60f932306662ea403481c6a64703ec2658393019e0bb4b888ec48177308482b97410996302460d880913d2123c99180baa6630cdcb3f883b22d54c8e2658c0913d24964424886318464c5e33e888ea0af306c610974120ad30861b48c20a0af415c61153158a8e15241ad4c1396d22824609528f8a6a151c3be45ed8ade1c24b3f866b0bd949e619b928ea4d30bb4226915d08052d0ea8c925c899749e4a929279084202dc0f684cb23fa2d0c934836917312d0e93c9401183e49e4265911d09b647848fe81f513d207cc98a8a43168252845a15315a4f2132c88e84db23c247f40fa89e90356308c9458c2089974c5493c84cb0ace4b4c60f5315899649e40f68b6915e601940f98a732e8254140d5935f2e82308a265caf300ca49e40f68b6924f24c0c610927903ea27a42658c22a6070ddc3b4879309b6447297ec1ab26bd4b2e0d5928bad020d64b9b527b8bd61d42098c0d5026149e621080b7183549beb6093fea4d32cec0f68ac8a4bf03ac00152558aae53ea926c5370a8e112a91fc5b7003d48960449658816f02dc579521381c24a2a8e8d4a32d014726172879ea2ff19848bf4b978cfa2e5a05bc0b721153f1e2ec85e30e9d0d9e5f98367184124ae8e48c229253579413acd0314e905be2388002816f302413a91d1242602dc08cd69116d102de8e88c2300e70dfc60f922500f2214c4248863109e1ee4423883d2e82308427f8377125224ac2ab817d1f8e27a416c80d709324e7c08c879f09a205b40b78023016e1e6c3d3923f0c061814039523f8d8a1dc439b4fc7866a3f1a912d6eb0cf21a54609882713d2300619a83771801484eb488b6923921e141bf91fd00f2307ca8288531086480ca3751d1a3c6308cb488b69300247262ab81ab06e647943ab8c20a3170d0c6ab4d1f8aae347a13ac2752315463e06292fca31730841b48af2a2bb39fc96b427584ea2bcc845c36317e5224e27193a484eb5d048458c230ec630242b7858325a633248fe8a7311262bcc0f489e906ea30242b792d323fa155c92c884f10921ee44318065183e126438e915d066609d4162935b0caa19f4aba42758ec606dc1ad8c090ade19f416c92570d8217fc32a911b061e09d403181c691270dd40db81dd098a03542058415231e2cf459f8b2f0cf612048c597d71046210c44985870a424fb28c7c0d524b2210c40e80651826462e33d9620a1175d048458c22a2bb5c448e88ba8a11b552c9d2508b94e62bcc82bd3ab16d12ac6ba08ab0a0ab0dccb80504b817a0b2c75b4913922649ba818c6591fb53d163178f44a04b06acb404fd981123f62803d15d27513a2e8258be897a32f445f2865b17a532a6803829d05423a2a5e8c65d0cb22f4465450079dbe0a6c8124df9845e37e2802d1731ac53ff60ae90368a0b1414037923e9ff319f433f8cc4833f14540f38173033d3fc62b392a890b71a4c42d4f4f81d657da7a6cb6b05de01dc09c4eab851a387a111d673044611ba079c1e901e52f2e3b18bca9d1f3a3c14795e69d1f401c14a8e8e953b52e41418a9c9d030bc407d8a9383de49d211ac1ef067e511207dc2f101f6519411a8a93007653b410b8333073604a401d82f10dae0ccc0688273001e4db272cc3332ce1395e002800f01a135e61418e029ae3136426d85fc9adb39646db81811d5533febf0908c99e31d8c1af4b6b874e48925a4c5350a7202ca11ac2f1046a10a65b5906105123ada07dc23505e2532454982072cfa2d240f484290b9e098409a8b23042e1b1c19b8315000a001c00680fb1d4a1df429a961328d618ea214ca93040e532411a842906320c343bd92930d8e1864442931317971df42f8c53906bd10a65498207299208d42149645007655c430c931323f6034405185f10ef60c7c18288008be3081c989963688530bc45498b4903ea07a4b3e823501fa04d42f88b6b085117c612a85f088532c8c3349213286e1b1c442865f2cfa081ca6485ff08523a9c8c787130c2e14745e58619042e0014004817b1ada33fca874bcb8a8235e467e961325962f2c6784cff851233fa6b6cd751ada543a214ceb705124164701903120ae41547a78237009610a48c54b6b84fe0a547544b49acfa0e6c2e7813a953b52e413f900095270bc411a8a75ade6542413f9008910b0e941d3846900051e263c4888504fe0a5c7fc4885a00a0a2c7f84789851e0a74b5a45cf84c2591211ac789046a49ec0fa81e90ef65d049ad856d14e90ef61de8eab052e3b021dec2a1052a422a11ad2792d320bc432f827b002a02ac0038d030cca34841058163169208d430c81350b7a59f42e742358cbe0bc411a839304f6001c8fe914f1692546c00a8163069207a405880ab03ea19943c4820b063e1ba43848701110a1b5c33c8b6b15522a745598aa3077a2a4a5b5caf5183630a45b54b4985e2340c32f827b000e199493442358cbe09ec00386650ec60054057927907160d6c185877d0ada0ccc10b8d0305e21e24ba0880903ea058c007821d175608d4af080ab1a42082c09a8095060a5d4a11ad5eb046a395c14a8f4c846b57ac5a48e81046a) (ReplayFast.packedGroup 6 0x19ee23e86030cf54dde86a94631db94dd61bd8ba8a6731064a2851f7a2fe112242fc51527c11b0e99c87da8cf719ec361885f103a480c8fb5373910a557292fc1e324bd297e1bf8a5e8937009c24d536f823e51c25d3c479174d0d863b4836083170cd40c5536b8ed659ba342c11d0d0945d6a00917482cf15740b34b0580e62c120aec50f02b902b629d80aca6c71a443468695000616f28e3c4a9238d4d7e383980e85d31b241744feb8e4e3faa933c4e924cd3ca6794877a841f018c10744c388e6130a832c47f20c90db61b7836ca69f06ec20c901ea673208c41c41018202372a28fc32b0a3d2e4e06b80db17254c9e1a9854ca43f1a2c90f89a0a64719a4991981c921f120c345890ea64710648df83b702ae5fda980d45308dd20e62068838a5cf5a6443352e391665fea0b7c3a5074e05ba1e1c717078646ca7eed7ad1fb937f632997c10a6a4c9a41cc4731071092619e870f1bf905760ae82489bfb474c6fe523fa42a502a88dc3dd224d37f6387815f27220cf41fed19b2e0a0ff43a54917a27a5e6205cc727248a44f49d94099922e1c1c05c84b90131107e0b981e3241616040db87631e9e5fcc2a6923f083d02663b181b71a9e16042b681b709421d8c2a6925b2c2e0104383850d1bfa446c0ac948722f65e7492285bd0132186c00f874f01620c2467852cf8086100a3d1c4770f452abe32b8aae817316040db80b8a2d303148b452c7a2f619ba95dc4dd03b1117627b847308b93fa62458fe8a4df4ec409c525f8672021ca1852518a72494252bc41b14ad35b66b6831ca49f1464ac64f438ec61c2419e8f4326024b4c31092e70ef614e432f8d4f110a4912915d2452c69484e0618a14a32f122c03695ac9ecb01a45d8436d86da2dca7acd5f724be4aea79dc16529b93bce0ba8075034939de24694489bfb1d8c39183051de537762b7922a9bb7061408680329ba7159c6fe4d6da5c60c6a6a6d2570e3617fcb174cb78e9a465c3a84c8b9eca3dac3598f58839b1e4c1b581cc98371c04b4b4ba998362ea49b14c8387a211cc425408382b6020a616c47d2425308e3089506978f4ff45e38bc298371da4a774c13a58e3eba5ffc12f024a55325e3c72b1a092f0e1bd911e86c30dec0db836097531a5400145b38b5a16ca5cdc76728812e662a281d8970f14e40ec4b6988f62a522d9c5b30d3d2d7632a85ff0d7d2ac6075924e8a0b11f4282445b8cfe116a0e6c0e103991de62b494430eba1c24b4d88c50ef20cec89c4aaf891a1b02555c68b08f25a9c9e64a738ace1652504c0e700c124ae1bd83d290cf0d8c3dbc07317e5132ec12919284db5cd49fb8a0880e701cc579411983de4caa05dc2eb073501e60f9839480e701cc08c80ba80e7132c604826d00f201cc74089e92e82587442196c518450716b7080d7038901e613684cb01761edcb488b6918120dfc43389e9017e123cb0e884f0f724e5403c486798120cd4ba0837f03160a8c06188672fd2051c11a8c2317520dcc4954867981211d42468867196e268e28c80892ec10a8e0f78335054524ae03c8c1f0c0a4b3a433c48d090e322a3dbc0bb2d222da4039c073125609b2039c0bb2d222da413691e300e602ea151c51b2cfe597c9808efd10764894663426d817609b460d932b017509b60f98c1a8317056c81b40bb95e602ec53940fba59627a205dc0bb10ce02ec3db84cb1812062c98280fb019e030c13682ed156109b606180fb13d24c1413683332b660dac15187630ad21dfc32f877d260a15ec4d193e10fa613547d69517040e0c3c678854914af584c38949a393d22e640e387af01f2304a151c0c300d62abc5c3814702d24dba136c9e91346025c1658db68317062c05d826d284a132c6a68bfe8317295c05d87b704da166426c93450a6a062c23580d508d203a49b684f305e250942658c0907360c9419982a32c3e574404a80351e762d740d59116854704ec6eb8ddd1ba6518c1518ddb1baa109c6818de094af132c3db80bb04da509417880630276518c2cc84d9268a14d40c5846901d24db41cd83331555062e52b836b01761edc136859909e60bc45b481692a421f649248b9b03160c941cd4b9b8996018c09c813b17864ec2555cfaf1f9e3e3c7e483ef04662f1a52bc7b704da0bc41cb426d81761edc26581f515560e2c1c68a5717361444942845907ae14d423596c1289e5ab4b85863122f250dc1364b9b817607d4555838d09962e6c60489e9017e30b44f4875324de2e5a616ce3509162ffa5cdc9e900d62ffa557c063155d2e6623c848b19052e5e75b8e5302123b72558c9a329ed2aae2658c09017607d43db80cf1556295a557c2cb1ad92aae4f480bf2b662aac4d180971b7a0da45574aaba50a11641eb92f52ac5295e05d81f501ee132c0678c0913d202fc729836912d62e622bcc0050af11ede05d87b710cf07b41ba899522111ede05d84cb18124c8c2b487b714ae2aac558934513d20dcc61647b780ca132c60480bb26464d244f487630ad21dfc32a974109224ce45cd8b9705b21b0443392850f6e39dc5c353398996302405d932326724d262b49344a64729cc0329323099630245b4933993d2124405f900781ae401c9ca5323a64602ec0fa942517fd332e32e865b19954c8e05d84cb07ca07d460493231cf6518c7e493791f9e0fb4213970ea647))) (q (ReplayFast.packedGroup 6 0x22223fecb7d06c62b2a3fcc7f90ffa03e490185230a4258e2a9ed515220d543e63c94a786c62d4a9cec36315f942a60fd8fbc9eaf3d5c84a84ab21511f8e27a9656866305c4a87420184021f8c1984361841a082c1b04aa381c22a8a693d4a72bc6349a351c4810cfe1a8a2a9c5530182167298dc495091e30da04fc1c1013d49a637486ed24d1299e28c8a6701124fa48ea918ea4d34e740394c2b8dd21bb498d807283bf03ac55884ed03bd188e0008fda8773199c61583b90c4649a23a0c6070e81351e1b18a5116fe2b245bc8d4716e954ee9ea81f6aa6f06ac0e6553584ca1d42616cb21185a2c42890c3ab0ab24482a99d35500e501b60be8a3700da28f20a8c79d2ec61b62012c02502a110b66cb8da3085a345206cc0d92f121ebc060975aaa5f4de428991750c5a06648fa4e239c464edc8634101820237020bec17d00d228da3d0c0c30f4144be9aa89e8a2430f448974bad9e962eb47f0506581b25ed2639c06b2e99316e4338b3e969b2d441b18c7490432cdc1b18c5a8e6731cc1b18b4c8aeb2e0c1b18ad089a70f4423f85750a0e05a406c912120ca208439984d2aa4f17fc367551986c62be2a88d38917f127e62ad89f8a7af0f2c9eb550d86c62bea471c94b06c6238a564cb7b06c62b22a18c9c706c626b25bacb7506c62b0a4fac9f506c626d2718ce3103023d8a9e9d18f089921460be885117f1218652882cf1511141630388610a09473e28a94309baf06046eb4c5d973e31720c4c06f03113fc625093d29f6b44acaa64eab88ee4392702c363157d322664491cf2eb11e8e07087a29bb31a2c5524a979fe22caa4fcc55f181104360868e488def1bdc4fc4a6990a23c9a507ca0f1b7104f66ec813d1f69283e7558e04934f269c034806d152d269e507806f134d27764ee8a689c8f543475081071c8d543607f810d1e11275624689f693a3274489289d4aa17191ca5c916b0cde15bca6a5509891e2742a7ac5a129e954162ef8674a9f720ec9229206a9ef12bc51454f58b5619d2a79c6470bbe4a324aac479091e3152475c95511d52d265a4929098e331c41b18b4aa9df586c6478ca508e632e2642d6cd242931ee63d8c84a9d755942a6405580aa0ffa4aac36312a953760bb97f4a9ab191ca6554d3801e5352a68c5d30c8e082c30a92450b7a48549b554cb8ec63eb2a32c4e303453ca6a3285fc8df31be479454c3ab9a4434067532fa65e4d42a60d49b08d952e62d085a32cd60882605c005181552ce2b7935aa8cf13bca3354b1825254da34dc0a5299d13f627e869a8b370fc42cd8cde937b26f41b189fca3cf14e48f340238096008aa55c5e314ed0bee1c782faa95329dcb3e85e30e95525ea4d86a1237244aca4b54a38a1a145c8b751858a6e4612a2fc53928bd52860b981e083bb07fc0ee51818bb24602a4fd1bb2dd51926324869ca92f17d423549a5892e2692930d261035d29964e98bc500d62992a4ac48b091e2f22a47d1a92d825922a45c21f043a16840028216a907087410f800f2d1d51f629b8590a82f1934a0b4ccb99963022802c5092009293606b8a4c8dcf081c922922b242a0c1c373547b801e001c04a46fb8df6470aa06d40d15794f669ec8b0c8be717ac2f98ed8a8ef591410b83370e1a1d2a979d2f30ea151be2f986a4a69b17ac2ec863a8dc71b8c9a6537da6fa01c626c911c8047008c0385469a6aa50daa32c4d90e91513e105913c82a306040a854498c9a4a32a23c03d01a5288693e94368fcb26bc2478ada8343578cac3402b80561f940d04a05940a285e2478a20895f12bc50b5445afba54fc3064a0d8bbe29da502ca05091a2832502ca1709262812a09c5dd282550fe0559542a8772c840708ac4a86726d41d589e8946f26bc51b806b15b150be4db8adb00da2c42a16d79516e95046a088a42a85715a4b7853f58cfa4fd2642d5b7190a122464f4cbb891228525acc67d0cfe32ea529c2cf148d266e4cd8a7f00da2982526cb5914a601b45264b5980d22d62a0ecae506f22b9aa0dc379165150565968b1f08e62ce2a08ca4714960de4524540d935e28dc56e912115b1501e06b80e11371500e5628ac307562b229ffcacd159e180c56153f5969e19fc59c53f1965a0eac58f53ef81822cb29eccb0b0dda2c1273ccb770cae2e0a667cccf164e19745a64ccf8cb2196c5954ca7a7b2333c32d8ca69cdf02f40618a1a9cab39bc72a4b8d971a2e82737ce6f095639e22b1c0011fad15861b185610ac6313a9f6cc75059e2e0a8e0d1c12f354f9e1b189c7017e2dda60ac03118294f6632c865d19494f5e226844b0a924b1a9e9d79d258d08ce1198feea6a70d8c5d2473b8b4a1cea446c1711119315e20a97a325512ed61b180bd018627da385c70b26bd1f46062888d02e205d48c7418383061f425d1c1ef073504c605a8130939f2e8c4e7806f13e92e8e035806917692e7e33e868b18ad2e461b18bee971b2e8c5cf8b9126a62e329e2c36317f94ed61b18b60a7670d8c53651a789c613848d344658b0211929d7d1670899088e02c8222a74f000c0758b6aa74718246475213817a484a9cfc0cf0ad656729cec56b25494ce60ca9742a45f001c99c5173a45e45ca9cdd75323e94e5e33486d2a63705842b5931aa71f29bc1d58a70a3e347c49e0538d8aba1584604538389d65ab29bfc2072a2d) (q (ReplayFast.packedGroup 6 0x466c9b34e8785a2465a73bc15f260d282604493070a3205cc0f1920b226a056c0aa8a0897331234240894f2fe2311a4eac49913a928265cc8a089cb708349774a09803e467450447ff974a2fb416985858b0a124c30387fe99cf1aa484e4b998b0201645cc805c981b5ea47a54b699b823b141268ee0954b08342d482070b761c6418e4a8f8e4e4cea48cd691013122a66f18faf021639ea40fc03b01951fee2508eb28f0f1e1c2408b688f0f2a942498a8e8aa70f5c9df85170ff510ce2b78ab109be4aa208bcc592222313204cc301013103ce9d388a8813302640db811701e6207c18592e70ec6496442287cd10860d8c45e814d0dd251345c880c328aa00cc2968bfd240644445fc8bed17e21c749e0878706d619e41ae949b28d502660db811701e60d8c2a987090ec602648fe94ed0ef6353c32f8a6d06c624845f98bef248a0534999945517d9045e03285530ec606dc07985810aae160c48c837b0c7e045ca4d81ff1f22219c88388450f9a20645ec968308662e44246865b018610d4295803288670d8c540848d0cb6030c219917107562a0c9188a7e97b30dec8d349198ec603cc1b193b324b22464424877d10c615bc1668bfd17de19f473b49198dd21c5445e886690ab1d74a21877d24461d2a40fc0f327651f163ae927c8aa703cc185c36305b30da45fd416186d22a2a079c0f302c20bb419994de82c3058416c836901e606dc1ba8301186a3a04a7691fd0ec65a640678a1d06b60d74039830b06120c1c3bd9177000e118c8c182dd871e25e440f82dd1d1d058616c80f302c23a040db837523fa1d8c067835b06ba0c2c183877b22ee118c1dcc38f2bc90b7614784ab1d0d058616c8337064a0da4079855714f630c4acb8847249205844f8855717621f1416e806929c630146738147029a303c8df807282c3155cacb8847107a14040f482f102c2497479d807285b30da407981b706ea0c0416c8c351d024e848fe87632d32033c50e835b06ba01cc53e814d18660ee472d832d17650ee6188897b0ef6001c8bb42d986ea06dc1b480f329be0b1417883b90aa62154a76876305b25a64949835d0ef60c0c8bb94f3000e058c191485593e202f442a8f651ebd21561968bb08aa713fc1ba811b14f647f4067899f1d963a6c4cc8a710576123c2a943b981e6537c178837506d23ed41dc93a123fa5a64039814d13de4d9460643b981e60da41ba94df05e23ed428082c52ada155c61889f1017a21541dc8919179a481c31684ef0e4e1d2c9d2921501aa106c2ce871189062f621dcc36906ea03cc17889f1058a55b40348ce70e22305c49f8c05181e106c28b83b924553ed653d93a114f13d7e762915d1c4137f67708ec50e6a3ba2673d1032b6237f242ac8552b6246f20b0c3752ada06dc0f493a719ce4974aa68409064a13740718161293254043748307245a12fcab1803d22ee3a32388c68b0e213d1606d84830f3f155c05e82cb0f3d3b66aad940a9bfb123cad64ce783d20e52079c30101e5045e08b8fb50c7d05f607e817c81b311e406c4c5d8d4e317217ec2fd17e9330e20c941e98f700eca3b488fa41a223a3aac4e10ea921de5b5887698e711cc8904851864e2142601cc7b29dd269607e89a4959315948024aab83ce473a391c07315911bee39186fa94df1114a094a33acba2f0220fd3bd083d02e627080b893cf193467349e38b4637f24d5c017269d223e0ae932286830d047a241a78eda069a3aac4d51db11b0621091c68ae7036c55542a39d020a8a1f4c3631ebd0b6637487152ab105fe92c884724924c4441e88450c22210c28085730926180c935817f07d103ce03280f3111e423416c8c7324b2210c901871d0cfa4d743c3836b0a5a1d5460142d98d82496442787b90a0226ac51982d9093255540e380d501b601acb4c8cc3193601cc894814d26ca32c24d5d2591092218c976967f0bfe19544f982d921b51b0692c884910c61b0433e870925da59fc94785ff0fe6195435e84810932124c4f3946b13c5223e079908d111e29f433e82cd13321264aba86550cb64d6c2b78a70911f42340798a6f1576223c4d592ed2cfe126492a85ff0caa5a4a537c55714f24bb4b3f87f30caa17fc33e82cd215a5a5417b863314dd423640480f298e749644f9884f0f72211440c87cd0b0206dc3b1955d09320b642808557017a55540e3803301aa036c035852b1832301cba291291821300e92c88450c221f342c081b706ba526c7c8807302ce00cc1d480b51d3a5692360d2591092218c42787b9108a184433e89ef05b2126492b83750ec61b042ff8655255a01cc45e81670dd20ea43c0856f181a02fc3448c732b5a03546018063211955761ba835d29363e44039488f85b226aa08dc059043a05e49d240f381e60b3403240f380ca03cc1b48a7b0a02496442788490f72218c4f880bd0932555408d80d5186a5b9c33e80db111e305c8948c0ea4c318cc930555b8dd21c3caacc8bd00e555562ab80bd09321672aa5c36914f503ce0f480f30d420da47ef8ff92ce94f9620a912927ca4cd21f4c49d029a059c41b83e90309552620a933501d2463a22fc68b08bd1fe61b887f8aa8323b41b18956aa7f2fd41b18af4970b2b4c1b18b849f7f049c36a4b7d97da58445d24acb8906311a1ccc3350731222636a86d70c2a45fa440c8811f7e) (ReplayFast.packedGroup 6 0x210c07c920305fe06ac9758a7d1b4229ea17fc04516e601145b884f50aae16244239249066e01145279271029a3b64aad871b09a206145aa933d00de2d8a155c2ab23c601cc173910710860d844f942e7808a271208bc51b066e045a155c2e7066e478c03984f50aae441c42188450c220b441b482ab05fe0d8682a806485ff146c19b8c35128a045a155c065220e2124431884301f2478ca9e8a7d186a4bac9d492ed2cfe0b041558b5c85cf011415183690a360cdc5b888ff1202045a168c20d040e35b2151c369008a293c92c884910c6478c0328b7116e64bb4b3f92d30cfa17fc32a856f0d7a12345b241c7866a355a0d6d2eb1331055e54c84fd153d053e74081f91c65052e079809c827f1cfc61841178bda0a8a04ed107108e492442286110f9a210c07c81ab09ea053445e8169275200cc0b3887f013903ce30188bd02fe1cc497c409d8dd606143d8809d2fba00a43d387c90f360bfc09f4083875a1bbcb7e40498a1e1e3c041959e808b1bdc024804506c24dd2077c499239101260798049123201142c18099265224ac06a8769036e0d840a289750c7e0c145e18bc70ff603bca4483c32b0903ce0328919008a160c04c932912560354024849910ce13d42ab8587109e1ee446640ef86c6232c344894c8093011404c891926521bc2022c919278a1e1404c8173123216042ab8363036e012428c80ef008a03cc07e86f70ec615b47c8840b27ba052cb0e848f017e210c42284bd0f9a206438386ff08620ea425d8147255614b408b91992b3245e208bd203116a045cbfe835c82970124077804501e603f437b93dd12322e42079c04501de0264024891906c603cc0a58421035a27820a5c14b035a27da0a5c88f1cee229a079c78512320d8c48e83f4808b03bc04c80490a3206dc0b989190b020d8c02286f70ec63e4420580f3029e2fba079c56d0aae587424780bf108a206421a86550efd011607784a1013201240db81731232155c1b1814b0ec615b402280f30842055c0d689fd13fe275433e84ff0e3a0ff41b5846521d906b62b680450942078c044933f083d055e210856d0942055c92d40f386c603cc28c8173029e27dc4a5860a829f06dc2c087631f221e141b191bf09721fec20b841906321a845cf827b205a420c142827d1dce42b4c08939e829703bc0248785123202641b183f50b6216dc45389590d3a3d3c5cc8c5d21d903be34180990092052c0d686f7029e071c24780ef05ce493c883884f0f721d8c28c81b70f0a05cc48c858106c6353cb9583a105a22e921d0c41b091e56b42a980630e024e6a173c5190c5a1c148fa81991f9d03be0a591070dee071c48c80ef26ca051c247884910c6026402483e502e60d8c032867d17f20b9c5be40ef8296071c24791071092218c42787b91086480c0a786f70ec602640248519036e24641b187091a9e019419e81730cfa495c07785ff274a1d3c1b5871b0f19071e48c8b91035b052c07e8049036e246437b87630ade053c95481ad0cd24f920d6c0fd05965ae20a7c557121e052e02481b70f0a02640b9891906c606b410685b1041616dc453895103c63d3c9839295129e1a9418b868b067a33c44ae94bf12c101260248bf70ded012604c847b02e624641b187e30f164c6c3ff93a506d6226448f8bf3017e155c2c4884f0f72211440c891906c6184ca2a83ab029e052c882889d038e14a41d0840f0822171c3cf804929ce1c8438f891b26c1247e48c83630f162fba44cc36312322fb23ffc47b0f1603541b1891926361e7a3c5c47b0f161bdc3b180fd036e15bc20a92a909be1ffc7c98669266a4f8c23547ff86c6246423d878b01321bdc2b793bd0ec606dc95484df094e247c2708415168a155c3f185891092218c0b98d4d11324e9433c836b2a261c740328bf90ffe495c1a285ff0e121d3a6a6c0d50f3d247e20a856f0b061254be3846b128e3e4c3349585007a4cd23c5c78b08f5243e487891906c62fc223dc09912320d8c48f847a97ef49b404c44bd976a12f223dc0991232155c1b181ad129e251c453847b2c1257dc42180d517ed247e7a788a70359055e0ab841f13c1154e1eb868901aa4a3c23544bd8a1e12f49a5814707524f7a1fec9d50cfa544a0d6c91901320d8c2a980991e7624641b1800307fa0d8c2ab891917f21c745f681ad17e11e2e48c83630aae243c5f846f792320c2a378c36313c10fd61b1891901e602641fa89e10c1706dc0b981e3241657fcbf984cd828a007a1fac91907ea0d8c5fe860b12320d8c3418bfb123202641b1923909991a0e48c908a8c1724641b180990aa73d3c4f044cd899a1bdc4ff44cdaf760daca8843fd941227821facf3b01323d646a683f512324f121fac099067a05cc1fa815f0e1e0ff49c843f592320d8c5fd891906c62fcc2ab890f0eae1a9c3978919013205cc2c0858306c613d48838843108e213c48d891f17e2480c98887b901de0f4c1b593870f161c6c266871f0e4219e434185532b262fb45f784950c260eac74386f10c160fd2077c921028a146c0b980d501de03b400f815b01065c145d28063010a0b44bb78bec921f036c4874d4d9e76026419e891906c602640328bfb17fa495424c867d1086212490188631a9a4fca79dc363013224647ac89e08b3b120c06d82d10b393ace0a596c89d1f057c19e870f2722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ec51445838e4e49ea2a9c0d701b62b1a296c9bf019a28aa25ed355236911ee47d80cd131910d6559843514b511964df8045145510d648c8a46885f270c0668a2e883f285c20f44278c0e326220fc9a5191e122c6524101a2ae0402208d0451c0209047f7440f884e5942205c61d2f650ff66d48d97095634c21edc07d07b5050e191814306390fd61fa82370482413c31b8fee87eb380471c822b0c6e37d21e1c517151d0eb61158df4874340a485f82411c710e7638e855d0dda4b6c455439195d22b9c56d8ae313f21bb432b965086c32b540418baa85ff4ee457e42e78ed2464c1ae42d382ca4f1a168c4d909da0692160d05d28d50aae0a6818885473ce486782bb20a508f677381bd1ed508ce235846d07ba46e2111c9b1019a27aa0e4c223039208f41194235981a2bea0b7c16f13e508a671f8e2d0956373a111c1c91bea08a470041c99c3608f480441ada83a2ba20bfcee50ee23ba20b7c373138905b638e87570dda220ca6d414f97be0114572414b97be0334572413f819a2be2098c8b30e5103be19180ef063d03ce1869173097d03be186859e81bf1124681844a81bb14040b491aa819b033406e802900e613d42ab858901065d0404e91fd109e1ee405e96e1091e304206ec07309ea155c0148589108603e481280cd810602748fe802901fa011405e80cf1dba123c5b2409d80ca00a404e80bd0aae12640d581c4813b01942ab80450052020cba0807309ea162404e884910c62d9498b8b72813b01cc014809d01065d0427a8065008a2dbc2ab85891092218c05e80ef01aa12640228b73019a495c8949528813b020c0228583013a3d0c0a7409d813a01cc014814701be13d4a7e409d813a03cc041409d810600a406f807302624d942c18045005203f40fc80832e8201cc38492ed2cfe4b4c19b809d251e4944a6487f30ade0e548b5836b19e258ec06e897b15365b0423641318106160c022802901fa07e40a3809c81bf01140148083054601cc96980f30ade037a079c3430a361c24976832323a659f40d140df828e4d945b240dd835613d40b4931d0176440204ec70925da0cdc191927f04ba0bda041c09d005201cc27a80450aae0cd41b480dd06ee020ca5696eb0cf21a5405e80df104e305a06fcb5f0b3a2e52041c02900e6020c27a85570b12213c3dc836901fa019472e80bd2729037603984f500520da4022855716e2162442196c5186903360228f4516cd02ee0a687d70fb21f349248dda813b020c039910709ea00a404e8a7b00e613d40149107108e20f4421809d0176033419280dd06ee1da453c942929b5037653c950329b5033603984f50052160c02280fd03f2441c421809d017629e409f96e314f902ee8f196c514f902764239249108a1f3442180f9035605340b493a9085e00ca041c04506d22dc2014c09d017601cc014809d01e604c44f99107108a184442180f9035613d42ab88a111460da44f891fd13ca020c1b997a123ca21f4a4280df01ba1d6c3ac868702da3acc0669360826305bc04e89ee81e70b9c04ec02902de3a041788073013a441c423883d01e65b5c8f08325066a1c6caa38a7929b629ea079c073013a441c423883d108603e40d58e8105e213d4079814b066a07bc098839106d652140b284d1252a05fc5d98c35180e1bb4304873682ff03e40e480d52406368443e868b1dea088c60b414b81e602747408073220e2114308813f14fa4a6c61a413fa20e210c9019737275629ea079c073013a441c421920301f206ac74082f1027e0cd40f7839106d603cc6d08c30827f027461993ab14f102761788073013a1e14b6b83350359027674082f1008a027409f833503de0e441b58b73008a4ee45b8413f813a01cc02282ab0dda22f4527409d808a2dba014c029013a27cc05dd74106d227c204ec065005201cca9e82e6805300a40b7807309ea02ec883884301f20274098813f00c904c60f781ab026104fe19a81ef046a155c03984f5220e211430882d1028a062c424886302960ddcba08f7307220b141b48bb1127e04fc3518c1728a605fc602863d0b0a0b0477c414b9766181416986a31832052c33c8a251b5621b47ec8c0682972514a29937281e70ddc619409d80ca05bc01480bb05fe01cc88388450c22211c0a5974106c24a6c079893b127a02721b0d7412a95052e883884714fa25044a1814a85ff05bc014823598665d041b48c308177019411a81ef066a02ec11a814503160cd403980450aae0d845b988ff12022d5417f83770cf219fc3cb8b6709d64c021b0c1ef008a5b8c5d0423580e606b60228b7316de293cba0814d0f4a2dc2014c1ad005104c611a9265028e0dac8628131039106b60d68072805305bc03980450aae00a40a281ef031613d403288ff16de240438e867d05fe2d5404382eb24ca0daca8984810272514c5b342ff920223fc30282d30d4616145b38b6328a605fe89489a2805305bc039804509ea155c2c488432406293c45e88450c22059c2e6884910c61f340328b6f11fa1c740bf86eb0cfa0b349e5852d0eb600cc01480c305420e7430086be855701145b841adaa7a01920b7c07305560bfc8f189f30aae13d419b82e7220e211430882d1108603e40d583731a3e5e8443e80d50cf205bc0d692bf13e10bfe15591e300e60bc4740918b2eee0dac27a85570b12) (ReplayFast.packedGroup 6 0x34009851b022e530ca8b838d05ee09a40d2401380061c2419b800d064659fc97685d325a615bc338864717960c0c92897d51cb64d7cbcd9517071a1802006c0030e1259fc97685d325a615bc33886471796494419b8855001a396c9af80730aa2033432a91d32cfa0c34b82806500262cb45628589147d004eb3e855109ea17fc24685871092218c51c86c504fe20a2006d80106ea60a2001c8d9003a00341d193810006004c02289008007004c00c84ff003a000c1d190c5016a030c6ee892480270074009892e803b24fc1b488d88033055c49c4013a93a003600982df06c616e40ab85a709fa1c642d787e311ea003431a95f921e9003616f84fd00260d8c0ab87e3016e16e42d3871900060e8c00683a72c965d3c891934129e25094a6b87b11aa209a4857401385be0d8c05b809b11ca059c00180b7110a19e404d914b074a0b7c1b18157001a007400c801311ea238447288fb0342239a1d2c79705bf13f416f8963016e00342da85a7074a4d140fa8b6b110a159c9d8912b0cea56821d2c4fd05be258c05b8003001a0e9c2da83a50b4e11ec04d880b0cea5fb459186e505da085a23dc4fd016e16d42d3866f2c9a596cbf687b885bf0b7c1b487e2881f0b2c7f4409b8136549423d947885bf02dc2dc81570b4e13f438c83a3074e0b7c442840f0ace593406f90850d9209fc857440f8b72055c2d384fd0e3216d400c827b0cea421414590f885bf103c05b85a709fa16d416f440f8b4e13f42da866d0b72055c38c965321f106869e691eb1221059e00180b7110a2dac21083a30b4e5d3ca78961f0d8e10aa05bc4fd02ae000c1d3869d0fa602dc0d0896312be254c4a686ed0c262524207923d02cd103e27e869d0342258c0ab895f12a61bb405b894d0b72169c38c85b50cda491c4ad41a186c613f447c80b7124a0d8c00183a7034251ac3f187d31246184c49641a18342000c34a84fd02ae19e43ca83630fa615542dc85a70e320e8c3f188fb21ba249c1b7840e83431f4c3ca84ff06c602dc44286790f2e239447882d703422aba3cbc3630f2d1e560ab84fd06ca264a05bc4210fa6055c27e869d0b72169c38c87fb0f2a236c4b18953008a02dc7f087a503fa11ec0de8ee88ff7055c47a836312bd155627e85510aaa260a05bc7d30d3a13f40ab8363016e258c376895e8fc713f40ab800d003a006400988f911ea1bb447347d38d3a55023dcc5b500323b94144827b21011a7634e88d88f2f13f447c469d89fa020c1b4898a89fb055c27e88d906c61a744c480cd12bd1a7646c836309fa1a743cb87b92a8224144b288530356210c07c97a101aa2daa3dcc69d0f2e1f4c74088be89fb1e5c45f85690d3a1e5c0ab920d260a4f8428a84fd06fe0d8c42388fb11ea2354164888a8d3b1ee400c85b50ec61a723dcc7b9278655023cbc8d92e821fea34ec27b0b9b0dd484444fd96d603543e99345108e236c4a68953129224149d4814d0b9911ee08f8b6a82af1ffc0ab85b50b5e22148f1869c82cf259446d8963008a347c48241578fc622cc4428b6b274e19e406a815710d250044c792d526aa059c1b188b911aa23ec47c83710eae1e5a0b3c94d1186259448288db12c6254c2bb81ab27521d5c0b387d682af1f8c9d380fd0f2a213c0ab847b09fa0bc47408d2110da455443a898b06d223b243ac02911b113f64ab890511b60dcc0b48d1f09f911ee3ca87e3116625941788e811a4211ec8aa886c82af1e543f188b302ae23448c5896482af24bc3ca87e3274e364443a88bb1172230c1b980cd1a3e3a048aa815690eb1e543f1918b124121b62da85a72b7219d459144fd92c613f4906894c909f1e543f188b3274e36444a4896d121225c4740896f1a3e2382423c8c306c622e23f1c7e30ffd20f614e90088fc7478c3f188be904f0dd4ab147e38fa616d400c827b001a03242d38375104e2c8c17682170fc5209ebbb86c91109206613d8b228fff50243fdc36312411f8e2da80190fb309ec37247bd8a3646c4b17409b87460e9c04d473f8e7e418414590aa8f730114a0447b185960b3445847a78eba485a3cfd43706451e6e38e882b0c22480c43a879b064a536a3cdd78b27111e5e67a977c8f171c2442a477383ea3e1a3adc16919110d661ac81ca875f0dbc3ab83ae8eb30cac98c46b1858a1ac4356473f84fe0a5c84047378e6e40ac1458ffa8e6f0a0c14e90808e6331241b18b248e530d8c590472192b20d8c477471f818a106477546bbafbe42b487986bb21d91ae6960903c8d6b0d2467146ab8d6a426485086ab21451ad635c86b50d5e429a35ccce721351ab635686b30d7243ba358c6b10d764392107c20f1c691c1e6e08e91048a3b82382cb0f06e62b0237fce8123dd1bde14490688ddf0a6c1448ffa876b0ed413f8f9c8dd708dc73246bf8d7e0a3c14e8faa8d7f3dc414b8f7a8d7b0a8485546a38002451a344ce69051e398a343d78f0ba64892341c0ab293645042a6467f86a6526c5a2463f9d1a450c3c440f3861e03ca31bd1671ac5182e2b5979c8c0327b4ad4429f9f023f6c14f8e7a82af2974bc381568bdb15543ab88810ee5173661187d6884b2b6c2468ae282cf18443e68033084a059a2e3c1ab284654822cfc4890c0e1ef22cecc3527562dc22c4d5572a2a0192160d1490a6a0b022c2c567089d107e20f8a051416)) (q (ReplayFast.packedGroup 6 0xfdc03f8333064a07d401481711d0254941cb836b28220b1c03981ef02a2062c30491e9165107be58d83791639062e039806f03165e0c1d5941a8317424c708866d2cfa3ffa0b6c55b0cb205b20b8c15d0e7207d403f83330c7a0b1c7d4415da6920da40ae802914f5057603f832506d20fdc03981f5072e0dac42e955316e104666948b9c813b020c66986091929020e302842680ff07d41cd40758ab65d52014c02905d60cfc5d14029866a00a4ad5807500fe2eaa03ac0750106027403f8ad4810749b4014c7f500ea01fc56a8797000607bc03f80750942143c77981191ffa464c01486730c1615ac0418bdb258d00a67fe811903de143c77980288233057cb664083800615ac0ae81ef0a1e3bcc03a919300523fc4b238d4880eb300419a800300fe3a0408c824b01060b4414880730ab605c417881ef03160e64533927906d6052c93496ff2ca21e6c94e8655095a051c1d4819d089a01d406284cc81072ba40418be285a33a040f7833524f22a92125c24b041a081c19a815f0635092e001817103de092c19a87d084970cd40f781711f8a01d4178813702ba092c41a80030156223400942919d0201fc5d8417182e20464740807f06c105c619a82f105a205c4125c50f0316057c0778717042d05c60f78291049605c48db903685a30cd40f782f125be143c74094f502be40dc0ce94872cd212fc2ed967b0cea191c320951727623e120b8c29101a2092a014cba3000607bc0b8802902560674168814702aa007c3fa87948053000c0b8807305e20bac03f81ef0052051c0aa801f09d20b443ca896723f221bc2c382f105d601fc3d287ff86d22f923d2d1f912ce0bac03f836917a62f3432d80c311d11e5617882eb058a01fc3ca8797813a0da45f0479580e601fc5738ae315c21e546938d250cfa052c8f18ae88f2b12047f244e985e20bac03f808909d247e43ca916f05521e5c5718ad909262b823cbc09d175513a6044807305e20bac03f93b70b0e02743cb87f509d11e5e044806305e20bac03f81ef05523e0c3d28ca70662263c5e8458795ce2b6c5718ad9084b195cb0a402980e60bc4175807f03de03f40ce92dd24ee1e5c8b782172cfa1e542f185870fea052c3ff8029084a3f8c19890e68fff13a465390e687230e44572479783de0a7a274cbc9179e12245ee417180060bc417581ef07ee5fac287815f2542022409580ef09da05c48c98717003e59ec6a9831b05521b941aa8c030ad613a2212c0290849071e2d4978c80ff01fc0e3834303de146c0ce8227198e1f8c3cb47fb854240447f682371be5090614e82411c3e08ac6ff4241848208b482147e39f8e4bea3e9c7d3053a36fc1208ec08fa736c473e82371d05069626a84e3034914ee6d8822b1b650fd682682a105163a5ca5b9032838f0cd40c5807f1526071c1138797042e16842ef85d90a7643c485f828b07ea114c83f453b83de089c0e3833500fe1e5c8b3818b042e1764aec97eb0fea14ea3dccd031c1501fe19a807e8f63090c1178e948f4b451c73a836901863202343c369192514ee39c809d0a76181c3028c9086630a8476a42e780060b9a03fca93024a01fc04480750256071c11381ef072a1fd4198829f22ce29dc3ca85e3177246cc3bd85712b42000c105949b23260ddc1a882330a9a300c6cc453ba7463332198c1c7044e0224198863d152607bc506853b2f1e59a47b6453b8d0e14ec549808900fe04ac2b7926d28a11a1e5498a0d03de04aca4d86008a77000c0e397172a3a19cc77e853b0c8a4cdc947453b9526071c50687f503de0e540928089025614ec2ed86870e170d2418e468795261fd40f78395024a022409581c72bae300c2368377144914ee36d916b0a750cc654987f5024a022409581c729521e9441d83310ce21b6c8b586450a7711b460195d68663000c0e38a93011201fc3d2883b0a3604ac3d88687244a15bc2d8870b28a248bc2a0853b06624a423d8c1c715261e9428d81ef024a04ac3a884ef25421d2c28d875125ba0c4427384e1107601fc04487b10a6a1524a4d8cf127ad1ec6001874b0112146c3a892dd1a7620ec74e844b0cde16dc323887916911e96a54812b074d1e5e11383ad2cda0e861d08797048609147104797a5ca404a3cac12b08991ce61138fe31696181c58d46b384fe379a34ed0a105423ac234ac00327a519b6a7a91cc8c6b13b426e84008b730a741508e828b6b457c37245af96ee0d8c56244e9800613a4271854d24ce02c437245a78e7230f462a847d18d11626b8e97c713f5161e28d874e8aab35ec6c38d2a8aa3418483c86b321050a0612384fd0502149e7748d411da513f68428f53095641ca157c2af1f7913165d6807283af553426281d7221113d626b84e70e9912be77f942c8823093c69b43ad8822149c11b83ac890b000cbc7866f0b6e19045cd43a7874e3a44150902a874f0a741d3447b9f020a0c7d043a785363b921d2c0650cb6196460743a39ab2356c2a642df87460b7c1d28479090632921d2d4f70747287c1d18481090a28521d1ca1f1426126464f42df997212bc2478ca0834300047e6416786c623ca0abc1b719e1045e06586e4816f0d8c46b409b84164dfa00ec5a12af9006629b95508027000c10594cc801b000cb3f92ed0ba61be419b870923a6494472d92d30ade3bf433886472faa) (q (ReplayFast.packedGroup 6 0xec148c043089509ce2a585470a6e081c00f86e304e60a448b794512bd21a140ec4291840e0a4407993708dc70c4c183937087c71d941f186e29167170c1f685e7286922c6a7a9150915b5e7433a4285a0e63b4c142901c914f04dcb3c8134914747b4b7e48a18a1a1c3c077831f064618cc079489d967a0d8c6304889abe6490225fc4bf1109220e60580c907ee02941ae4881b016007a3f8c73d0e9d1f266ba827f050635523cbc12b25ad0cbe14b8ede85c728749f7842e847b02d410295e4846308f414a827f1b69081615282311112178c10b80211a6e59ec384830f063222041de820505123d4c4149063037a0b8a102c37f1d5239847628eb90516060477282050f921fc41978b69046e46bc74d43bd9c1a0a246e042a591120c3c2f18231042e001c69b917720d60e3473d82a11fb508f66db82891c0508c644088890bc6085c0038d372cf61c54384830f06325d04a45889d1b264d6c59188830ad21934152972104622b54066823d21f62f72152c8890bc659ec44e935b0ad234dc5918217000e1c54384830f1b26220c326856f0a6a22041de839329160dd400282071d021b4407894610f2e088c45082950549228645080c1017a2bba450cdb71d26392411b8b5a913b22242f18217000e34dc44cd1770851222644491670ef6177c10b803f23e6001cb38807322ee0a02447c9a713b90ad627e8e53056a3b2a446cf611cc212ac7744889a2ce1dec2ef8217007e47ccb38876300e6222443f838d2b952226a79877a90f3222443c90a0911309fc14b907a910b01cc43ec87d052a0a5c7688ee30956397a441c7631ab9220695c8315000e1dec8bb8307062a2f2a43fce5505123e5c79f84ab1f3d21f67ab82a112f117363b185cc90f30a2c82d48758c9a0542437c369184d046608c80498092020c1b48af48093020c613400380060122436c003141121a6001954890c7000c444485580065342429c00329f5213e0018c849093000c984484780064cba373c0030dcd20fe0019590906b000ca27482d8006315a409c00317352006001922a8fff000c91f47d18006245a3d2c00323ed1e6e00189aa8f2f000c52b40b9800602e2265c00309950d0600183408f2b000c8c7476780063a923b2c00322fd094e00182528e7b000c92240a9800602a239cc00313cd1c5e001880080ef000c03b471380063faa37ac00313b519f600186f48cf7000c389466d80064e2a31ec003301918ae00197fe8c17000c3b2460580064cb22dec00326bd167600188c88b0f000cba9455d800638ba2adc00328e9143e001901e89d3000c94044cd800620fa213c0031159102600196d887f7000c69943f78006464a1f3c003081102060018080873b000c3154399800652221c8c00326250b460019214858f000c94842c18006475a148c003255d092e00191d883bf000c94341ad80061d9a0c5c003227905b6001913e82bb000c8864151800616f200fc003003d04660018151008a07a427f809d02320dd40ef8395064a2bec46b8af108121a2c615928882a300a40a8954b005228e40a8c15102ba0da455f415db00604620a8c59d15f5046661a836915f90276607836915dd020e04e8083023205740a882f103ea0da40b691dd2ce905b60ae836907ee01cc014815105e20464041809d02da05344b3855d05d6062c6438cc1197e32f45eb86090ad20cb438e92410dd21cf20c5c15d07ee01cc014815105e20464041809d02da05344b382eb0d16325c5f38cd50c1253a46418cac82db376455b409d8106259c0a882f102321a840ae83f700e607d4014836902da0bac178836903ea4dec31e8be5013a3f4a0b6d1dd2842325455a8cbf195605341f3408383ea4dec0a882f103ea020ca9286728107259c0a882f102321a840ae82eb131e18f40b6856706d23fe404190ef053a0a2c0c5408381063a2a0c5d02720fa459ca4d80de82db263c0ae896702a20bc408c86a1058a07d41b48ff902da3f5c32d8caf190219ec651416d998a32cc7fc865b1d5504660a882f105d60fdc0fa937902324d0c160411983ea4dec9bc928302ba054417882eb07ee01cc014863d02da19cc08c8b8d03160da466b418b835a0a44301818b04962f52148c3691939092e302855d03162a84659814d00de05a43769358835b2fac55d8cb10b3e326a08cc15105e207d49bd83f702da19cc9bc82eb0c7a4a0c0ae8073005204640d6824b0522027464c818b195d0a461b4815c84970da45f441ad835a092c5e6882d14c5092e301818b06d22f4a0d6c71d0c0a0da40d6818b153e4bf45c741ad95321c7419692b525fa2e2a08cc63d0ffe06b408c8b89152a07be1b9912c8233046430480b501860e7465541ad86d2334a08cc11906d22ad208cc14d065a4acc08c418b8912196c86f415d82a20bc417581f512ce0574a74937926f618f439c8ccf0ce643c20b6d779144a46546e9415d83ea54940ae815105d60bc4571867d12ce2b641fb807303ea2b6c32d8c7315ba4a0c9bc937b157a0dcc1c8415d92ce0fdc0398029149613ec0a882f1169e0bac57482c5163e01bc30394e9165a4fc4244865b10260fea0a8c15d15fa01fc19b815d07ee01fc199832500e607d40a8816d1d025ba40d6416d82ba0fdc03f833302a20c94572807303ea2b8c9bd816d15cd05464b3815082e35dc4595415182ba) (ReplayFast.packedGroup 6 0x25f42818a0106d226ca281c10d1c6a04042cb405b8f7602ac28188bf01e2016c9e8827a8d031644340883291930b449b548bf8f76526c40584d9117e049c2cc48bfa87e1eea193c329064e291a3ddd49b08da457c00391bb08d6136489187bb06c60d9445f86c926aa44741e3842b165522fe3dd836306ca0b24a4d9123163a140c1bf857508da11ac8dd88c922960db48af80af0c9a137cb09820b1196270478988bf06a22a5a465c36306fe04dc09a81f128f6292444587ff169923268a5836306ca2d4a461c1690a0e45f498e45978b2e371a45fc2d501ae122c78b48bd94a628d241bc06b09160eac9e78e348f774f8440484d925e9140e28193e126f6135426c92f10ad215ec0e886828a070d9428193ad0a6a584c9aa937903ce5004289928306c6452c1058b5313822924595836f0f7611b4891846b0c9a2c74bc184eb00d6122c49b8e290ffe025a3ddd40116564de40f38a49250627049aa81d50f762c74bc1806b0916388a3ddd3ad0a6a44aca354503a2965434281851503ce164c33b8539268e54641b581e70a2a0d8c579836302e62bf42afc379122a4a72281d51925060d8c4d8950d2296127498c939c893b0d8c52241c38a061c743ab85770abe1274488882b24061eec41b81c3271109ce1478dc2805709cc0838105215e3d54800909900564242139c2731dde3c5478e8f0300563c62139c111051e3c12086c273021913a620a866709d11a2645e82950d1122f6344829b1ee122ee746863f019e00f499048b98c8e174c33a4899867a200243ad0cb2192389c4c38eca909327044df89c300ea27a2404c46f08da1364a5e4791815654023b2d091088a3aba396c02711651b8e1fb835e8d8b336c66e854c8d6f35fc6c0854c853339ec7ed82991f5d1ac626a94648d5b17ac43a46ab88e64352342c36f06f119b65fa804515d51836738829b1eed17de0ef97ca856740f415990ac8b7f30244f4848f08f232d22cbc109020636da139c10704e50436b12811102190abe1578fa08b1b16344fd8491892201922c6c48f091a27f2219c6a7091a120439484328a3b169c1b1813a88674c2c2408c46882f3df47ba8ef11ba2126c7bb43e386c62c6a16bc67918e50a9e32f8848852316fc2f4823b0c1909ce8ab962501fe3aba0aacb0305ae2cca04cc09906d205520acc5df2329026604c8aeb06ca0556a48809902aa056457d415785ae425a0aac1550ade1d8c3be830f02ad076619d83fb0e95073e68a82951b1105562b7805129361d8c0db968308661a843be877f0632340c0328da71a6234540de93f4813320240aa8051009200a404c86a103d201949fa8fde836b113422585df082e19ba0aac1e900a203ac20a8ab101d208cca6e81b504e613b45c3413b82762cc423e8b168277124c2408b1282731b14af1858c80a71aac35886b70d59014602980510cd204e40aa8135089a46148b392ad02750556028876300a20554334805302720a9c0bc843d040e1c7c33681d902524ab48b786311a3a5a0a0aac0510cd2014c09c82a702f2081c38f866d03b204a42b784490032105c3c08139040e0c5433d861902aa4e5a0bcc56f22ce085c00c96c6827315bc33482ef22ce113400c97070f01014602882ef22ce04e40bc98112ce2479a0bcc05105e2014c1779167089a283409981eb052105de1b1804506d231b209cc05105de459c029820702f205dc34a87952b6a53cc50686850266073c0e9835c80a3014c10383e303d2537409b813900a207621f1d49105230f8c022953e83b3014c1538207052207648b395b523cd06d606281b52e950146028879487c70f8c1b28aea87c75e045864291826e031414842a7807600d409a4291a9ba3d3209dc08b22dd014e071851d22ee014c09d8127054d04ee071851d22ee014c22383e300a6147422084470cc2177c2b7853701d656d4b3d803f02763f1436686c905211476029856b0a3a047c093844d1646459c8b7912b2e7d1476029856b0a3a110c8b3916f05de459228ec44d02421b5489583b482b30d8c0228c6c80a7014c0ac80092b6a459c10b844d0bb2048436c415980a603ac07180e7040e007c3ca8273007e010c01a8685082e11348bb86690366056417886cd024e0a46148959b0f210a46201829106c614741b28b1c8a3b0d8cc10836510421a2c5a94291880630345818aff161e1a2cc104159840e039c3ca80e3003e010c0ac844c83671b24214415981c62262029c0e701c6014c1098207003e06cc2c084a70d060bbc591811f0769055630c85f680a7038c073820700a618bc109833b003e0a443a5405381c6039c1038213003e0a4402986e3088a047ca8d815502b21304a92851c82b305642cb415582aa5a92371c0e322ee0f8a2cbc5970a390f8e177842885230c64187937080a7039c02980e30cc209ec17783e3052210fc21443e381c6198413d82ef054f111c21442918b023ee4139c207003e1e54148405385de19842ef82070a8e014c91886310e5a0f640d686a50dad014e342854705de081c02986c72cfa18648ff83e30cda0314071813480a71a1492f82ef040e09cc33680c501c604d409b805303a60a9c8478f1f057640f2153c2951ca60a9c74d42738bbe152c2a385370cc2081c2c0850f0d0a152c2a385430a6e0bbc2c085fb04e6031407180b3100e0782342c5470a6e)))) (q (q (ReplayFast.packedGroup 6 0x3c7c0839059056240e2082c105022209fc78441d39c6a074c266c27f021237120e9cdc71c060ac46fb40f3a80202ec1ac852914e603b49a087af036e066407e85670af61e3431f844f0892081c8b7869b181617942508509273e03cc266818b0eda0d5c30c81d30da239442d0419981fa159c00387b10f1a156c0cc844e8f6303f4a0084bd01760d6453993410f6203b43d78227036e002c00385670af6199c3309177021a00e401d803d087e34fc54e850f0c3244dc0158273021208c66bc8de8821b043411847b1800e30549f5803522ee545a3d7c0fd05960d1c04b86c109a329a452f84d11e4d09ce1398dc68f3f35d413f828b1b051e3620c949b0ab51b760b183208d833c447078107210d1686a3784f08ac308bc6fd406d81fa0d041b1806c81db03f405d80ed28e207440ea93550ace16449a094510a8e4c5433f835c81db02ec0e880ed01fa203a2adcb23299e1e22268c8511511131ebc093d881db4d5405d80ed01fa159c263800b09a200f42ad44d1882a159c99a844b22ee0eec8b795170d924df2263c4150ace51c49a0945086b307b4a9240bb81fa159c05d8415268244749aa84d9224e5b041ac43e387c631021acd47128a105f658e8363188502ee25e817d1a1e03f407b80bb0a52159c25e8cc5250a3cbc23f8c9c8177158425e817d1a1e03f407b8567280216841ac84d1098e1c7490d8c7516a25af4a9981ab1e5e02ec55c45a18ac205f42b384bd17062e54b5e92850596297422f8b8a86b3159c25e96c50f960d6459b882103565af4a9980bd00662a9a1acc3730d160d643c64561897a05f4687852928020dfca538b4d104215d41b6871d0d160d644d0417d81fa159c2c88515268203dc0be8a551e5e158423f8369147915861b48a4082fb159c2c88515268203f43408369059603f42a980f72dde03f404b817d1b9511869fb84608a5310dc88e84db0ace4c0c9fe8680899f018400f44378ace4d1421b8aeb086e159c9a284bd05b112a60978096886f0d8c25e9780886343fca67442387da0fcc70382831bdd0d064e7899a85a70b4c7f9829d20cd0b4e141828b2021070e0e18d55052e357a0e1c28f053a360a0c8c5672936037c0c880a525990666052856729364b3406f4191a936159c2279177223a1444284922e822738fc3b88e3a81f7313c2458c4281af07b445d408588d211bc0ea931480f701ec20a911d09b2202a03dc05b2296165c457819900f602145828b7b18ce03ec632408580b6165c575805b0b2e2d842cb805b13c2165c45785612296016c03d80850682035c8a5805b0b2e2ff206bc0d7017e06ac38e96c52d024a2c1b987af0f96205c3ef92ab112e051c9e0878d1a7e14a433c83a9086e10c432a848b0da2310c1628112810b2ddc5808c4f18a24b2c4fb407b8332165c02d808500f6313489d8c08810b2c2c89d8b0480f70d042cb88cb010a066403d805b22964d545bd8c6713d230ec1be837301ae02fc169407b80b6452cb5f952f0322064c03d8c63235a25f48cc91250dba5da20ccc085119614542cb834100b612a40e184232d7e53c4927952f22f20664a9c807b0b422efc11089ff17023134585943712fa02fc06b8e430f62393a211c59700b62fbc0e188cb0b2e0d0402d914b0416108c63b93ad0a6a584c83792ff27a20b42211c59700b627842cb805b16c212a40e184230b2e016c8a580d706e60da457f848b07560df479190c72d820f1a211c8cb0b2e22bc02d914b0aea31d45868c79189e2804a9780bf01ae0dcc621837d05a7122c79191a51d8d070e2548085119614542cb88af0682016c8a584f9038615d45868c79189e28042b081ab017e5a043eb87db0f9a18443da92ab028e0b4c25686e90846310c24596e088471454b5f917903321e7a169c3a922f225fa0e1c8cb0a2a165c1a0805b22962ff41698b610eae1c7437684a913f213e4b62928b278e20ac29581ab099e12b458081c3075245e457f42d38eae15dc4fb89c713665cdc0d58422810b232c28a8597115e016c8a593790cee164c29a8175010a280c50089c713d227fc1b9855e82eb13b40ba897d08d5021633b8597115e016c8a588d5010a2c145bd8c6725963192042c8cb0a2a164c29a8597115e0d0402d82d3161a313c05f86c1010a310a169c8d50b2e016c8a582d316ee2c049658c5085a7235446585150b2614d49bc85970682016c8a582d315824f9c3608b75010b0514b5f8085277e013c00942d38dda13e445c8b0f0e0a1c743ab82d30abd22e60d580bf2c1e1b040a388b92d4225f49df48d5a6f2165c457805b11a32d341b48b0a919b14d496248cb8b2e07dc45dd49b1016223626c85988fe7526c8af97d28b2f0d048a5949b019e4d54405807309b20f7c1eb859927c216444be81f308da19348af80072b86534c1e38597071a0bb4364929f0f760c3c43a816f0fe610aca1782288fe702f444647bb819e0e9a2cbc0cf0db219d425fc5df2bc90d068a5820b0b2e526c0679355101601cc26c83df07ae16649f0897d0f3a07cc3f9846d0c9a457c36595c329a61eec25f85030bb24a3437495b306820dac45d8369117f212432e89b6917727344e08c291351165e2cb86cb10121a0405585350765165e45785970f7522e657f8c41259631123f9d14b0fe620223ddc8b91175165e457805b2df2526cb3e880b07be) (ReplayFast.packedGroup 6 0x4d6c64694d4897b15a49ad445f81060bda02bd69f24ba015c796445d8d7a3ada120c7d304821fea20bc4171ef511566ea82831ba110de1b9843684a70d0c1294437ad8a210cacb85230a4247c20c8c77d03221dea1f5cfdb053a3e021f1c02b019d05269aa802c81230d8c1bf814901210ebe2dd88c8873f1abc45943858e4e3ca21bcce5b0fe10d662868fdc85c30c4c3f142c986aa19fa161c36d0e090a169d09330843308e410c4265823e399a108c20b0d59074e2b687a683971dcc04141b1841a1b840a841098aca1c8a082c5a50dcd036623e85048173139c05c40719cb63612035d3f500c900b6016804d06c600ac038806b01b228fc51e8a4109164b541e883af14910366035802d009a03641b18aed06c6117c57840d985aa0132035c36300562bbc1b1802d15da00ac1b1804d005a016c082807126f203f41bf806b091606c471a9161070a1d4c9db8d73213e10ac364880880e300b40268363005601c402d80d9020b290c51f8a3d0756122c9bb90d5016a5d8c08440d980e200b40268363005603640828aef0656141c38e804d00b600b41b1802b0362237c58e856929da0dbc16a8767256245320d8c0fd00d6122c71a90bd012e1d4c1328428820b0d8c1bf8b4d18b62ca41f1972313390366016804d06fe00ac06c810518b620dc1f141058eb2013206cc04d06c600ac0e54071805a01341b1802b03620364082807103971d64594407186c601c42b98b1a80e31dbc3c2837f00d615cc62d807108b904165218a3f147a291c1d584f7020a244206cc1b1009a03f41b1837f0056072c0fb81d3147e036451a41d3805a01341b1802b03a62c4456284d31651074e0e9804c81b30dc406c41d388f23f3a0e5c363036e074c59f8b411486141c19581ca83a706c4016836300560a140e98a3f147a08445244285805a0d8c1bf802b169a2ca41f18211ae46018a0e9c51f0099072e38e804d005615ec2b4876305c21df4374914d06d60d7445a8c8d0a9906c61b18af0805b0d940164109a86e1b92016d425260a01341b1802b1656042459b8479036200b41b790ca805b0dfc0ea802d1e5d06c61b18b3701fa0dfc832857482135094982804d01fa0dfc0d881f70aea493ca978109258506c694285352246016c29c8537284a07541ae410590622054418881b105620741d58559104a03fc41c404d86c601344d8406387561aaa026c04d06fe144c292859100c6016c3c285390a6e5ce2076c36306fe2cac5248b3702fa0356070819880c7018c3c2852506da0dfc28985910a7214dc96a836306ca2cdc070868b03960b243ed87ed058609dcb9c40638a4a3812026c36300560134031935501aa38140f5859909ba5fe4905810501da0d94bc1414987562cba088c5df0bb21b3a082d763286e518c1e285a30fb103b60f58fc881ab4d543fa878506c60dfc015930d0ad24c14b918a350b5e2b3c4698b75280654b4195871d21aa11cc56394ed00b61d9c839836d0efa09fcbaf4063809a0d8c1bf802b136e50c44df889b0e3a018c4cb832b01aa27042b4930513ea4d544f49723075642e4a76921f1372016c3b3877d019e0c5414240d586c6018c4cb832b0d0a44ba031c51525a216548e2817303ce27042b2836b0abe27a2026c0bb01aa01341b881c106c64d543fa8a43116e00ac51f878506fe018c2b4930527c253b4b918a3d09b20eac86a84731482016c3b393d10efa19ecb9c85492c25018e1b18a4301da2922026c71d06e25aec43996b70bfe0cac0b487c12ad20444031888b058a4d54953857706c61b5c33c981f112222543ee88c32efa4c741e7839f009a0fac0d8952311ba052458a40d583821e141b1837f137e1fd4523816901aa2c6c9829285169a14dc29c87572e72084402d8b3481ab0d8c9aa8c5b00562ca41b880d50fae1f7c308889724661ba41bf9243020a2d3206ac3630fea291c0b4837103821e141bf977d263a03540d481d3166a016cb9c853704e7151c128d2c50b21074e1b1845525450666361977c83231d7c38b411182d20dc4b5d87ee821b2e4c51180e1139504261b1837f169a0ca4573410586c64e2457c40f38a6e17c2076c49d06f100ae21b802b13620da421b802b097a27c206dc3652a1902ee1b189b0805700aca92407186c6036c0168b3514821d6459c402b81da00ac03882c5268202ec25e852906b229cc07988212a1e05f4a86845f151503ce076802b00e20b149a080bb0a520d6453980f306ca0da45818a3b08be2c3a079c36506d22bfa048cc3906c62c4a038c071224d00b606d8820805703f40c880f3097a02ec1ac940114e603b49a081b70056199c0cc80fd021a0244008802d26aa0f2a016d5170ace112ca46854702c60d7c1878ea70502219c263402b81e61984333940101760d6425e852914e603b49a087af044e06dc0cc80fd0ace1084353857b181657346818c15019229bc274879b0c3204141358a9d04de25a48a995c3226e00ac139810900590416a0080bb06b212f42948a7301da4d043d780f30cc2159c2bd866701fa0664064879b0c3206dcae684e914de305468180b5044e1084353948d2b8644dc08881051c6a1334016cdcd1c22386470a802d116504161138421020a156c08381d30eca426485782510b361cd4360455b9e363c6478b872d1e29074e0839607213904468a981d3020a)) (q (ReplayFast.packedGroup 6 0x42b203fd0351e1e0afc841400d84421d64b3885df0ce63bf4a1391df0722003406782eb00fe00ec06880a3014e4ec4b4e80291cae49f48c8846d0ea64d448ac84db27051d4e1c8927d00e628843a980cd00d61b8c187890a8ea701945ac890b0b7b0c3c0b6400d819e0bac03f803b01a2029c9d8969d0052477c2de800d25da1c243c58a2100e64644032863308da2d6460190eb0ea612ac86947599a0629d4067812d08f51d5e1bb83568443340c11080cf05e20abe72c8a748443088472c827484433bf40678e5707120e3c1758d0304420aba359cdf10506382a118c231051e1acc6f447539eaa09fc7a8473b9aea0a0c6b2413f8842046409f8b4706d23342396c34b23451c5e5518a588e0b1d8c44146879a8a0a7469a46378c6e126424b8687162d18de31b8493145a0da44dd46ef941603344da46eb87ee1532373d01705363b220ebd49b08c645040eb46e19a1e25ac4e646c387e2337c01387ac8d833e541448e6a8d7b05040b145f180023d1a2dccfbb054239b220fcbb929a90b7e16f9125083d08ae7db8f8b0b7217c4115967d1ef51ab669a829b19e51aae7bf829b1ca91a9e10294c48d0b3e641418f768cff3de414d8e728c6f28441b489b48b7718dc7db45b98b763eda09ec13d2c8a17c42dc8637854239aa2f8cfb71f1608dc6f0413d827a16e42ddcf8b04723f422dcc00105421a6c3758dae8b433ddc14e8fcc899f138c26f84a7099d166e26c84dd00c1165e85d829d2019157e2af828b053a3fd22afd07705064082294ced7051241da282c2831a6913a62ef92fa88bf24cc7cd8e73050659c47bc445988b23a8c150907a88b30a2c1448ede85a7141416981f5019d0b4e282855f08b2015c22f8529293e13a4169445f8abe0e2422f85991066136cbd5445f8666157c02b845e8a0b157c22c85970a0a0e3c14f44e98ce6442c1c684e88b2f15ccaee4577abb641a22b9c0570ce615a4b8f92408abf57942adc1cb019d14a604180ce88b30c9422c852900fe033a294c4592bc9148e73780c113811166192845903ea5b8c04144e989d2213222cc2c500ae1cbc3dd86731dfa148c0f6838d221614a42ff973d24422bdc22c864701ee033c26680cf0ab602f40618a131392576c0708f0e8ab70194035855b136e26b44dc9407113d156e2a98f368a531eec06780572bba5c7c02b87bb0ce60c9406785690af637f43be854329aa1bba290c6730c8a1482291c7bb00ae4dec3394521a51e176c33844e98ce6509c2ed97cf14490a8e88f879322be13843f040d7a936201a02bc2a300ae0e6c178802b019e035c27489310d9a0a7a274c0d70546015c1cd84e90d9a24c2274c2a300ae0e6c06b82f10056033ca1282ed0e5e24c4a3085d9251a568206bc2a300ae0e6c178802b019e0bb4a1286770e5e035c10284e90a42568206bc2a300ae0e6c178802b019e19dc397937b0a420e9a02bc2a300ae415c04140578ab6015c1518677284a00ac06b839706d614a47c385228a5314a4921452380e60c94397852306d228444e68a1b222a0cd44d44523917e270206bc55b00ae0a8c33b872f26f6157c32a86c92dd6035c4d689c306e6212206bc2a30cee157c366802b284a0ccc291937b019e015c1b480d713bd157e01582a3019e015c2af8313181a26c22afc2a30056033c14f4523a2ce0f14bb183c70b4653fc291455b8546265415195450712076c29c883281af28445138e6f0c123b3a02bc2a30ab603f4aa2838900ae209c5a1405781ae015a2adc335005603f406782a30ab6165c41984290a6e14e41c4835c8ab70a8ca1280fd0666025c01580cf064a03dc2ad855f0ae6154c05e8dae8ae703f407b8dca8abf03f40678069149a267c720455b81fa03dc04b940d017a36bc5268e408ab301bc0894529854619dc01583150e5e4decb8485210a4652dc14f45238dca1e2417880ce8a431cecb7a42a3805607d4067816f0546148418a95e48a4307d401580cf02de0a8c21495e506fe0ad43db943706660814189887d09a7191ca8242b58a1215941998636854705bc151839303da07d401582b500f622d43239177015e5b5c1a883f50cea22c424dc5d30dad0fd62b48b4527c10ad60fa802b019e05bc21442a383ea00ac06781ed164601ec36a92270c9a5b5c352416f85461b340fa802b019e0e9c0f9838f05464d5490895330d9a1b2c1c682ed03ea00ac06781ed28d20814b3e85d90262085cb6083f51d3e05bc15a8a0f05760a2472343f5842e00fc397928d2e120ad415d82a1218242dc2558f5a85773b047618e4b1d7a36e424d8ebe856b10ac3c18a7085470e3c1c682ed03ea00ac06781ed03e60dfc15a820b00f6134c8b3948d0f6e0a8cae095c3061a00fc1fb914106b50a8ea7980f700560a8ca2486ce8547459c22994f30b46178c13d8e7f05460fd4201887505763cca151cf5d0e6a0a8a269c2b509a60e3c0fa802b019e07cc3979355074e45dcae1973a8a0b16e4760829b202113a62f18ac92e124a3215ac4d3071e0e3417681f50056033c0f681f30e5e0dfc2749167291a1edc28285210e76177cb7a9293042e0c34b6082b48a433aa428fc28b1dc9141606782a10512267c8409167040e1b2450685df080620fc43a9069065a5982274c1f50056033caee44d385da07d401580cf040a131caee44cdabb63aa2263c5690af6) (q (ReplayFast.packedGroup 6 0x138418684e9049e097418c85450a86137c299835f094617f4364877d298906f60de830d05bd02ce05984ce85bf06f4250820f22de0c3c1fe42a58956344a0decda3037a150429984a1041e45bc16e84510a860c643c082a10942083c8b78d07054a303c1d58c04837b0b7416f94ab03790b7e2a085330942083c8b782dd08a208cc35885450a86150429982df05c60a8467781810d890b8e250820f22de28e4538938f0186341a16fc2a11a010b7601d82070a8a150c25384df09c60d7c16e8453014a168c00f8a7701a60182119c23304b20c1c01d82170b460b762a28543296e0d7a119c2590a8a150c1898307062a06f4a79835e837b1284107916f0379083e1199167041d08ce26f84d50466097412d840685a7029400f42338466083c25083cd039d08862508d750f3e0f3411042bd89be1354b9940718bb201c215bc5bf1b310ac68b582891ae90a963b88d12837b150c2998781037a0a946cf82b10542344a152c4a116820d9458241bd8a8614cc3c084a1037a0ac403982a48563367c1508cef0956341a152c4a106cd06f669781bd1a250a166ba82891a2908ce6d182971b110886144827f19f9083e26f84d5080206ceb3e83fe82df01cc54283631485052e12e87508203040401d869b029651c46ba85df1a3209fc69e8411056234e2080c16f0a0a04020b7c68702971a6c0008d448203340c6ba40b19a061cea034c29519fd003611080690162052c1c6800d03ea040433997171dfa05bc2ef83912bde48720b7c2d30c5621ea080c0b1044200340fa814b071a01a40b7887b2ac64eb2006c1010442052c1c780b100d20a240d9814f001a53d433982ed0d9a087c834907f20f240d411c87e4801b08840a5838d0162003403482892bba41b42ef82050db6093c84182bd206907962468499136d06ce0a58069001a0792080c14b016201a400681b306d204040f2c2f105d619cc10295dc82030404b4c8252836702c411081f52b49053e9098b25018226ea0a5c00d00d210a2058c069001a053c0d9800d00d210a400680690162053c110838f071a0bc4176814b040a19d410b8005000e079432286cd06ae0c3c6fe97d5036e56ecbe9810d1ca50796af794b4829f01a4110800d029e07861c68428829f052ca138069001a3aa477382b71d95052e2ef80b180d2003426640698442003432380b1038207b40f481e50296083c0f086730cea177c2e984bf071e0bb4a5a8dfd029e45dca5c843508ca01a473f853b1b710786058837503c20e4c0068333054a57920f0c221041e4944ba0814b01620dd40f281e903da1604006838f2c520784271823305ba0a12119d6291dfa08ca142c2ed054a45dc11ed5c30645083e05883750b02191c2ed86750eee58a444994d48297191c0a586750bbe088400683b90c8e052c33a85db0ba6177c11080b103d2003441d820f10f5052e11080b103d2191c006814b10f608f4afe86710ba6176caf2838f041d08f611080b103d2052c43d8375001a0a141c795b304790b762b694d4850b0dd40f281e903da16041c9949b2c521d8c17686cd274a0a94271820f0eee53aa0a5c375050902c60588573044207d40a5887b0c8e131c355867484a7148c7378b2a829702c40a585690af60034111cd1529a9052e05886470442003433a85df0bb61774b27807302960b74191414b8162191c33a85db0bba593c11081f32b8645da058c30905be191c2ef8675054a08840a581f924da56cc19f82ed0416094cba0800d016221ec171810113620304592843715890406066921281630d248bb80b1015607e475b8d171a2a201c3bb831f03260404111430985be08840a581f90c8e082c0068309071e1b2417696290d9a0e34a4d9177223e11b405786ad04a61d8c3858ee11d963a4476282432cc11c2e43d820f0eee0a6c37fcd651ace1532356c22103f2003433a85db0686083c086887b1ca50c2600695e4851f33f41478cf685bf08840a581f9001a57f4af286470ce65d0433885db0ba657f477e8221001a0e3cb148343041e21ec119d1b905be3b72107cdfd0536404c81787352051052e3238221001a083c2ef85d30bb61774356814b06125d0474095e5071e58a409785211bfa08cc201829b1806408a184c6470612083a356c647041e088400685df077220ea107c6711d0219d20a5c3091d025d0411085dd0bb6174c2ef800d0a425794b1482eb025e52e420182332482300c2b6820f02950c26006867305e212fa110c2210c8e0c2433a85df001a574a355c33710750afe43d82be86870d0c41d43098442191c18486710bb657f435686ab00520bdc93a46ab8612088432386710bba176cafe800d22ee5a64003801500e6058c35546ad86661c2c1ca43098442191c006827b0cca001c05880af0dfe0abc5e083090eea1ddc356854c86130884323827b015e1bfc0038665055e00343a983892a624904b4c83092bbe1aac03947538dfe0884323827b000e1994157800d0d111bfe110864704f602bc0588e81001a53641cd8395054a1b34263834906a2520c7b68bc1063a5a6456a8777019a484c679854c8d731ae45888495136d1ae6247848713690afe0868e40855f0ccc10b4221801a01fe4bb8e7a801b00340678129143204ac157839a801b033c3ac969d007659c49d882eb001a1bfca8286410dae095403f827f0d72) (ReplayFast.packedGroup 6 0x18e28985910a6e51049bc812d025e0b1405b801702fa018c18a816e80c70c9439293550a26447449b85910a6e510433c91cb06d614cc9bc81eb03ea1fd4119857f0be617d434c84f102ca0364031818700c9018e031826503920b7c1e882b1166505be9bc812d02dd061e1b1818703122a042448a7e830f30242448c3a82fb1c9428985910a6e51049bc812d016e005c11987510b0618e40b7c6e50c9a0b4206cc0b704660c5419e8745064a19e41b58513223a1ba40b7806506c605f451f8adb16220364590417d86c605f40c38a43165e036456f417d86c605f456c86570c49061e1d59233105620c4417881d1036221ca2c9405104105be289911d046605bc57f8b01161a2c24582930f160505be11980b70dd2144c88e816f030e312c44e8bbd055630fa0c3c233016e1ba4289911d02de061c6048bb7186e311c0a687c6830f08cc13693d51a8d05be032816f14c22a0453f8741150502de2898599275a14dca2086792d36061c8e5838906d623148ed85650a6a005c05b851304665f3c88e8c21050a0c94392812f03e2049c09681eb035a189c39c93bf0dca50dc1898e99079e0b7c171806505f62a04528953715050bee17d8c0910ba16ba17dc26d0e462de473c847721cd09b642e826d18a50b8e5608b01161228ec5818169081a038423b93f885bf072415882dd86c62b345938b3302d25d64070840d08c10ac61b1842b158a1d6c59041c986c60ac20d6c79d035a0d8c13281c9056310ac51f426586c610ac58841c986c607245738b2b2f061ccc03784891c5107261b1811300de10ac56d41ad835a2bfc5868a3b0ab22b5a0d6c065035a05bc5408a8b084a29fa0d6c189177630ec2ac8c64831321742d78b750b3e2d5a0c3c7252f96005c462969b0a2608ccbe7911d18420a140c3878923024a1418380f2830f23142f580172d36144c11997cf223a30841428725030e46042ec855d0e721bd20c3c513030e51f48e54187918a005c28982332f9e02dc88e8c211d1a02940d68627016a072c326969b050a59cc2f59355064a17fc1b583490d3e0dec3fa93790b220c8413294b10a6a153c0a3846b079e06241b1806503920ac4a95818705b90ac60b782b1147907261b181c915b50b765a08b150ab22b7a0c3c36309f6061c3e186112a0e2bb20c4c065031216bc5ba872314a22d5c2cf8ac0831306246048a811a522c020c4c2dd02d2171c57f8b0503122b5a16ec16f14fe0ac6244884a835b17ac39286f5035a1ce2142c72504c2099c30e86290ed212c43c48739102502deb4d88c5002e0a1405b82610c3a18a440982b1056f193432087888563005c46280b70c521bd4b4d8261050a5f3c119851307f648dc88e834918421e2205bc285016e231411985130ed2472ca20913923023a343c480a50692447487e8320850b5a6c462823304ce0a1429b82fb22890a168cf91ca816f5a6c46280170466189c31986f5233e1c9411988c50c4e186c00b855d0dea204c39c969b0a265f3c9a08c210f1202dc18380f3228902de46280172d36189c37a838b067a54ea00bc2330a26081c10580b72682045461086e50f12005c08bc12d2849045638497ce816f082c10382330a261de405b8789223a308200bc20b040e002c00b8c21022d02de28982330ef2045405b8947050a1c8400585a90e4a447461083c907f2238c2128950850b23dc1b18960822b16dc1058207002e16c42d48725066e04542428cb7109e1b9417593da84970d8ca1d940301c20242119c5130466083410580f30b2108ce392920f0d221a3416883af04962312031cb0316022c140318afe834b27fc1b189be82a745d41c792008273193436840b3894202cc039820f050a054c142823302720ac4358413989420a140d2812d0272083c8b785410a660adc1458d7508925be215bc285184a35dc09c80b304661284107916f1b2a36346cd8ce91a5a0fc40c08a90834b0a140d282b1861a0b720d2c2b70466069414281390166128415882ef2f0a17c40b742b7850a04e4250820f22de150426f853309aa11242c982b7056257146018d42856f04e40598543094214cc18c87811996368a158c233050a00ec09c80b3034a12840b791430be10a1610784a122de04e405985410a661144604820f094245bc216413981661284107916f0a82137c29981390d92323423482b108960adc17794f305090ade2508c0913d216fc0608d08856304e436684e109be15043648469191a177c05984a1041e45bc10384a50a6659c420882ef0bfa1e9415b413982720ac467282f88563177c05984a1041e45bc2a08533113a112c36d8efd0562344431c8d0d0d5e3422152c25d05e904e6059823309420a9409c8d8f09d20c6412e8da91b3a1cd460f42a58466083c27084d50ea21d3431c87092f1d04e61198a0d0d620b1432a80b30942083c8b78cc91a6233ac6cb82a5155a2aa454880650c060fbc09c42a59ac2363a0dec12d05f102ce6a581bd040e150c05986c9054a00ec09688c711050a960de85df01661b6c250820f22de1504299844a816706f40598007007645dc16f84a1041e45bc2a285431aea0d7c18782891a0e0a9467740b3846606f450682df0d62177c10385450a86137c27084d5042e097412785fd09460d741c685d1016604b40ff911d019d0b7e16f81bc816715142a080b285bf))))) (q (q (q (ReplayFast.packedGroup 6 0x1184b308579095d11862308bfd17e21a2c866459f9d760a8485a459d8ef615c22bcc77b17f6044c0378a6c85b30f9ca4d86210c5e1dec8b382f3089a02cc30a883522da14c419e8747060e15e41be929f0b2207ec2dc836d05b20b0a2bcc525036e5f8a1f3c6e51646081c2ec85790c2a18f41f383070b0705b41ab81b706f915e637282a5164515de1e0851fa1020a8475443e7964609748b388a1089a0f0421584fd18110f06144851e81c3038488b408187ce02020cac19503fd055e0ab83c08ae7402c81f822f21650f06af883c11bf237aa1e0c245078115868c3914e804738ec86c90f11dca41440658022849b0934878455d88421b0a13ecfa11f0209f47d7455b82560bca085c2470452042c293455980a601922aac1fb013207fa29dc4eb0e7a17844b9452d9ed23dac3548f668a53136ca364523853a408a282d68303ed04e609c8b2289e3176c266440b802a526c8a081b90a990b0620582c0899b191c33744c7ae5e0eb20b2c29b02c912fe9b5815088bb0d1422e44b1852a3b82256d097052a3b4a251c52905420a2c7504487a5c61dea242c25d1269076633186f90e120762232ce59072511865f7865d17f5115e12f967a886b0a546df4431852e0a846db442f8932124c377442d86ea0d5a040d471010101d6217852d019a01d4516442599e60a5469e4417a86e4d0c8b744138b3a0262206cd7504fe15521fec3fd04fe3c7478a84ab1ddd0ff67838f0d09563bb21fdcae7008a2f821fcc56b13210f462418adc851b02949dd42439c0e0a346dd40238b86008a0abd5f10486055a1e7c0b308610ee636980648407009c1f8804b0fce080a1ccc6690019054e0a9942486f704b431143678ffa12342d74345852a0a5c7724341809a270a011c3f10bd2008c307433f900617a411d880c864b07fc311431787e2438a149cda51b160a4c6b3430982d60192171c51b05c500ce1b18033150d0bee19e97052cfa0c8a171c3450815019e0339131006507c6103820b0f11072e0f881ca85bf5254155848713b10b7601a92ce856b1b649a686d484cb2ed41324055a2ce59f402a406d80da0d044cc89f506c601bc51b42b1961a4f645808b0f161627e4b7642af8076503a116c417053a3f5c7c58fc3045a3bea155cbc92a122f12148cdd1053a3782147c34709a215da142cf01020639ea136c9550e6109964d980c11601092e7708e91045e3a6a11ed02305363b72047cb4d06ca234202ac035012e023c28880548473359414e8da2845b041c1f78457045a2742119c6f71bf907d686182a11d8907c60f89047045a38920f8c2450ac107363a883170e91072e80a8fe7047637b20e4c62d082506b629a8f8883331b9c150829d1d09062669b8187814a4f6c191417d8a3622620bcc29b1a2905c601d817882df001c10b4165a0523fbc11d8df482af08e41268de4821b1fac3fb87e9100a0fc466f865b0521008e1f8885710b220143d58cdf0182008a03cc07902ae01e40b282b506264c0ca1b8315021a2214981855a82cb4c0c08681650ab63a320b2c07902af0e3c82b415580760aba086d303001901e68f084db00f24474006407980f21da41bb8165293e0a8c94f830f074d01e60aa91e109c215fc086876906ee5bac03c81570dca558cad1832282af1da4151915f0aca08f2086d3031cb605548f084db0e5613ac91d8017019e1da41bb96eb00f20594326827b2352526c15181df000e00542b285e50bb2058c23583ff2d961a7c04b805710f604340ab416586ee478426d95630b21055e4478dac82ab07d4b71414b9e620a2c785411581b20a2c83f40ed94aa266206cd4f9019743e439a90f0802f478c00b406384b2052a00bc23300c60be400b40b784d254d200bc063016e005c119851301b24eb429985370a72159c8e594410dfa1c341cc80ed0e4a15fc7468789014a15e41a48d0527aa032c87e831b0bea002419e8d6a81db1c9418783150ea2505c1af40d98a261c94b0580b704661c242424091851e0a5414d8d5480c7018c06c81cb0121036638780b681234f5400b80910a26164429b94410d3202dc34b82d08123144c119911d022a308403180b7002e1c9404892970a725f2c2d9801d067a1d442c182110b7a1e22048c76901220d8c2898233223a04546108063016e1ba406c85af14a22dfc5bc87231cf2103423b814d09f64e4c7b180b506323a3206cc36309620dac289911d016e1ba407680d91812417c54040ed8466019206cc1ab06c612c41b5872501b254840b487db121a208c96c40d9839a2a0a048c4b106d60454289911d046602440328a3b147e28d452487a3148102462898233223a04546108063016e1ba439293790b2214dc2a7944105c619e404880d90b5e2b340768ad081b300742d9867918421c940b480d902aa227459982dd09f65d641e787d70c2212b41d48e9907fe04a41088b2282ab03b4410817129c903b632b90ab21d211dc0aa40d986ca2caa048c93701b203b4048816f02ca055c593416f82aa425a0b2c16507a244cc16e41658f462c62048c24b2efa1f6c411816501220664b618b1882cb30b459340d9958e16bc5618acd15a24c3c39140638a264474119806325aa3082031d42b016e08cc392851326f216440fa8127025a14d429b85392882018c9df85b3003a03643a882112c6e1b9206cc33b05e9) (ReplayFast.packedGroup 6 0x46bc1698065080214721d7c2ab2b7e100c2d3851d06c631c416793fe86830c2c17c8a74867f0ce45554327825a2db20dec30b0f121b940de8b6c861719a439b42db882a4c9216bc0c72b8a137c416408d8a3202341ec839d08090b1e09695dc849b0d8c193416782ce257211dc145058d088eaee9177015e526c2b787630dfe0a6c68b822284331c445f04203804e0434229851e821b08140118313071e30340868ae320622b9a086c10d05423b846e0823b1d35043671d90f104764142011c1f500462da4150824d1c75009e113825d049e096416b81f50047008c01382a11c764364878905100961b0c0608202804f3b4c7728ee11b823a6c2e483f1004e012c2f487a88047008c1508ed31dc2370474d804b021a0862011ce3b0046060418c8f6885af00342ef842105ae13342b7821e85af0ef4839903504420cfc66f42659da60a248394221a0fe0a24770421f8166177c20f84cc83a7054c0d2c1a507de383413f8e1a838b054c0d283ed214a09fc83f41a5a12e09fc8394153a13e09fc83c40bb8056054c10f914b01764c14a1589f5034a0d8c0e941a58caa26dc44d89b90cfa211c16b89e882a700ac0e280bb805602ec0d2800d044226dc4df89c102a60cdc016870f0e1a19741e2943321b1088601580bb034a033c006822102a60cdc016870f0e1a0f141b48a2704a63b4a110c3691461069610f80170349087e4f08363068102ee05d821e83a700ac0e9421f80ae27820e9c9e1038b15a4006935a83830fa4336418588ba46ec39f41838b8a179c357824507e651120b4c3631621058663780cf01361812083c673093619d2080ce8d16461b5436c912b2cfa04d2019c033061503e6269802b29890376ae68c0b079e1a6ca67803b0dc643fc186830f04421032019c0dd0ed215fc07c8033020e07f40809809299e0be410f8d030261041e067856f0ed206dc4958bd925523a22019c30101f20374019836303fa0584132810702d20ce404693e905f209ac3d995fd053105a616d82f31cd1058606e81fd01f215fc2b782f9084a0be43d994d50531041e1b1858904ca39c207cc0dd06c631bc180826503fa0eba06ec85f006700cc06e81c1115e0c2a06ec36306022d82019c1ff12264ed41b182fb02c200cc54380dd0932123c0328c6f150103761b18033150e155c0d582fb017a0712019c2fb017a05840ff83630ed2037447580f90066051c0a68c5f0ada19f4956871507a503e627d850718be074c635403381ba0bec05e816101f2060c06e88eb03560bec05e816106c600cc62f867d200e019207cc8eb035602f41b180f900664aac62f8c490cfa1c5425c97c681f305a43e587cf01f249249d481070309037606e82fa87a746244eb85891ce10ebe637886482c307fc489816106d215d20b0c36302c20bec1b1836901ba31b217dc6f11361023e1ab84d3005613a404780510dae0b7e89588a6811f09d416f81fd1262023a16fc3572c520f4a146c4b7096a0a3213ac31904ea579216cc4a50f92082c323815084eb0c6413a40d18cd200ec06880a3073214c40679671040e199410786312a36022caef852f07620f641c842d3824204ac2cd42b78c8a191c32183a31ade33848bd42b19e82375c7d142ad9f321a1413f825d1f4d0aae811828320f10a4616f82ab13a612545e7421f83fa09f20c3c73723760e9a09ec2ef025635dc8b3840281a7034c39b413183fa1afa069c3a72376034c09882f30da904c61d391bb0daa0e9c05293db23760c8c13386ce81eb0da415840d3874e1cdc05295430e6e029409e80d305da46eca5b949b28c251ac0c3838f2286001401e8031108203d4098413d8e6e08b40c3838f07d5034e09e821f0f12034c116d1bb0da5087e746813d827a00b6016874a827b0cdc19d82f281a700b4317964501a604f40c4c12d07d5050e816829d21ed04f619b82f282630a4411685a081a718bcb2287890c2a188401687430daa0adc1d78210805b00b43179645064600e40a18e5b0c5a185431084f523a604c428691c30df613ac39e818b273e04f436580d30256087c4f1806105a504f63c482b7014a218c8db41318c5e00b4b2281310f12188418e830504221b52098c62f005a591419180390286396c30a86210d9604c4052801f2f36146c0c4812d1de504c663e84f50646396c098817d035a062cbe08fa48263050cbcd8322805b396c09882ad0c161884317813d05f60b64310862f042e00fc01642fb826218843178b231d1a085c01f8349063d04f609882ad0c4218bc09e86d514ee0b66372834925250ab6310862f0d962c8ca248e8c827b474c3bd81310c5a1854310862f0daa0bc41c6821f26f2444c16c813d055a044c53589df179a5edc5f0413d827a090216cc44d22ce0a7a156c2ad22ce494c19142ad94ca0b7c15641318c5a1854310862f02620e4c8e982f1043e0e9cb3e821722ce00fc45082fb089a0b64230842b14c911863bd8e3502262f4c4ef848b17990b661d39167007e11342158c091eba08a411b8e9b0542414215dc44d04a61b8415d8dad046e3912098c3a70c42396c098862f042e00fc22e802d87ce1854310862f106a459c8b685312cfa18b410580b305e65124226877b29360b6418f91d306920d4c17d854d005a14942b8402d889a45b42ce85130e9a1c4c230836322c600b4a0a44618ef6)) (q (ReplayFast.packedGroup 6 0x3e82013c08100ea0e340af814f05da19dc12e825b082e02cc2bd856701ae084c2bb8215258e443c35e802682bf020403a838d0cee105c176825b04ba00341018576829f02041c6937a80eb02040a780750af6159c214949b039e201a05ec0f9085101d60408377029e0dac103802506ea085422e8075046e099405e815f20962b420afc36915a6057c9dc866102fa2b3a05ec215004a081c05e836902be19840be82ff15f1057e2668428817b009405e8afb035603342ab824902be33648df91d1193102f601280bd086e2d4a05ec0bd085258a45cb4265804a05fa11bc333073602041ba81f880eb117432a8333073608540408375004a0ddc0a7836b040e07e42148351069e5314323817d136203bc03a89e881df10a4a4d84a10ad6153407782951a2d053e006845c82970d1475b40f78a9a1dd49634081ab66019407b814b0102012c11b821506660e4c5dc80b3004a0d5ca628395262a4a7c109820704ca152c3c882a303f2053c1d28ee485475a44a4b82cc84cb052c040804b046e0ccc1c98bb9016600941ab94c5262a4a7c1098215040e3eb4aa782790c9a0ecc1664237a53e0d5c3b482a281ef02040a5802500960d5ca62929f262a113a040c065046e03dc04080ce846f00ec10388830e0a1db48c640f79aee173c1c940818d36020439f80f7007651c4103888306ae052c12d8259072a07e411b9439061a50f211bc76905b6192207bc03b28e2081c43b4081840e00ec34d88830ed203dc04086a126de085402993a50822062c27684ef0bf903de01d820711061c143b687690d42014c12c839502960d5c07b81f9046e0994187915b0972066c03986ed07330da457c426584b6081c242853b203108de31b96dc8297081c2bd807900ca0ccc10a8213072a0e4c0f981ed0166097411b936f0d36533c06783572ac61c140dd9341061a0c3c963935500e645bc6e986a10a5a052c485423786660e4c12d825d072a07b4109826501ee5afc11b800d0aee02ac3f9426586660e4c12d825d04ca00342b39341043e0d5c186830f235a45bc013426586660e4c12d825d04c90b369ad82cd08e20f741ef818b0dd50b360cd865921ee09de1b4806a84cb01e42bb9497293620242c29355286e100c50384a3040709dc10142378ace447420a850928a108d6076814d0aa626c20aec20702b21a8481d911b02b9052e032806b029a03b40a586a91e69066e3708ff91e6d05fe4378af4808f065c99c818f0bf500960128763008e00341cc86630ade019421482cd01df36246c58fac808f1174012c2050426085412e825b004a4d6c3bd95df0632009a012c20504b60974b4c82ed04260ccc113804b0ec6081c006856f2482087c18c83570dc60ef41c68047004e3034a2d83e51f623d2c01286c080970c3c025877b248215bc006404b82fe012c57d8045184d012e183804b0aee0d241ca845d01de07e417591670856113404e40ef860e012c2bb8349072a1174187830d046a096c0cd916701de01cc293823704ca12ac15090f884cb0a8486c423785423da211ac029009615dc22e845302fe0c1c0fa823504a63b946e08e9b046e0e941768bb0846b0c34183943d009615dc1aa835308ba02cc5dc823522ce010c2f2825d293615342b58871079508d6226804b82fe0c342ef804b17720f8411a956307a508d61c6823480970c1c025417f84ca0c1c187804b036a0f841fc825d02fd0fe6183830f00960f8422981b507f259f40bfc36903ea05fc15080cb15f10fe6089836903ea05fc1509051046e2b521f0c5df298a191c176928c84cb0c1c132804b1772558c2bb85df07a70f4c2a483f9060e0e54187916707c2531c952956487f3112c00643e1860e0e54186820722ce010c1e594c707ee403cab243d38bbe0034ab180b306ba4b1c2a382ed22ce112a132c307061e012c0598bb9061a0e341a4834b069a15dc006918707f221fc039414f829e0114ad341b5861e0c1c186874b09ea1764b3e88a104ca459c10b80052cca012c1e080731eba08a40da8c0d072a2b541a4823709fa0a2474d41b585ee02cc8b38303040e0e341e2800d0d4e558c0da43c58d2a15dc2b8835329364f221e0c74b0d9a00b2132c30f060e1214025c393069210a2013c259049e0bb4113802704ee0a241e083bd04ca088474d8ec51cc2003402581810ab908ae000822a850f10c470b4025804a1efc14343af851642121a0c29710790b5e83c82891db90b4e1ce8c2e837b15bc1c881bd0e021df20dec39102ba4af20d8c7352109023623d95dd037a15bc920808d071657b2046c1bd0ade1cdc9208763178209a404687c90e5a2222046c7370cd6198c0de856f248209a40d88311041a1c04374969900e65d042e68763088a19a405a838d025a0d746058883035200c404695ab2682447426c82d3055621ac41480670d4201ac141902c85a756ec893408d83f2019415582f7011a56ec21782db0d422d648168283210509a618d8357071a09d2133c38f08f506f6c008a75068206f418582d30e42059c13395dd088a04ac09684032a4a23ac15582cf0926241c02288de84cf0b4c185801b00160d040de97272e52099c1348e5b2d9a1c540b195dd088a04b431a929485a70d040de866306162f042b787630efa19ecaee873b087e111416b80c7025604b48d182ab2d0654941fb83e1075e) (q (ReplayFast.packedGroup 6 0x4384054838d14e902a65e0800d011a111c05880a92b66557c2e082708153131c1b0405583f2570c1ba842d274a0c44ac74039801a0064681808d088e443c9d6935523825cea017c02f06825c52017c341215500867e78fd51f1e3f247ef8f81045e00bc1cf40058042003400c8039000a0bb4054883b099a5e3c0e3818b00aa5774223875518162f0487f822525ae09c202ac0a90042001401c82ed1076133400c95dd0072001402a8021001a0bb405480751076133400c84470c66019431b82b72aca0ab202ac021000a00e417680a91076133400c80550c66019431b82aa81e30064aee405585da5e3c0e3883b0316133400680190eaa5f1427395dd088e568c87f92d70f7900e6010800d000a00e431786670cc20154824873d2f89008600c80210f123a34052800518164b5c1354021800a0bb4054801900421cdc1d380a500ca4b5c930863680430014113872f00320aa42af80a50b2e0dfc96b914327b6008401e85cb0a464084718820081bb033c02340a9800a00643b180a9017b4af43dd40a9801a198c046856f0416490416084d509ae535203ac83b0cdd001600282f7000a00e600c803900ea024474696870726003441d80d70ade133203ac039003202949ed839306920c6a01cc01914e9001600c8005072600e435a834906960d343e487890852468c006403986360c7413a8e8d007218fa02ac39306ea07e41cd402784165772002c3c10dfa009c36686c9001a198441d801900aa20040a88d7129060874002800f0192577202ac02707820064106820b04d211ea023c019074d009e00c802723fa1eea013c019074e0064023802706ea02a408d915d075a0fec1b48ad4808f082cae686e4804f00641d3802700321e5c0528736804f0f0400c80271816087438783ad06c1009e8f186e529060904b30829f071a066200cc027040a459c0238019066e015403a80b3071a2ee422994a918f602f40da83e1262a4a7c22880dd039200b42f18319251a085ca24864f04f2069c002954f2aca03c428d81a302ea04341b489b10aa6045435c8af4822b39341508f2a821b0aec37082530522393206ec0550032009c63d80dc81b31d2c3a8872705a102f6013804700ea0e3402a8019066e081407c82f7005a0c3c94f93ac80eb009c03a85d9042e015400391770103591422e407580aa00640138075010253cc05e40818d4e0cdc3a585e3042e001c0408818817b0cdc09c874b1032178c0b740818c9a156203ac055004e5e1202ac02700320cdc0238c7b00aa01d4015800d1646020401640758032009c63d8055008e081410381b500ea10b41c681f916460d0c006866102f901560138019040a31ec023805503c201d202ac0550032009c102978f001a31ec19b8047268248d43a595ef071a02f203ac1b506ad015600c802718f615da00cc02722ce01d400c9671299e033c053931e803301d40139167291a01cc00c820501b201548b38b2309d2604c14040d9808e01d40f9802722ce523400c820501f20bdc06c40eda2ce043206cc07322ce036443e803f2b86085c2d1881881b308142f19709042e001c40c40758032011c03a804b01b2037601386a705ee117206cc1e106ad01d601396710d361cfc02ac02705ee006602a8047004e459c00c800d0bbe59c427495b5009601d494983d5071e01cc12382950a4d01d601380192ce2011ca7981e12bdd006602380270032178c69b8075164602061c695ee80eb009c00c85e3042e001c02a8d37040a0c3c0239167251a4504b84954f03f2438494f838d08b9006600c873f0d36117202bd16707160c4c94f887d098201ca00cc055008e009c8b38207071a015c01d80cf0032220a02bc047071a0e3c013916700964a4c18f807106ae168c229827b001e52ec0114055808e009c8b3948d03e600ac02b807310f6015400680cf00ea052c2938577071e0c342298071004501d6015800d22ce523410285e3061e5c2410b800710320e3413d8356808f01d4023802722ce0814ad0800d09d2020402580f3089649342a4835e81035684006948d00565084039981310fd01d601391670102523403a8313062a131203ac081004e53cc03a804707360bdc02b8f49291e01ec9bc82be81030204023839b004e08140a74081808e012c01394f322ce0c4c18a8081253e1304262408187120a6203ac027275e011e0138d370b4652dc02380271a6e178cb228c7b2ce201d4a45808081730364a7c8115075d02061158931175d01d61c4830706ad011e01396710769009e03a924b004e1a6c02380750e7d011e013800d088e020468184450bbe0e2c076837500ea081c0fc94cf21c2028c039815d008e02e4171851b0b7a1d32023c447088a438421f85df0302198467c94cf0146081c06e850f0a860d3430c8047226e0c7a0c0d18d0c8633e406e415d99e20c3c92040ed80ea009c01d808106ee15ec1998215073607cc0f6869b28e2533c06780a701464d542b393410056570c0398c1507960194101911d02ba13549be80f707fa03b46458f5d030208a2101c02700ea1a6c39f41158e6a045203ac081071a009c34d80cf00ea111c3114075804e01d45dc83ce80eb020401380cf299e06ec03a869b071a0bb43b6918d0c4501d6059856f26b61d8c5dc91a2804f02040138075004a057e1c6814f9cf60a841448fdb07c2) (ReplayFast.packedGroup 6 0x4d4c56a4025800a4adc246849302d1008e002851d00c90086002953e803b00141b883870ff254fa00dd5e5000a14c42f1842908ba1334323856f0eea073c7d6400d800a30343ea8aea801700143ae820d0016006c10381671ad21c2493e86dc800b011c0028055003a00940108023001a1174178838d00ca10e404e40298e1e00b2011c04700aa007402580230a8e1524661835e804700840238055003a00940118029298a057c2144029804619540108377008e015400e8025000a012c01482f10cc2014c1998429069e0d448bb80ef2b860c7c3748049008e00841bb836b00aa007401280cd15f617b457e40538046011c02a801d0096459ca7980f30895008e00e845d00aa007400282eb275d0086010804700aa00740259315253e001422594c722cd0086010800505e2014a010c0550042459c023801d00964a7c011839506260c549b484c48047011c02a801d00960014029835708a600848b3800d004a0e3c09780570bc64a34011870f085605fc0668aee804701548b3801d2e42008a02bc04700aa0074025807101d9014e010800d008e015400e804b072e0e4c18a80568043531c002401d80aa001400e97852376340c175802100a60ee2010c055003a029413d85a31a0600ecbc291bb2d3a055400282eb0736047c010967f008e478ca4d846d040e104c05a862f0c660194030807300d604ec57d865921c901ce066870f06b2051c2ab8005005201cc03a92590f0e162a03ac5571086211440e87cd037e0da42958b9508b62e2a039d7e9218a14043c3406180920012010d4b32dd6008403a401d800a00741bd873f003b007402a8207000a0034b388e59088e10fc22282eb073657a4030807325a601e437e808302b2019435d855104aa09fc1594083800a0bac006866110c61ffcab9869322a501e602a800d088e4b4c00296711cb211142ef803b0052400c18f940b09ea058c6128141258d01ce002800d003a01842108073179601e2039c005001a007421080732d3201e608c8075873230c2039c6e9008e001402a967105d639641cd800d088e0074030811f0132177c01d80b5040e00a403980751d021d8c33181bd02ba1c0403286e302a6086c16d81a905a61a8409d8551019a019c13f87171e3d01d60028047027d018600280552ce20bac0068445087e111c186830f13221194039834b069a103467c854c803b01543ab8005003a0bc418396d6803b0ddc02a803b040e0b9c72b876906ba15140029563105a0ddc002911f003a531c69b4055808e001400c82eb05e201541bb87692e824fec88f85f92ada136c27784eb0e5601d4a4f812b02420d74030854903720fdcae28795007a31fc2008c030abd01d600282f100ea1b941ae95630c82152471e4075800a0bc48af8d531a09015602a8075001a0234681822280eb001400c82f100ca0e9c0968b6d237605aa02ac005003201541ba81e92a9a0484071860122ee0a7a02ac00500320bc4175805500f204b409783a7001a108408c95dd0c8e133403a8fb32972055c5d74079800a0064178807916da0a7c8dd830880f30e54002801905e202c423d40559782001400c82f105d60cdc1c4838f07d63e046a58fbd08f65984bc7829b2a16340c7c6824a808f001403c80828043001421094b302310066494802e800b0014023838f003257940028047071e00640178d030041011e0238055000a0064344833305ed011e02a8019008e0bb434440478042011c8bb962900aa006434486c90d9a183433f80a91cfe02f673d8f811e023f7c0c18de281530cd40024047808e015601080191a060faa023c019053d00e63b18d03257a033a010c019000a099c53a40058032008439b803900aa526c010801901a6011c00283a7014a033ca5b93db22825c2418d84a1146615ac99340558042006402a8377030e447a02ac04700aa02a40108019074e02948dd93db25ae50f40a18c0b00ca526cb8c847104ee066a054c039004200640fc83ea80ab011c01c8005004200642c081b704720e9c05280cf27b64504a4d94b70a9a168c2b5968c808f008400c8763017900e601084bd0042006439b802101ba15ec0108019221e00ac2b38065007202948dd949b22824df40238055072a07b49ed8e8926aa0c6c03983530a9a02a4691829d1a3502a637082350cb234b202ac57b071a035c26a8592808f0e4c0e180d68073011c010c019001a00e4010910f005602a4078864709e2133413d8323077e570a010c039001a006411180550736043436686c905da0e540028039001a108400c95dd22ee0d241a8834f2906001c18d831d17820a34b7a84a50ac20082086c055072a00e400c95dd01630d24278831c80ab00e40068019015202c402a8647021a5e3c2788fb306460c7417b801904f6003c003822504e2064c4bd84b929a5043601c80a901620154b148647000a003400c866705da1b24366959304f604341d0823d022a0da44d783d115c1045610c89de821b003ca5d8e7f1e7a5e94b4640b180325792054c00d003200e411140a1853640a202ac0f100730064681847b0072340c00c8bc1000a00340468445087e111c02a96cd06460c6cb9d85db0e06128487084bb2aca136426d8b45258e1f441a683930de60bb436685fd1816087202ac0391a06003400c8445088e4f6c60580a1014601540c9818f032e)))) (q (q (ReplayFast.packedGroup 6 0x2261038a0d0dae190434981510cea081c3af85690cf61df203ec02b00c719d402bc57b0ad25352020c0e9013900ce1f1811d025216644668832804f1fd4177947b22bd003600282fa8003003433084450006009c000400d8006061436a40038002003401e80a3000600cc8b34003801a00f4001818901490036001945f0001000e00680030002152c29f85450a7200ac22285dd0cc21b343648fad0082459c12c824f14ee0bbc02b8063000a35c4071808f061e160a031c00501c6023c18c84c90aaa01fa02bd4a301b1010629f85450a9614e47d695dc801b081c1058063040e082c39b4003800a000c0068207041601f4372804100ad01f6006820b040e018e22295dc801b000c000854b001a177433081df2ecd0036000800d28bd015e19382f280830004051803d0066000a006c001014600f4001800d00670bbc064400d800a000c179812d22ce2db401e80030002152c29f85450a72450c06b944702560bbc1fb87932906519a001c001001a000c8b380330f1248a4ab74033800211143308027aade10a2006c1f1088a026a001c005001a1984346973f0002152c2a48653015e51042d1853f0a8a14e401581b7100e06e4071879909de009c8b7800303f60a6434d86d3013e173c1c18b60804f00147468131007a01dc1e5878f03f61afa006c0012ade10a4222873e800300cc0068001000a04542989186800300cc00680010111003601984410cc2177403e80010056003402b892900c6009c00282ef0e7a062ca2b804103fe180419d80d905920c6a020c04101e602dc0694063801a00040138005006600042ee800d125201f4177853d0a861104334802b2bba58a406b8355031602e460e80cd00c502e618e962b226d018e019800d0002015c49495dd2c521b2403e82ef005600140fe823d017a19fa02bc6cd0171003601985dd00fa0004015800d05de014402b86d70c3220d42144057800a0bbc16f8428801b001401985dd00fa0004015800d22de018c22b8259067207fc3d9835100ae304c4f040638c62081c334866110a6018c36b842922561dac38c806913de2e5c1658f1f0206427a034c0691bf9018e1038631049e29dc36480630315023e6fe8289046606c411040639ae24682006c033088210ec2ee807d000200ac1db809d0196003412e8a7700c652d4952800501c607fc4984063800a0c6425984c900c50036002802b013a032c29e8543011e0c64214962901ae03340fe800c811f081c04786190315023e002802b0cd2027406594190a7a150c2148355063e201c04740cb800a115c130833900c707fc7ea8de307e63f3a019c00100fa00cc177845c8067043403e80330c5e528ca05833b0db2018c38794a90a5245ba019c00500fa0434000918523f6117412e86cf0bca29dc12c80e30a6204541d481f5019615dc8af912b0c9a4ba42b5916f226e14a489480330d49032e6fe82a1019500ce00291fb0a62081c0158033084e00140718319061e25d41af835b03fa526c40385bb033a15ac57d82fd093a127c3db410d80020e9a044cced0876028203ec00500fa459c0008089293614c4050c3a70882461c0bc86fe81130004aee407da2ce0004aee80050002461403e82f30d921b342ee85430a7a14dc8bd820b22ee035c205800f000e062c1aa810d0112520c6b84089800a46142ee818b05e61b34334916701420f2c89b91a101120d1c18e40a1876e027429e854322ce011c071805d04961824050410d8e7a03cc0e6881101e64b24a2d91a1078602245ff817a81e7145c75a40d3a592468469d40b99252461203ed16700310006221844500fa00048b480b922ce034c096914116d902e6000844505de02e42f285d7045a1e22069d1410f1102e6222800100fa0bbc36c8619106a1cfa000c07d0a7a150c22284430056034c2f2916701e61a6c39f82591aee093c53b80b900021c3c930945c8003459c2f2803d021a1d3c325852922de3a3ca388000821b18bc19d83788173001407180b9063213241924001800a07fc00085632b9e3e2a079c0d30d36111439f80d32946459c22282591aee03cc05c80e281e7034c8b38259294601f418c86df061e12cc67894ae81a7111401e80a5a2861cda03ec005088a10f401e8443168a03cc26f84a7094204540e18c7d021a082c05280d305e6007ca2e807d2ac10436079810d022b1284107916e821b11140e1812d0d0d03ce002843d088614c42a640f18c5a145c384967f29da4b2415340ef800a0bca030c06108060272076c5350a8e1dfa074cfd51f9e0fb47e440d986760362071d519000a2fe205fc67b032102a69aa8005229600ac05880170602027407480bb01c602fc4a78c59188e314c054848b10421bb43d040bf800a00ac9c68bf3000a02ec01580bf17dd038e002914b0056005c07140e9800a02c4180809d10ce2d84002802b03562fbc00287f501d2053446083690c0a2a2a074c3ab09ee547a071c90317022ddc9f38b7916f602a42618b82817f02fc5d383ab102e209206ec005059d033600294a103b902c60028aea813b4a6404e40a98ad25bc49718160813b00145f6408381d20fda03cc36f05aa0e0203ac00505f101ce00281fe80d71d8c3714061953a3fdc1f9823080af001407e81ff11510156002826d091e2b2a029c00517e9012e0028bfa8093001417a4047800a) (q (ReplayFast.packedGroup 6 0x4da009c05b017600cc009804f00be00ac50c949b1d1a202c097888c80bf1e2409586e480b703f4009803307c60e9a027c05f00b64d540278013006600ac03091bb0d9602742da8ca90552001c1f983ed078e37bc14d8dba80c3013c02d8033002646ec746405f80b64d54009803300560f5c288974f2d5a3c9401e8e8c80b7013c105805f00f6018c02d809d08360f5c28891f52292161c182808480b7013c031809526aa4eb402d805f00f616543db80e3017600cc8a5802b01261c7405689f90dda549c030409580664d6a031c04f00be01ec05d935500b6082c8a5802b0a6a14e42b4846908da51ac26c84ed07be02ac04e806326f2076c1b580950f6e03d4056c0cb0236103c08a4095833e47540ad801e812702f4074840f1821018e29a946b013a15a42a7804f00be01ec05d935500b6004c019914b0056079c36786d50bfe024c031862f01dd024e06780fb0551018e3db80e30dda1edc071815f00c351fc45583ab0232053406b405f8066017c29a846d1f7e017c29a946b013a15a4941804f00b6452c015937901c603740b0818502ea0424488882f110e229202fc033009e004ca4d846908da13642c98127023e3a32027c01300661b943c4802b064e033a009c033005601842b2943700c6004c04e804f00be024c04a80ef04ba06fa04ac093058a017c05d804f0026027401580610aca15a429a80332296016c077807b10160cfc12e825909b213b427586cf0ea2119c3db93a506d603d4065811b1fd20452049c05f0176013c03180330a062c8c89586d480bf013c031803300be0bbc591943f0269017e03085350026018cb0985370066017c59186d90daa0ad42ec82110d1e144c082405f80c2011c3fa85352506013c009809d00c600ac2b294370ad200cc8a5805f0b1e049c236846b0d9613ac0df805b2892178c97980e30f6e024c0c8816f019607bc08a409382260da403780d280bf013c009809d00c600ac0308565286e00cc02f81330d9644ac0df404f80c214d4027846b07be024a027c04f012700d40098033015a02543fa8092815b098c12d86d88027018c01580610aca50dc29a803307ae14449df974f28d60ffc02780350d96098c2cc8b231aa20514009406387c600acb4e8061250614e429b914b01490186031802b02ee0394afd817700c6018401980ad05de049409391672d7e164c04e84d9037e4f448d4417780660184031802b055e05dc36741bf894611641f683f3048638aa0bbd12b0aed02b605686d2800b00140bb41b9800a160a0dac0050ab506c6002857881eb001407a4195800a0652098c005026106a600283e6834f00140e041a3800a0d9a0cdc0050549065e002850483270014147406d800a01b207dc00501f50646002950e831f0014268418b800a1a020c3c0051179061600285ae830700143fe4181800a16320bfc005086505f6002873082f700141614179800a42a20bac005170905be002857482d700144304169800a238a0b3c0051379058600293ec82bf0014b59415d800a14c20acc00503f9055e00281fa82ab00145fe4151800a24720a7c005188d052e0028bee829300146254147800a31220a1c00513ed05060028b02827f0014541413b800a2de209cc00517e104760028c54823700146274119800a2a0208ac005151504360028a6c81d3001454640d9800a2c1a06bc0051601034e0028a3a8197001458640bd800a2c3a05cc005158102de0028b60813f00141a34083800a0df2031c06100661b64002806101060bcc12d824f04e6081c10a82130b22202426c80b70b361a3c97a806302a1020e04f914b04e64a1404e80b300c24eb4019857b25060bbc041800701c6011c304845922be5302041c005040e085c2d18fad2e721524041409f84e602cc015857b007651ca030d3ad00564a140308251083a027c05d80b904c6097440f85028173176431d934d0bde11ba04fc06104a215242a3802b250a17649d6914b2506216c31d82ef04c604d4b4e80a480c300cc03086cb1066027c08f80ada2562c8a04fc0610b221454419802b0d261a3c2ec857b000a02b410381f703a2143a030c833013e01842bd807b03a2526c23484df0d05027e04f8061250a17649d68033164609749aa88330b2218ec28a9613095203b42ea800501760274019914b0056011c03697db022630440a48c4e813f018401582ae80c300cc03086d480fb129c2054061824e20ca019c00500c200cc363805f101207544c0406180c255b4ab180330d8e0052030c0330d8e164426c84690a92151c1ae80330ba6164426a84d927a201f2019c00500661b24404962900be049c2e895630b221a0426c81d108d2151c1ae405f8b3220cc26c8984806700cc36b80610a6a027c044805f26d9027e03085390a6600cc04f86d70d2619042ef807d02a20c140b64061800a01848a5837d10660184019802b2506075405d80cf0a05027e10482070111018636b86930c8200ac01996bf26aa5d8c05c809f0b221364ab6815125ea177c030409f8ad21b5cab180f9013d02e636b80b9060a0d5a05cc4a50b4a190403e40b78d2635c2052c0052e71022611f826f008d018e18286e2806700cc01580a50112029401580b70d921904214809100c502962ef80a5016f2024b1495dc814b177c04f40158c8e09ecb148007002a4dca04fc6c91251) (ReplayFast.packedGroup 6 0x15bc0258295047a0b5c84f85df08a658a436d9040809700fc15090e8807f15bc76e856d007e0274a3190d50096013415581531aee283418b8e34809b340c025d0e92dba0a74b4e9022808b04b40d0403f9dba00fc2b780192d3a054a01fc56f019e15b4000812b007e0f342018d770ba645ac155403f819e04ac096803f080635dc2d0403fa86e00f49ab855e806b3ab414b8ed0805b121404780e280533b346de8ed508060212013c11f16450076384877b0cd20074067801d004e605c0774027803a1dec214809b10aa1d2cc0b833d01e2009a00ec77b0002006401484290ef6197c33282070e7a21543a4851b26660072014d8172ce10076c0b86650cbe4a348bb801d28f6520c0444027812e03bc006804700e601b4902402184be59c200ec5d30c2a0b4439e84be802f019406e81a2801f06dc098400b919e4342004c3f307da38ac1458e06800b342414d83a2800300241b188d7000a00241b1800700021f14005800f05de011c19494ed058a121c5d486e90e020dac9b193510e364532007c4ff09f22cea000c009000e001400082ef001e020c1b182c5002e0fa400e8afc802f0db476d833d02f1003e0008e050013000405b8005000e47f405881ab29da00243e2800b0042052c0a887b7183613fc06192e3090e4d8c07696f10dd24d442fb861300ce136c27581ad04f2027408694a5047604e4200847507525202005c0e300164b8cb3f40098002020c058800723fa052c0aa80c306e63ef40968eca800f036c00480b0800b001c06d80070af60bbc0238001000a4de49d68513002e04bc09685330a6e14e4041805d001e02941ad802701f20c1c187802c804f066436681ca800b001c3fa857b05de011c000809f031e0014a1281170a224a1409785330a6e14e402e8027005209048b3840308021b2c27597ca80531b342949766804f011c04180a5001e167c36694f30ae5003e0bd800986d2012a002c7f505de063c04f80e3000e4d54023809d0c1200140958125004e599c0c9967d1e4100160718047013a18240c7809f000a01bc70e86cd0baa06c2003c0130fea00049aa802b05de011c07e937b27c24c1496a812f025a13cc04e9723013e063c90880090152001a004d305002600ac1b1804d0c0a020c1b694152161001e3db800702f6034c05c80d701aa0502003c007030a013c08c814f035601bc070400781860eac6dd8ecd00de11cc09f400581a60da408a4001801201441779167000e000409781eb03c604b400783150ef610ac0028aee801f003c1b1804500a5003e8b380592f4e02c401686e906ca00a4b3f8b412f06228c57a4009800e000409683a6800f0bbc0008047025a04bc366800729e6520c0b28706800f1b34000812f05de04b400391670806027411082d707e60ef2003c2c700030bbc00380090d921b34000800f036a04840238455006a091422f40359de23df415c8f6e801f000400386008003002400396291a060002004c00703120a7a003c2ef22ce014400396711aee5a7409e86a30139001e1778207008e001c092800f001200d407185772352027c436809d28c2182404980910542437c1f78e36806b002418a800f000e049401f805101660bbc8b397a7013a00d403881a9037d01c62c0949b100e075a01ad16d0a4a1672004c00f000e039c02880b305de459c1038581006a1b2c082800900e2149476d80292b420f142b8949b036e201c3c84071800e049401f819d001e0bbc02cc18f03e900d60038125001e03ac17791670212100c2d5809d060206fc67d86ce801f001c092805105de459c10386cd2c52177c201809d00b2003c01a8edb296a53d418781b702d900d601a804680b3011c7ac8034801f0c1c0078006806b038c304845e801f0c5417786cd0602177cb1486c9040e016404f83850371001e0038a0d0265001e10382ef026659ec01a85a3001e0254056800724e500fe177916709d20c34189803f0632085c03885a30212041c007c00f04f615da083d4dd007e0c4c2749167040e025405684dd09de058c170948d020d042609291a9080606fc04e4107834e07d2003c4ed09ba459c0d940018266049409585810d9a0bbc9c284dd09c613b40b995dd0c8e526c8bb8007015e118ca3d83510a9a0ffcba480012bbe19d2082c111042d040e84883f12131040609a96290851007e00f859b241103ee26f84a5073a101a07ac17f02fa11dc074c11d06c62cc2072cd030119032e00c969d0e7d02f629b8643072222b205dc0dd030902b60b9809481570a5c7a34095a9ba2202049c091016a459c14482a120e2435c50696290265024607791671dc204ac0968403013a024404983ef1f81024e0778ee1025a3f2a048c0ef1dc204ac0968dde810b0fc404e407b88525a1c04894d480c706040a3814309320522030c13b06c62b1a02fc1670916016e59383630291015e51f8363023100ce5cb80330206043c78f403385d23cba013c0270066340c09586d48067009c0199379284a4cac02b86d50d9e0bbca3d946104f5015e995942526f600ac3239177020e0bbca3d4033804e04bc36b967d0daa191c01581070122015a013c013005622d48dd8027025e00cc080917703761da41fa80f92bc9013e071824d065a0462019c0130c9a1a94013812f005622d4913827b037653d43b183f4804f46eca1280272256))) (q (ReplayFast.packedGroup 6 0x10c38a9182801703bc12e802704b60134014809d0542002a00ac01100260004077800504b638d43b1825d0cd258a4510802a800b004c0008011001200543b1801d000a1dfa00ec013000200e200ac30b019e575a009c0750026009400880450945004e012802d011a066c009802d004a023450680110806111416b4013813a00b4019801100ca005400981d92e26038a00bc3010131004e00a806500260274012802d011a011cb38860725ed0056012801f0059004e012802d011a2834331866b0066002403a8065025a004c12e91672fde49340c64013813a004400a80170c06010c8b3801d01c60964009402d805a00fc1098048807f00b42ef80b300125c5c77e8391006a283401f8a21005a177c02e8216807f085c12e8025002202741e48016806b00ec0ae9472805b009400882aa805700340268029013a03fc6e440278662437a012c02500121d8c681877e804b0024011821f00460044002d177015e1d8ca4d80090746001414d8d0b29a9005e00a80290512382200aced5051241d2009c0f30fe1004600a8013002200ac03a40118026004404e8015001a11fc24b8495001201943348003223203a2009c011013a005400680530022027400a800d08fe122c24b805f0026009a00ac01700460004016971f2e2e3bf4008809d00ca122423e8025004e5f3c8dc8014805b00d401180170002004404e800900ca00b4244847d004a174c2ee802725aa00fc94180e3025e02ea01fc4230d660fbc80d828320e100d601180170022027400485df005b000433886450db60194027848908fa009c2368469024e598a013c729029d005e00b802380124d6a00fc19b0119005e3b180110012009c00b85450a7e1524011952526aa04b4a288e9d0086007a011c03300020044004802d018e20b4011402d80223a74111801d8e2a45ba00bc0270066005c2be926325c2105425380b30f2a007474e401780020044013802307ea106400b949b2c6d009e004877c803f53540464017a2ee0232008c017004e0004024808b02ba00d4008801f011a0974201843b088a1794059800901ee00b200fc027000201240458017006a023412e840300221114127803309960f6c2cd812700fd004600b8035011a009c004871f00224614a2f96370f01004600b8035011a009c00080490116097416e824f0066048400f8011060601aa01ac017004e0004024808b02ba00cc004949b01be0eec01a84d509c6138426f82bd01f63bdc12b86470e3e133a01ac0170012526c06f83bb004e0004032804901160574019840b29aa21a438f844f2d06467409681af2292038c06e80610902060a019c20704160232013c01700ea03bc33480030c625384226840308324b5a00ec7750141005e9828033002e03bc067800d0012009c00e80e3009600d401f817d02d2120c590924f0812015c608832b00f100fe0068009018211e4247803f01d1012e01380cf001a00241b195a500aa00fe2be924f083601cc67994cb2b4100ce00b80ef019e00340049305004e00cc1b195a500aa345468b924f29aa01cc03f4033a60a005c0068033006b035c24780d88067005c982802701de033c00680090066030468a8d1729aa5a64aee9437009900ce00e80e302fa05a424192e31642304492780790656015a013c00d00c612441b1817d03ca016a00bc009250a0004032800901ea005c09393bf0a4203b200bc001004e012403280f5277e15242a3854107ae15f404593990266038c1d8801725761002013c00100ca03d40758049002e4e6407140098a6a15bc2b4803f00b20024000806501ea00949df923107ae049c0928017009206bc0714009806615b42b7804b286e00fc01380670012027403483ed006901a634e8295065d00262b7803f009615b4a1b8033004e002402c85350ad2019c14c8123277e03d436c806480cf00cc2b7803f009615b4a1b802700120164b4e812907690026201809d00ce5a740048878804f00cc2b6856f009650dc01f967d004e02740658067806a0fbc1438431086900d601a829505424252013c04b2cfa0164019856d0ade50dc01f85690a6a019ca8d921900ca038c07a946b277e48c48958027002d019e025803301010166019856d0ade012ca1b803f0ad200340678053013a1174026c0ef04b60162019c56d0ade012ca1b803f0ad214d43bb804d001a033c029809d006603bc02eca0d00b309742014033801a50dc21495fd00661b5ca35967d0c6213a408585be806710a4895803280a71254245817c809b012c2ef87770ade00fc2b48535009a013c21495fd003a038c02980592cfa097c03440598bbe013c08040538ad215bc025804d0a6a00fc2ef804f00a353cc214404f80021b6c03280f528d60092026c04b0bbe15b42b79437007e15a429a803b2d3a4ec402680d1013a00040d2967d03890136032942708da03d2025c03f0ad215bc29c8535009a012c3bb804f00a204b44944051abba5794b14800100ca03d49df8024809f033c0ac95dd2c5203341a48321032a0c72025c03f0ad215bc29a804b005d013600c803f0ad215bc29a804d009e000403280f5004a51ac9df86db24420494ae38402809f003406795dd2c520a12026c03f0ad215bc29a804b8f76000403280f5004a51ac9df96cf024216d2012c09d004a12240be402d84b200b201fc03f016a) (q (ReplayFast.packedGroup 5 0x3c06480a303b203dc071806505ca33fa007d67d041e35d404e827f0a8a150c6bd8d7d07da1ada002c00926b6003c00280030012033c21f911d1066062ca4984d5032d003e00280110006003c07280ce801f1d8c0088003000200240e187890526004c328800f0a99004e00880010f120a4c0e180092995001600880010009004600180150d3600540088009002657f49ad4013802200040048012802b000421480152ce200ec10380030002085439f80cf088a198c0de81d30b5a027400b84028023004401140198006033a008c6690006033c0ae800a8007000400480230006004404d801b003e008c000801100a2006200dc011000210a400e80010022008c00495fd0027006c920401180460044537809d002604a40008d0303a5007e32f8619017d007600089290045004601180030022186c30f86172ce20394b5740118046000c2e98011006606f2008c0010046000c2e9801f003a0574008401f841e0b62008c001003e004200ec0230006174c0008391040e0062008c00928e5000e0118013000604a40088a6f088a0f3401e85dd0a5e00dc27283d923be142c00480bd28e50046009800302520004008827f08060274011801d004a009c1f78d0320e9009e6819070804b04a413f87b8803b04a413f8403013a00741f683f31a06381a00ec1291a063822008c403013a004400e81031c2500761f683f31c21004620180270139000e0008003000b002403d80228007008c2ef80030022008c00081008007000c2bd8023000200242c884d50009000e00180230026055c2c0800a8007027401185df000249b4001916f004a12b41f8801c804f426470a83ef2125009625890a4803b386c14a8dc0802f17641ce8216802b000439f4013800200541da80150026005c000969d0d7d005e00a8001005e009400b944b0e120c5418c819d003a02ac1584025802a00040178013018a07c40b88077076a0574004807c802b004c01280c522ee00940098445002a000404696712cfa022c0e2809c804b004c00a803126ae00942ef967101160004b3e80212c4e0102012c00114e900560098d030029007e01d8018802b004c00a8a6f013a00040e9401d830e0d8c0b540158026000400a8445007a49ba00ac0131a06100c0098001002a1d843af8a75040e0e74b3840158806174c0098009002a081cb38801d0c3e06f200ec20f00690056000827c8027000414c8001001205743d9842529a90046045967a8017000400481cf000b53542144003810e59ea000c00900260004002800b019e533c3348003014e1122005c01105ae004c3b1949b000a00040088009002a1e0477585e30016) (ReplayFast.packedGroup 1 0x7004605740058d03000a00c4001800d0002002400c80330cd202343358445087e59f4b38802102ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36557 : (runProg 6 (evenMask 217) (s36557,get4 s36557 0) p36557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h78 h87 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36557 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7428 u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4866,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1885 u104 104),(R (R Z5676 u27 27) u91 91),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2633,(R (R Z6805 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨Z179,Z3873,(R (R Z7629 u64 64) u128 128),Z179⟩,⟨(R u22 Z1098 22),Z5013,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2057,Z5794,Z2057,Z2057⟩,⟨Z2801,Z6934,Z2801,Z2801⟩⟩,⟨⟨Z356,(R (R Z4208 u27 27) u91 91),Z356,Z356⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5149 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2249 43),Z6062,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2979 90),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z579,Z4680,Z579,Z579⟩,⟨(R u30 Z1626 30),Z5274,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6476,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3683,(R Z7475 u104 104),Z35⟩,⟨(R Z985 u87 87),Z4885,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1943,(R (R Z5696 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2665,(R (R Z6847 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4001 u27 27) u91 91),Z7678,(R u65 Z221 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z5035,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5819,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2837 u87 87),(R Z6965 u104 104),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z382,(R (R Z4476 u27 27) u91 91),Z382,Z382⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5165 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2300 45),Z6140,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3016 43),Z7132,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z614,Z4744,Z614,Z614⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5311,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7526,(R u65 Z70 65)⟩,⟨Z1003,(R Z4914 u78 78),Z1003,Z1003⟩,⟨Z1986,Z5758,Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R Z6885 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4082,Z7764,(R u22 Z263 22)⟩,⟨(R u23 Z1168 23),(R Z5063 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2206,Z5849,Z2206,Z2206⟩,⟨(R Z2864 u64 64),Z6997,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4509 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1457,(R Z5181 u78 78),Z1457,Z1457⟩,⟨(R u109 Z2322 109),(R Z6262 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R Z7176 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z724,(R Z4766 u78 78),Z724,Z724⟩,⟨Z1775,Z5380,Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R Z7378 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3828,(R (R Z7577 u64 64) u128 128),Z139⟩,⟨Z1030,Z4942,Z1030,Z1030⟩,⟨Z2021,Z5775,Z2021,Z2021⟩,⟨Z2763,(R (R Z6916 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u23 Z320 23),(R Z4156 u78 78),(R Z7834 u104 104),(R u23 Z320 23)⟩,⟨(R u22 Z1215 22),(R Z5083 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2233 107),Z5972,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4582,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1518 93),(R (R Z5248 u27 27) u91 91),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2338 45),Z6336,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3139 109),(R (R Z7277 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z776,(R (R Z4839 u27 27) u91 91),Z776,Z776⟩,⟨(R u107 Z1830 107),Z5410,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R Z6775 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7433 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4870,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1889 u104 104),(R (R Z5681 u27 27) u91 91),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2648,(R Z6812 u104 104),Z2648,Z2648⟩⟩,⟨⟨Z185,Z3878,Z7647,Z185⟩,⟨(R u30 (R u22 Z1103 22) 30),Z5018,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2061,Z5802,Z2061,Z2061⟩,⟨(R u23 Z2806 23),(R Z6940 u104 104),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z363,Z4220,Z363,Z363⟩,⟨(R u90 Z1336 90),(R Z5153 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2269 107),(R Z6078 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2985 90),(R Z7101 u104 104),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z589,Z4700,Z589,Z589⟩,⟨Z1656,Z5281,Z1656,Z1656⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6490 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7315 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R (R Z7482 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z990,Z4894,Z990,Z990⟩,⟨Z1956,(R (R Z5701 u27 27) u91 91),Z1956,Z1956⟩,⟨Z2669,(R Z6863 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z231 65),Z4012,Z7683,(R u65 Z231 65)⟩,⟨(R u23 Z1155 23),Z5042,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2155,Z5832,Z2155,Z2155⟩,⟨Z2841,(R (R Z6970 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z390,(R (R Z4489 u27 27) u91 91),Z390,Z390⟩,⟨Z1431,(R Z5169 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2309 45),(R Z6170 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),(R Z7158 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,Z4749,Z618,Z618⟩,⟨Z1731,(R (R Z5357 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7338 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R Z7552 u104 104),(R u1 Z89 1)⟩,⟨Z1007,(R Z4919 u78 78),Z1007,Z1007⟩,⟨(R Z1990 u104 104),Z5763,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2718 113),Z6889,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4100,(R (R Z7802 u64 64) u128 128),(R (R Z294 u78 78) u86 86)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R Z5067 u78 78),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u43 Z2214 43),Z5854,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,Z7012,Z2870,Z2870⟩⟩,⟨⟨Z463,Z4556,Z463,Z463⟩,⟨(R u93 Z1503 93),(R Z5186 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2326 109),(R Z6284 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),(R Z7186 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4776,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,Z5385,Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z6742 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3439,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3842,(R (R Z7596 u64 64) u128 128),Z158⟩,⟨Z1034,Z4949,Z1034,Z1034⟩,⟨(R Z2043 u104 104),Z5779,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2774,(R Z6920 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z333,(R Z4168 u78 78),(R (R (R Z7839 u64 64) u104 104) u128 128),Z333⟩,⟨Z1221,(R Z5087 u78 78),Z1221,Z1221⟩,⟨(R u107 Z2237 107),Z6014,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R (R Z7036 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z519 43),Z4596,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R u22 Z1539 22) 30),(R (R Z5252 u27 27) u91 91),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u109 Z2358 109),Z6384,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7289 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z811,(R (R Z4843 u27 27) u91 91),Z811,Z811⟩,⟨Z1841,Z5415,Z1841,Z1841⟩,⟨(R u49 Z2579 49),Z6781,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,(R Z7405 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,Z7449,(R u65 Z25 65)⟩,⟨(R Z907 u26 26),Z4874,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u45 Z1899 45),(R (R Z5686 u27 27) u91 91),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2653,Z6822,Z2653,Z2653⟩⟩,⟨⟨Z189,Z3883,(R Z7667 u104 104),Z189⟩,⟨(R u22 Z1107 22),Z5023,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2065,Z5808,Z2065,Z2065⟩,⟨Z2818,(R (R Z6945 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z372,Z4246,Z372,Z372⟩,⟨(R u90 Z1343 90),(R Z5157 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2273 107),Z6090,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2989,Z7108,Z2989,Z2989⟩⟩,⟨⟨Z596,Z4720,Z596,Z596⟩,⟨(R Z1672 u94 94),Z5291,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6568 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3258 u128 128),(R Z7320 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,Z7489,(R u65 Z62 65)⟩,⟨Z994,Z4901,Z994,Z994⟩,⟨Z1965,(R (R Z5705 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2673,(R Z6870 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z4036,(R Z7742 u104 104),(R u65 Z239 65)⟩,⟨(R u23 Z1160 23),Z5046,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2178,Z5836,Z2178,Z2178⟩,⟨Z2847,Z6977,Z2847,Z2847⟩⟩,⟨⟨Z400,(R (R Z4497 u27 27) u91 91),Z400,Z400⟩,⟨(R Z1439 u26 26),(R Z5173 u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2313 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3056,Z7163,Z3056,Z3056⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1754,(R (R Z5361 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6716,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R (R Z7563 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1017,Z4927,Z1017,Z1017⟩,⟨Z1994,Z5767,Z1994,Z1994⟩,⟨(R u113 Z2726 113),Z6898,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4120,(R Z7819 u104 104),(R (R Z298 u78 78) u86 86)⟩,⟨(R u23 Z1207 23),(R Z5071 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2224 43),Z5866,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),Z7018,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z480 u26 26),Z4566,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 Z1507 93),(R Z5190 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2330 45),Z6298,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3103 u128 128),(R Z7221 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z752,Z4790,Z752,Z752⟩,⟨(R u43 Z1789 43),Z5393,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z6764 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,(R Z7388 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z164,Z3854,Z7613,Z164⟩,⟨Z1039,(R (R Z4994 u27 27) u91 91),Z1039,Z1039⟩,⟨Z2048,Z5783,Z2048,Z2048⟩,⟨(R Z2783 u86 86),(R (R Z6926 u16 16) u104 104),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4176 u78 78),(R (R Z7845 u64 64) u128 128),(R Z347 u87 87)⟩,⟨Z1247,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1247,Z1247⟩,⟨(R u107 Z2241 107),Z6036,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,(R Z7053 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z542 107),Z4620,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R (R Z5256 u27 27) u91 91),Z1582,Z1582⟩,⟨(R Z2381 u78 78),(R Z6428 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u30 Z3176 30),(R Z7295 u16 16),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z821,(R (R Z4847 u27 27) u91 91),Z821,Z821⟩,⟨Z1853,(R (R Z5665 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z6788,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3581,Z7411,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7468 u104 104),(R u65 Z30 65)⟩,⟨(R Z960 u27 27),Z4880,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1925 109),(R (R Z5692 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2661,Z6826,Z2661,Z2661⟩⟩,⟨⟨Z193,Z3976,(R Z7673 u104 104),Z193⟩,⟨(R u22 Z1111 22),Z5027,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2069,Z5814,Z2069,Z2069⟩,⟨Z2830,Z6956,Z2830,Z2830⟩⟩,⟨⟨(R Z378 u16 16),Z4308,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1353 90),(R Z5161 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2277 107),(R Z6106 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2993,Z7113,Z2993,Z2993⟩⟩,⟨⟨Z608,(R (R Z4739 u27 27) u91 91),Z608,Z608⟩,⟨(R Z1676 u128 128),Z5301,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R (R Z6670 u64 64) u104 104) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3263,(R (R Z7326 u16 16) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7506 u104 104),(R u65 Z66 65)⟩,⟨Z998,(R (R (R Z4909 u27 27) u78 78) u91 91),Z998,Z998⟩,⟨Z1969,Z5754,Z1969,Z1969⟩,⟨Z2677,(R (R Z6877 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u22 Z255 22),(R Z4052 u78 78),(R (R Z7753 u64 64) u128 128),(R u22 Z255 22)⟩,⟨(R u23 Z1164 23),Z5054,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2202,Z5843,Z2202,Z2202⟩,⟨Z2856,(R (R Z6991 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4504 u27 27) u91 91),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u90 Z1453 90),(R Z5177 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2317 109),(R Z6238 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3074 u64 64),(R (R Z7172 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4761 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1769,Z5375,Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6721,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7572 u104 104),(R u65 Z126 65)⟩,⟨Z1026,Z4932,Z1026,Z1026⟩,⟨Z2015,Z5771,Z2015,Z2015⟩,⟨(R u22 Z2749 22),Z6905,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z309,(R (R (R Z4144 u27 27) u78 78) u91 91),(R (R Z7829 u64 64) u128 128),Z309⟩,⟨(R u23 Z1211 23),(R Z5079 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2228 107),Z5872,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7024 u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u90 Z495 90),Z4574,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5199,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 Z2334 45),(R Z6326 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3117 45),(R (R Z7237 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z772,Z4794,Z772,Z772⟩,⟨(R u107 Z1818 107),Z5401,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z6769 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R Z7393 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z175,Z3861,(R (R (R Z7622 u64 64) u104 104) u128 128),Z175⟩,⟨(R u93 Z1088 93),(R (R Z4999 u27 27) u91 91),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2053,Z5788,Z2053,Z2053⟩,⟨Z2787,(R Z6930 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u87 87),(R Z4184 u78 78),(R (R Z7851 u64 64) u128 128),(R Z351 u87 87)⟩,⟨(R (R Z1251 u86 86) u87 87),(R (R (R Z5135 u27 27) u78 78) u91 91),(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u43 Z2245 43),Z6044,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,(R Z7063 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z556 107),Z4636,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,Z5270,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6454,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3205 u128 128),(R Z7302 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z825 u78 78),Z4861,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1862,(R (R Z5669 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z6796,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,Z7419,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7429,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4867,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1886 u104 104),(R (R Z5677 u27 27) u91 91),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2645,Z6806,Z2645,Z2645⟩⟩,⟨⟨Z181,Z3874,(R (R Z7631 u64 64) u128 128),Z181⟩,⟨(R u30 (R u22 Z1100 22) 30),Z5014,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2058,Z5796,Z2058,Z2058⟩,⟨(R u23 Z2802 23),Z6936,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z357,Z4214,Z357,Z357⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5150 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u43 Z2250 43),Z6070,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2982 90),Z7070,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z586 u16 16),Z4688,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1627 30),Z5275,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2435,Z6478,Z2435,Z2435⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7307 u16 16),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u1 Z36 1)⟩,⟨(R Z986 u91 91),Z4886,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1949,(R (R Z5697 u27 27) u91 91),Z1949,Z1949⟩,⟨Z2666,(R Z6857 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4003 u27 27) u91 91),Z7679,(R u65 Z225 65)⟩,⟨(R u23 Z1149 23),Z5037,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5821,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2838 u87 87),Z6966,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z384,(R (R Z4480 u27 27) u91 91),Z384,Z384⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5166 u78 78),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 Z2301 45),Z6154,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R Z7146 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z615,Z4745,Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5312,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7333 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,Z7527,(R u65 Z71 65)⟩,⟨Z1004,(R Z4915 u78 78),Z1004,Z1004⟩,⟨Z1987,Z5759,Z1987,Z1987⟩,⟨(R u113 Z2712 113),Z6886,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4084,(R (R Z7765 u64 64) u128 128),(R u22 Z267 22)⟩,⟨(R u23 Z1172 23),(R Z5064 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2210 43),Z5851,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2865 u64 64),Z6998,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4511 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1458,(R Z5182 u78 78),Z1458,Z1458⟩,⟨(R u109 Z2323 109),(R (R Z6270 u16 16) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,(R Z7181 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z736,(R Z4767 u78 78),Z736,Z736⟩,⟨Z1777,Z5381,Z1777,Z1777⟩,⟨(R u49 Z2525 49),Z6733,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,(R Z7379 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R (R Z7587 u64 64) u128 128),Z141⟩,⟨Z1031,Z4943,Z1031,Z1031⟩,⟨Z2022,Z5776,Z2022,Z2022⟩,⟨Z2768,(R Z6917 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z328,(R Z4158 u78 78),(R (R (R Z7836 u64 64) u104 104) u128 128),Z328⟩,⟨(R u22 Z1216 22),(R Z5084 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2234 107),Z5976,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2930 113),Z7032,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4584,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R (R Z5249 u27 27) u91 91),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u45 Z2339 45),Z6340,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7279 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z808,(R (R Z4840 u27 27) u91 91),Z808,Z808⟩,⟨Z1833,Z5411,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,Z7399,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7445,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4871,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R (R Z5683 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2650,Z6813,Z2650,Z2650⟩⟩,⟨⟨Z186,Z3880,Z7648,Z186⟩,⟨(R u30 (R u22 Z1104 22) 30),Z5019,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z2062,Z5803,Z2062,Z2062⟩,⟨(R u23 Z2807 23),Z6941,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z365,Z4224,Z365,Z365⟩,⟨(R u90 Z1337 90),(R Z5154 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2270 107),(R Z6080 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,Z7102,Z2986,Z2986⟩⟩,⟨⟨(R Z590 u16 16),Z4704,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1657,Z5283,Z1657,Z1657⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6492 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7316 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R (R Z7485 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z991,Z4895,Z991,Z991⟩,⟨Z1959,(R (R Z5702 u27 27) u91 91),Z1959,Z1959⟩,⟨Z2670,Z6865,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z4016,(R (R Z7684 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u23 Z1156 23),Z5043,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2175,Z5833,Z2175,Z2175⟩,⟨Z2843,Z6972,Z2843,Z2843⟩⟩,⟨⟨Z391,(R (R Z4491 u27 27) u91 91),Z391,Z391⟩,⟨Z1432,(R Z5170 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2310 45),Z6186,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R Z7159 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4750,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R (R Z5358 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7339 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R (R Z7556 u64 64) u104 104) u128 128),(R u1 Z91 1)⟩,⟨Z1008,(R Z4920 u78 78),Z1008,Z1008⟩,⟨(R Z1991 u104 104),Z5764,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2719 113),Z6891,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4104,(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z295 u78 78)⟩,⟨(R u23 (R u22 Z1204 22) 23),(R Z5068 u78 78),(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨(R u43 Z2221 43),Z5858,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2873,(R (R Z7015 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z466,Z4558,Z466,Z466⟩,⟨(R u93 Z1504 93),(R Z5187 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2327 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3100 u128 128),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4781,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,Z5387,Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,(R (R Z7383 u16 16) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z159,Z3843,Z7608,Z159⟩,⟨Z1036,Z4950,Z1036,Z1036⟩,⟨(R Z2044 u104 104),Z5780,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2777,(R Z6922 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z335,(R Z4170 u78 78),(R Z7840 u104 104),Z335⟩,⟨Z1244,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1244,Z1244⟩,⟨(R u107 Z2238 107),(R (R Z6026 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2949,(R Z7037 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u43 Z521 43),Z4600,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1572,(R (R Z5253 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z6392,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7291 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z812,(R (R Z4844 u27 27) u91 91),Z812,Z812⟩,⟨Z1847,Z5416,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6783,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,Z7406,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R (R Z7452 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u90 Z923 90),Z4876,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u45 Z1905 45),(R (R Z5687 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2654,(R Z6823 u104 104),Z2654,Z2654⟩⟩,⟨⟨Z190,Z3884,Z7668,Z190⟩,⟨(R u22 Z1108 22),Z5024,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2066,Z5809,Z2066,Z2066⟩,⟨Z2819,Z6947,Z2819,Z2819⟩⟩,⟨⟨(R Z374 u16 16),Z4248,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1347 90),(R Z5158 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2274 107),Z6094,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2990 90),Z7110,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z602,Z4724,Z602,Z602⟩,⟨(R (R Z1673 u94 94) u128 128),Z5295,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2483 u104 104),(R (R Z6628 u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R Z3260 u128 128),(R Z7321 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,Z7496,(R u65 Z63 65)⟩,⟨Z995,Z4902,Z995,Z995⟩,⟨Z1966,(R (R Z5706 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2674,(R Z6872 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z244,Z4044,Z7743,Z244⟩,⟨(R u23 Z1161 23),Z5048,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2195,Z5837,Z2195,Z2195⟩,⟨Z2850,Z6978,Z2850,Z2850⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4498 u27 27) u91 91),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1450 90),(R Z5174 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2314 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3061,(R (R Z7166 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u109 Z657 109),(R Z4758 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,(R (R Z5362 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6717,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3394,(R Z7354 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R (R Z7566 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1018,Z4928,Z1018,Z1018⟩,⟨(R Z1995 u104 104),Z5768,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2731,(R (R Z6900 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4122 u78 78),(R Z7820 u104 104),(R (R Z299 u78 78) u86 86)⟩,⟨(R u23 Z1208 23),(R Z5072 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2225 43),Z5869,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u104 104),(R (R Z7021 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z483 u26 26),Z4568,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1509 93),(R Z5192 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2331 45),Z6300,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3104 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z756,Z4791,Z756,Z756⟩,⟨(R u43 Z1801 43),Z5395,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),(R Z6765 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R Z7389 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z165,Z3858,(R (R Z7617 u64 64) u128 128),Z165⟩,⟨Z1040,(R (R Z4996 u27 27) u91 91),Z1040,Z1040⟩,⟨Z2050,Z5784,Z2050,Z2050⟩,⟨(R Z2784 u86 86),(R Z6927 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z348,(R Z4178 u78 78),(R (R Z7847 u64 64) u128 128),Z348⟩,⟨(R (R Z1248 u86 86) u87 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨Z2242,(R Z6038 u16 16),Z2242,Z2242⟩,⟨(R Z2968 u26 26),(R Z7054 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z545 107),Z4624,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u23 Z1592 23),(R (R Z5257 u27 27) u91 91),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6434,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3179 u64 64),(R Z7297 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z822,(R (R Z4848 u27 27) u91 91),Z822,Z822⟩,⟨Z1856,(R (R Z5666 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6789,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3582,Z7413,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3675,Z7469,(R u65 Z31 65)⟩,⟨Z972,Z4881,Z972,Z972⟩,⟨(R u109 Z1930 109),(R (R Z5693 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,(R (R Z6828 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z194,(R Z3978 u78 78),(R Z7674 u104 104),Z194⟩,⟨(R u30 (R u22 Z1112 22) 30),Z5029,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z2072,Z5815,Z2072,Z2072⟩,⟨Z2834,(R (R Z6958 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4473 u27 27) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5162 u78 78),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2278 107),Z6110,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2999,Z7115,Z2999,Z2999⟩⟩,⟨⟨Z609,Z4741,Z609,Z609⟩,⟨(R (R Z1677 u94 94) u128 128),Z5302,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,(R Z7327 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7507,(R u65 Z67 65)⟩,⟨Z999,(R Z4911 u78 78),Z999,Z999⟩,⟨Z1975,Z5755,Z1975,Z1975⟩,⟨Z2678,(R (R Z6880 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z258,Z4056,(R Z7755 u104 104),Z258⟩,⟨(R u23 Z1165 23),Z5055,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2203,Z5846,Z2203,Z2203⟩,⟨Z2859,Z6993,Z2859,Z2859⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4505 u27 27) u91 91),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u90 Z1454 90),(R Z5178 u78 78),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2319 109),(R Z6244 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3075 u64 64),(R Z7173 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4763 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,Z5376,Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z6724,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3403,(R Z7373 u16 16),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,Z7573,(R u65 Z127 65)⟩,⟨Z1027,Z4934,Z1027,Z1027⟩,⟨Z2017,Z5772,Z2017,Z2017⟩,⟨(R u22 Z2750 22),Z6907,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4152 u78 78),(R (R Z7831 u64 64) u128 128),(R u23 Z310 23)⟩,⟨(R u22 Z1212 22),(R Z5080 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2229 107),Z5954,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R Z7025 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 Z499 90),Z4576,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5201,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 Z2335 45),(R Z6328 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3119 45),Z7253,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z773,Z4795,Z773,Z773⟩,⟨(R u107 Z1819 107),Z5402,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6772 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z176,Z3863,Z7623,Z176⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5000 u27 27) u91 91),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2054,Z5789,Z2054,Z2054⟩,⟨Z2795,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z352 u87 87),(R Z4188 u78 78),(R (R Z7852 u64 64) u128 128),(R Z352 u87 87)⟩,⟨(R Z1252 u87 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2246 43),Z6048,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2975,(R Z7064 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z559 u91 91),Z4644,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1614 93),Z5271,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6466,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7303 u16 16),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4863,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,(R (R Z5670 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6798,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,(R (R Z7422 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7430,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4868,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R (R Z5678 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2646,Z6808,Z2646,Z2646⟩⟩,⟨⟨Z182,Z3875,(R (R Z7632 u64 64) u128 128),Z182⟩,⟨(R u22 Z1101 22),Z5015,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2059,Z5797,Z2059,Z2059⟩,⟨(R u23 Z2803 23),Z6938,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z359,Z4216,Z359,Z359⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5151 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2251 43),Z6072,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2983,(R Z7076 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R Z587 u16 16),Z4692,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1636 30),Z5276,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2456 u64 64),Z6480,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R Z7308 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,Z7479,(R u1 Z37 1)⟩,⟨(R (R Z988 u87 87) u91 91),Z4887,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1950,(R (R Z5698 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2667,Z6858,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4004 u27 27) u91 91),(R (R Z7681 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u23 Z1151 23),Z5038,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5828,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),Z6967,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z385,(R (R Z4484 u27 27) u91 91),Z385,Z385⟩,⟨Z1413,(R Z5167 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6160,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3031 107),(R Z7152 u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z616,Z4747,Z616,Z616⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5353 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R Z7335 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R (R Z7530 u64 64) u128 128),Z87⟩,⟨Z1005,(R Z4917 u78 78),Z1005,Z1005⟩,⟨Z1988,Z5760,Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z6887,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,Z4088,(R (R Z7768 u64 64) u128 128),Z277⟩,⟨Z1201,(R Z5065 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2212 43),Z5852,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),(R (R Z7000 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z455,(R (R Z4512 u27 27) u91 91),Z455,Z455⟩,⟨Z1459,(R Z5183 u78 78),Z1459,Z1459⟩,⟨(R u109 Z2324 109),(R Z6278 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R Z7183 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4772 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1778,Z5382,Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z6735,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R Z7380 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3830,Z7592,Z146⟩,⟨Z1032,Z4944,Z1032,Z1032⟩,⟨Z2038,Z5777,Z2038,Z2038⟩,⟨Z2771,(R Z6918 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z330,(R Z4160 u78 78),(R Z7837 u104 104),Z330⟩,⟨(R u22 Z1217 22),(R Z5085 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2235 107),Z5982,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨(R u30 (R u22 Z1534 22) 30),(R (R Z5250 u27 27) u91 91),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u109 Z2356 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z809,(R (R Z4841 u27 27) u91 91),Z809,Z809⟩,⟨Z1837,Z5413,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6779,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,Z7401,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7447 u104 104),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4872,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R (R Z5684 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,(R (R Z6817 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z187,Z3881,(R (R Z7651 u64 64) u128 128),Z187⟩,⟨(R u22 Z1105 22),Z5020,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2063,Z5805,Z2063,Z2063⟩,⟨Z2815,Z6942,Z2815,Z2815⟩⟩,⟨⟨Z366,Z4232,Z366,Z366⟩,⟨(R u90 Z1341 90),(R Z5155 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2271 107),Z6082,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2987 90),Z7105,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z591 u16 16),Z4708,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1659,Z5284,Z1659,Z1659⟩,⟨(R (R Z2460 u16 16) u64 64),Z6554,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R Z7317 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R Z7487 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z992,Z4896,Z992,Z992⟩,⟨Z1962,(R (R Z5703 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2671,(R (R Z6868 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z4020,(R (R Z7686 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u23 Z1158 23),Z5044,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2176,Z5834,Z2176,Z2176⟩,⟨Z2844,Z6975,Z2844,Z2844⟩⟩,⟨⟨Z393,(R (R Z4492 u27 27) u91 91),Z393,Z393⟩,⟨Z1433,(R Z5171 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2311 45),Z6218,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3047 u91 91),(R Z7160 u104 104),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4751 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1748,(R (R Z5359 u27 27) u91 91),Z1748,Z1748⟩,⟨(R u113 Z2512 113),Z6713,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R Z7340 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,Z7557,(R u1 Z101 1)⟩,⟨Z1009,Z4921,Z1009,Z1009⟩,⟨(R Z1992 u104 104),Z5765,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6895 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4108,Z7812,(R Z296 u86 86)⟩,⟨(R u23 (R u22 Z1205 22) 23),(R Z5069 u78 78),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨(R u43 Z2222 43),Z5863,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,(R Z7016 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z472,Z4560,Z472,Z472⟩,⟨(R u93 Z1505 93),(R Z5188 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3101 u128 128),Z7190,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z750,Z4782,Z750,Z750⟩,⟨Z1782,Z5388,Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6752,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,(R (R Z7384 u16 16) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3847,(R (R Z7611 u64 64) u128 128),Z160⟩,⟨Z1037,(R (R Z4992 u27 27) u91 91),Z1037,Z1037⟩,⟨(R Z2046 u104 104),Z5781,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2781,(R Z6924 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z341,(R Z4172 u78 78),(R (R (R Z7841 u64 64) u104 104) u128 128),Z341⟩,⟨Z1245,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1245,Z1245⟩,⟨(R u107 Z2239 107),Z6032,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,Z7040,Z2958,Z2958⟩⟩,⟨⟨(R u43 Z525 43),Z4604,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1580 23),(R (R Z5254 u27 27) u91 91),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2361 109),Z6404,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7293 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z813,(R (R Z4845 u27 27) u91 91),Z813,Z813⟩,⟨Z1849,(R (R Z5663 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6785,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3540,Z7407,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,Z7463,(R u65 Z28 65)⟩,⟨(R u90 Z924 90),Z4878,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u109 Z1918 109),(R (R Z5689 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2659,Z6824,Z2659,Z2659⟩⟩,⟨⟨Z191,Z3885,Z7669,Z191⟩,⟨(R u30 (R u22 Z1109 22) 30),Z5025,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,⟨Z2821,Z6949,Z2821,Z2821⟩⟩,⟨⟨(R Z375 u16 16),Z4252,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1348 90),(R Z5159 u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2275 107),(R (R Z6098 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2991 90),Z7111,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z603,Z4732,Z603,Z603⟩,⟨(R (R Z1674 u94 94) u128 128),Z5296,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),Z6638,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3261 u128 128),(R Z7322 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R (R Z7500 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z996,(R Z4904 u78 78),Z996,Z996⟩,⟨Z1967,(R (R Z5707 u27 27) u91 91),Z1967,Z1967⟩,⟨Z2675,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z247,Z4048,Z7744,Z247⟩,⟨(R u23 Z1162 23),Z5052,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2200,Z5838,Z2200,Z2200⟩,⟨Z2852,Z6980,Z2852,Z2852⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4499 u27 27) u91 91),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u90 Z1451 90),(R Z5175 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2315 109),(R Z6234 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,(R (R Z7169 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u109 Z659 109),(R Z4759 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,Z5373,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6718,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R Z7357 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,Z7568,(R u65 Z118 65)⟩,⟨Z1019,Z4930,Z1019,Z1019⟩,⟨Z1996,Z5769,Z1996,Z1996⟩,⟨Z2734,(R Z6901 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4124 u78 78),(R (R (R Z7822 u64 64) u104 104) u128 128),Z300⟩,⟨(R u23 Z1209 23),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2226 107),Z5870,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7022 u104 104),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u90 Z488 90),Z4570,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1510 93),(R (R Z5196 u27 27) u91 91),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2332 45),Z6302,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z7232 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z758,Z4792,Z758,Z758⟩,⟨(R u43 Z1802 43),Z5396,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R Z6766 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z172,Z3859,(R Z7618 u104 104),Z172⟩,⟨Z1041,(R (R Z4997 u27 27) u91 91),Z1041,Z1041⟩,⟨Z2051,Z5786,Z2051,Z2051⟩,⟨(R Z2785 u86 86),(R Z6928 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4180 u78 78),(R (R Z7848 u64 64) u128 128),(R Z349 u87 87)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2243 43),(R Z6040 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2971 u26 26),(R Z7056 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z547 107),Z4628,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1601 93),Z5268,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,(R Z7300 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z823,Z4859,Z823,Z823⟩,⟨Z1858,(R (R Z5667 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3586,(R Z7417 u104 104),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z7473 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R Z983 u87 87) u91 91),Z4882,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u109 Z1931 109),(R (R Z5694 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,Z6843,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z195 1),(R Z3980 u78 78),(R Z7675 u104 104),(R u1 Z195 1)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5031,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5816,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),Z6959,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z380,(R (R Z4474 u27 27) u91 91),Z380,Z380⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5163 u78 78),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2294,Z6112,Z2294,Z2294⟩,⟨(R u43 Z3005 43),Z7116,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z612,Z4742,Z612,Z612⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5308,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R Z7328 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7511 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1001,(R Z4912 u78 78),Z1001,Z1001⟩,⟨Z1976,Z5756,Z1976,Z1976⟩,⟨Z2679,(R (R Z6882 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u22 Z261 22),Z4060,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u22 Z261 22)⟩,⟨(R u23 Z1166 23),(R Z5057 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2204,Z5847,Z2204,Z2204⟩,⟨(R Z2861 u64 64),Z6994,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4507 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1455 90),(R Z5179 u78 78),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2320 109),(R Z6246 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3076,(R Z7174 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u30 Z688 30),(R Z4764 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1772,Z5378,Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R Z6725 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3412,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7574,(R u65 Z128 65)⟩,⟨Z1028,Z4935,Z1028,Z1028⟩,⟨Z2018,Z5773,Z2018,Z2018⟩,⟨(R u22 Z2754 22),Z6910,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4153 u78 78),(R (R Z7832 u64 64) u128 128),(R u23 Z314 23)⟩,⟨(R u22 Z1213 22),(R Z5081 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2230 107),Z5956,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z500,Z4578,Z500,Z500⟩,⟨(R (R u93 Z1516 93) u94 94),Z5202,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 Z2336 45),Z6332,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3134 109),(R (R Z7256 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z774,Z4796,Z774,Z774⟩,⟨(R u107 Z1827 107),Z5408,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z6773 u16 16) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R Z7395 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z177,Z3866,Z7624,Z177⟩,⟨(R u22 Z1096 22),(R (R Z5001 u27 27) u91 91),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2055,Z5791,Z2055,Z2055⟩,⟨(R u23 Z2796 23),Z6932,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z353,(R (R Z4205 u27 27) u91 91),Z353,Z353⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z5137 u27 27) u78 78) u91 91),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2247 43),Z6054,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2976 90),(R Z7065 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z565,Z4648,Z565,Z565⟩,⟨(R (R Z1623 u87 87) u91 91),Z5272,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6470 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7304 u16 16),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z827 u78 78),Z4864,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1879,(R (R Z5671 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2626,Z6801,Z2626,Z2626⟩,⟨Z3618,Z7426,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7432,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4869,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1888 u104 104),(R (R Z5679 u27 27) u91 91),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2647,Z6811,Z2647,Z2647⟩⟩,⟨⟨Z184,Z3876,(R Z7646 u104 104),Z184⟩,⟨(R u22 Z1102 22),Z5016,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2060,Z5798,Z2060,Z2060⟩,⟨(R u23 Z2805 23),Z6939,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z360,Z4218,Z360,Z360⟩,⟨(R u90 Z1335 90),(R Z5152 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2252 43),Z6074,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2984,Z7100,Z2984,Z2984⟩⟩,⟨⟨(R Z588 u16 16),Z4696,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5279,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6486,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),(R Z7310 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z7480,(R u1 Z39 1)⟩,⟨Z989,Z4892,Z989,Z989⟩,⟨Z1955,(R (R Z5700 u27 27) u91 91),Z1955,Z1955⟩,⟨Z2668,(R (R Z6862 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z4010,Z7682,(R u65 Z227 65)⟩,⟨(R u23 Z1154 23),Z5040,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5830,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,Z6969,Z2840,Z2840⟩⟩,⟨⟨Z387,(R (R Z4488 u27 27) u91 91),Z387,Z387⟩,⟨Z1430,(R Z5168 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2308 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R (R Z7157 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z617,Z4748,Z617,Z617⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5355 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R (R Z7337 u16 16) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7541,Z88⟩,⟨Z1006,(R Z4918 u78 78),Z1006,Z1006⟩,⟨Z1989,Z5761,Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z6888,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z4092,(R Z7797 u104 104),Z286⟩,⟨(R u23 (R u22 Z1202 22) 23),(R Z5066 u78 78),(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u43 Z2213 43),Z5853,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,(R Z7010 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨(R Z1464 u91 91),(R Z5184 u78 78),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u109 Z2325 109),(R Z6280 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3098,(R Z7184 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R Z747 u16 16),Z4774,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1779,Z5384,Z1779,Z1779⟩,⟨(R u49 Z2527 49),Z6736,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3436,(R Z7381 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z152,Z3831,Z7593,Z152⟩,⟨Z1033,Z4946,Z1033,Z1033⟩,⟨Z2041,Z5778,Z2041,Z2041⟩,⟨Z2772,(R Z6919 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z331,(R Z4166 u78 78),(R Z7838 u104 104),Z331⟩,⟨Z1220,(R Z5086 u78 78),Z1220,Z1220⟩,⟨(R u107 Z2236 107),Z6012,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R (R Z7035 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z516 43),Z4592,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1535 30),(R (R Z5251 u27 27) u91 91),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 Z2357 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3145 109),(R (R Z7286 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z810,(R (R Z4842 u27 27) u91 91),Z810,Z810⟩,⟨Z1840,Z5414,Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6780,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,Z7403,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,Z7448,(R u65 Z24 65)⟩,⟨Z883,Z4873,Z883,Z883⟩,⟨(R u45 Z1898 45),(R (R Z5685 u27 27) u91 91),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2652,Z6819,Z2652,Z2652⟩⟩,⟨⟨Z188,Z3882,(R (R Z7666 u64 64) u128 128),Z188⟩,⟨(R u30 (R u22 Z1106 22) 30),Z5022,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z2064,Z5807,Z2064,Z2064⟩,⟨Z2816,Z6944,Z2816,Z2816⟩⟩,⟨⟨Z369,Z4240,Z369,Z369⟩,⟨(R u90 Z1342 90),(R Z5156 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2272 107),Z6088,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2988 90),(R (R Z7106 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z592,Z4716,Z592,Z592⟩,⟨Z1668,Z5290,Z1668,Z1668⟩,⟨Z2474,(R (R Z6566 u64 64) u128 128),Z2474,Z2474⟩,⟨Z3237,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R (R Z7488 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z993,Z4897,Z993,Z993⟩,⟨Z1964,(R (R Z5704 u27 27) u91 91),Z1964,Z1964⟩,⟨Z2672,(R Z6869 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R (R Z7687 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u23 Z1159 23),Z5045,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2177,Z5835,Z2177,Z2177⟩,⟨Z2846,(R Z6976 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z396,(R (R Z4496 u27 27) u91 91),Z396,Z396⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5172 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u45 Z2312 45),Z6226,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z627 45),(R Z4752 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1749,(R (R Z5360 u27 27) u91 91),Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z6715 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R (R Z7560 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1016,(R (R Z4925 u27 27) u91 91),Z1016,Z1016⟩,⟨(R Z1993 u104 104),Z5766,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2725 113),Z6896,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4116,(R (R Z7817 u64 64) u128 128),(R (R Z297 u78 78) u86 86)⟩,⟨(R u23 Z1206 23),(R Z5070 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2223 43),Z5864,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2887 u104 104) u128 128),Z7017,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z477,Z4562,Z477,Z477⟩,⟨(R u93 Z1506 93),(R Z5189 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2329,Z6296,Z2329,Z2329⟩,⟨Z3102,Z7215,Z3102,Z3102⟩⟩,⟨⟨Z751,Z4789,Z751,Z751⟩,⟨Z1784,Z5392,Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3454,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3848,(R Z7612 u104 104),Z161⟩,⟨Z1038,(R (R Z4993 u27 27) u91 91),Z1038,Z1038⟩,⟨(R Z2047 u104 104),Z5782,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2782 u86 86),(R Z6925 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z344,(R Z4174 u78 78),Z7843,Z344⟩,⟨Z1246,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1246,Z1246⟩,⟨(R u107 Z2240 107),Z6034,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2960,Z7041,Z2960,Z2960⟩⟩,⟨⟨(R u43 Z530 43),Z4616,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u23 Z1581 23),(R (R Z5255 u27 27) u91 91),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2363 109),(R Z6426 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z7294 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z820,(R (R Z4846 u27 27) u91 91),Z820,Z820⟩,⟨Z1850,(R (R Z5664 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6786,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3553,(R (R Z7410 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,Z7464,(R u65 Z29 65)⟩,⟨(R Z932 u86 86),Z4879,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 Z1924 109),(R (R Z5691 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,Z6825,Z2660,Z2660⟩⟩,⟨⟨Z192,Z3886,(R (R Z7672 u64 64) u128 128),Z192⟩,⟨(R u30 (R u22 Z1110 22) 30),Z5026,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z2068,Z5813,Z2068,Z2068⟩,⟨Z2827,Z6954,Z2827,Z2827⟩⟩,⟨⟨(R Z377 u16 16),Z4280,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1349 90),(R Z5160 u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2276 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2992 90),(R Z7112 u104 104),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z604,(R Z4733 u78 78),Z604,Z604⟩,⟨(R (R Z1675 u94 94) u128 128),Z5299,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z6650 u64 64) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R Z3262 u128 128),(R Z7325 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7502,(R u65 Z65 65)⟩,⟨Z997,(R Z4905 u78 78),Z997,Z997⟩,⟨Z1968,Z5753,Z1968,Z1968⟩,⟨Z2676,Z6874,Z2676,Z2676⟩⟩,⟨⟨Z249,(R Z4050 u78 78),Z7750,Z249⟩,⟨(R u23 Z1163 23),Z5053,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2201,Z5839,Z2201,Z2201⟩,⟨Z2853,(R (R Z6981 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4500 u27 27) u91 91),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u90 Z1452 90),(R Z5176 u78 78),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2316 109),(R Z6236 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R (R Z7171 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4760 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1768,Z5374,Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z6719,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3397,(R Z7358 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,Z7571,(R u65 Z125 65)⟩,⟨Z1022,Z4931,Z1022,Z1022⟩,⟨Z2006,Z5770,Z2006,Z2006⟩,⟨Z2748,Z6902,Z2748,Z2748⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4142 u27 27) u78 78) u91 91),Z7823,(R u23 Z308 23)⟩,⟨(R u23 Z1210 23),(R Z5078 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2227 107),Z5871,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7023 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨(R (R u93 Z1513 93) u94 94),Z5198,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 Z2333 45),Z6304,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3108 45),Z7234,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z761,Z4793,Z761,Z761⟩,⟨(R u107 Z1815 107),Z5399,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z6767 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R Z7392 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z173,Z3860,(R Z7619 u104 104),Z173⟩,⟨Z1042,(R (R Z4998 u27 27) u91 91),Z1042,Z1042⟩,⟨Z2052,Z5787,Z2052,Z2052⟩,⟨(R Z2786 u86 86),(R Z6929 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4182 u78 78),(R (R Z7850 u64 64) u128 128),(R Z350 u87 87)⟩,⟨(R (R Z1250 u86 86) u87 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u43 Z2244 43),Z6042,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2972 u26 26),(R (R Z7062 u16 16) u104 104),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4632,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1602 93),Z5269,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6448 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3201,(R (R Z7301 u16 16) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z824 u78 78),Z4860,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1859,(R (R Z5668 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6794,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7418,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7474 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z984 u87 87) u91 91),Z4884,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1939,(R (R Z5695 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2664,Z6844,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z205 1),Z3988,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z205 1)⟩,⟨(R u22 Z1114 22),Z5034,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5818,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2836 u87 87),Z6963,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z381,(R (R Z4475 u27 27) u91 91),Z381,Z381⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5164 u78 78),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 Z2299 45),Z6116,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),(R (R Z7117 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z613,Z4743,Z613,Z613⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5309,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R Z7330 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7523,(R u65 Z69 65)⟩,⟨Z1002,(R Z4913 u78 78),Z1002,Z1002⟩,⟨Z1979,Z5757,Z1979,Z1979⟩,⟨Z2680,(R (R Z6883 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z262,(R (R Z4076 u27 27) u91 91),(R (R Z7762 u64 64) u128 128),Z262⟩,⟨(R u23 Z1167 23),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2205,Z5848,Z2205,Z2205⟩,⟨(R Z2862 u64 64),(R Z6995 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z429,(R (R Z4508 u27 27) u91 91),Z429,Z429⟩,⟨Z1456,(R Z5180 u78 78),Z1456,Z1456⟩,⟨(R u109 Z2321 109),(R Z6248 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),(R Z7175 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4765 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,Z5379,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z6727,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3413,(R (R Z7377 u16 16) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,Z7576,(R u65 Z130 65)⟩,⟨Z1029,(R (R Z4940 u27 27) u91 91),Z1029,Z1029⟩,⟨Z2020,Z5774,Z2020,Z2020⟩,⟨Z2762,Z6913,Z2762,Z2762⟩⟩,⟨⟨(R u23 Z317 23),(R Z4154 u78 78),(R Z7833 u104 104),(R u23 Z317 23)⟩,⟨(R u22 Z1214 22),(R Z5082 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2232 107),(R Z5966 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),Z7027,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 Z501 90),Z4580,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5206,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2337 45),Z6334,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3137 109),Z7276,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z775,Z4797,Z775,Z775⟩,⟨(R u107 Z1828 107),Z5409,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z6774 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z178,Z3868,(R (R Z7626 u64 64) u128 128),Z178⟩,⟨(R u30 (R u22 Z1097 22) 30),Z5012,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z2056,Z5792,Z2056,Z2056⟩,⟨(R u23 Z2797 23),Z6933,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z354,(R (R Z4206 u27 27) u91 91),Z354,Z354⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5148 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2248 43),Z6056,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2978,(R Z7066 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z573,Z4676,Z573,Z573⟩,⟨Z1625,Z5273,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6474,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7305 u16 16),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z829 u78 78),Z4865,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1884 u104 104),(R (R Z5674 u27 27) u91 91),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2628,Z6802,Z2628,Z2628⟩,⟨Z3619,Z7427,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36557 ok36557)
