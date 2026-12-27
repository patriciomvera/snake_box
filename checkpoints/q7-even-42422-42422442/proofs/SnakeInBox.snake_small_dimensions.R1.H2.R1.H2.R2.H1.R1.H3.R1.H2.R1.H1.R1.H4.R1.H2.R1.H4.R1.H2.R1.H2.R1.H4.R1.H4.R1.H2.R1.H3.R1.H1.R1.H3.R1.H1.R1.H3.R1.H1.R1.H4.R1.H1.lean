import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s21874 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9372080988917983051816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 133602810945683) (lf 761931) (lf 3440925)) (node (node (lf 11476885643) (lf 113263120072776) (lf 11476885643) (lf 11476885643)) (lf 11585104749883086422042) (lf 15638241477) (lf 3309929)) (node (node (lf 10268893331) (lf 134149814779916) (lf 10268893331) (lf 10268893331)) (lf 15503777927) (lf 69826572574799) (lf 15033983072)) (node (node (lf 1026913085091496068) (lf 130852890460196) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 62127843434573) (lf 17114833147) (lf 954868679756480540))) (node (node (node (lf 4630585349) (lf 9298086853637220974644) (lf 4630585349) (lf 4630585349)) (lf 64324987297813) (lf 6510321741) (lf 3424567)) (node (node (lf 1171591) (lf 8855392031758801862734) (lf 1171591) (lf 1171591)) (lf 35738356244511) (lf 16577847527) (lf 3408255)) (node (node (lf 119309428007049) (lf 97866467393556) (lf 119309428007049) (lf 119309428007049)) (lf 5302231115) (lf 7584211049) (lf 6862999526919656341528)) (node (node (lf 2751766537) (lf 9002839868166017318962) (lf 2751766537) (lf 2751766537)) (lf 123709085556937) (lf 1711436585663037532) (lf 16912449564))) (node (node (node (lf 9597689991) (lf 8265096210403906191418) (lf 9597689991) (lf 9597689991)) (lf 1098977826827436180) (lf 1843297) (lf 3375437)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 17114325179) (lf 1049465172316979368) (lf 1597468)) (node (node (lf 12550627475) (lf 1392682) (lf 12550627475) (lf 12550627475)) (lf 130306155323595) (lf 16846315699) (lf 8855337958876459368472)) (node (node (lf 1400875) (lf 129756331606096) (lf 1400875) (lf 1400875)) (lf 134704738771093) (lf 17114718399) (lf 109961766567966))) (node (node (node (lf 10268778629) (lf 8855355995265201438784) (lf 10268778629) (lf 10268778629)) (lf 3825541145) (lf 1990887) (lf 3359067)) (node (node (lf 117108257235091) (lf 8560117987306438590472) (lf 117108257235091) (lf 117108257235091)) (lf 112713432342661) (lf 68727060930637) (lf 13087752250)) (node (node (lf 104464276209814) (lf 130857453863016) (lf 104464276209814) (lf 104464276209814)) (lf 8707854107422429315212) (lf 1103514964915290292) (lf 131951596797976)) (node (lf 16040419471) (lf 1630359) (lf 138554573062336) (lf 139648580960286)))) (node (node (node (node (lf 1335429) (lf 9297996781644673400884) (lf 1335429) (lf 1335429)) (lf 1089970077883973778) (lf 614427) (lf 3359007)) (node (node (lf 5167620109) (lf 9371900862525073948744) (lf 5167620109) (lf 5167620109)) (lf 105015911211163) (lf 15906676901) (lf 3309941)) (node (node (lf 10671546503) (lf 129751902421006) (lf 10671546503) (lf 10671546503)) (lf 44535120437257) (lf 17114734831) (lf 17046986878)) (node (node (lf 10847144904496058220550) (lf 8707691956389057855526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 53331750395977) (lf 17114816755) (lf 1080976068271767580))) (node (node (node (lf 11074084997) (lf 9298239976024551850036) (lf 11074084997) (lf 11074084997)) (lf 134702591025331) (lf 8389369941) (lf 3506491)) (node (node (lf 1695887) (lf 139651802185806) (lf 1695887) (lf 1695887)) (lf 69823350956063) (lf 9076870068535266164902) (lf 3539327)) (node (node (lf 7969822186296669536392) (lf 114359142055956) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 13893197963) (lf 7584161873) (lf 9371756720948718764056)) (node (node (lf 7046766601) (lf 104465953177656) (lf 7046766601) (lf 7046766601)) (lf 15101206733) (lf 16980484317) (lf 9297915704756752678942))) (node (node (node (lf 11208417415) (lf 9371900854828492554298) (lf 11208417415) (lf 11208417415)) (lf 3825623063) (lf 193520556802128) (lf 3359055)) (node (node (lf 12013723795) (lf 139654083887216) (lf 12013723795) (lf 12013723795)) (lf 4362592313) (lf 7181262891) (lf 10603749406)) (node (node (lf 1279038238836817932) (lf 1605700) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 130305886871693) (lf 13724936101522781798452) (lf 112160387203096)) (node (node (lf 352293) (lf 134156257230956) (lf 352293) (lf 352293)) (lf 1098997070629994644) (lf 17114833089) (lf 113260301500446))) (node (node (node (lf 110512261111941) (lf 8855365002464456196160) (lf 110512261111941) (lf 110512261111941)) (lf 106115288703129) (lf 1925315) (lf 3539291)) (node (node (lf 117110136316053) (lf 81373255860236) (lf 117110136316053) (lf 117110136316053)) (lf 117111747289221) (lf 132507057873101) (lf 927851487487967304)) (node (node (lf 319523) (lf 8560036937906308562980) (lf 319523) (lf 319523)) (lf 12322920481182758551622) (lf 8523800679) (lf 864777994168942620)) (node (lf 130854635782310) (lf 6510288981) (lf 3178761) (lf 105564391079976)))) (node (node (node (node (lf 1204363) (lf 109963242962996) (lf 1204363) (lf 1204363)) (lf 31339638579221) (lf 2056413) (lf 3211559)) (node (node (lf 1171471) (lf 113263388508236) (lf 1171471) (lf 1171471)) (lf 855786745484361882) (lf 7449944167) (lf 3375485)) (node (node (lf 10330573011789929414664) (lf 114359142055956) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 114912455598217) (lf 17114718439) (lf 918817891967795224)) (node (node (lf 1035920284480454790) (lf 101166478721066) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114912858317001) (lf 16846250171) (lf 1080980466318344220))) (node (node (node (lf 13221601413) (lf 105565599039546) (lf 13221601413) (lf 13221601413)) (lf 101716973625493) (lf 8389369885) (lf 3440961)) (node (node (lf 14026924169) (lf 9371954912317672259668) (lf 14026924169) (lf 14026924169)) (lf 8523341855) (lf 108807456308923179341512744) (lf 10200834072)) (node (node (lf 2080612379) (lf 9002866873271107174420) (lf 2080612379) (lf 2080612379)) (lf 59928551710733) (lf 16175177937) (lf 7379562404179991855128)) (node (node (lf 128105521160359) (lf 8707908139066776682552) (lf 128105521160359) (lf 128105521160359)) (lf 16174948553) (lf 1720444884832141374) (lf 98966650126366))) (node (node (node (lf 40134926082057) (lf 9298239979323086733370) (lf 40134926082057) (lf 40134926082057)) (lf 11437512781245633052694) (lf 123709823844560) (lf 3375445)) (node (node (lf 15944596496403) (lf 1114120) (lf 15944596496403) (lf 15944596496403)) (lf 565315) (lf 15906726059) (lf 11275624488)) (node (node (lf 10478164980977407000588) (lf 1949806) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 130306960629957) (lf 134706483601589) (lf 113259898847256)) (node (node (lf 303117) (lf 8781713142954398154832) (lf 303117) (lf 303117)) (lf 974919) (lf 16980517089) (lf 9298113863140357341214))) (node (node (node (lf 7379454317793297612932) (lf 9371900858127027437632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 105565532881048) (lf 1597603) (lf 3440993)) (node (node (lf 954862087250813074) (lf 93467883945996) (lf 954862087250813074) (lf 954862087250813074)) (lf 8412670170696942895236) (lf 139104127590605) (lf 13691805772)) (node (node (lf 1400995) (lf 9002812838871671652388) (lf 1400995) (lf 1400995)) (lf 1071971074416656582) (lf 139654554599654) (lf 11274616860)) (node (lf 532521) (lf 6510288921) (lf 3178773) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 112162266251316) (lf 1597587) (lf 1597587)) (lf 64324987412501) (lf 2056347) (lf 3424565)) (node (node (lf 10671480971) (lf 9298239989218691383372) (lf 10671480971) (lf 10671480971)) (lf 1126002723126591642) (lf 16040927463) (lf 3506557)) (node (node (lf 10330573028832560971784) (lf 9002749779680795328532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8560262138234951729288) (lf 1974385) (lf 86871619387416)) (node (node (lf 3825541159) (lf 129753781469226) (lf 3825541159) (lf 3825541159)) (lf 123709085573321) (lf 1711436586065756268) (lf 15033171996))) (node (node (node (lf 7231862348606289805445) (lf 112162668904506) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828761849185206420) (lf 14832804045) (lf 3195205)) (node (node (lf 114358739894408) (lf 138552693194836) (lf 114358739894408) (lf 114358739894408)) (lf 12953575583) (lf 132506789159081) (lf 107212987154460)) (node (node (lf 3959676955) (lf 107763145932836) (lf 3959676955) (lf 3959676955)) (lf 100344237589254090412032012) (lf 16577896691) (lf 8855301930079440338968)) (node (node (lf 1044936279962468516) (lf 134153170223166) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 64327135043605) (lf 17114816759) (lf 8264979101420431556638))) (node (node (node (lf 13490004103) (lf 7600959383852160712768) (lf 13490004103) (lf 13490004103)) (lf 4362543157) (lf 1990885) (lf 3490133)) (node (node (lf 46732801155093) (lf 8560027915313891016712) (lf 46732801155093) (lf 46732801155093)) (lf 1613893) (lf 16846250155) (lf 1144021519816441908)) (node (node (lf 1288063580368977934) (lf 130855037943876) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 8707854109071898132676) (lf 134705544077493) (lf 9298113859841822457880)) (node (lf 11476983951) (lf 1777863) (lf 139654890127584) (lf 9371954882630858309662))) (node (node (node (lf 11476770955) (lf 9298239982621621616704) (lf 11476770955) (lf 11476770955)) (lf 34638576115755) (lf 7047258181) (lf 3539297)) (node (node (lf 2080579607) (lf 107761535320076) (lf 2080579607) (lf 2080579607)) (lf 15503794375) (lf 1135039063399416012) (lf 14228676692)) (node (node (lf 125906229469349) (lf 104464611000356) (lf 125906229469349) (lf 125906229469349)) (lf 1071970524325265550) (lf 8389615675) (lf 12080021532)) (node (lf 3959857203) (lf 14564368537) (lf 3490073) (lf 131952670539816))))) (node (node (node (node (node (lf 1106053) (lf 7379535397975390371892) (lf 1106053) (lf 1106053)) (lf 133603213598867) (lf 1007709) (lf 3473693)) (node (node (lf 13624500363) (lf 8855392028460266979400) (lf 13624500363) (lf 13624500363)) (lf 105015911276715) (lf 15638241445) (lf 3342697)) (node (node (lf 10671562903) (lf 9003074034455920082956) (lf 10671562903) (lf 10671562903)) (lf 8486430125394151096454) (lf 16175194347) (lf 16107724912)) (node (node (lf 8412526037914533249156) (lf 134151425392676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 53331750412361) (lf 16980599027) (lf 12885426204))) (node (node (node (lf 4630618117) (lf 116560312827956) (lf 4630618117) (lf 4630618117)) (lf 11363716797751741530132) (lf 8389402717) (lf 3522871)) (node (node (lf 13892706439) (lf 116562057658446) (lf 13892706439) (lf 13892706439)) (lf 69823350956091) (lf 16040911015) (lf 3441023)) (node (node (lf 828746454143238280) (lf 9002812830075578630164) (lf 828746454143238280) (lf 828746454143238280)) (lf 13893214411) (lf 7584211025) (lf 7084360455804573614104)) (node (node (lf 7046766629) (lf 104465550524466) (lf 7046766629) (lf 7046766629)) (lf 132505178579145) (lf 16980599029) (lf 17046683676))) (node (node (node (lf 10134560903) (lf 8855392020763685584954) (lf 10134560903) (lf 10134560903)) (lf 1098979476296204436) (lf 1585320401323098192) (lf 3391821)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 140200551866527) (lf 1080992019110232232) (lf 138551552344092)) (node (node (lf 12550627467) (lf 1458226) (lf 12550627467) (lf 12550627467)) (lf 114912724082829) (lf 1126035163149394098) (lf 109961363914776)) (node (node (lf 12550758539) (lf 130855843250256) (lf 12550758539) (lf 12550758539)) (lf 1098999269854716100) (lf 1148555360443678910) (lf 112160789856286))) (node (node (node (lf 11342520453) (lf 112163071557696) (lf 11342520453) (lf 11342520453)) (lf 35737953542169) (lf 1892547) (lf 3391835)) (node (node (lf 117110136283283) (lf 114358336749576) (lf 117110136283283) (lf 117110136283283)) (lf 125908377215173) (lf 8389533805) (lf 12886237248)) (node (node (lf 104464276209806) (lf 130857722298476) (lf 104464276209806) (lf 104464276209806)) (lf 8707854109071898083468) (lf 9298262528114529304756) (lf 9298239960631389061144)) (node (lf 12819161231) (lf 2023575) (lf 3162371) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 9371783757939645825076) (lf 1597573) (lf 1597573)) (lf 1089973376418857106) (lf 1007643) (lf 3408159)) (node (node (lf 13758472331) (lf 131954818023496) (lf 13758472331) (lf 13758472331)) (lf 138001528610987) (lf 16443547845) (lf 3449251)) (node (node (lf 711652314142883974) (lf 90169885884436) (lf 711652314142883974) (lf 711652314142883974)) (lf 57729259970569) (lf 16175194319) (lf 17047249022)) (node (node (lf 11342766215) (lf 107763280150566) (lf 11342766215) (lf 11342766215)) (lf 62127843418185) (lf 17114816747) (lf 13690830876))) (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 99517816152213) (lf 6241820701) (lf 3350935)) (node (node (lf 10671480967) (lf 8855446078252865290324) (lf 10671480967) (lf 10671480967)) (lf 4228341791) (lf 62129454227529) (lf 878300893584719896)) (node (node (lf 972878684850667656) (lf 129752305074196) (lf 972878684850667656) (lf 972878684850667656)) (lf 8634004080183119200394) (lf 132507192107241) (lf 7379535382582227583000)) (node (node (lf 101716168335525) (lf 127555697705016) (lf 101716168335525) (lf 101716168335525)) (lf 16174948557) (lf 1139548161054703836) (lf 7379508364282998194206))) (node (node (node (lf 13356032135) (lf 123157785346106) (lf 13356032135) (lf 13356032135)) (lf 7986470969) (lf 193520556769360) (lf 3408207)) (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 175926223028280) (lf 16040960235) (lf 13087522846)) (node (node (lf 10478164980977407000588) (lf 1704016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 130306155323589) (lf 13724904574675183108148) (lf 9298077831044803428376)) (node (node (lf 352269) (lf 8707800055974254477374) (lf 352269) (lf 352269)) (lf 1098999269653250196) (lf 17114734817) (lf 8265096195010743402526))) (node (node (node (lf 11342651529) (lf 113262583201856) (lf 11342651529) (lf 11342651529)) (lf 101716973658265) (lf 1925283) (lf 3318163)) (node (node (lf 117110136283269) (lf 1146892) (lf 117110136283269) (lf 117110136283269)) (lf 125908377182341) (lf 139104127639757) (lf 954873083104755784)) (node (node (lf 417827) (lf 93469494558756) (lf 417827) (lf 417827)) (lf 12322785372643846045710) (lf 1040503) (lf 954849988058529820)) (node (lf 130853293572238) (lf 5973385289) (lf 3211529) (lf 109962437656616)))) (node (node (node (node (lf 1335435) (lf 9298059832039456702516) (lf 1335435) (lf 1335435)) (lf 64325255864371) (lf 1810587) (lf 3326247)) (node (node (lf 43432789794827) (lf 116561923440716) (lf 43432789794827) (lf 43432789794827)) (lf 1126004372998078634) (lf 7047274535) (lf 3391869)) (node (node (lf 10330573028832560988180) (lf 6567779561946705330196) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8560262142083443769540) (lf 16040911055) (lf 10200776728)) (node (node (lf 1384489) (lf 107763548586026) (lf 1384489) (lf 1384489)) (lf 123709085573325) (lf 9372081034555501134010) (lf 14227767324))) (node (node (node (lf 11074183301) (lf 9298023806540972556346) (lf 11074183301) (lf 11074183301)) (lf 134702591025317) (lf 15101305045) (lf 3506497)) (node (node (lf 14026907785) (lf 131955623329876) (lf 14026907785) (lf 14026907785)) (lf 12953575611) (lf 132506789404873) (lf 10939990040)) (node (node (lf 3959660571) (lf 9003074038853966594068) (lf 3959660571) (lf 3959660571)) (lf 44535388872717) (lf 16175145169) (lf 7527136356769936703512)) (node (node (lf 101716168319113) (lf 8781713129760258621496) (lf 101716168319113) (lf 101716168319113)) (lf 16175079633) (lf 1720444884832075838) (lf 9297969747952281223198))) (node (node (node (lf 9740205152082650513412) (lf 138550948364346) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11437512784544570589206) (lf 106994141370981130044981282) (lf 3391829)) (node (node (lf 15944596496389) (lf 130851011411976) (lf 15944596496389) (lf 15944596496389)) (lf 1614019) (lf 16846282987) (lf 13087604776)) (node (node (lf 1279072873654419468) (lf 1998964) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 121509793800333) (lf 139104664461525) (lf 8265096191712208519192)) (node (node (lf 892965) (lf 8781713156148537688168) (lf 892965) (lf 892965)) (lf 581655) (lf 16980517057) (lf 9371900839435329765406))) (node (node (node (lf 1006739467) (lf 123158187999296) (lf 1006739467) (lf 1006739467)) (lf 101716906541208) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 954862087049461892) (lf 97865930522636) (lf 954862087049461892) (lf 954862087049461892)) (lf 8412670172895966150788) (lf 9298240007368016167116) (lf 954876381639639118)) (node (node (lf 1466531) (lf 101166076067876) (lf 1466531) (lf 1466531)) (lf 936862535504150670) (lf 2056315) (lf 1134999473395925020)) (node (lf 925737) (lf 5973286937) (lf 3375385) (lf 123156577386536)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298077846437966217268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 31339638464533) (lf 137453719077018) (lf 3506485)) (node (node (lf 1171595) (lf 138552156323916) (lf 1171595) (lf 1171595)) (lf 9224227823600260169882) (lf 16577798375) (lf 3539325)) (node (node (lf 84122774184073) (lf 91269397528596) (lf 84122774184073) (lf 84122774184073)) (lf 8560262142083443769480) (lf 62129856946281) (lf 9297870665461944008728)) (node (node (lf 2751782921) (lf 130853293113386) (lf 2751782921) (lf 2751782921)) (lf 14027448521) (lf 1711436586065756252) (lf 1144037459110920220))) (node (node (node (lf 1006706695) (lf 9298077849736501100602) (lf 1006706695) (lf 1006706695)) (lf 1098979476296319140) (lf 16980353237) (lf 3375433)) (node (node (lf 13959807116) (lf 139652204838996) (lf 13959807116) (lf 13959807116)) (lf 17114341567) (lf 1080992019110461640) (lf 116553869975580)) (node (node (lf 10671579283) (lf 114360215797796) (lf 10671579283) (lf 10671579283)) (lf 100344827885064449117683724) (lf 16846332147) (lf 105563317338136)) (node (node (lf 1044928033423917192) (lf 114362363281476) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12544308438262711230532) (lf 17114816751) (lf 102265185058846))) (node (node (node (lf 92919001325703) (lf 7822320312737077985344) (lf 92919001325703) (lf 92919001325703)) (lf 3825639449) (lf 1876163) (lf 3359063)) (node (node (lf 46732801187861) (lf 6789149491433807593480) (lf 46732801187861) (lf 46732801187861)) (lf 46734412161093) (lf 15772246187) (lf 12482723875)) (node (node (lf 10551816850382935736334) (lf 127557308317776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8117504253868195217548) (lf 1135041812513980628) (lf 9371900836136794882072)) (node (lf 16040419495) (lf 2023641) (lf 139654890127552) (lf 131951999451166))) (node (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (lf 34638576050203) (lf 7852564549) (lf 3162467)) (node (node (lf 1677910023) (lf 114358605185036) (lf 1677910023) (lf 1677910023)) (lf 13490512007) (lf 1135037413930598604) (lf 1144030864524427348)) (node (node (lf 125906229436549) (lf 114360215797796) (lf 125906229436549) (lf 125906229436549)) (lf 1712209) (lf 8523833459) (lf 864793387331960860)) (node (lf 92487031319405306755432466) (lf 15101272265) (lf 3522841) (lf 9298239969427482083368))))) (node (node (node (node (node (lf 1138821) (lf 7600896326860307644468) (lf 1138821) (lf 1138821)) (lf 837768498751226002) (lf 761883) (lf 3490077)) (node (node (lf 7453250302387237781643) (lf 116561655005256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 105015911276699) (lf 16443613413) (lf 3482023)) (node (node (lf 10268893319) (lf 1163278) (lf 10268893319) (lf 10268893319)) (lf 40136939708425) (lf 16175194343) (lf 16912769148)) (node (node (lf 1026919682161262724) (lf 93469628776486) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 62127843434569) (lf 16980599019) (lf 13422362652))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 101716973740197) (lf 6510321693) (lf 3359035)) (node (node (lf 1302671) (lf 9298113889528636407886) (lf 1302671) (lf 1302671)) (lf 4362592287) (lf 16577781927) (lf 3473791)) (node (node (lf 972861642219094152) (lf 101165002326036) (lf 972861642219094152) (lf 972861642219094152)) (lf 15772262603) (lf 7584194665) (lf 7379508360984463310872)) (node (node (lf 3825541129) (lf 129754318340146) (lf 3825541129) (lf 3825541129)) (lf 14027432137) (lf 16980599021) (lf 8264898036627138740254))) (node (node (node (lf 11208302727) (lf 116560715481146) (lf 11208302727) (lf 11208302727)) (lf 4228325427) (lf 1585320401323098192) (lf 3457357)) (node (node (lf 10403094675) (lf 9372081019704308629600) (lf 10403094675) (lf 10403094675)) (lf 17114325151) (lf 1080992018976014504) (lf 10603487262)) (node (node (lf 837756402512576650) (lf 1507384) (lf 837756402512576650) (lf 837756402512576650)) (lf 130305886871749) (lf 2007157) (lf 9371846792941266337816)) (node (node (lf 15772115115) (lf 129757942218856) (lf 15772115115) (lf 15772115115)) (lf 990910679573102740) (lf 17114833137) (lf 9298077834343338311710))) (node (node (node (lf 13490004101) (lf 9298077853035035983936) (lf 13490004101) (lf 13490004101)) (lf 35737953443865) (lf 1892515) (lf 3440987)) (node (node (lf 99516071190661) (lf 127552476479496) (lf 99516071190661) (lf 99516071190661)) (lf 117111478853765) (lf 7584194637) (lf 13087801408)) (node (node (lf 104464276177038) (lf 6789149506826970382372) (lf 104464276177038) (lf 104464276177038)) (lf 61028331806735) (lf 1135041811574325428) (lf 138548666662936)) (node (lf 16040583335) (lf 135254427353238) (lf 3293443) (lf 102265856147496)))) (node (node (node (node (lf 1138823) (lf 7822284277342989189172) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 1558312547454107674) (lf 3490079)) (node (node (lf 13758472325) (lf 138551887888456) (lf 13758472325) (lf 13758472325)) (lf 102816351084699) (lf 16443547813) (lf 3187075)) (node (node (lf 1253401) (lf 101165002326036) (lf 1253401) (lf 1253401)) (lf 99135754527527676485877828) (lf 17114718443) (lf 1144052856904466556)) (node (node (lf 15503532199) (lf 134151559610406) (lf 15503532199) (lf 15503532199)) (lf 62128917192781) (lf 17114816699) (lf 1135019264605519900))) (node (node (node (lf 10000375941) (lf 139650057355316) (lf 10000375941) (lf 10000375941)) (lf 134702322573477) (lf 8389369933) (lf 3375425)) (node (node (lf 13892837519) (lf 123159530176596) (lf 13892837519) (lf 13892837519)) (lf 8523341883) (lf 62129453998121) (lf 954852741401444376)) (node (node (lf 972878684850651272) (lf 130851816718356) (lf 972878684850651272) (lf 972878684850651272)) (lf 1679437) (lf 16175194349) (lf 7527109335172172431384)) (node (node (lf 92919941079177) (lf 129754720993336) (lf 92919941079177) (lf 92919941079177)) (lf 132506252353737) (lf 2089087) (lf 7600869293167915466782))) (node (node (node (lf 7305658333200028598407) (lf 9371954898024021098554) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228276263) (lf 15101305041) (lf 3440975)) (node (node (lf 801725406134829203) (lf 6124949611188743929864) (lf 801725406134829203) (lf 801725406134829203)) (lf 12953575609) (lf 16846266603) (lf 1008898686447255592)) (node (node (lf 1279072873654468628) (lf 1900648) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 121510062301325) (lf 139104664576213) (lf 9371864807339775852568)) (node (node (lf 892971) (lf 8707908152260916215888) (lf 892971) (lf 892971)) (lf 974937) (lf 17114734785) (lf 8855392005370522796062))) (node (node (node (lf 13490135177) (lf 116561118134336) (lf 13490135177) (lf 13490135177)) (lf 106115288604825) (lf 1990851) (lf 3375457)) (node (node (lf 810731505810817156) (lf 90169349013516) (lf 810731505810817156) (lf 810731505810817156)) (lf 7822338331541218279556) (lf 132507057823949) (lf 13423370312)) (node (node (lf 1351843) (lf 6789203550022498926628) (lf 1351843) (lf 1351843)) (lf 12322920481182758551566) (lf 17114783987) (lf 10603446300)) (node (lf 130854635782286) (lf 5973385241) (lf 3293449) (lf 112161460944936)))) (node (node (node (node (lf 1597579) (lf 7600977391653600460852) (lf 1597579) (lf 1597579)) (lf 29140480991253) (lf 2056395) (lf 3162419)) (node (node (lf 43432789794823) (lf 123158993305676) (lf 43432789794823) (lf 43432789794823)) (lf 1126004372998078618) (lf 7449927719) (lf 3416479)) (node (node (lf 84628054252196339615170568) (lf 6789140490831622602772) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 7969930299079227113608) (lf 17114718415) (lf 7822131139562495524888)) (node (node (lf 2751782949) (lf 114360618450986) (lf 2751782949) (lf 2751782949)) (lf 132505178595533) (lf 2072701) (lf 1135023662652096540))) (node (node (node (lf 13221666949) (lf 109963645616186) (lf 13221666949) (lf 13221666949)) (lf 134702591025301) (lf 15101305037) (lf 3522881)) (node (node (lf 9530605704) (lf 9298239993616737894484) (lf 9530605704) (lf 9530605704)) (lf 106115691405471) (lf 128108608430249) (lf 10201096216)) (node (node (lf 2080595987) (lf 91270471270436) (lf 2080595987) (lf 2080595987)) (lf 59928820162573) (lf 1085498367919587536) (lf 7600923333064909127704)) (node (node (lf 128104447385737) (lf 114361960628286) (lf 128104447385737) (lf 128104447385737)) (lf 8855446076609906966728) (lf 1720444884563640382) (lf 7084387480700872769566))) (node (node (node (lf 10268778631) (lf 139650460008506) (lf 10268778631) (lf 10268778631)) (lf 11437512784544167936022) (lf 1892581) (lf 3424597)) (node (node (lf 29139004497941) (lf 6125057697579801018376) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 16040943819) (lf 12080930868)) (node (node (lf 1288046537603203086) (lf 127556100358206) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 130305886822541) (lf 139104664461493) (lf 8855392002071987912728)) (node (lf 892941) (lf 974871) (lf 16980385985) (lf 8855446048566051340318))) (node (node (node (lf 9597722763) (lf 9371954901322555981888) (lf 9597722763) (lf 9597722763)) (lf 105565532782744) (lf 7315726437) (lf 3490145)) (node (node (lf 954862087250813060) (lf 101164465455116) (lf 954862087250813060) (lf 954862087250813060)) (lf 5302198343) (lf 1135039063399416036) (lf 13826023502)) (node (node (lf 3557105701) (lf 8560118002699601379364) (lf 3557105701) (lf 3557105701)) (lf 1071971074416656526) (lf 8523849851) (lf 864790088797028380)) (node (lf 925761) (lf 15101272277) (lf 3408153) (lf 9298167911833444024360)))) (node (node (node (node (lf 872488965) (lf 8855364995867386429492) (lf 872488965) (lf 872488965)) (lf 64325255864357) (lf 1810525) (lf 3359031)) (node (node (lf 13892706443) (lf 139651667968076) (lf 13892706443) (lf 13892706443)) (lf 1564735) (lf 15638257863) (lf 3359103)) (node (node (lf 101715094462601) (lf 93468420816916) (lf 101715094462601) (lf 101715094462601)) (lf 8560262142083443753096) (lf 7584211053) (lf 92369177608216)) (node (node (lf 7046766631) (lf 134151828045866) (lf 7046766631) (lf 7046766631)) (lf 15101206735) (lf 1711436586065690716) (lf 16107044892))) (node (node (node (lf 2617319431) (lf 7822347331036307374138) (lf 2617319431) (lf 2617319431)) (lf 1098979476296319124) (lf 16980353229) (lf 3408201)) (node (node (lf 13959807112) (lf 9372081013107238862932) (lf 13959807112) (lf 13959807112)) (lf 140200686117023) (lf 1080992019110461608) (lf 116553870237724)) (node (node (lf 10671579275) (lf 134151425392676) (lf 10671579275) (lf 10671579275)) (lf 100344827939109294114947084) (lf 16443662515) (lf 7600959361861928157208)) (node (node (lf 1044936279962468488) (lf 129755526299716) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12544200349672429617172) (lf 17114816703) (lf 105563719991326))) (node (node (node (lf 110511187370119) (lf 8855337980866691924032) (lf 110511187370119) (lf 110511187370119)) (lf 4362543145) (lf 1876131) (lf 3424599)) (node (node (lf 83418980840616371454885892) (lf 8560036922513145774088) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97926681079912863791333380) (lf 9224444023324234301610) (lf 12483584058)) (node (node (lf 105014032031887) (lf 129756331606096) (lf 105014032031887) (lf 105014032031887)) (lf 8707800064226900869260) (lf 1135041812513980596) (lf 123155503644696)) (node (lf 12819193999) (lf 1777815) (lf 139654889996480) (lf 9298239963929923944478))) (node (node (node (lf 10403045515) (lf 139650862661696) (lf 10403045515) (lf 10403045515)) (lf 11585104751532957909018) (lf 15906709733) (lf 3195235)) (node (node (lf 204823) (lf 127552744914956) (lf 204823) (lf 204823)) (lf 15503843527) (lf 1135039063399366860) (lf 1144030866671910996)) (node (node (lf 810740302977712260) (lf 127554355527716) (lf 810740302977712260) (lf 810740302977712260)) (lf 44535523156041) (lf 8523833451) (lf 12482723868)) (node (lf 102816485367955) (lf 15101272217) (lf 3375389) (lf 138549740404776))))) (node (node (node (node (node (lf 1204357) (lf 102266661453876) (lf 1204357) (lf 1204357)) (lf 1089973376486105250) (lf 1007691) (lf 3522845)) (node (node (lf 1155085) (lf 9298113886230101524552) (lf 1155085) (lf 1155085)) (lf 138001528610995) (lf 15906676933) (lf 3178869)) (node (node (lf 10671546515) (lf 114358739402766) (lf 10671546515) (lf 10671546515)) (lf 57729796874309) (lf 140203907735759) (lf 16913031292)) (node (node (lf 1368103) (lf 8560118003799113007142) (lf 1368103) (lf 1368103)) (lf 62128917192783) (lf 16980598971) (lf 954875276826345500))) (node (node (node (lf 10000343173) (lf 131953475846196) (lf 10000343173) (lf 10000343173)) (lf 101716973740181) (lf 6241820749) (lf 3391803)) (node (node (lf 13892837519) (lf 138552290541646) (lf 13892837519) (lf 13892837519)) (lf 8523358271) (lf 15503777959) (lf 3506559)) (node (node (lf 972878684850667668) (lf 9002839851673342902292) (lf 972878684850667668) (lf 972878684850667668)) (lf 13758980235) (lf 7584194641) (lf 98966247473176)) (node (node (lf 7046897705) (lf 134152364916786) (lf 7046897705) (lf 7046897705)) (lf 132506252353741) (lf 16980549869) (lf 92369580261406))) (node (node (node (lf 11208351879) (lf 9298113878533520130106) (lf 11208351879) (lf 11208351879)) (lf 3825623079) (lf 193520556802136) (lf 3539277)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 1581121) (lf 7449960523) (lf 10940039198)) (node (node (lf 15944730714125) (lf 1556542) (lf 15944730714125) (lf 15944730714125)) (lf 112713566560397) (lf 68727329169461) (lf 8855355973274968883224)) (node (node (lf 1053944578863022218) (lf 130857722298476) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1098999269854716052) (lf 17114833121) (lf 7822347315643144585246))) (node (node (node (lf 92919001325701) (lf 9371864829330008408128) (lf 92919001325701) (lf 92919001325701)) (lf 106115288703145) (lf 1990891) (lf 3490139)) (node (node (lf 117108257235077) (lf 129751499767816) (lf 117108257235077) (lf 117108257235077)) (lf 125908377247941) (lf 8389501005) (lf 918844288233209928)) (node (node (lf 855771350710796430) (lf 91270471270436) (lf 855771350710796430) (lf 855771350710796430)) (lf 61028197556239) (lf 2023543) (lf 139648178307096)) (node (lf 104465014505614) (lf 1777753) (lf 3547567) (lf 7527136365566029725736)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 31339638579237) (lf 1810635) (lf 3522847)) (node (node (lf 112159649513604) (lf 139651399532616) (lf 112159649513604) (lf 112159649513604)) (lf 138001260109995) (lf 15369543845) (lf 3219847)) (node (node (lf 10330428896601853558792) (lf 1212436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 99135754527527676485877768) (lf 16040943823) (lf 864774695634042904)) (node (node (lf 127004935774343) (lf 8707908129171172032550) (lf 127004935774343) (lf 127004935774343)) (lf 62128917192777) (lf 16846315707) (lf 13825064988))) (node (node (node (lf 11074117765) (lf 9372080995515052818484) (lf 11074117765) (lf 11074117765)) (lf 134702322573461) (lf 6241755165) (lf 3408193)) (node (node (lf 9597722761) (lf 9298167936022699835476) (lf 9597722761) (lf 9597722761)) (lf 69823216705567) (lf 13282160193960349040680) (lf 954870333587488792)) (node (node (lf 1269787) (lf 134150351650836) (lf 1269787) (lf 1269787)) (lf 42336231399437) (lf 16175177961) (lf 102264782405656)) (node (node (lf 128104447402149) (lf 134152767569976) (lf 128104447402149) (lf 128104447402149)) (lf 15101206729) (lf 1720444884832141422) (lf 8855247890182446678046))) (node (node (node (lf 1122313) (lf 131953878499386) (lf 1122313) (lf 1122313)) (lf 11437512784544570687510) (lf 15101272273) (lf 3457359)) (node (node (lf 1220629) (lf 8559919828922833928200) (lf 1220629) (lf 1220629)) (lf 12953567416) (lf 15906726091) (lf 1008913530189774888)) (node (node (lf 1279072873654468620) (lf 1933420) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 130306155323533) (lf 139104664576181) (lf 8855364980474223640600)) (node (node (lf 7315218445) (lf 8781695128555888640080) (lf 7315218445) (lf 7315218445)) (lf 729111) (lf 17114603713) (lf 116558836432926))) (node (node (node (lf 13490266249) (lf 9298113881832055013440) (lf 13490266249) (lf 13490266249)) (lf 105565532881064) (lf 1990819) (lf 3408225)) (node (node (lf 954846693886673028) (lf 8560036924712169029644) (lf 954846693886673028) (lf 954846693886673028)) (lf 8412634141899923931268) (lf 139104396091597) (lf 927853686511222860)) (node (node (lf 1368227) (lf 97867541135396) (lf 1368227) (lf 1368227)) (lf 12322920481182758518798) (lf 17114783975) (lf 1008898681950502940)) (node (lf 130854635749518) (lf 6510288969) (lf 3162383) (lf 9298077839840896450600)))) (node (node (node (node (lf 1335443) (lf 8855355988668131672116) (lf 1335443) (lf 1335443)) (lf 64324987412517) (lf 1663131) (lf 3195187)) (node (node (lf 1216014781350232070) (lf 131955086458956) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 1126004372998013082) (lf 6912794663) (lf 3441021)) (node (node (lf 10330573028832560988168) (lf 90169885884436) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8560226109437932765320) (lf 9372026984762366017742) (lf 8855148807692109463576)) (node (node (lf 57727112241189) (lf 127554758180906) (lf 57727112241189) (lf 57727112241189)) (lf 14027448525) (lf 14020088513050675347548) (lf 1144030862041055260))) (node (node (node (lf 13221798021) (lf 8855355991966666555450) (lf 13221798021) (lf 13221798021)) (lf 134702322458773) (lf 16980386013) (lf 3547567)) (node (node (lf 114358739894408) (lf 9372026969911710318676) (lf 114358739894408) (lf 114358739894408)) (lf 140200686117051) (lf 128108474212521) (lf 13087473688)) (node (node (lf 2080595979) (lf 1343524) (lf 2080595979) (lf 2080595979)) (lf 100344827939109294114947140) (lf 7852679219) (lf 7822284261949826400280)) (node (node (lf 828755251310133384) (lf 129755123646526) (lf 828755251310133384) (lf 828755251310133384)) (lf 1744981) (lf 14093884496544902529086) (lf 7822257243650597011486))) (node (node (node (lf 11342520455) (lf 9372080998813587701818) (lf 11342520455) (lf 11342520455)) (lf 1515577) (lf 1925349) (lf 3473749)) (node (node (lf 46731190542357) (lf 90169080578056) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 16040943787) (lf 13087703092)) (node (node (lf 1288063580369010710) (lf 129755526299716) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 130306960629901) (lf 139104664330421) (lf 116558433779736)) (node (lf 12819194023) (lf 1540295949652901910) (lf 16175079617) (lf 123155906297886))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 1531963) (lf 7852597349) (lf 3514795)) (node (node (lf 1237015) (lf 104463000387596) (lf 1237015) (lf 1237015)) (lf 13893181639) (lf 1080994218402152652) (lf 14228414548)) (node (node (lf 99517145063557) (lf 9002839860469435924516) (lf 99517145063557) (lf 99517145063557)) (lf 1071971074416623758) (lf 8389615731) (lf 1008905279020367900)) (node (lf 1466419) (lf 14564368585) (lf 3424537) (lf 9371954888128416448552)))) (node (node (node (node (lf 1409359877) (lf 113261777895476) (lf 1409359877) (lf 1409359877)) (lf 64325255864341) (lf 6510321749) (lf 3408183)) (node (node (lf 10671480967) (lf 8265096221399022469198) (lf 10671480967) (lf 10671480967)) (lf 4362592315) (lf 15638257831) (lf 3383707)) (node (node (lf 101715094446217) (lf 6789203541226405904404) (lf 101715094446217) (lf 101715094446217)) (lf 1663051) (lf 62129856913489) (lf 9297915701458217795608)) (node (node (lf 3825541157) (lf 101167015591986) (lf 3825541157) (lf 3825541157)) (lf 16174948559) (lf 14020088513050675347548) (lf 1135039055815114780))) (node (node (node (lf 2617368583) (lf 113262180548666) (lf 2617368583) (lf 2617368583)) (lf 9002839869819446395028) (lf 1135030266232471756) (lf 3424585)) (node (node (lf 13959790728) (lf 131956428636256) (lf 13959790728) (lf 13959790728)) (lf 12819325087) (lf 8855486620552901755048) (lf 1335324)) (node (node (lf 12550660251) (lf 1359910) (lf 12550660251) (lf 12550660251)) (lf 100344827939109294114897932) (lf 16577880243) (lf 7822320290746845429784)) (node (node (lf 1044936279962452104) (lf 127557308317776) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 12544308438262711230484) (lf 17114783983) (lf 7822320294045380313118))) (node (node (node (lf 110512261111943) (lf 109964048269376) (lf 110512261111943) (lf 110512261111943)) (lf 4362543129) (lf 1925351) (lf 3490135)) (node (node (lf 99516071190675) (lf 101164197019656) (lf 99516071190675) (lf 99516071190675)) (lf 117111747322053) (lf 1941613) (lf 12482797626)) (node (node (lf 87421510402190) (lf 129757942218856) (lf 87421510402190) (lf 87421510402190)) (lf 8707854109071898132620) (lf 1135041812513849524) (lf 9371954879332323426328)) (node (lf 16040583339) (lf 2023623) (lf 139654084690112) (lf 138549069316126))) (node (node (node (lf 11476787339) (lf 112163608428616) (lf 11476787339) (lf 11476787339)) (lf 11585104751532957843482) (lf 16443580645) (lf 3211625)) (node (node (lf 253975) (lf 129751768203276) (lf 253975) (lf 253975)) (lf 13893165191) (lf 1957999) (lf 15033720928)) (node (node (lf 1026919682362613922) (lf 129753378816036) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 53331750412365) (lf 8523833403) (lf 1135009369000722460)) (node (lf 133603213615283) (lf 14564270233) (lf 3391773) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p21874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f434f862516ab15fc1568a8a96a7040c0528b51817a057c02a806102760c725a7c50b06e92d360818413169702940af4abb85ee0e6c55d4b2587f22c925a4c08d00350b8e1e18ab705c613da530c0d714c12d1e52a862e968b10ac590430f85ea0c3a5a1c2a5167d2d060b6823a9667036c0a64a5b84762ccc11e45e581b6296a000c0010cd6179259fc42502622b62592c55716492cf607c811295f310ec57c4b3b85520b2a59cc06d076202f259bc2b113b92cd606783be8bff19bc34a85ff029d2cce01981809663021c0a5465987fe01b405f80bd00ea023c018802d062a0f8409246498cee196208cc69f0c91043e08c83cf021d2cbe205840302992cb608985f70c612cae07e8ad296530b8c1e14a1f8876155c50f4b2784ba0b2a57ac3ed15e92c9621d8ae89647040c0af812b024e026406f8b049643035c0a64a4f854203e41658a4f14d52c7e21880d515c22c76550811296370abc4f84b1981d6038c00d4b1782662b8258ac43b0b552c4e191841a9623038400d4b0f8a121782577c4230aea2bba586c6050cee1a624f8c9f102ad2c2e208841305292c2605080bc960f01b45054b0580c2015400d461f849e09f430f86278d2a189a30ec69f0c392c0e17a865b8d3e196c1eb4b018ada15bc2394aff83ee093a57ec40b14f92bee2058a7a95f30fe41e346358c6e18d257bc6a50c9f1a143274af581ae044a579c2b115b92bc6134812295df16c4542ca85088d2bb614f82ca95d70b0c4f54ae981d20f1a221c3ef071e110a573c9d900352b961cf837695c715d453d4ae181aa053256fc48302fd2916522869c95bb15d4567cacf13b92b6e1f18a9f856a27aa4fdc0a913f519d62128a768c1318b4319869f0cee182433a8a9f02ad2b6653b80f90cf2055c307c6370c1d2b5e4a28953043a24da56ac43507521142310c24f0d161882569c42507e229dc0898ad18ce217de34585f6959f0a4c53d46938d2a1a4c2ce4acd8aea29ca565c62d0c661a7c33b86090cea055c202844694a329440ab4a73854e29cc53e4ac9854e2aa2563c2bf13d52aa62128aa894870afc5214a9195221822562c58b0b1211ca561c02d01da2b06008808e957f16242a14abd8b1a0b0c2e14abb814e0dca55cc439078d2ade16f83c2956b11f427a4ab3810e053a558c091155f053c04380b4955b19dc33a4aab818e0812554c3f1150f2a1c2234aa781fa044a552c13302992a8e0a68aa194aa17d2524c13101f229240ab49f393e6044a516c49908fa28b254fc3cf088d1436286851108e52a7606b8a5a953715e42cd49a383f2268a54cc1f912852a5e4f08a958cda1a7c30489dc9527096c1274a918d3e19b2547c4470cda1a7c304869d14b92a3609e809902bd2a2e0fc812c94c30fb453046238c6e188a544c9e1150f0b2c33a86770c652a163368a838d3e1a72540c69f0d3a29ea53fc57514fb15ac15385b094f715ac15885b094f307142394a7787e2111a53ac5b114e71a7434f862d059529c609c857901fe07e4155827d0c4e1a54305815694df15ac1538a4c94db1a543494a6b854204e40ab4a698d2e19541df46538cb219dc34c859a8c7b194c34a863c94cf27fc4f046558d161952532c3e914130efc50489e0949b15d452685b114c71a4c34a86a094c30efc0898a5f8ca61a542fa4a5d93fa055a52dc3bf0caa1a2c300814c94b3166c22389ff93fe1a4a306c6770c19295e500814c94ab1a542ff4a53854a2794528c2cb149f182434f862c949b15d42cd4a4b82622794524c14d148f1824522c69f0bf9290e08189ea873310e416f83c486530ca41cc44a7894e12941f24a2b82de129c5154a41805a023a2fcc6770bf128fe23f84bc9463134403c81c68103020420d453f82e614fc5188190947b122c2ae4a3b88660f1a1a3c41b13b20d1c0474a39811e28de1a48357083528d60638a33805a03b217dc2fb003528c6007820a93ab05cc4ea4a2f88fa12f2516c52b097d28ae02581909453132c27a4a278286050400d4a2585660a422f1c5e30001288e0a082949443122427a42f385a60d541794a1f87ee0f1a30ac351068a106a2fdc68d0c29179e08b85e70bf50d7e20a835e943b012c1f24a1b893212f2267c4cd099e106a30bc2d3006e123c17742f185a600dc24782f086c71a3c30b435d86c6103c1ae4a1982da00dc24781808107136c04181c689fb10cc1fa845089f313e422b84fc942f1a7c3044a15837a06dc24184ba9427020c20d44c587f60ebc22844c3898a115426148d9833a065446c4a1189a6145a507c29909ab16442c78472863b04f400d4317863a0f6418b44d389aa134c20d4a0d87fe04a2505c3ff025528263378a078d2a194a502c42b077a052c501c6550d161802500c5ff13ff1a5433749fd87aa16c24fdc2f706460e441b949f985ee0dda1ccc2f707320dca4fbc5870b5527d613687a693e7182434f85f293e316c4149c60d0cee1a9a096c13304f9048e09683dd02450a461498419052127be083813b02cd27b623f84ba89e313ac278847293cb04c44f249eb827e05824f4c259053e07e4127422383f2088a4f3c6d70daa11ca4f2c2a513b9278e092812700d609ba4f0c3e9083e111a4efc9df04be096c40749df8e76096439349dd81fe055a4edc3f10885276603b807b0835275e2358457006606124eac0c70411) (ReplayFast.packedGroup 6 0x243a5d0c0d7121d2e760848b9c8d2f1e4c3bc87a30f421e741f6856b0a8e2f0c2ba84290ca2195454186970b5e14742cb48d987160c8417a88d88a370e2c190851b174131fe052816298fb175c1ce8c7b904e140440f4c7981ae0fb44f9c13113e531de38987270eae036c2ea855f0eca151c4974b5596aa189c3508b5898eb2d643ad4c73857231c6052816498df0ae40b24a61885603f45304c6d82622dba635c4e10af21672634c46709ed319e195841a98cb09b413380f08cc7198c34c46538ca60efa631c4e70b39318625c83b1062d317662e81c903a223c262ecc5d12d5317e0e481d3133131760e588ec8217030c0854c5b80663166246818493e703e44f98b6e893b100c223449b893a126c1f24c578eae0fc44564c558c860cf2625cc4b12a5314e2b5869d8d3a1112628c4890309313e16d83bc989b139c4e44c4b9286085c49b46238c461aa2089c5f9022518862b586210d4531260998431029d2dde2128b76988f0a9407f8acb0595311612d8b1e988703545694c418266053a612c0d5184930fe2fb8af48d3b1a7433640f5887a13bc1ac40f181ea001c0784c3d81fa30ee06b8ad2985310ac61489e098730eac05c4c378cc217f261ac3eb174130ce03f801a986302b41bc4c2f8aea29a2510c4d11441295e06b842b14ad30b65bd8c2b940219d2614c66f14aa2dda52bca570ce9309e2fb8110984b096c0894c2393c2308659b866c983f0b5c20d4c1d891a156a60dc56b05622bba60cc41f0889141e2838370982f2a444f04293852616d260ac2db1375304e1f181669823278454ac2ab02722a52607c139055e15fc5474c0d891212de0178184896b12d425b84729817062c0db4c098b1a0a52603c4d708e530160e28296979704e45e54c03890e0bba600c13102ad0c0e18183e4963703fc58d46858d0a0cf25ffc54701b624ba5fec56b07ae1a8a1b0c2d906c12fee23f89ed17f311842ae4bf7955a111a5fac53b0ab92fce2c685c297e30bdc1b84bef880e0cf25f6c69917d72ab42244be9864219825f3c3db07c604925f2c2f517112e7e20f83e907120b6c5cf4b4f8146006a1cac39506462d3a5f1c50b15c92f86035812297bf01ac0954bdd87b20f840944bdb8ad62e6a346c5010d192f661f1812a8ce7193c3394bd7820604aa5eac1db038606dc0bb801a97a70aac09c89dc97a3132c27b4bcf87be0de25e6c64f0d4a16d25e5c2af16dd2f2601882ee978f03f42b5865f0d4e16ba57bc36915ee16ba5e2c02b037d2f0e21480d90a8e0efa5e0c08706c12efe3228602977b003c07645838b06106a59ac54516692eee20385ae9773102c2d84bb783860a5a59bca1715062bee57d8b36976b04fc0b34bb3802203b25d8c4610ab516162a28584975f0c9c1ad4667895e199c33f4bad890a13d203ac075011d0ca604e8328975702a41ba4ba9815202f25d3c0f9026205525d2c425088e04c45d1c66d142e05525d0c2db077a0cdc3228656973f0ef4503866f088918f621382db0c7a0ef25cec10700352e6e2ba85b092af0b6c4ab4b998d2e166a5cbc5570795122e24582ee8acb0c8c1b8455f8aca11642af4b95820e033228dc51b06d12e4e07e8af4972310c454d45f180f2023a2f1c5e30be12e3e26b81c6971b00dc247818497130c841b44b7f94aa19da594c42513b52b8619b84070b392a7601a82ee94cb0c8c1b948d98a020da234fc0cf15711a561308b888057009c01583c48d1f00cc1e4468d8ad616ba345c33706d21a1608c86408d070fe45bf45e58856179233ec42b153919ee20f8a648cef10c4570466b84b2088a334c19b11b107ee0b581fa831305a40c442dd85a20b72331c6770cc5197e33b865e8c0b19dc30246678d1e199a31cc68f0c711916342864487af1a2c1eb46198d16186232ec6950cb9190e34a86428cc31a7c33046258d3e1892315c62b0d0517b633585ec88a71a3422945e38d1a178a2f7c68d0bdd114e33d84528ccf19f4229440d8cd21032332c6650819198e333840c8cc31984206465d8cc610321ebc65d07ad197e32f83d6963715fc09c8b1a819308a429e80c904112ade1fb8439156d2aae21d8b288a7f05cc55544a5894a14fa0c2c16d0309060e0b6818282ff05b40bf418182da06020bec16d02f906460b7819086570b5c19542ed85a60bb2177c2d305dd0c0e16a8302838f05c40e3420b82e6082a104c173041108160b98204840f05cc10343a187f60e8255fc56d157d28c60b88a30810705c40414b8b820204925c4c0fd07e2045c56889da970f0fc44f085e78bce19e25c2c3a506292e0e23084bc9653154c5944b81843e08844b94b7f824e04ac0708b0494d3151c53443a1886a0e842284b7d81ae2cae1308b2a96f710c45524b718a8e2dc25bcc13115e529a62188a6896ef04c40a64b758aea10c42cd4a698b36036c534463d8c7a0c3204cc099013e006a5b9c50915792dc621885e495d7040c5754b6f81f2055a5b6c42b01ae2a92187c383061d2b7e0b68ade8b0b033c1e345838b0a160c2394b6b882610642d5463f8d1618fa5b4c0d7154a280c1de4b6795a2043a31bc679154a181e31b860696cb04c459b469d8d3e1a742d84b638cea19b45b0c69f0d3a2d662bf82ad16b12d7e212857f16bb04cc1578a8f951e0f3c1e689f096b7110c336869f0d3a2d662b585b096af)) (q (ReplayFast.packedGroup 6 0xe7c2858baa9abf27fc54d4d5d8abe249a6acc48d0ab9134e20d84d31ab1284e2c68a13052d356e27385989ab314541954d5782da08e2171c5ab07ee0b8a6aac1790485354e59e8ad114ed354601581249a9f16745f7c40317dd353627284e710a1352e0e384570309352616a83e49a8f10842214b8b87f203845c54d45945e11f46764d4383fa34fa6a0c45708be130269fc101019934f6082804c9a770e7c5d44b0f85822c3c5f94d398d42189c13e4d37884e197269ac0e91a6709ac5f04d31848608e429e820a9a5f041402e81249a5b0afc6474d2b82ca058c1ee841308a10dde054851506ed34a61ce845107b20f741b9841702bd313e2138c4e9a4f11940b7817108d6145c0f44d25884a0942635c42d18d5309607e8c248237087c08d452b893214aa691c10302c1042e021810a999701e46654bc387da2f0a690c103153d19f61fa867c98b708dc62d4aab87ee2aaa68fc1ff157d347606d8c289a3715d41548a8e8d170c843454d19820604ac5468b049a2f01ac25f46538a8e194a68ac269059d344e1fa84330785344616b82d5073a02a41b94d0f85a60b5c21a83a906b1343616982d508c6116c1fd83af06260c5403784bc9a170e946824d0985a611b422d83f9078a0f0c074855c939f0fac37c49cd939a14744e749199226249c107891891ab0ec4682466991aa19a44b481a111b90c6618c8a0a8ddf0f540ab40f5875603d2374c28908351b9e373837f07121ba2373c6ef07061b9a07ac2d305ae03d2683c42106fe0c84558862a9a0b0b4c16a8d0380da0ffc18a4507873e141a60ac37d1829141e16b82d50a0d17fe20f85ff0c552c5e5948a01162d340606d842b149518f603c81c68a370bd421783f305b6035c1de863d0ca2046428d467d88660f122d0c3ed0cf916662cc84030b413086610844899ff100c2058ad899fb090c24282390a7a156a67dc2b314610bce018848705e5302e02b8c0a8a071414281847299f305cc0b8829899ef05c40e38469003533d6004808e99e700bc65c46cf805e0602366c6cf0d9a2c12678c483036a33be014818099db117c27b4ceb83ce128c28b4ce989460642673c49f03213396022819096bb089414a4b1b8ad62c6a42dc3ef10b51256218857916b900f601e849499c7148424884b0892b12540c44c19826210940a5462b87d23062309c62b0c25046e10d89828217046c085404b8096011c1b94ce1857231fa2cfc579055610c409889dd0c1629543138a6d029e09fc0e7859e99bf0ff456a4cdd870e0db266dc53d0411336617383588b0710f42c14cd787de0e0c2224cd5818a01f400d4cb387de32ca669c3ef08952f3628088d90ad62f32668c3f900c2039c0924a87884a2a1a667c3ef071e1a72666c4d1091213da4b1c9630a4a2582665c02f011d332621e808e91ab068c0ce81a911a9331e4cb81c912f923f64be81d111f9331601380709987090c063820a9983000c00780ee8a5714ac5174cbf802a002c0474cbd828a106a65dc97903a626da65cc489030132de246817e963b00bc0be497185fe09ca2f2c1330bc925b63bc81f90ef9247e07e83f11639244e48f896d12e2087c489496d843a086c491491f9342247c110896c996b12240bf4cad805a03ca0a9c42f011205420a4c149080a054a0aac26d04ce05543934c97806a006a63ec4210889315615e8c98983710841c68444956700cc1e5415582aa099c3d88ab305fe09b413382bd18ee31cc1ee85c9192e315463e8c1a994700cc01b83c4992f2acc15e841318fd31f60058c9698ab1174004846f01da15741e34c1b8dae3262559c15518fa32b417f82670dae1b543d88779105a19d43368a8316b2201c15a8ca284a33084223416b956602e20b4c16902d6094257dc4e309ca206a558cc550cdd055663e8cad04da099c39383f102aa209c2e985cd1056306c416415598fa32b4133826d0e4e0fc407e82ff04ae32d4225866d0cde19c450b8a8314aa17dc57d8117105a013c2e4882b08461de40988ab102a932d61bd8387071e0e3440f881110320bdc1fb806f05be0c52659c423088931f62ea82671056099c17f83f5086613f42eb85cf105a209c2b5857518fa131456a839d0b5e204440c881f0d4a193c46c4cb18a7a32be242855c99530f0c65483c6995b099c4124cab88720f2a654c03501d9329e2088413052d0a4e158829316c932961d884b90635328e64b8c9887330fdc1cc4c97857202946398163192e0f742098ca1805a00c41e24c9f80ae028405a4c9998ee326264ec47d0375326e0c581e69933026418ecc7702ca058c084831c992f31dc63980a50212058c05a813d00c6006a64ac09b0142006a340c06300ae006a17fc68104da099c17f8726982f03fc09882b1182e055a649c57f0d39324620a83588d2f0ad409f829485ff1a5c340826705fe2092647c13f02c50c661ee83e106310bfe340826701fa208c12b8c3b0ef1028e17f80a306e53236003820898c301bc6304c8b9286243c10a8936991315ac5774c778276041c0b0467b8a8e19ea504c41f14112e5609d8b9498cb03e4621468198ca09b463b890e8bdb17b43404c8781fa310a58ec0d5084a2c72642c13b08352c7658e8b169907161c14a4c7798ee1e4c06c871298ef035406d87568d2f3194136826718ee173c2ea85d70d2e2e844118c8181aa) (q (ReplayFast.packedGroup 6 0x151c2f24e5f82622a5a72ec16d02de09b40db4e5b885a2ac272cca6d18d52bc60368af095630c841bf84e115621122500ca0116f5335609581270082009c66a41838052120c0c14c6f820631ba6a8c3f901ce354272bc53d040d39560818c729b03023405f4b5182062d420adc13901fe0aac0ad493d846e360200ec03b003a014a49cc93d1271284e161813f0b1a284a574c3f915d100e61fb80389ca713640e34e51934e260c10789ae9c9f05d449b436d82322a0c1b64ddf886229545368b7b1bbe2a6a726c5fd0d222dec5c88ddf819e377a70ec4d1099a0a5a4bac975033a259248ac915043225da49ec1d303a223fa49cce1d12fd242e49e890b077224e2725c4a70605392616389de84a715ac1294a4981aa29225ddc42117d10dbe06280ec86db0dbc1b683d11775391e33a866f14aa19b431284250afe0a8c099827f1c8b072c0a74e43814e34a4207841306e639061f0815e9c7f142c7044e3d8206059271dc0db11d12c8e5918e398276346271bc4e1129d29361e68a4c983b307411e4e35884a111a719c0d7149138c621184489c5f19bc53684231c0d25c64b8827087770fa41dd431b87620c6a627c3eb189d34be1ff8d2e9a37108c68d46cd80d61b32622c0fd1889146e1c0851a97df2fbc1ad4e2d8846357c6d04e2b8a8e21124fec2a90a0227f2714c5110b0e36440ff8dea9c4f14545654e2584b20b2a711c5330a5e0d72189c2f90625388612c8c4695970b045f949fd942e2a0c2d985b508161bba2b1c48d0ac51276154862d0c662b2c5418aad093a27f270fc25914e538760ea88ec9a9f151c6a74a919522112270dc4831c3300cc0c24e1789a213d270acc5b1afa16aa173cc5905ce0612709c5451a9d38462ba859c9c1f27c44654cff8a2a3822229c4530a9121a61f8825f188d02160e1808490bb17cc2fb8a170ce233fa42cc85910d2217242cc38f10b135561338d5499ff29dc2028b6e93e30fc407c82b10ad6094467f840513e1354e1f88d529c1b013c05c4ddb992a02e25f5cbeb0d4d1a5602886949a83350429a439b8736376a250c4a10ae1307660e82389b0b36143364e0b89de0e8c1ac4d5782e6355a704c0a9072e0c8c1ba43bb883e0eea703c5791a7b138c2ce4bf1831634f225cc4b9062519fe17483c4896312c416e86390cfd0e46191839117e1381617b8be290d30e3c4344e03992a380a42cc38710b136de1358db695cf0414573425583ee09525ecc3db17b12ede5138bb70035380e59880b4877f035c1df4e0181ae2dda6ffc009002e03b26fec2b118f137ee4ec808e8c9b236417a83d70c9937e61e383cb07ee185a434c38310d137de53a83019bca0b2a026c301009937d61c7844a9bdb10f46f6448b878a122c1e34df38a6202f26f8cbf70c6537be019817c9bdb13bc4fb4deb89e216aa6f4c09b13b202d26a1c0df1a85056607f82a502b1379e1ff80e700710dae05a80bf01220dec1b54de58c5e29545974de38c120b2a6f0c5571475377e2a28a3a954710ac57a80d71545377613889449bb70bdc1bb4dd982e605c41484b158aae2c525f1c0a917c5028e0518a269baf026c05e4dd59716006a243c487090a0f0a6e9c02d01dd2fbe24384f4977f373c6d88bbf17dd373e2188dce86370f7c1ed84b9063537461cc8235156d373e2738db1161a1672532c39714c937361558ad89b9730ac6244dc988be13d26e3c0cf17c1371603580be9b87325405a4dc188d613d2329c4290ca536fe1d282df06b536f603180b49b771a64556844295b3108c56c4d538846354a6dcc3ab017d2d1e5a3814e9a8705046a14db780ce03940914db5893627b26d9c3a909f9114e22986869b6310bc044814e9b5f07dc13e4dad87560d726ccc55905cf0b9c1e543a7886a0e9c2284d4f89c61662322c06f017d0cde19b8d990b2d00e6172802b1942328c01c46038c06181c322869b1a9d2f961be8be49b570b7c1fb82fb00b20c526d4c3af09f9369e1fe84509b4b11cc27484dd864a071426e4da38abe10542088bf505ce12141ac4da18846111a6cfc3310b3928f61e28a3d078d0cf618f833c95c310b45704d8787c62c3a5eac58d05822fcc5ea82969427284c20d46578ca2195c54186451b0e16c26cec42d18c515562aa854f08e5284e2c68a13052e136c1954a3b87ea28ea17dc2d505f5366e272833c9b330b642a28d129b2f12e429a4d95873a13f2329c0d90ca5364e2a28257047912ee23e84ba8c230c8469b43638c220d8c0fd4d918aaa153c2864d8f93aa0a624fcc3010951186e1cd89f8863701bc18d41138226186a2aec45d08de15725fcc45517f1363625381909a93118c23685711a91362e22d84630975362622e846502de05b425d81b89b0f101c19c4d85950616d26c1c45708be12f26c0c033030535fe1cd8ba89afb00cc6284cc3998608ea6bdc2bb0bb135e622b84590b2535de30b8d129aeb14e42ae84550ae10c461fa8a3b091619f2177c31100560bba634c45918d10cfe26881c686770cec200833e909b0aac158884c9ae706fc0db849f13d935c60638227041135be06382949adb0bfc1674d6b88ae119c2ae4d679ace32ba4d9c45708ce156a4d8c9b10a4226ca2c5c08300f2106c2c581c69ad3121424383ca9acf116423384f29acb0dfc63e4b4f815227e204ec09d169d358e24681829ac3) (ReplayFast.packedGroup 6 0x1a9432788d90de2112c36584b91cea1ada225c5b30d4e18345e5844a8d73040c6a4444b99be1ada13dc6f504f61bb4360844b07660b4c3788d0f0a5e25244a683071295112e2e585d10e1a0c8435c810d0e0e393422546b98ba20ecc16986b71232305437c444b885e273c35b86f905b62da213dc6ed0dca1bd438083ef04f610846b2866f0cf2295431a86c106cf2a94067846908da118c22d829f15da389412e825f13ce1b4c69986b684f71bd4380838307de09dc1698469002a1bc407a83ab038e112c361857908460d9c4ca86b90bba09ec483c2c51369112e0998425132a112c3378a551c89238e16280a503d90d9e4dd89950bba072c0e6850911f627042ce89c30a5e1a444df866106160d9c47180af120d244e21c8d088973040c1fe8d48875b19f462d8d12842f0b4c16a83fb075a12e20dac1b51226084c10b891492df25bc7284beb97d62d6235cc13902661ae2776c2b91a451c362bf85790e1916ce15185b297fb03f45fe8b588b6715fc28085b2949f097c5274eeb84c6114a760cb6d01ae3b043004ee982722a5a76dc1cf0b3925de2c389768ca70fb43294d0581ae2a9a60fc3f9078925de09f8c1e923310cc684421587f23b6a0dac9131232084410a8976830706d40c14b6196c217f2373c37b1a0a1b9a187c3ef061d3b9e0468065017d3b9621d83c29dc7133c55a4ee19b420f345cd4a5b9682296a5c7c3e90d39128e15c83e5814a34b46708c73171e04f41ee83e307ca117c25181c703d92e3e0528d2d19c2079c0f7813d171d3b7e0b8816f014a0ae40f34d398afe34e21b6c3870a020db2311c2ad0ad6188c5ac4395815a0e52229c3bf077a11ec2294a93882e0d62311c6231525361e161813f1b0e39b2554c25f15512b2612f8ac89dbb0ecc27e4a9381fa07e45494bc189be2f0276dc0e907913b661d98b529cf7111c1e78a6a8cc7198c635465987420ebc32c4e6382062d2a725ce111cf61a42560c02d158203ba62ccca318b1287650e8e4a948f097c530415782622ddc5238156992f14f47314aa19542044253cca7903d927a630e89e8923f096c48f405d80da2c1c02e81230202325a76bc25f1dab03f4769cb6d1da32a8457a42ed8346261a01ac03505d93b3e1d8865881330fe40818c6f1aa2352404c4ecd802a00640a28c1e9c6710ac71949a3853e268a58fc13101f22c7a30fc3cd0c3d2b465688aa6868f00c41a34ecb82423632764c3f90785124e0e68940831310e4559403f892600fc0c44247848e24fa763c8eb03962502762c46709f53b0e16586311d8317dc5534ebf819e037c0a6801b025e379a75ecdb70035310e1318c429d7728641e44e0d810e3832328c651189d2ace01b8ab298f30a9412f8c789d7301ac05a4eb78afe16ca1b6c36d0c553ad62b58c9298c710c463143bd81ae0ef2759c2a9167d36166c2867481f700ec07d81108ca31944758c11917c9393621881330cc23932757c0a51932328401580b49d5b36c42058d9c877f10ac1df4b998caa102c5cc403981d600e2755c267059d052e21580d7029530de215813316da15fc61b4d1b8876106a5bac1311a352c365868b749d53285c6004ea78bfa2954541866f1d4b16c41e684469d47040c15f8bb49d4304c4154814f0bfa285c5418c0107aa2e6a74fc3fd04d203a4738812280cf019c09440b182062a340588b049b7f01ac0944d2d814a34b26d5c13915b10b86170841708260e941cc8dbf05f603141b7808b1b562c62170c41708260e94170808d06b52ee61708065062924f60818bb88c27123449e44af827e163416182968313062430984ae9d3b0b1405685c3082a10641bc83e102cd3a6e4ea854108353a6604c81dd18ed2d9e5b384469d2f020c2688081038d3a560df81bd02ee062c5db4e9387e219d433885f7184938ae71588529d2305cc0b8829a808f011c0f44e8f8f621f7c2a387ce9d1b151c3fe4dc988aa37224d9c9b317593a2e43d886d0a8e203a62fc8c7104e151c4594ae782022b9a269c5bb09a525ae62f897f039a25aa5c0c2b5041526be4d7892492df2e04109821d12dd2e064b98217133d26be5c089ae9d1309645294b8980aa01b408e8302966710ac59945af82322a0c5c483d187a216ba743c4311a793a161c684489d0728ac14c4e8194c631aa73fca6d1c0d27fe4ff8c7c985b03546164d3983f234e45ac4e7d8af204b25fbc3cd17ed39ee5418a7e9cf315d473a4bb987fa2ee471e4e7784c60354735c56b054e37da66ac57f1ce92ee666a81609417108c1f88df11cd50db61b6866c893b18b424e860915060f345dc405d820a01745054e7584be29ca609cc130b8513b627684729ce700ac2454e71886600ac1884e6f86fe31f45ddcbbb0cd939b605281669793251c164894494570acc0e349839ad20f2c1e3835507ee2f22490c90f12a6087c4a24279928e09e44a043e59456064402483e4844324dc0ca893e8433088448b8983043225ba110c2211242085c4974221844208544d34e6b84be2bb2553c25f154d39a61588bcc9ccf040c0958d19016302c4732c13b02bd1a4e27084310aea2364349864a9c870e747214de7820a027c0af42fb80da0ffc21c82df07320e946f3831501c20bec0458bae9cc708bc4ea4d2f8006003c0798d2e9cc303140a24787883e10842128786974704c45d184488bcb)))) (q (q (ReplayFast.packedGroup 6 0x69446e42ed833e236c0d48986833f06640cd819d11c106560cf8195033225d20cfc31d033e0bb218ec965034e25a200ac171000a005403f831c8d8705fc0be8457000a071a35cc7110e5a2d543a6467992c61474290895e8ce711645c146638a2a3a722dcc2c50a2a02b474e85b91825193e1d48d2a8c8f0fa4534463181e6006c08286828c3f07e4155813901fe096c52489f30806187a2ffc26b1b7d16ce32386071b61146e2808292846f0f0c11b83c488d308ac11683ca88c7035c50443fb820631c21bec43b12ed0ce61368bde828f2f943258643085e0c8416d86511a6e051c19c430984122c2a13dcc3f0c6109960368a0c842f097c61d40f587e22b42005c27b0dc2002c69686ca80171b0413286b701f2085c169800b05ae006409880f50e020ea456a84351b660e841f3835b0df203bc376808701ae28140a589110c020c2461340f584ca1adc212837d0262099435b82170dea0fec385846301ea1c1c2ba89bb0e1a10e437c44638e161bd423484630e06145c280895087f71adc1fd8b430dc913ce1ee841c87f711042e4870707f61c0421285cd0e060e1c4ed866f14da04c416984e316ee26ec2cc80cf0df2151465543fb98561c021beca550cde29da18acb7f0cdd099613d86e1042e337c38086f51a161bb41c183ef04ca1b042128131088a19b450b89e50dca0adc2e4870712261be45b88d150dad099637a821719be1c0468586ed0706118c22d82650da613041be800b08b60eac0c0895b034624ea132c6f5042e337c3808d0b0dda0e0c035826501ea0eac6e286c11226021c09885ff0df1099638586ed0dea0b4c23484630e06362c28b850112b2258418588d2842f09ec37086f50de2085c13287010dce108452186cb062a1bb4224866d0cf2183c59b870b11aa1c0c52186cb0e0210841fd85c90e0e2ac404486c087f71b944f286c0862b099438083ef0dea0bd410b86e70de209ec370831507f617142e68707161e03fc71885670cb619b21fdc27b0dc21bd43788265062a0b042c6870107de0bd43818c1b0ce619c427f85c30ace03fc1eb43158e021c2c1f7842104a1099610b86f104f61b8437a8a430d960c54132870a86fb1c2c37a846908c61c0c28b8501095a258218ac6630dda1bc4169846908b6172c2e387030e0e246427984e112ae1be2132c6630dda0ac45e687030ba21c1c5bc86c0842f1bd413d86e10d6e085c38086c11a5a1b2c378837f165204c43378a551b61085e36086b70de2085c37285d70e063434376851b0df21b0c2e787070d261c2a10bc6f1085e1adc16982d50b661c0c1d98edd0df20fb406b864f06fa1bb41fd8217062a1b4c0278265021e17d452a8a0702920ccc1de464f8d6e3b7437c80d70016006407783b3122116ce35b86f108d2116c28c8d0d0dda146c37c86c30e0e13cc71b427b8dea09ec2d9864f0e06172438586b90e020e1c360842517d51ae62d985d504f5193e13d85d30b6709ec37a86c10c9e1c0c2d985d70e0116ce3838431026615e42d986b70d7226d448986f1177611224dac7070b661adc35c81330af21be41f48e6f0de21c1c2bc84310df218ac3378a6d0b3a137c09982d30bfe021c6d645b3826616cc33a86f90cde29544dd46b987062354376464f8e0e1b0421881330dea193c35c891309721bc235cc64f0d821c1c37a86b70b661ae438045b3826615e41f885b30de210e438646b985a626d2327c6c10dea002c00c86f90c9e1c0435c86b701de035c28c827b0dea11a423185cf0e16145c280892c8d731bd438386c1026610c425c86f104f6193c380843504ee11a423683fd0b9e164c35c8ecc8c9f1c1c21886f907d20e1c327844493771094590470d8cea1c3433749b58cfa344c225c0cf0a8a112a386c43105a60b5c52a8a6d029e2f042ce461994c616722d9c1330af239ba20ec43b05a6002c00c85b307890d9e15e8d2284f709ec37286f5083a1be430c8701083e1b043868703070e1124337867914aa18d41b3470d883a1be446a86b70d4b30ac5b6466b853e3ba230cc27b0c321adc331c8d51a19186613d86f50dca107437c83ed1d821b0220ec41d1b521c02225c43116f6181c34d8a9a883b0fdc20e844b0e0e244c378837f1c6219bc53688d518d61c0a225c2d30d821094234846d08c6116c21d8b25078a0f0c4f380cf0a8a2a9430086190cd5107635b83f705a6002c00c841d019e112c21d85b38d4a0f0a225c3f10e0e108c6d086370d8110761fb82d3078a0f24360841d0876151433a8d5f0e0d09ee37a82d304f6112c33185b308761c0c38086ed070e0fbc4da86b71bea19bc52a86c1084a2c5c552870d0dad26d61f782d307f21b041e28425019e18dc6fa470d819e2e5a339cc1b0ce62f922d9c6e504f6112c33182770dea1c0438186f9070e18ac336866f150629542d9870b0b021b045b686b70e1a3b3448ac103058a31c2386c6ed0dea0b4c21e83b5182a1bc2331c44b04f61c0c37a87010dda1c1c1c38e2f1965193e73f866e889709ec37286f508961c0c32786628d870b4c00580190d85198e169800b00321b0435b866304be03f476986f90d8719f468986a58aae03b2331c6c10d6e1c1c12f80fd15da3b4c3178ddf0df1193e2e389190d821c1c37c8133085612e466f86f0897315e41908662889709ec38186e50dea1bb4385857f0b66) (q (ReplayFast.packedGroup 6 0x31160e48994987f24dc61ac1c9128130b616a82d706e2002a511c8f503aa26b2426c1fd14451ee642687b9055a1f625e1c079178530ae03f80ba984f01e45154c1597a61f3a4c8c97303922642604c1c913092fb616a8bed00152fde561898297e3142c0058502802f002400b80ef1aad266609880f91da2052a009c01319e9233e48081cb13392336466819d0336233a466c8cd035223ba470c99903aa23825f7c011000e023a5f6c39f06e503ce004801701e52f964b5807912712f7e03c8cf687cb0f940528dbc97970fe45de4bc3804a023a5e0c0ad00152ef621d8b8d18b23b925ddc43b07952ece01481ad02f928e600380cb14712ec633a872e97572cdc2fe449b894e126c0ca4ba9891a12da5d1c1af15bd2e6e014817c972f05540df4b8388aa2ec25bfc95f06de319a119c233196d2dc615b84bd143615bc5f945118a2215bc5654b69824e0404698461381d2048a109c9451286083c109821112a624dc309890e8437251449b821b121d2ca634c860502912c860308122962f161c5db474d83fe150a377c4310dde3a843058a6d03aa1d32377c1310ddd2c267408b5882af055c3d34a8b884631ac1c68bec92af0a7c54589571c49055e3f287f308460aac09c80ff0ee2055c5e98a97019e182c50b87f114aa29b4336814f084615e45c884471c6216742a283e7066a2ae43f64ab18a8a167a54ec2ab13ca182c3138e7d03ee29b42188a4b019e294c6c98a9a94d32cbc2ce4a3d854e314a506ca83155a3b82504c26b04792816152829f0f7518de212863713c1280e14f884e93ff03c446d823a93b32764520406784d6019a4d1c1390542378a4d0cd13153a28ea4b1c0db1666280c62748d585862352419c71d04be1fa22c4c45519d9161621e835a83f30e745d541139342258c0fc8585022620cc4d1858893cf1f6c58f8760939f315c1f483ed0eb9270e20a841119b1268e20c8ce10b7926862e785bc92c716f44b185cf1049258e0fc87270b7a20cc2c2896304461ec24b1c41919c1191e1fa8ca884f309e44a141e982de05c40f4461f879e3aa22c4c58901aa187c48f87d68b1329c438c436780062ef20fcc5bd0b9a20cc2c285bd134207e42e7841906ce258a0fcc9a1083216f41b38585106629c43ed8833022616142de89a114e210641b385890b0216342b98647040e1f3c0fc8431134626fe3e089a59c5e110a4d1c6c705f61f0c27c84e1134926862c285bd1342251c15589a2936b0e344ff8c6a934710641b387b093430aec2de496394e21f5a4b0c3e916e11cde06d80d50e6d257e0028bb28dd335646bb45bd906616144af8961101e16f420c8d230dd1258608988330b0a257c4b1896112c6044c41985850266257c2e5873b10ee19dc30086070caa1a6c5e18b9118d621b42a28863156e217c1f98c4492c7257c407496190e630b439d46e994e21ef22c2c95f0b1a20c42c2858d0b9a213a2c2c95f0b1a20c42c688071066044c2c2858d0b9e212a2c2c58d0b0a3a4c39745858b1216042c6841908220d9c37484310ae6166c2ce85451c5613843dd83f9107204c42c28ab70cde110c41a46e98d3218143dd8d1d16ee211406789648227044c2c6877c82271de40898a711065044e20c86e902260d9c3b6411382261c4a48cc25b12311a561c786948227044c37485cf0f311ba64af878281b303643c0411392be1e0c0898778844704e46e6411384b620cc2c6877d0dd20fc42c485810832104407e8a710eda0af44b0854502c20f7451e80cf0226088a4b0c10d083210440b08c7707ba32a2374c10d0b1216042c6855f040e25c43bc896d0dd2096c4d048338b021e8420c883312c20d9c4d149618b0225844af887b0b02173c46049618b0225843ef4481890211fc1e149619066258c2c0858d12c217f452a8a170cde38d41e78c010556214a4b0c5890b0210440988b771666033c4b288b8906726d44b1895f137e16042c688330b12081c12d8960937f26d42e7858112c63a4c46049b58b021d924d7c3e91171268e4af858110f5267e2128a950885261e1f8825f12eb0a7c54349638b0220aa4afc58112c620ac20c897512be16f4691497592c625d43d88573026210c44f2860b14aa29b40a7897783aa16724bac9630ef1257e2c68963058e09c44ef8807053e257a4b4cb050249258e4b185bd128d25961fc8a3c92c70a742c68589040e268c12c8963053a10640b08103058e37724b1c2a50b1a1eea2c2c4310ae6104452a8a6d029a16142cd496184e224624afc5bd1351256e2448c9c92b32fbc27c49578c4a18b249dc06b037d1bbe15486ef173524be1ce8ba8923307e44cf49118afe0a8c1658a7517ee18ca478c2430b4e33f2333c4cb090a169c27a4477892211dc33340538076014a46ec8dd11fe23860e688f091bb07540e58998843b185c30983c2823726bc08d8917043a24ba374c7a10a8e1e4a2b0c47f0ac10a2e14586e891b7031c07748d5827e302224ec2a90939234e2128ba288c70fa4231474d88623842396c3a51dcd1c4602d8bf0877b0fb41de470d87ea39c21dfc3ed077d1c0e688800a8deb029c69445078a0e002a171c43b05c50b9e21c82e6884f109c61a46f1887a382a376c3ef1be901be0378ca48dcf015c58446d38206334464c467f806608c40be431d87fa1782176c4390cfd067e0cf82ed034e) (ReplayFast.packedGroup 6 0x27942008a170cda38d41f7888503e20c6c3f841358262109409a88ba807700ec2e28401884a279450b866d089222cc1c38cff114504de744882280770a9409884250c12279450b866d1c6a22ec1e683ef00760a4c44284ef09fe04dc59387f080a3007c0288892861f0de400540519a42014418787ce87470c8c28a8bcf15950c3e2ae80ff0262109445988bb0b9233fc45c88a3070e38c4469866f0ce2024452a863f029e021c05d8eb9016a0e943f8804f110a12b418740519a4201443e741378746365a028c4250262014409ac25115e626ba028c5d3007710942b5825105260fbc45984ff0a0222141c888a2803f224c20084fd0eae0144422889307e2110400f803b0f2a1e046d0866d150629fc6c387968077007c07e83f1088219d433885f7007604d409b825f022e013c2b88d8703ea22da2b8c13f057e39b41f18b73027e0afc736810702121bec37e81bb814a30e40acc08b169104de2208d8710e104d633a866d150629fc43640dd837a2d740dd403b803e110443782371b0e22f200fc0fd07e208342b886bb0d7a1e543c0876b1b42097c152885d0cda2cf408b8ad9142e007c09a813702b2037401d85e28ae31f3c33a866d142e27944364051908a1e4c696805082d71cb464c40518eae22e43e7853b0aba19d43378a6d14aa03f41f88ba5012222ec0288cff00162ddc067816b0a8a166427188b282d7144451282b31a3e35542868a7880a303f41f88ba5012204c433a86710bee19bc52a842501fa0fc43f88261022e013c0288885074a05aa2aec5cd1175100620087930aba1d5a11bc25f046d15762ae836390da066e0fa88b2807b15ec0cd8363007915762e288bb159221b211bc2a707e20b2c11b8e74880321142ae84010b0e224c21e85d30eae0ad409f816308360c7c19187930cea19b408c80911166228c2808cdc8abb10043ab853b93e21f3a27ec441139e1d5c3c986750ce217dc61288228803172445d43cf8b921d6a19bc2af027234e211bc4031be1087612c829f150e2bb41e783cd13d218b208ac2c71b0d030e6d483f5086636cc0618115046e0872177c2ef0ff613943f742ef89ce138c44b411588660fd408a8ca10bae36cc2ea84f9127104566d985d70baa13e46d9810b92d617c449c40c3822a10cc2eb85cf0e0613f41ce8db307ea36a40aa8d89018608dc19b82ef14762684071845909022e5c34081b9094e042c09e8ce085df08dc2ac82ef1ae50cde6d483f5086636cc06182370bae04540aa85cf09fa0e7433e8d130aa235cc16783370572042a19bc4a71b6a06e211bc617046d030e6d48db307ea10cc08a81550baa175c2d7862306220cdc2e784fd073a10040dc853b094e030c07644a7943a129c2b8453b87ea10cc311831108b2119c4d08bf516fd100627e8da91b660fd4219811502aa17542eb85af0c460c4419b839d0c2e33dc374433787ea13f42eb85cf0e0636a42ea8db31d3e157467a8115073a20b427e837b104e100419b881888031ecc40d88131cd2208219bc337103d045608a8da90baa36cc21985d7041a193449083f5112e14ec318821d08021fe2318cda90baa36cc2eb85af04da24ec30b83ac8a77175c08a876104b604542eb8da911161d841f9864d0f3a14ec4f3462399462f1229dc4330bae04546d988971b521754106864d0aba248438183f51532139c4d6440189ce05d44bf4115880236a42ea8db30866175c10685af0c9a24842e78623022a14ec1368cfc8a7713f41ce85cf0866175c6d485d51b66083408a86e908c2119c28b86171a2614ec1fa89210c9a16bc44e84e10c46157438189b104b61d9c0358de90c6104566d484331b66173c27e85d70baa0834490864d0b5e0e74454889d09c2188c447868d037e013c386806b019e1d9c1f9825b01fa04544d885f309fe3ac2346c5cf1b52223c326825704da1d9c1f989190fc22c7c3d14623913a138444787ff095a27122d7c43307ea2fec24089a0880319346d485d51b6608342ae870309fa0e741fa85af19ea100444887c9085a138430cc5750c3229ea200c4fd1b5236cc326857506f6140419b887f05ea15ac3468af70d4210045368d3c8b5f19346d98da909fa0e741bd85af0ea222041f9825b0c4620fc69687c9163e1e3a2d7c5750a020cdc43f874905ea0fcc5e343378a0215d421684e1064216bc3208691066d193627e839d0bae173c6d985d51b52223446588c71136229c685876507e615ac3264d0b8baa175c46385cf119636cc44d84fd073a229c6d4888d041a157438183f519ea39a43ef464d81fa193267ec4fd073a10cc1fa8da90c2e328c374867d19ef344c233853b16fd0876651821d1ac637e2318c33904da31c408080e70c61157622e855d134133d636982cd1ccd24861fa8d67090e268248cccf504ee0834721800b021a24846ff80f10a7e0fd4219891915330b34757492199ea09dc106810d1532395c51d897112412a6654c8cf59a5a2152676c3fd02060492512c17102e6289266cc27102351cde10482188e1f05cc0b6821881b31cdc06c870e996702f401280ba99572fb434080bc8f0f1e1c2234ae587e22d9a1bac50b014e0e7c1ba8ae5082e3902652cbef195932766508dfa988b31144bd45398a7215c25c4c121171131c61368be098cf33cc1338c0c98af0644001c003001a023a5f6c2d717d9))) (q (ReplayFast.packedGroup 6 0x6c2386c3b7139e1bfc35980d715a2278237dc0a509961c3423e800b058e1bec2688b010e2b0b1429dc53b0b851c3605284cb03621bf60d78343858a07ba0d8c2c70bc2132c1628581076e170c4f78c130ada04fc10581ef03620d0c11c46fb89960b140f644cb8a2a132a379ced3109516ee21585ba8b830b0c1f18bb48997132c0b78171058a02940f3423f998208fa2ddc1491882035c39744cb8016126416385e10b8216ec37984bb0b4e16a426584b51a3e2afc05286fb035e3a5c0f346fb899612d410080a50b76170474b83b703ce06c44788dd318b91bce2dd85c1058e17840058d91014a16ac20981628dd3074c495434d876e0d0e077802d12710c0e1a1834d0835003e00781010605143628a800b0a191af60ab87f48cf7036c33d462398f2188a35dc3830e811abe0538a648d27035c1f6842b154e17d452a8a6d14d1073e0fb81cf0501193e1528a968c471f5410bc0fd042d186612f8ec2826f066c30c85cb026e18640cd86230eae1f3c45d80f90552300430786a90dde18c62e888b88c4722ec6968757026e33544224619826e18643ab88ad046e22ea30cc6190336171404d8d870eae04dc45689871089186609b8757115a2d0c3e745e380d60ff408180a519da2f5c0af80b504d604ec656453b8b02178219ec4e501120cf21e7c25f14a501a61d2813f1cda00ec1ee83e117722e7202fc06900be2c5a0cdc19b026d0e56160839d0a2a0ddc1ef8bf2826f21b404dc793026e026c1ca8d210f9d04de2f185d3026e224c04d8395079e178c6908ecf0b9a1c341c48cd30cda285c318853a8bc7026c1ca8d210f9e0f3c09b809b0262224c21785e3089219bc52a814f0112224a2f1c37f071a178c32788a08bc70e341c488828a772d9445e43cf879e174c1e785d7079e026c3118394879f0f3c2ea88ac89fb09a4276c2b3059d0f3e1e7809b072a04dc45c88b31a42224c21784e1117618643e74401820a04aa1e7c5cf11590ebe0728b20872b026c72a83950ba60f3c20087b7108e0ebc579884888030e542eb84010b5a13f44564401872a175c1d784fd11610ebe2e68395872a395404d4395872a0ebc2ea840110861f345af88aa88030ebc2ea8395026e224c21784010f6e21041c68c2088030ebc1ca84ed0baa10043e544ed96360e521d7c8b3075e211c1ca87b7079e2bca1d7c395026e224c58488b8872b0e542e48137109217542e488b1116e224c1c6842f152214ea1cac5e3026e224c217809b075e193c1ca8887115e211c1c484ec872b026c09b83af0c9e02a41e78893108a10bc1ca88b28c9f01b46bf43958af2193c15d851503da070463586910d321894556827f072a351c442464f916222246dd8c6a875f224c1d7889f114220f454588a4875f224c21783af0c9e22bc42384ed889219b450b84ec8c9f0f3c449864f1082210c0448e5a8c9f10bc25c88b2875f0dfc1c088aa8137026c3c943298262373a04dc6bb0d5e34b435e87cf013604dc34986fd11761bec1d786e9073a02a465980bb011e0ca432743af91260e045bc8887075e13e4379895c8e1b193c3df46fd8b9e026a379c4e709ca22d2349c09b0b9e04dc44988bb0d261ba41ce87cf0de61bee5bc88b48de7224c375c38b12951ba64528b790f8d1a4e37487d10d261f32374c1310dd22bcc45a46e98d2622e2357c6af0d7b175404d46af8d5e1aee2eb809a8d5f026c45c85e3108a04dc4498b09116514ee5e987d2879f04c409987b681371e4c35785d3013614ec3aa8d2d0a761d4c09b8893071a1abc1e7842f18421c5229dc09b1a5a22b435785c90a7622ea357c757117204dc45688930cea19f433746ad819e2b4a346c415082e0a5233eca6d14aa3ab204dc09b10890cc60448d9a8137026c19885d31171026e4568331139e04dc449809b0f2a1e4460d866d150617245ac8796813722b419889cf026e224c04d87550eb2306c3368a830b9231d204dc8ad0662026c2e488b88abb04cc6d843318f26211445681370eae15e40998893085a19d43378a5514da31242ce83310cb904de33e81370aba1f3c54f83dd15a919f609b85d50f2604dc2e786311171193e4448b79110d19361f982f50a022f1a318cb79117515762ae88448c4734843e58131115e34843e585cd15e622c22aec1370aba175c4594609814a193a2aec1370aba178e2e788ba8abb04dc3c9857f0baa2d643508a6d1d0e22e209bc32d026e22b21cac2ab0f950d8e12d8924828739fc35041378f26007e2ae8363003e050c44983ab12960e54052800b16722d4437583830de5007e00f855d026e0d8a2d7c5fd14aa285c3378e7a826f13f409b85c510da1f3c54e88b8826f21b409b87ce8abb050c72a801f0aba17342e485af0d3210944598e07117116be3068c148ae311ac00d455d803e050c72a84fd917610065af87ce82d701b468b41438eae050c00f898710d9050e449801f02861d5c33a866f14aa19b450b816b057604cc2128401182913b65e987d082d7026c0b54401814a3b7c0a7808707ca02ec64c8397001505ae3aa875b16be1c54212857f0d5e1ab4156856b199e1cfc15c816a8287173400f875701372d8c45d40859b5e08f200fc793003e2112028c3ab16a500ee04583270286026c042401f803e00ec028413589d213b2028ca430f9d00ee4498051088221b401d8135161e) (q (ReplayFast.packedGroup 6 0x2a944b185fd111e2fa42628579086e232a29bc21700d21d9c131820d076e03c406d82c704e2243210bc0691a5a2154099882d0e121c2c0c3842b1c8622a476b876707fa337c591889d04ae0c84576862d0c5e198452a8579165e232c067843719da02c42284187842e1c5429b821713c219b454181870aca2d644034565842e061c29b856507d21c5469287b08acb290c29b821713c219bc52a866d1506061c57e81b08a6f085c0c387151049114e229823a894b0a8c15487ba84ab04c409987ba830f061c29b821713c219bc52a866d15060fa421582a71a4a322453e8a89094a1f7c205825d029e1e9c03580871b6207d40e581d50f8616843ed41878a6e085c4f0866d1506061c2b78b5913c219bc52a866d150610ac36e86e10e5e0a9c53e8a89081609742b287e4830f14dc10b89e10cda2a0c30e856b054e29f42da857309fe04fc05282bf1cda07bc07b818704aa0a522b2c06b1b6e34cc06780df1c05030676b80c08a6f085c153856b0856193c3ae85690a6e212c2bf8b5914ea1a8412b825d14aa1fcc6e3814c8a6f085c153864f0eba15a42b28537118210ac52187d714a62cdc12e85fd0fe6053c0358087039607546d888950b4313bc61c88e103ba26da2b4c2a70ad61bfc380812f081604c40998a750fae212c12e81031bce350c3f98a8d1d7915960348549858e177a29bc217054e193c3ae86ff0e0210ac53f8b7902d22b3435087d70fe6095c52a810317c236dc5468ebe842f01a4461821710aa01a476b8767053e10ac4f08a890cde095c12e8a550ffe371c552421780d2230c10b876713c201a43368a1713ca290c3f0421780d2085c46144c79a3a2022168cbf105ae30c400541b596b229bc35085450c4e02120b4c5750ad103061f68a4701fa1ab412f856b054e06d42f985f50bee196c168847b0c3a2a0c503825302d20304127427b84c6035c6fb82cb07aa09ea042c1330afe0a8c0428aa4852715ac1494497898e30da060c4970181021606780848a37041402a812a899315ac28d41478a02051a263c5a10bfa180452a862515061954317827f099209f2229cb3504710efe1c9856483f710ac1df40c18a6e0fb421584530a9215f434385b70bf6131c0fd80c10cc91a4e07e83ed0ad61ab42f9865b054e097c30e8253092e291c12785370bea281c541842b0e2a1a4c53e43bf8b422e641df45b1815a3a8a2b4c25d14e51326264853707da10ac2d882cb0ad23baa308c6110d411cfe0b7816d036d1cb62158547149a30ba38ac0db0cf51ab61f68d048d2715f4229467b84b239aa327c0d707da1862034c0690c9d0bde17b8d028c9f19ec2e2864f0e2a1a4c68e86088c9f1a4c35687b10262193c38ac6930d5a209468087d68cf71a4c356867b026234041528a97104919ee3d887d70cf61f7a386c25d14a51ab635680698b9601a421589150c12292c52980cf04ae09745f086fd83ea1fe2379c3db07c617fa2a7c54f1a3d1ab6349806908561ab41f484470cda19bc50b8a5514da1bcc0fa89e50fb6171437dc7bb0fbe15e44bb8c408de71bcc160826b17911bce4f281f10f4d1ab637f87010fae04c44f2860b14aa29b40f881f51b62053c3f988bf112a021c0ea806b0a1217141d588c10b3a15e44258d431596376c1ed83e300cd1a4e48a806881cb0a7c425406781ca019a311c0d708562db40a681310f75186e1db85950a8e35722e0c5d10ec901a603485cb097a01a42e585c118f218260fa87da8b8301a42e58d2d00d217042e384ca8b830b14696806901ae0fb407e825f0d2618647698a0309c2182441c44cb84be1702034c4cb00d21c6415284a4899701a406b83b7139e2b4426545c19daa214a034c5c1076e273c215875d088e19bc5368a5500d20b1c2e28d870eca1cbc2dd857912ed170603482c70ade16f62e28d868adf03f412f8c3b0de514ae06d890c899727843ae8c790fad12961db89cf094a035c07e825f13e630ec3eb44a58eba397c38c406980d207d43118760893f1514231406980d2127c252825f097b07d43b044a5876e273c76a89750eb906d62158af514be0ef2034c069058e06d47248271027e0b0c2c68e911cda16e407b83e300162af425284af0386076c5ce8029037a067c25e44a5827e0b0c73680f707c62af408381090b1a12946748195097b1c7461d87f2836b01a4163813f0586163474885111b0e39b42dc84af01ee0f8c0848107001623540e181c5157a2edc2aa81ff03b614340bd81b504ea1a0406e41b5832a090c0dc871d0fe620cc35641b188562ccc0a6818381ae1c9a034c2c703620b14034853b07c639b409f818280d306c403481839c92127c76a875d043a1c9a034c499058a0edc0d880f1058e04fc73681071c9209c40348673147e2b7c10481b50e4e20945be87e280d30b1409f8e6d04e2041c2de8e910a2a002c24c84a5035e060c2418a15096e0a5c0348ccd1445129609f82c51d221454005829703b6070c34081b6893f1cbc10b884a869b0b1433180ad07c6059211fc90f12920ee44a941b1858e06c411f8483143612f42b78714847f02940d882c7076e0d342658275058a0d0c29d849f19ce129451f823e8997170455e434d893206c451f852b058e09d416289ef069a090a0d8c4cb0e1a1bec05386fd0e1a1bec26580a70c3606c425d856f0cc506c638686fb014e) (ReplayFast.packedGroup 6 0x2bbc38e83ef00de1d0a072c03b01ca13cc08bc03b0a550396072811700d204dc1be8587027e10ec56382bf07ba03dc08481071d22310c2b7840b8aae2c5c075c0eb078d045e0348137087600ec24b88c31cee0a9c12f88250aae27dc2778895085e022473a82cb08162d1a072c03b01ca045c279c98710aa39dc279411784ee00ec0728ac701ee310c08b803d11950b4622d846d05a115be13b803b007a20b208bc03b01ca2b1c07b8c4307ba09dc33a866f00d204dc24b802b007a04565368a551d5a2272072c8c31cf2230201dc0e500760a7c08b849701ca0a7c2e2856f022a0704164456f95521d9208ac1330af2045413f42c98a12238a08ac579084a01a409b86290c4a2ab430286910cea111c2248c4116f62a6c2ce83e7066a033c2a28ab90e9100ee07281150076045a161c765167e1f7a08bc42515521c64386813113ca1c743058a1714aa19b40a7844708920fbc043837b0c8a1d0a01dc0e500d204dc163803b15521cba08ac49700d204dc08a81170b8a0a943ef411785861714429411585920a7424b850701ca04543978a0507e219d428480a5068603f4337867113de17dc08b804f0add17d656285c28adf1b740f8867d0fca20e40c581ba822b04542b782a50e3115be1638497022a165416480e507e219d407e86710bee045c587804f0ace34ec0f88c470f4e0c6c1eb87c905ea1f0208ac595022903963ae856f0eba125c16385c51182361c42580e50af204cc218825f059618b4317862514aa29b413f8edb1881178e1c3838d0f821f244fd87c28b830a4c2918c208b771f84744882c8b6f230c3eb8b79118116d62da885505ca20b22dac67b01ea201a24bc2c7092e177a25ec10313c5125e25e849703ea213c45f8069033608744138b25118e245454e87da8ae33a2410e87ba897b15c425e81f50fb616c674488268b5f209474487d68ae32bac24b454987de1f0225ec497058e01a40cd8b250bc1125e25e8571168615c42a48497130e1eea2b8c4970eba15be1e787d68a930b1c2a485de8ad33a243934549892e0b044a382a50c1114ae4258cd51185125e24b854889e71cbc01e8854892f125c2798987097913ce034819b058607d442742c3858e00ee161813f0b1a3a445638d8709e600ea252c0d505c9125e0fa88be80772b1c083810907ba361c21d803b1952336c46a403b887604fc2dc85570076284a225c4250b5e2a921d9c2a91492098c06a8403076510362a2869e87f7039c17643738af204cc212837287ab143456542e5853e255c6f28e2484a70b941e4424f854e2f3207ac2a3084a15fc7538aa4807b19d433885f70cda2a0c30e83f10ad60a9c12f80fd01ea094c53e8d85049e045c068803c86030a9c12f8301076500ee55c803b16310ece53a82cb07aa0f34596432b82062a3409f85870b62379c20d857106550dce576862f0c6a2954536840d1b3e312218bc037062d09be1b9800a84932e3434742178732112c55b402b8872029401d82bf17da2ed44f781090362006c01581ba836305bc0b881e681eb03d433a4187853e18620a3c4cf09e903063d882630e3101a60a380c1042e01a40c38cdf07fa10ac0d884370ba21314228837b073a1c5440c88271022207c1f582db13fa140417a868b0c76149418641b183621c5410b41b1842e01a45bc882a80d3061c66f83fd042e0edc1638069086e174426284510e060e740d8810307fa09bc07989e280d3061c1fe8069076e0b1c2af89530bb63a3c1d98b4d08a106c63d887c30fb61f043e480db0a021942060c147042e03040988bab036103060a38187018217441db80f1042e157c1248d2d092e1c9c13dcbff0ec903060a383b701e2061c16385690b2a10dc1fd827b0182277c138852a84f7085c25287b104f61c621fdc2171a5a1c543d842498f621f7c38c85750ca5051e12483fb028d132e69980df0add0fee10b84cb07f6294c58d825d0fc9132e0c382171a86132c1d985d10ade16865298b7904ba1ff22b7c26b00d636dc39f8d3b017a14de0058c9489970fec529825d0df90fee2158d33019e292a0a3c2490996061c1fe8537028e0ecc2e88451169a1f7a0a3c537030e337c1fe821707f61eec3e187db0fbe15fc21b84c508a21f041bd839d028e1f221fdc1870e06337c1fe8217076e178c72183fb1cc60a7420984c50ade15fc4278839107e2f3441a456f94e6095c12e86d1164514de0c38cdf07fa085c03485750a6e0ecc22884131cc609542b2cdcf0f8514de2ca85648997061c12483fd042e290c66f87c309961f7c21b85d1098a11443ed82a70f820e745e687c88997061c5218cdf0f86085c2ba8a7d0cfa1a82124c249042e0aa4719818709961704154813115b9132e10b82a91c6612f2124c249042e061c1d98537092e1cbc38c80a50176021c5ac8a450b75125e0c382170ba239e42654249841a085c0c385370ad2165421b80c1094a1c6436286c90f760954311857f092d030610b81871c861314060872f0ea215ac3a182a716b204cc2bf8a7507d60bd435086a70cbe189c124827c8183030410b456980d2159616385da8a6f085c69687190d8a1b2473c869284df0ff408185e3014a09bc71c815e842f01a410b87e118f21d9c034842b1496294c067825704ba2f843ff42178a6e085c06d818700d210ac7218cdf1152227469688550266))))) (q (q (q (ReplayFast.packedGroup 6 0x9364dc89a7049a26321bec61116b10dce004887c86d7002439d432b91ea07444b9431b9cc2106a138c54f0a2210f427889f71b2209c42aa431199a23752180c1c9039624dc60688ea85db15d474342e5885610bc44942d39c7a2f0449e42d187fa0e9c2ed42a7849e2d4a138c59109b9099612b896e849f0b54168421d84d20eba108c58f0e9907a62968666836b10ac1de41b181361e020c3c3f907f505a639f8e94829305cc714412d9bb22eda094c42d0c050176169805c822b05c474c40f58a7a2592058c4d50a063692034c4c1032900ee5c683ac801301a401d8009033618c401d8069001204dc0cd86f70df2172c45d8a7f0d4e18344f28ed90f9d002607a8009007610cc1fa82c71b663b7437a84c50016171c0588103164a35444f180cf01c20cac08a81179192213c5aa8826822b045408b82e5105a207c408824f103102c607a803b0012171c21984c50dea3b746d98d2d01621d844648cd5109d02c608a8117016215fc73a87490ea22f343a140b180761d9c44784a507e620b40588186822f20e441f8835179a215208ac29f054e215207ac009007610cc1fa82c71dba1bd400585db058a039605281b11d5d00260048edd0075002601d80e5001203d45928117022a36542e385bb1d1231ec1494115964a00ec21987db1b2a13143e485c70f82093c2dd40f58012039401d80f51bc2171c0678115079e292c2178748822b1c6418087e081eb0b1c4ef8a53007604542e387e08013039407a80090fbe3a24386882b1a6a1ff2004c2c7007610cc2ed84c507ea1824098812915d203a42ac8551062239cc0918be7024a002412b80f707aa28145284129807610cc08b89211c6e16c208bc1490f8503d60fa80f4822b1c6473b87b081eb1f6c1e7876081cb36cc01d40c18b4e0f0a058c0cf1bc1021663087c0807700ec058406f972a00f201dc0850182039401d806f164a109424b80f5022a303c2e285ba822b08743d840f58ae2201a060c2c7007603940378b2507f212f40678915010a16d2037c03b01ca0fe407a81150182045c04284251346095c096844b019e109401d849700d604a45ee80f700de29ac50b866d088e0fbc10e8810822f039401d80f50182045404284251346045c096c25d02ae1ff208bc425022a030401d80e907f2125c08b85ff01ee29ac50b866d088e0fbc54e888c818304540428a0500761b1c3ef821d0f6204b43d3825d150e0dcc1f780c10f8504b604284250076125c08b87c107de111c3378a5514da1bea08ac085084a00ec24b87bb10a627942b8870d142e201c0ab866d022e111c1f7883481eb0b1c48a85dc81cb125c2128085007601a442280e501ea1f3c60785c5117503d637b86f916a624541bd8beb117503960998069003e22e42bc8dce816302144258497007601a445680b1010a212c3eb8069115a00ec2d78b25153a2302058c13307f21bfc380810316a601440528e63122a0ec4058889519a2104c461848b016a10bc06780e9010e05445ab882481830bec3e04085810a03942d7842501ea0a9c060803b092e04541288c211d120fbc36a88111c0a0bec40f837f0291045621280c101ca00ec24b86c70f6238943198aad0892111c1f787c11c0a0bec3e4837f0f8503d601d80c101ca0b1c07a81150b76125c212803b01820fe407282c70b8a2c3c1f18119025a3a24529870d1496095c3f180cf1b7d05267448818825b1f7c3e1842503e219f43d3866f0636152422341198a120b040f4856d0a22141c2c68439075604d426e853509022c0208ac3f9020604fc5758a8d097a35246f38cd10e122c4207ac03b01ca230c57585ae81cb0394060808500762c942d685b7084a0a9c24b81f101ea2dd412885a107de045c44640f5964a1f7c3d38c89022e1522072c03b01822c9407a88cb010a1f84072842501d2350c09887090e1600ec1fc849713ca1c3430587ff14aa0454035814f05da0eac0438dda822f01b407483f904d62f7403740f5807603940608b25010a0b1c58783e300762c9407483f90bfe07c43d387fd14a6279412b8a1704ca19b43f583ef1b41039606088c3007602143eb870d0fe62c9407482c70de62c3a060c085092e01a445687cf003e10944f28a170cda0cb43c3844907de0dfc4428e0511450216521803a807b040c54689688077125c01d8085007a1d7438c8767084a04c45ba82a9181e2a3c161872f0afa15ec2b48069026e10ec35a86b10a32155c4fb852d0a5e254c4a8894d03e211da01ec03d010a03940608eb31c8e1eea060c117007b021424b80e5007a03d421283f11d6619d406087b10cda19bc06a8c43023229545b383d302920534027808708120dac69d87c881eb00f40728085104a0ecc3eb403d84ee0834072803d01ca02140348137092e1f5c09880f905523004305860f14aa1aa437788c10876155c4fb84ef1b622252072c08500761f845a188c2810b00ec072875d0ece10940b4872f12220a8c2bf80f5010a1c9c108812d0c52189c55686a11d490216212872f054615fc75380f5019e244412b8069026e06d421d8557078e0f9c223866d0c4a02120dac4250e5e0a8c2bf8ea71222095c0da876482d3039401d87670d6e1acc0348137058e2b1c15f83dd07c20424083856b054e05a41be89df04e226a21bec43b081505a601d8767054e1d7424b876502d2) (ReplayFast.packedGroup 6 0x1c4a2b7c2d90add15562aa8aec8adf190c5368ae08ad320d41cc88448aab3964317454f8c9a1e1205bc0a5016d15260048e790f41151e5368d9c836304dc0d8452b81f20fc45d24507800e00b439b450188aa1402281c48909f5140622f84fa89e721dc004879c89e321cc004879889bb264c48e83b913390b5e657821885ab072c47d4107820e3992137c2d505ae09ba26ac3e1095113066b88b0a897b23a447c83b9120112de0cc819d13551296022811d1d95125e69f8b048917104c549444b847e026a1afc41106bd036606c8722861711b416b850d0615081e661820680970c8c02544319ae204921f3c00d000a01c2173c2ff04ce0b9a0abc1570ee50f464c6898b0772246a0d2c3d111ca06944d543d18352069c46f43b583a627120d0c1a111ae06a44be41a183460684472430f926e074c4a7430b85aa0c3a029c30b00a50ebe0b884d51ca5014e010847900a617b467143698f3a14043c7436386c61e24273879e86c7138c272878c86c3116423384f485c713642c9427b81ae10ac52a8b3106c1099619085010702197432586a107a20da2031c063022e02ae41280090baa203a04cc9f70b56394c4b540638132045c031827b021a03c421d80ab04ca16942d382e317ee00b41a4836f08350b8e13d8099022e018c05582651afa169c2d285d3021a03c44af8c5d09a20cfc51582e301da009c05f8363076a02a405a43638b4e16941a08d1b051a312a076c0ed06de35ba132c11701320434078843b12be0d8c561802d01da0dbc06382651c2a161c6a583978926253a132c96b049a099468d424d864a020c515868c80c7043421b806301e2257c12683631b662b0a031c5d10baa10dc06a810d00120e5c09b83af0b4e21dc0318c0d19b1018e00481f30fd238ec04481d10396218c48b891d0752314449480630a4602e40f0892c875f24ac0e981d5039a245c71d891d005e2ea403c89f71a950e5e01d8a3b122e169c374437391d6074449b436391ba24e470a82658b0e394a126c3f50ba210dc2d285a7090e344c32380c50c2a0932124c4d11759045e04c8249104a026406a8117021a03c44874117813209244608099021a09ec4af82650492176406a88c30aea045c49b8d7d0066275c70c894f01da0dbc24984e7018e28ac0e38895052a0eac4e1427b99020262132c0990bba0926086824901860eba124c009101e0354086824901e225c41b1424981860dca08bc43103a60744594859c8133045c04c8824841f2e6c0be8033024502b665b824902f9026604c81170159026613d811701321d742e988bf09da09b40f987f2813309ec08b80990eba34841cb844b01360f9c37f84bd112a083c167826d056223dc58e84a4841f0fe4107838b0822104c24582650bb1122e5c684b71752332c22c8d8f0791099613288ff09ce2302132c5311b8a32d2107c2cd07f21764767820f17de0994208841309160a0c03c896f1ad628aa245c96b092e0a62132c003197e3284245808f144e01ec03c899112d637ec74d848717ea0992107c8ed041e23d225ec099022e09ec3ae8d21072e112c04d843907160acc167826d056212964bc81750fe5083e1078c5d050623ca24bc20908ef1164762444b85621cb446043f394c62f6a1f3c11704f61d740448895010e13b41598dd908720e2c48981870bb20eac6dc8c5d0176047402a811f03b201fc51380f5019a088436643b382021a0a1cbc1170fad0e2e1fc8b8d18b23b22051c3970646028c589427b8156045e04c83f30baa045c13d81310716337c4158575075b373c40c438b8262337c061809b05ca036c32c85d7075a0ecc44d888d01120e2c16d8c4f056215ac32b43b381b6353c617869907d618140a9887e875b112c463427b8e4e04c406183e70135045e2ea827b0186337c08b83ad0f62146427c8afb1a420ecc40482ad057226da1d6c5d71052157c2eb84f918be313440b411799be030c08b84770a3213e404d80db0abe0eb474787c5011213944998ca5120511de28c84f90136151c271855f1391045e08b85d70fb5045e69085d7022d112e61783eb11150eb669083ac84f7030c13d4427884e1d8c2738746884f138c272874a84f71c9c04d855f01e209ea205c5470ec90fce04c840b086e00241f985d10896066c1b583fd098a203c43b885f10c6114406d84e50716109c1ce832110d5112e2e8843700123654262887710c6217c43584e5085e02241c583210d0a2362219c00910d90fce00483f2881700241b58cdf101e21ec431837301123a2c2af886d120232945ff43a7874e138c2728864874f21e4273886086e73b742ed424d899e13da04cc099049a230a082c08b0d0604040828158849b0dcc3b3882d0baa030c04d813101b60e9c12681531196181c34d8d5a849b337c44e40998132002443a87d9049a1d7a04cc40b06e61d9c3f085d50131102e1b987671a421f82204c2ab059a251a07ac3f901ea0f1a1fdc2b1159d0f9e1f3876487e7337c39d43e78a8e2c3459943d390fa2de443d43cf8012203a1b0c42b140e19740da831f06c10ef60048830876720645848806875f026c0788ba0875b2d5442942d38aea15e442a424d9a4202b6461882516aa212a055c00910e502661fe81031dda31bc15c8413027602b405585d7040a349c169809904da026c2af8d8d105a09341d3c5471195)) (q (ReplayFast.packedGroup 6 0xb6417b87ac840b17243ee41db8356070415d8d14835706ec0e085c9013604fe01581ab027d07060ed81c1040a026a122c0f9060908161f48d2510a9076e0e081c380561eea0e0c09b18220fa401587e10afe00ac21287db0ad60ab46498ccf0bc506ee608809a835700ac32a871882f7305c04d414d952e052614e82ce827f1a9438d40eb9a4a215a06ecb2f1cdd0146004886a805700ac521805101ba0ef2028c02b00a203ac1d880dd00121b8c15340518056040c075827701ba1094004805119a20dd400586e310be32641f7829d122a0e0a028c0dd0012193c015885f00a2218c1c48c7d0cda2a0c5ac891510f9014606e80090dc600ac02880ea81ef05cc5a040eb8056245406e868e81cb0ae464c40dd9caa00aa053c85301b618da015c0dd014e00ac4ef8c87014e0daa06ec02b079e029e0758e931a5a03741a680a7005603742e680eb0b9220ac41385c907e203dc403881902660592053c0dd005603ac33a82bd014e002c196866f14aa201c072864481ef208440e8805136a2052075cd2d01ba0d34005802b01ba0af42e480eb18ee081407280f6821304241c386ba82131d3c1c7873c81ef026c078855f12e2036c20589271262091449140eb80561c9a06ec0eb07e219d433885f7184a00ac06e83ce81d70dac06ec0dd1d2600ac09f80dd0cea19c42fb866f140e19b41f883750016174c15c80a51dbe31cc69680e5021209bc07b809b076215ac5b1830510050376015813f06ea002c07582b9014a3b7c69680e504de026c1d883ab01b603745cf86b881d700ac21287291a5a03aa09fc68f094a00ac15c8c7307ba04fc20e80e4827f25c416741378cea19bc52a891f0cee2142084c82f10161b6434140eb8ad63b7c15c80a504de0dec355872101ca0ab42bf8b8f01350376392874516aa1caa015c02b01ba197c22085bd005603742e2865f0c0a197c01580dd0a121a1433a866d0c4a0fc405282c9068607041de81330ca638b42bc82810cf6033c2a281f704ea06ac120402b829204fc06e865f049e0afc563859118ee37641ee80f702121a140a68587162e0a540ff802b02f603ac09b417b8cea19c42fb800901ae2bd43178b9f04ae0984419805f10bd00ae0158ded093e04da0a6c6850cea19bc0a4865f029a18bc33e8604829b19d433885f707e22b1c08480f7057e376463b80dd005604dc06b8111009e06ea075c557087603aa015cac707ba00aa0a4c1490cbe0ef20a4c1490d0a19d43378a550cda2a0c06e80090cbe1094099855d082a053c043860309de2c541d5835e8293197c22085dc81bb002432f8425088205240a6813f057e2b1c2c88c771bb203dc1f1810906762b2c2c688d5095e16e40ed81ff0386002c1ea868117aa05e44ad80dd04ae08a45878099162a12d4138840f0336184c61d866f0e72190c16d414d8cbe0cec1b58687001220c433a866f14aa05ec2c082c50012109422081330c7605340a7819b019e10ec58a83c7143e2eec6b48e9707b6198c29d885917a20d2c0e589948677110432f85de85b70024399838d09ca022419d8d0705b61cd455d873082f715142ab84630335052632f86870d160afc5638c7707c6042413a868f0b0e04fc15f829703860a540ff8cf90cc6170c1ea800b1b22052458b84d302f616a421d8243158224e2347c4410bbd1a2e343865f0d0a002413a88310cea19bc52a8425026618ec0a6819b019e155c5dd8a1904851a1e32f84410bc11a1632f836a8d071954072809a8cf710942bc86750cde29b42ce866d0c4a0fc432980cf1b96192c2a28133039e08f2072c2b918e6039467045f5831a076c2fa44a588821762193c26d09490936193824c80a706a402942eb8aa60baa238cb251795093e238824e8377093c0dd43e585720f92333c0111471052621e81488c37083430d46659812259a028c24f00a100fe0ce803e84bb002412e465b8a8a155c32d405f9bb2161c25a805f02d116462c88c0484df09bc6598c988cbf0ae475584a28cb7118c04d463593c21e4a175c2eb1775184e42c89db0c6a111220ac55d0c890c1606b81b50cb60c14088439f9c7e0e7c6b080a9081e105405d8cb31bf50e0e435883110fa0e0c75a449d85521272306ca8516b10d4e004877c868f0d4c1a3415b9a76002c10e82690af2108c30981230136037c1f4856b055a2d6434e86a706f6183405e8091192a056c36346578d22283434c465587d2195224ec62d093a285c54184050806297232ac0d70ca728046d046518efa2de43dd401f89c6191c2cc8a67003d193e1f4885a8c9b0eac001464b88462962072c41307ba0392323c4e301120e345df4645803e18ee09989ba8c6b0fbc39844b981d218ca08cc3db0231094e1fb825282cb10b425c40a7814e1abc1f081648c6710e46cc46319c5e19d2317c00910c5097612e87708c5315fc70f46238aea15fc3bf461982660954721883e81b30edc00480d701b11846004878a8c1300243c2460782721dea302c7a1001221ea2dbc13101f216da301cb5910cd011602280708c0315fc13f45ff99d607b22fdcb1b0ed917b620183fa82a72d840a945bb96f221f22dbc3ed168a035c55045b595021a422d8c1310f6916be3d1877d055e1db22d0c1d90cd10da63d1878b0f0a1e3c1b486508b1f03e40988aa28afb1314326885e8af70ea46c045718012) (q (ReplayFast.packedGroup 6 0x252c33780b314aa23ac5bb81d1019e24dc3198cee80b3016403285d9001737642c6800b109a04b204bc3f101f2179c53b4093803a099c04984c3012e23444a681a90e39025e098842514ee14ac337809114aa2aba049c0170002007425280931ba2025627c8427129d024e6ec800b0b1a005c12b852b1aa6024406780b5073221341fb8003193a04b4585822904a5007627680008017002c054801c80e708ac75d400180be00ac3ef807300be000444d8bd30c1629542ae407390a6017e03985790266017c000802b0ac901ce0e1805f80be01cc0008a710af204c41d6405f80be000400b809507f220e4049884e812b01cc0988807014e1cba039c00100e6025c134801701d20fe45788b691a2a185c14e82150a8a025204bc05f00e609a404b8131109e0e34718866d142e05244ee4097800220e2039c00100e6025c2e682230e922a2c3b04097976219bc000867d107101ce039840900e6125433d8766812b2e44716861f0d21024e1c684e11c6219bc52a8a6d16ee16642a280cf0ade0f2202fc02b0b9a017a000c0970b9a005c015842500020fe40498853109e1b743dd82fb106a110c3378a5514da2ddc0678e131571024e00b802b01261c143ef88c705f6267c4464093802e0fe421c8093042e03ac1f7809514e2204204acab115d1024e00b802b084a1f6c36382fb137d000604b8017076e00ac06b8853109e1cbc3dd83f101f219d45d2866f0ce2024452a85f7000215a441a80cf074a30647068110800300ac3dd8b3f19fe20fc33a83f101f22e940488255014e201c336829d0dba1b8400b84250d2a1f9400085510ab214340f781ed0bea159c5814001805609543dd86db0dbe0bd41f880f9174a024c04a83870cea19c431f866f14da29540538439076e2ddc06780d101a60f2c00082d909c63a1c344830d0b3215dc255854a81af035c06e80fb0eca247c41540fb802e085c07d84251349037601582550ec204dc41340d781ae00ac06e82ab058503760158255002e085c204857901f603742bc842501f60fbc71a86530cda19bc067862514aa29b411e8c49039e167207dc88b0c621d0a06bc02b0fbe1f6c3188718812f005c04b83f901ae232c384885505f6223c1f780eb9c5a103432940d78056035c00b809700562d7c0758b550f6103ae0c383f9097209a40748d3503022da204bc02b012e232c3f0885504461d9a04bc09710a61cbc33a866f14aa29b40158255084a053c0ea8e10812f00ac2128b5f012d03762a283ef0c95035e02f8852812f1c641f88096814f0c5433a4097888e19b459b860d0f7501ce015805f8ca2215200fc43d1bd5005e04d801f1a3a017c04d801f002e0fa403985cd105901ce2d6807280bf007c04d8d1d0136007c4f0866f14aa2ddc02f80cf18e2005c042c82703e61f8a039cd251059017e04d801f1852026c00b8182803f005c04d83e90056017c2e987df003e30bc2e687e080bf005c053809b00be00ac3ed84ed03e627d202fc3e90056109400f84470ce217dc6128718803f00ac3d84017802e029c2e6809b003e04c40a6809b003e27843378a5500be38043b3405f8136305c00fc5cd09fa00ac3f0809b07d200ac2128719088e19b43378671140e17dc0da82d901fa15ac09f83050109007622d830a802f029c27e80a701d6026c0b4801704ce05ec133825701fe30ec0f9871c802f029c075809b02d227843378a55002e38043b04017814e03ac0c58193013605a44f086710bee19bc5038a550cda285c09883e901fe27745d2829d00be16342e4801701ae118c0a581b51876044407d802300e611ec1258245003a17a42f585ef0c72025c06e82dc802f005c35b876502622ddc00f80cf02b5017e0c58017013627843378a0707d2109422085d90e161d9c2c3865b00bd062e04d8169031605ee07f87f902f61d820c5c169013627843378a5503e6380438e417b84c230ea0b4c4fd00561f6c04d83e9005610943f087190b92111c06b87df0cde29545368b2f1d0d04fe015813e81d705ec075415b8a8a015a075c0a709fa026c0758257187a05a2075c0a7013603ac0ad858707d200ac2128017088e19bc50382b302d2035c32d8b2b0d961e9c02fc05f00ad05a6015871880bf005c2c38cc100be114c14a8177144d017e0ff81fd11b608ac6e98027036e06fc0c6893918ba134402f84ba80af0acc11e8d55048607fc0fe8177025a325402b818b02d207bc0f38499180d056e01587de827f1e9c5be871881d711042d685950bb1029e07585cd014d03ae075809b014e04fc0e185d3098e026c09f81c301d604c44b0817b101503ae09f80a70136070c1f485d301d604c40a682d313c219b409883e9084a198433885f70cde281c52a866d142e04c439780d701f22e9c0a581b502220244043832f009e30e441c413f8376029c2e9813f01360fa401587b10bca1f7a09fc1bb014e174c05385cd014e026c09f802b0fbe00ac3f0802b084a2d640ad86a700da2ab43e08cd7073e1f22053c1c10b92026c0d581db038604c40538961100d029e053880883b706ac0ed81c3013604c40a6c2690299076e0ed81ab0262026c52b872e83b7070c0d5c09b182207040ed809b07d200ac0d587af0bca08120d5c1ab03b607042e4809b00563a3c3ef83e9005610942f28b910d322ab4324844508860eec1bd83870f56) (ReplayFast.packedGroup 6 0x3c13482d3001a28c403c809700aa01845828a2702420c2a04bc1930cd2076405e834f0b12315a02ec00f04d200340c981fd18ba25ac034805d064e068202ec193001e09a40fe800d18ba25ac02e8069945e351426182f906aa0d3c681405d8326003c13481fd0cca0674663400f83260b3c007820f043a060422b8489090601740348097184e12dc060898f034e2622060c1cd1309025e18688dc810701fc5154069833e02cc51181a7033223bc0ea898e80bb003c0c9820f043a060422a848319ca0692007c2cf001a003c4b5893900f228ac22b845f00f205c40c981d7032a12fc0b58b0700ba048c1828a40801f003400784f919be35ec167400f859e169c159800f02b602aa007c2cf056616a42d385a5001a064c10e815701ee330c0c1846118d219cc74b819518ba3394060400d8326003c68a821d04d201a40c0848308aa122404b8083001a07940c888dd0c9a14d2041c097001e345413485cd032601a410e818108ae12242e98d79091a286410a85d702de23746d68083145610fc04040d1883e0fa4068862318a505be00c800f1a2a09a42e6819300d208740c08483012e067c02a85d31af211642468a19042a05b42eb816f0416056460e843f13b105be10a809b04d2037c25b83d0812f13f4007c00f012e05bc62e896b059a14bc29681ec812f003c0c981fc801f064c0ed800f127214c408480ba801f003c0ec809682430a3c333409782de0c3c29883270179003e04b816f05661734169800f0a5e0c3a007c01900f219a4090805500da01840578b05144e0c2c10181ef0942142c282800e8617006408f8496801b115422b81c7001a064204bc193012e1b0c0fe409782de095c2eb85d30326173416684a3061632ec3dc8001012d0c2e298830b146230ac19f430b8a5a14bc0b782cd18ba07b60f680af034105be0c9820f059e01a618a831b00da0c2c22e846502de01a218dc31b12d60cbc29981d703290cbe0ee80bc863714bc298819503c602f218acc5d12721344298830d985628aa185c06d0ba602cc1858011061a25ac51584d71a810c362978cfb198e069c4c8430b80320154582815900f225ac2978501061306440ca430587c20f745c24301841a018a08bc20d022d0bde233845909f6174c27b42a7854e209216ec439195e0f2a16dcbb303b202d216ccd4d106e138c41d42d3849602a437140f382e205b462e40a982e205b462e896b08ba11ac05484fb06aa1b542378caf01e5062e235817102da11744b585d709e902a605486d502e205b44b5816d02e60b340c540a98ba605c42e4816f1a4e02a40f3418b8b4e25ba079c70f1bfe062c07942c988223242161c01902e230ca0feccb502fa00bc46e40c1869e02f2055c2c3015609b4638806b059e075c05340ab83fa0b0c26881710ba602ac1538cb508760fe424384f705f6130c03288fd06aa0302161c1fd01560ab41538cb508760fe462e85a50b4e32846fd835503150ab600c826d18e201ac2768d7d0a7e2f6439f80a70b5216942d38c5d031a150c00f89d883fb02ac15381fd07f22ef44b541fd8b92395405582a707f22ef449c804d80320fe421d817100f2328404c808f0a9a168c2a982fb15ce0ab425381fd038a11cc1618b05192a013400d42c387f203840a08347078907f603c83f9038e07f422f8539001d0ab600c81710146382428781c6854f005c3bc4125824a048c08082cd061102ae15380ab0eed0a9e2ea8281901e09de0048778836f31c466f80c3194a2372053c1bd1c3606da02fc77d16b21e8a00cc2a70e0e1b0413b87030e02017c13b86c1054e1c1c140846d003200ac365801d02622de436b82090e16029c15b86b716163422153c2a70e061c02153c6c104ee00ac21285c90d961c2c610829306f613fc616427784ee1b02140c7030d82002438080170dc909de00486e484eb124c4a78301128109be0c180b484c3127459d425b8a260efa129c25b18c9093e21189a284430884111424b80121afa122c3531061088e4e685230a4e274a110c5210a52274210bce61146d081621d8c5d12d6022c2d385a506920c6c4c141fd810601e40a28e531a35076e5cd817d196a2b7c01788dd016a076446681d183aa253a0e7c18303d9070e21c84868383108c2ba86570b2d06ee3d183370ef906d6031877681a30edc06841ab905a1ec44f8872683532d6c3ce418b88723b220c1c0a90a6d05ee000877880e701cc3ef4137826e214a08bc4410b9e045a0b4c2b5059d056e4b7853f0235016e02d8400819b038406641578486031c11d414d88461e7a0a5c2b902931af40008156812b1dc400b8094827f1634513829682570f641f0812a826f1f7c58d88ca825b168405a4111929614a44a6410983b2088207dc7130f4627c43b640f98002018a04bc7a112da025a075c0010e2609b43b840dd8ce6158206bc36d0f45034e2128ae481a3223c45d8b9f1139025e3d1876d01fe0ac43108ae2812b1fdc3d2876f16f21fd2013c02701d9024e3f980170ee101ce707876480cb1f8c41384ad1021007600084fd0039016612180730479007602c801d0b9a2de43b3405980ca109453b866f14aa095c04b804f0a56024402c40658262052456c401d80020acc00e405982621094557401d803a0004220809300b2099c2128257009e025c00b84410bb2025467f81090892)))) (q (q (ReplayFast.packedGroup 6 0x3405a80ef15560f9a02cc08d00b1028e4e081d312f502761b38cc4803f007c01a8798803f00d43eb865f00c5006600c801e8133006407240578032015a04bc019075d020e00c827080f70064058407180320562037c019026901b600c809c80d70064170406980322e72032c0190229018600c8c5480bb00642c1405b8032289a02cc0191931015600c8b0480a7006458c404180322c0201ec01908e5006e00c801a806b00f4061803505fe1dc42eb803d03e61e7201ec5d5018600d404d803d0082030c17f800d0e3e200412b8dfd09461ea2020c03d001a01042eb81f30ec50106061809b008200f401a82ff04ae175c0f98899094602244cc87dc808300f401a8041001a1d92020c019059a030c17f85d707420ea40c582570136003402a805900e232640208053017501661d4808d196600a40848c5c80ab00641d4857b017e3264029c087133207cc3ee403d807a030c01a82ff04ae026c00687670b1e128c3f0403d818600d404d825701860bfc006803d05da1a642fc81f317261c7201ec5d7001a1d846fe84a30fb500d601a80c3013600f400682cf053a1d9c71982b90fc100f6061809b006a10ac167829d0bae1754006803d0ad6231c2ba8bdb0d421a8c5368e1118c61d8426f889707da03f471983a1086a0f5c3ed888b04f605a417a8618807b00d416785d5007a0ae41598136807b0a742ba83f31d0d00d616785d70baa030c04d87a30f3a1e8415c84290eda0acc57181430ef900360068c71019e00f401a85d70b9a395402981b509fa132c1d580550f31014e006826d09da00d42e9803d02f6003401a85d30b9a31c40678d351d5613f4265801701360a741bd83b10756034201ac00d04da0b3c63880cf00d60aec032865919be030c497809b06d20064006806507fa0ce4080806119be13e463880c30cb200d4136805b00d6110402c82cf05760a7472e806305ca08740c18dc3003602f45ef807b00ee11344b5841b00ba15cc0f581af00d20b640294069810e033c09981510bfa189413f81cd00a7271c4e2890911ce014c4de4065801a09b416782bb0bb20186006803d00b201ac6388e5d0baa02ac2e4821d164a037c04d8183017a0dec03087990c5619b4541805e80c30064006806b007a02ac10e8c7101be39746e1826d0256060c3888b2502b2395402c85c90baa033c00b8055909609544618153112900f601e820d1caa01542e6805901f206ec3b64059801a09b42764055801a09b401e806b18e2083405382cf0576075c2ec8cdf09f206da01ec019001a09b40358c71041a029c72e85d50ba60b3c2e4829d03ae06340f18eb9055a25ac70c8b8d08e2316c5d184590632026c652801f0ae600c420f80170f0a06a43d1403186021e62006c00d0ee200f402a8031001a1724212802b0ff21e9c2e087fe807b015401e82690062003408680eb1a421dc400b83f9015a1ff43fc87a70262191c3f6830f04ea070c70b4055807a09a402a80590186157c04d803119be13e400687e31d1a0bbc4e44059801a1fca02ac03d04d200342ea80ab0ede1724180403d80aa003401e85d50125015601e8471164a02ac1098ad7192e086a01ec2cf056600c4006803d09f2337c0a5403d807a00340a5403d80da00c62e6800d0bae024c018817302da02a413480e9047100c600c8031030e0eac01e8105011601545c581830179015600c8269006210e42eb85d3001a047c08e8b0501ea03345ca8141029100f600c80310872061c1fc83ab0bae174c0068db9007a09a408f8ab901ea35d46d18bf900de05240518b88807b00c46dc8055075602ec0c3805918ba006403f83b3058500c601885d7001a024a018c031007a018402cc3f9041e087407480590ab20602030cbe51272042c5208b20807b00c476783f90bae174c006803d1642049c601810302920f2427e8477195d00f62e9847701d2275400c803107f203a416980e11a32039c2e985010a36175c0068149144e00f400c8299141e1044243403d8be20192018c0191d9e0fe42eb85d3001a09a41698031007a300c16684770da632bc0a483c91d92047c0708d710822104c14d85f104dd00f600c803107f209a416985d70ba60034003806101ce00f40a483f905ee04944b2403180320fe413480ad05a6175c2e9896b127201e45e1800317de023c5208311007a00c46508069079235ac0648c27161501b60068cdf0ffa1fe471b87ec80d300340a44065859e0c5462889d7041e23740418eb880bb0b3c0ef84f9072d013622e8dc0801f006409f400d801a064c03284c300da003c0348d45074a02fa007c05d001e09a40c9806515be24e403c800d1b06071c6908673012e1724055804d01ba02642838cc8812f0034007806504d2064c261865900da17641ff8673056e025c2608124812f0064032800d0326003c1348adf0986196403685d916e211fc2c682b712720ffc33982d3090234bc04b8a2715ce10c414a40979272141c0f9882680cb01740078269001a064c04b8def196e2e6c361817d196a05fc5f38007005e116416d82b3041202d44668b0b03c227dc5f985d90cb201940ea89c480cb064c03281170181025e0078269001a064c07b8097034201b4193812100ca05d40ce896682430ed44be40f780ba003c134800d11fa04b40c9806d1c9e0192060c79d095a1e1204bc01900ba) (q (ReplayFast.packedGroup 6 0x2764090403d802601342e9850108ee01cc26885f1007a00b424280b680e7174c0268bef000214c46eb82cf017a290415a815d016e34c403b406b80ea37ca026c04d0ba601cc045806b009a174c280800300e6064401a847718ce004c26884a3007a11f4334808e81170034139407388ee319c0068bef04ce0554561820905ad013600684f9009a099c17f8ac30876169c4c1404d8b1213e463380031a8a01ac26885f10baa13dc01682eb03220132035cc67187d013633480928093090410c8106800325ac62e80950b4e01342eb852f00d60004232850117f2022c03983c100a608d4024808f031e06e2024c1950092126a039c04d0bae01ac4b580950b4e00045fc8c5d0a020d5c1aa8073011a14bc0f48399078a0f641ed84a9031a023c02281a0811f1dc43f987a7003a1ff2039c0e9183d01ae4b5804d0b9a175c04a85a70a8a00e6006809b0072005c07d40398f3223040fd875c800325ac02685d7012a169c62e803900ee1544000806b00dd00064b580950b4e01342eb8039001a173424284fb011e000403981230ebe1e6c46287d90cfa182c6364123918215d43cc83290fad01ce14e8e1d0f7100064b580950b4e01342e68c5d007201dc24284fb001a151426f8073000207043d1801d0fc1000614e8e1d000216ba047c00d024901de2428caf17ea28dc23b403992d601342988c450b9a175c04a848503d2169c2a28c5d09be048c27d8d6b001a049401c88c111861f5c21685750b6a165a01cc0770832105c209838906fe023c64e803907b20dc44404125912a22743e189f10e91048e02685d712d602542d3806b00de154413a406b85a61b1c38286bf003a1bfa026c96b012a12142d38c5d009a13e46e48123024a27b403589b2824b31744b580950b4e13e41a78c45090a048c03b8355175a133409381e9198e14a40568d6b13660aec2e183db078a398411782908247049c267814709ee169451b41219306046e62e8dd3024502de121811b020d025662e896b016e04ac05b8c5d12d602541ab8124812b25ac2978cc70ba6173413a80b7048604840aa82cd048200d462e850108ee000c5f7820b0322329c332898305e6025404d8197121502de13a8c5d12d604d4166823b026e17342e980b708ee0acc66140b7811613a409f80b6826f09d409a82cd04763174016896b025a04dc09fc287050a28da09bc00d18ba00b409a82cd13fe25ac0968275040a0d84661413598ba00b413a803512d60b3c7558227052204d4093812d0116398451b85a51b9205247718cc70342068c0ce8ce5126904d614880350b9a174c13c81370efa1eec00e884a816f02dc10b412d824e13e42d28dfa82570494093c5a906ae13e2092cc5d1306048e62e809b05e613740e4890a8243083413a4069841a25bc51a811a8043147c010401593d60054034411d8032288208bc4d10a05045613b8774821b1344515410b83fa3172084c5870835041e14085cd0ef2018c006802b0355041616f8ab70de22aac2a68325007904062108e848163147c058405d88ae0172005c2c1001502860508c9a803b165400e40358b9e00d207cc1730a7a00f207bc5d1058e181407b81010aea03e45ed85470d41040600482c705520a8c3b68a43048903de00480f70e2503e6004878b01eb10d42eb810101f203d408681050f7a13146d98e4301d606c443583eb05ea34b45fe8830820b03e42eb87830ba2172c1e9410181f2172c2eb887c81f3172c00487a301ea03de2e8854881eb337c2eb85710b961744168873a81df330412040eb8c12217a073c22b1af903963c183d30f79033624480cc8043008405840e18f0600ac43940df83662e6a06ec0090ee1030600482630e2502de2a08592813f010456540718c22218a02cc3a9086a0162036c489145101661ae835b09120c9427a404382da010c15c809900b20f92021c06d005e00a402183a9016d010e02185de80db010c2ed843d00da13142ef406d81ba010c2ef843d075211441ee8a8d00da12242d2818100e21b9c060407187ba105c5a5406d875210f422883dd02da0d741ac82c900da105c5d48c5b045a057c5ca809f00e1037602182f11b66177a064c2210a4a088a02ec45f064a0172021c0a5075605b408380bb017a010c1d580a501a205b4064815f143232e42454043808601c2064c3ab0176022c06440d1805e00a405c40cd890614d2064c1071955030e1d58b8d06b10306642816d003601c401b835a816311e41838491096102b63ce84f3015a030405888c913e21d82058c0c10162209c27980ad002e2c9400e88c6818313cc056802b0fb502c627980ad005602c40068e930e2d02c627980ad04a600343b040ad806a22fa053c22d045602a2036c4370b55012e1d28bee808f012c28b80470bfd012e025806d03cd006600c85a703a2006424686cf11d5006650c8019091206040198bbb000a02c40608a5b19e617242e985d5013602a419f828d0126029c00b841f07d21e8c1288ce10ed9029e0f988be8033029c367845708aa116400c863d072d00660b685870032332c1cb40a791ba02c450c82cf015a00cc0c08457145601fc05340c1996a2c7406086c311b903060be8007000a05fc22c8457196a2dac10480b58b0e3a0c64140b18cfe286411980ad9776112a055c09b0153233c25e81cb123a0ee44c940a78022) (ReplayFast.packedGroup 6 0x6c26c84db0046374c0628303065d008e21c80e3051632f200fc079001a00d4665802f04620dbc4eb8d4b01e228d405b80b50872093406185d8803b001400b830f199600bc00e82e7006628640be82330c66112a00ec005002e01e41878ccb005e00041678a2b08ae119c26c8185003a08f414181dd017a082c0658302803b0014187801700f20b3c51584570d9e1364233845f02e2332c01780110002017414481d703ba05140de80bd009614cc4f6401b821a28ac4eb830e80270b3c11a8da28003005c002801b061e33ec1678023023e28c400085a7090a08d45fa8026800300140128017006a006c1878cfb059e008c08f80cf04ae05c45188015000600040278c4b02aa00a4009809b1ba633040a0800b1906007407e810f170e17cc00f8b371185004e00d830f0006008c00b800519f60b3c08f800118960554014802500f200d405780cf04ae0d3c518835706aa013c0b88ab700a60f0c02283db03de08440098a2d02221d8445f80ad15ca034c2e4814c805303c455b809c8047005c002801b061e33ec1678001191605540578023009209040424023801a00d400b800519f60b3c0aa8171004a28c400a84d1000615142d381e9175a027c01c81ef020e37440224021890a35a4225401b802e001400c801b059a00cc06f822508ae123c31e868d1616332c0598358803701e41678a2b08ae1b3c0d68cf10032135c33c894f129a24fc23a81dd007e241200cccfb18ce0b3a00bc005072e000c0038355069e0cb461a8937128625246798c67059e251400b88d1035a091a00bc94b048e064c0d7894d004207944a84005802e0dcc76380070006093400d8a21023a16a42d285a700320d2c0118d7d18a22eec0028d6c80473aac040810c8033000c2c280bb171a01fc00c401b891214c405f80bb005233bc03f8c51003304347554017929e075447540138a5e14b44fc806e8023018402140078002000c01e800701ce0d5c4c1809b00060d5411f40078002039c001803d002217542d485c90ba600640118013025602b400d8047171a31445dd800700ae1614191820908c228440328095035e07bc048809b0062005c06b878e806300c4412406580320bfc01480691429015e1a08108808f006c008800101ce000c2d28019007a05cc1128056803700442d480130b4a3a5a009c0230002000c01e801109d6169400c85d30b9216a40098c5100ca0d2c30a806b019605cc105846100e604f4023801a80e7051403e80b9035a079a035c0110b4a000c000803d0b52004c62880650c2a008c00c81730131008e01180110b5216941418e96800b00140868012804700442d48001000600f40098c5100460196039806b0135008e00180110b4a0d2c30a80cb050a0ae40a2807d01750046032800306a2008c00881ff0a823a5c763401180ea3b1c14180108133028402d401d8e321c4c3ae801d0ec9019600080230456000c01e8073013602a40328011050601d60118001044a0b3a008c20b00220cfa039c43908d101961b08531004607fc000822b000600f419f81250872112a011c001000600f45c68d7d196a31440c9802903120bfc032846706c204b42988107037a008c034c1d901a1008e4678075004601ca032c001191a314201ecc5b0a7a08b42d38563171a0b72000c0650002317449c84d10256169c00181e9090a01a45d680f9065614bc2eb853117062fe447e803d087208bc09283c5021a0f641ed83dd095207640c68167034e023a000c0650a7a0c3c2d38069059e33ec00082bd056a2e04058866680d3169c1148cb080bb0c9422b841b00ba10e42ad403d82561344001843906aa0d141a5841b0b4a0a3c2a0803d12b10196187800300d210e400680650002031c04c82cf026a0a0c2a08e96818f0d541b9409988720f2c063822714660dca032c0030872026409582b902c6058403283dd05d20f0a04cc003087205cc62e8983005a0262034c00d006a0c3c1b9811b059e01a467d8001026e0a9c1008dd30485046e187800306e60d241ab811b027e000208dc2cd061e000c1b9834906ae003463b811b027f04ac518828f083504de15a8206826b0b3c1418206825b388c55a412b8832104c1468e96824b01e45d741238b1a394a090c6290f45036e06d819a8227308420285ec820b0fdc08282df09660c4a085c10b026616c2085c6070ed103ee219879281db271c0e9898081bb149c29189c6816f03c403c8a41087200b41b781130b160b04076409f890a28c40f4809e816313342c940ab869e13e2045c2c11bb205e4115850d01160a42053c3a700120d8a04ac029062d024e06e87e8811705c40e2809e80ef01dc50282ab0f7901de5028830806700bc019404d822a013413b8a611019013613b8722807b3a5c2e682e28047008c298852f0a5a072c0268997007a266a03ac20d02160bfc47a821f11d101ce0e5899280d7029c62e403d866602c2001c03d09a201ac27d8489000501ae01e85d3199a000e0018372809b0b544ca403d80063b1a019c18504ce0602009cc5d156600dc01980aa8007000c012812d000602bc5e1852d002633cc0d681ea8027000c0098025178602640004003800600f4017806a807b000c017812c800700f42c484f9009a000c03984d10be2175427b802d08fa0bac0df8309012501ce01e84f9001a2fbc2d485a50b4e))) (q (ReplayFast.packedGroup 6 0x390c2fd4011800200342798007001610dc2208003048a1e0c43e813300c615fc008873b0026003c72187bd055e2dbc305860f0d523adc27f8e0903f2001418f8016802700042bf857c802310dc66f8b25000a0b946d3839d04ca003e00080510f1d003600585d1000d002e000800700060914302857900161e0c43e8133001a176c07a80051c863b74435837d01f5003600080e50017001c00487a300020062003c00100060914003800b0c0a108c006800f001200443b6829f00261e8c02f8e4b0d42189c731812f039a1802009c00f001200443b6891500190046000800b0c0a000c122800f001a001c000824f054204e42bc842304b209743358bd304ee03ec30580e90c4e29b413e859b03ee1514504400f800200340018245001618142bc800708461e0c07087bd0216003c5e98a710b3e2a5c3058a17101e151407d8a5514da19b4574814f0b3a38c421c83350009003e000800301c201da006c001000e002c3028003048a003407087bd0e7601dc6d5400d8002002c3028007000609140048a0b0e25002e000800b001a1c4c3c1800703ea13cc2e282370f450036000800b0f06000c0038245001e03ec006866b0ed9003600080070016003c07d83e9083e000408187830006091400689151cc62a3405287a3027601542bf8a3d06f602f2007c0010f06000c1228b25022a0484000801d0f05002e0008003000e0914004842500561ef4607887d001e004400585c509e50046000800900060914003802b152a1ef2007c0010012000c003802b0f7a1cec03b8b3e80170004006810113c21bb400280fb05f6006a003c00109e100160008070800700040058d2d0f7a000400380050006002c01284f30f0604c4007887d05622cdc14983fb0c8213fc29185210a3a2554008886300260e4c1c884bb1395004620384030661003e00383950005001e000800300160094279878301c221cc3de80ff000e21f471383df001e0dec1bb400f8002389c1ef8515084a1124469866f0122190c1d18379067a218a003c2930a46044a002c00100161e0c15f87bd058221f4001800510c60a4c27f8e08800b00040058783057e1ef409882c110fa0094279842f166e0a4c1fd86410a46101c19840038002002c01284f30f0621ac69687bd00060b04264887c8007000400587831a5a1ef4098886b004a13cc0018863085e0e0419085b30661000e000802509e607cc00a800b004e21f43c1800d000a000c003808d0142003a002c001004a13cc0058783004e21f469687bd026221ac0068873084a0e1c224866f14aa2ddc0678005010610f440780db01aa1cec0a7838b15f2021c00840278002002c69687bd10d6009427984c90f050096000800b004e03843de8873004a1714000887d0f0600340898d2505260dec1f483ef09fe03ec00d802d020a218a012c00100161e0c01380e10f7a04c4439800d0c0a17742888509161e0f7c2b680ff17c621ac0128863075601ec08c806f019a21b407680a307d20d945d240278002002c3c185d10c0a009c2e58028805b00041bd837f071221ac5a7801a8053000400485ba804f34b43de40259b62139c1bf80890251007e66f878b07fa1314228801b073a2f343c7400b80020024696876d001607d427985cb0049002e00480270f460b042c68799001609dc12c80ff054a38841658a51079a18b4097861d15fe0a52005c0010012009c3d1879910d2007c3898b0f07b60f8c2b681f1002a1bcc033826b0116302c005402780121e64130800100121e642d685dd005209dc01380c0805300244f88b370e2619b45928634804f000400487990f461774004802704b209da013cb2518461e4a012c0f70f45008e27084f9129d0086000800900461e640108595122a1c4c5058d870489008e00080231a5a0912011c9150002002438980211c861e3c00d829f04be172c2798385120e0ea42aa878a804300243d0801f800200762e281f509e5006e00080ea803303dc2ed4017885e197200ac0010125004e17e825a8023317449c85a70491003612586e2800f171c0048d2d000e0f6c18e83f5089e2b2c39d819b03c202f402785b70f79001e00185c7000e0ea40558ccb061d001e00180071596078405e8ad51785001e0e280030b8e05c42c680410b7e13cc00881270492003427c8487011a28dc66f805b051a03bc00340118192120c06e80a28007171c00480111272000c00a801311fe172c05340139272002404480130b962182009c00903e61f9c0bb8012802b03d402c80371432004e64f800a802316342e582c1002200341b9401189f203cc62e829700da01640a08037039d000e01d8e8b0abe000c4e4400d822e03d45104007801206c43028e8b13be03644b8804d01e2186a002c0010bc1000e0ea89008003001400b807900020034001800706aa0d5c5188cfb09a2006416780110042322c0aa80130482169c0f48bad0bae14bc0d0808f0d2e323c5638adb012e076426a4013820e0212008c005002e003400c8003069e33ec5188007000201e40b8802d006a02f40c180c5146e320c09180131896004408385d88023005c002800d19f60b3c003801900060d3c0b8802d00f2000405e8183018a28dc5188c830026312c0aa8123006a00542ec808f0a5e0682006c001000a005c03c8171061e00bc665800d0022007400f82cf1456) (q (ReplayFast.packedGroup 3 0x4cc2e386050b9613cc00683a9073a00140b2800e801b002c00385c70002001c0058605001a172c279801b0dd6001467f800f070a252a006c0010006091400487830266002c003839b0b960e8400784f302ca0012004c00b00120034008876d08260b1463f40118012002c003800d0eda1314010400d8002002400687130006293c122400d8002002c003800d0b9613ca006c0010a32001c0058cdf000a171c0118604801700040038003048a002c21b800d09e6004400487a30546004c00f8712802700040018245002200243d1857f001a13cc003800b086e004c00784c50a9d004e00080110006091400487a3000e) (ReplayFast.packedGroup 0 0x8009000e002c00182450f06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21874 : (runProg 6 (evenMask 217) (s21874,get4 s21874 0) p21874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h72 h78 h80 h87 h88 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u24 := (R (R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88) u94 94)
  have u128 := (R (R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80) u94 94)
  have good : Claims4 f s21874 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5417,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1290,(R u45 Z2299 45),Z3454⟩,⟨⟨(R u65 Z237 65),(R (R Z5799 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1491 u30 30),(R u113 Z2551 113),Z3799⟩,⟨⟨(R u107 Z542 107),(R (R Z7007 u30 30) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u107 Z1830 107),Z2795,(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R Z932 u86 86),(R (R Z7458 u30 30) u94 94),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2052,(R u109 Z3134 109),(R Z5151 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5636,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1327,(R u45 Z2331 45),Z3575⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z5839,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,Z1575,(R u113 Z2612 113),Z3882⟩,⟨⟨Z611,(R (R Z7239 u30 30) u94 94),Z611,Z611⟩,(R u45 Z1892 45),(R u24 Z2847 24),Z4980⟩,⟨⟨(R u24 Z1001 24),Z7695,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2086,(R (R Z3184 u30 30) u64 64),(R (R (R Z5190 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5738,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1358 u94 94),Z2435,Z3671⟩,⟨⟨(R u1 Z423 1),(R (R Z5866 u60 60) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u87 Z1613 87),(R Z2678 u124 124),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩,⟨⟨(R u109 Z663 109),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1972,(R u113 Z2937 113),Z5025⟩,⟨⟨Z1042,(R (R Z7783 u30 30) u94 94),Z1042,Z1042⟩,Z2197,(R u128 Z3246 128),(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5764,(R u72 Z178 72),(R u72 Z178 72)⟩,(R u27 Z1421 27),(R u113 Z2512 113),Z3733⟩,⟨⟨Z489,Z6843,Z489,Z489⟩,Z1770,Z2748,(R (R Z4544 u60 60) u124 124)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7389 u16 16) u80 80),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1994,(R Z2996 u124 124),(R (R Z5051 u60 60) u124 124)⟩,⟨(R u87 Z1190 87),(R u107 Z2239 107),(R u128 (R Z3316 u124 124) 128),(R (R Z5311 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5606,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1304 u91 91),(R u45 Z2310 45),Z3460⟩,⟨⟨(R u22 Z267 22),Z5806,(R u22 Z267 22),(R u22 Z267 22)⟩,Z1506,(R u113 Z2555 113),Z3848⟩,⟨⟨(R u107 Z556 107),(R (R Z7141 u30 30) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1850,(R u87 Z2822 87),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R Z959 u23 23),Z7527,(R Z959 u23 23),(R Z959 u23 23)⟩,Z2060,(R u109 Z3143 109),(R Z5168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5648,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1337,(R u45 Z2335 45),Z3595⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z5851 u60 60) u124 124),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,Z1582,Z2626,Z3886⟩,⟨⟨Z615,(R (R Z7259 u30 30) u94 94),Z615,Z615⟩,(R u109 Z1931 109),(R u24 Z2859 24),Z4990⟩,⟨⟨(R u24 Z1008 24),(R (R Z7733 u30 30) u94 94),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u72 Z2090 72),(R u128 Z3198 128),Z5206⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5742,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u27 Z1363 27),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3680⟩,⟨⟨(R u65 Z446 65),(R (R Z5870 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u24 Z1630 24),(R u49 Z2700 49),(R (R Z4243 u60 60) u124 124)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1979,(R Z2968 u60 60),(R (R Z5033 u60 60) u124 124)⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R (R Z7792 u30 30) u94 94),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,(R Z2205 u105 105),(R u128 Z3294 128),(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,Z5770,Z183,Z183⟩,Z1451,(R u113 Z2516 113),Z3741⟩,⟨⟨Z501,(R (R Z6908 u30 30) u94 94),Z501,Z501⟩,Z1775,Z2763,Z4596⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2017 u47 47),(R u43 Z3016 43),(R Z5063 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R u43 Z2243 43),Z3351,(R (R Z5379 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5622 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1310,(R u109 Z2316 109),Z3500⟩,⟨⟨Z300,(R (R Z5820 u60 60) u124 124),Z300,Z300⟩,(R Z1513 u94 94),(R u49 Z2576 49),Z3873⟩,⟨⟨(R Z587 u16 16),(R (R Z7182 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1876,(R u87 Z2831 87),(R Z4913 u78 78)⟩,⟨⟨(R Z986 u91 91),(R (R Z7588 u30 30) u94 94),(R Z986 u91 91),(R Z986 u91 91)⟩,Z2076,(R u109 Z3151 109),(R Z5179 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5714 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1347,(R u45 Z2339 45),Z3616⟩,⟨⟨(R u72 Z386 72),Z5856,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u27 Z1591 27),Z2651,(R (R Z4109 u60 60) u124 124)⟩,⟨⟨(R u45 Z622 45),Z7270,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1953,(R u128 Z2880 128),Z5012⟩,⟨⟨Z1024,Z7759,Z1024,Z1024⟩,(R u72 Z2094 72),(R (R Z3234 u47 47) u64 64),(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z161,Z5748,Z161,Z161⟩,(R u27 Z1384 27),(R (R Z2483 u80 80) u111 111),Z3707⟩,⟨⟨Z460,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),Z460,Z460⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2714 113),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R Z696 u30 30),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R Z696 u30 30),(R Z696 u30 30)⟩,Z1986,Z2982,(R (R Z5039 u60 60) u124 124)⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),Z7837,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,(R u43 Z2222 43),(R u128 Z3304 128),Z5301⟩⟩,⟨⟨⟨Z191,Z5778,Z191,Z191⟩,(R (R Z1462 u91 91) u124 124),(R u113 Z2520 113),Z3760⟩,⟨⟨(R Z508 u78 78),(R (R Z6962 u30 30) u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1781,Z2777,(R (R Z4640 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7442,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2043 u111 111),(R (R Z3047 u91 91) u124 124),(R (R (R Z5085 u60 60) u78 78) u124 124)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R u43 Z2249 43),Z3412,(R (R Z5405 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5629 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1317,(R u109 Z2327 109),Z3566⟩,⟨⟨(R u72 Z328 72),Z5833,(R u72 Z328 72),(R u72 Z328 72)⟩,(R Z1517 u94 94),(R u113 Z2602 113),Z3878⟩,⟨⟨(R Z591 u16 16),Z7200,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1887,Z2840,(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R u24 Z994 24),(R (R Z7601 u30 30) u94 94),(R u24 Z994 24),(R u24 Z994 24)⟩,Z2080,(R (R Z3180 u30 30) u64 64),(R (R (R Z5184 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5729 u60 60) u124 124),Z87,Z87⟩,(R Z1354 u94 94),(R u109 Z2360 109),Z3633⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5860 u60 60) u124 124),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R u87 Z1606 87),Z2673,(R Z4124 u78 78)⟩,⟨⟨(R u45 Z634 45),(R (R Z7300 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1965,(R u113 Z2921 113),Z5017⟩,⟨⟨(R Z1037 u88 88),(R (R Z7774 u30 30) u94 94),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2175,(R u128 Z3238 128),Z5263⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5754,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u27 Z1414 27),(R u113 Z2508 113),Z3713⟩,⟨⟨Z475,Z6788,Z475,Z475⟩,Z1731,(R u113 Z2725 113),Z4468⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z7380 u16 16) u80 80),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1990,Z2992,Z5045⟩,⟨(R u87 Z1186 87),(R u107 Z2228 107),(R u128 (R Z3311 u124 124) 128),Z5306⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5784,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1477,(R u49 Z2525 49),Z3764⟩,⟨⟨(R u43 Z519 43),(R (R Z7002 u30 30) u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1818 107),(R Z2784 u86 86),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z924,(R (R Z7453 u30 30) u94 94),Z924,Z924⟩,(R Z2048 u111 111),(R u45 Z3115 45),(R (R (R Z5124 u60 60) u78 78) u124 124)⟩,⟨(R u27 Z1255 27),(R u107 Z2272 107),Z3437,(R (R Z5412 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5599,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1299,(R u45 Z2300 45),Z3455⟩,⟨⟨(R u65 Z239 65),Z5803,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1503,(R u113 Z2552 113),Z3800⟩,⟨⟨(R u107 Z545 107),Z7032,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1833,(R u87 Z2817 87),(R (R Z4712 u60 60) u124 124)⟩,⟨⟨Z933,(R (R Z7459 u30 30) u94 94),Z933,Z933⟩,Z2054,(R u109 Z3137 109),(R (R (R Z5154 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5640 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1330 u30 30),(R u45 Z2332 45),Z3579⟩,⟨⟨(R u72 Z333 72),(R (R Z5840 u60 60) u124 124),(R u72 Z333 72),(R u72 Z333 72)⟩,Z1576,(R u113 Z2614 113),Z3883⟩,⟨⟨(R Z612 u80 80),Z7246,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u109 Z1918 109),(R u24 Z2850 24),Z4981⟩,⟨⟨(R u24 Z1002 24),(R (R Z7697 u30 30) u94 94),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2087,(R u128 Z3185 128),(R (R (R Z5191 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5739,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1359 u94 94),(R (R Z2456 u47 47) u64 64),Z3672⟩,⟨⟨(R u65 Z434 65),(R (R Z5867 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1614,(R Z2679 u124 124),(R Z4184 u78 78)⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1973,(R Z2942 u105 105),(R (R Z5026 u60 60) u124 124)⟩,⟨⟨(R u87 Z1082 87),(R (R Z7784 u30 30) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R Z2202 u105 105),(R Z3263 u111 111),(R (R Z5289 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5765 u60 60) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,Z1425,(R u113 Z2513 113),Z3735⟩,⟨⟨Z495,(R (R Z6850 u30 30) u94 94),Z495,Z495⟩,Z1771,(R u22 Z2749 22),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7392 u16 16) u80 80),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1995,Z2997,Z5052⟩,⟨(R u87 Z1191 87),(R u107 Z2240 107),Z3317,(R (R Z5349 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5607,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1306 u91 91),(R u45 Z2311 45),Z3462⟩,⟨⟨(R u72 Z277 72),(R (R Z5811 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1507,(R u113 Z2556 113),Z3861⟩,⟨⟨(R Z559 u91 91),(R (R Z7173 u16 16) u80 80),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1853,(R u87 Z2823 87),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R u87 Z968 87),(R (R Z7532 u30 30) u94 94),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2061,(R u109 Z3145 109),(R (R (R Z5169 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5650 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,(R u45 Z2336 45),Z3613⟩,⟨⟨(R u87 Z343 87),Z5853,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u27 Z1584 27),Z2640,Z4072⟩,⟨⟨(R Z616 u80 80),(R (R Z7261 u30 30) u94 94),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1939,Z2867,Z5003⟩,⟨⟨Z1017,(R (R Z7736 u30 30) u94 94),Z1017,Z1017⟩,(R u72 Z2091 72),(R Z3209 u94 94),Z5238⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5744 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1367 27),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3682⟩,⟨⟨(R u65 Z449 65),(R (R Z5872 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2708 113),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1981,(R Z2970 u60 60),Z5034⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),Z7804,(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,(R Z2206 u105 105),(R u128 Z3298 128),Z5298⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5771 u60 60) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1453,(R u113 Z2517 113),Z3756⟩,⟨⟨Z505,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z505,Z505⟩,Z1777,Z2768,Z4598⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7414 u30 30) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2018 u47 47),(R u43 (R u27 Z3018 27) 43),(R Z5067 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),(R u43 Z2244 43),Z3352,(R (R Z5387 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5623,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1311,(R u109 Z2317 109),Z3506⟩,⟨⟨Z315,(R (R Z5825 u60 60) u124 124),Z315,Z315⟩,(R Z1514 u94 94),(R u49 Z2579 49),Z3874⟩,⟨⟨(R Z588 u16 16),Z7191,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1884,(R u87 Z2832 87),(R (R (R Z4918 u60 60) u78 78) u124 124)⟩,⟨⟨Z989,(R (R Z7598 u30 30) u94 94),Z989,Z989⟩,Z2077,Z3153,(R (R (R Z5180 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5715,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1348,(R u109 Z2356 109),Z3618⟩,⟨⟨(R u72 Z392 72),(R (R Z5857 u60 60) u124 124),(R u72 Z392 72),(R u72 Z392 72)⟩,(R u87 Z1600 87),Z2660,(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R u45 Z628 45),Z7288,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1956,(R u128 Z2883 128),Z5013⟩,⟨⟨Z1029,Z7763,Z1029,Z1029⟩,(R u72 Z2095 72),(R (R Z3235 u47 47) u64 64),Z5245⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5750 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u27 Z1385 27),(R u49 Z2505 49),Z3708⟩,⟨⟨Z470,(R (R Z6776 u16 16) u80 80),Z470,Z470⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2718 113),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1987,Z2989,Z5042⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),Z7843,(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,(R u43 Z2223 43),(R u128 Z3305 128),Z5302⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5780 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1463 u91 91) u124 124),(R u113 Z2521 113),Z3761⟩,⟨⟨(R Z510 u78 78),(R (R Z6983 u30 30) u94 94),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1782,Z2781,Z4650⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7444 u30 30) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2044 u111 111),Z3105,(R Z5086 u78 78)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R u43 Z2251 43),Z3432,(R (R Z5409 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5630,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1321,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3569⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z5835 u60 60) u124 124),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,Z1518,(R u113 Z2603 113),Z3879⟩,⟨⟨Z593,(R (R Z7206 u30 30) u94 94),Z593,Z593⟩,Z1888,Z2841,Z4935⟩,⟨⟨(R u24 Z995 24),(R (R Z7602 u30 30) u94 94),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u72 Z2082 72),(R (R Z3181 u30 30) u64 64),(R Z5186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5730,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1355 u94 94),(R u109 Z2361 109),Z3652⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z5861 u60 60) u124 124),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,(R u87 Z1607 87),(R Z2675 u124 124),(R Z4165 u78 78)⟩,⟨⟨(R u109 Z657 109),(R (R Z7301 u16 16) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1966,(R u113 Z2924 113),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7776 u30 30) u94 94),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2176 u41 41),(R u128 Z3239 128),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,Z5755,Z175,Z175⟩,(R u27 Z1416 27),(R u113 Z2509 113),Z3716⟩,⟨⟨Z478,Z6796,Z478,Z478⟩,Z1742,(R u113 Z2726 113),(R (R Z4541 u60 60) u124 124)⟩,⟨⟨(R Z750 u47 47),(R (R Z7383 u16 16) u80 80),(R Z750 u47 47),(R Z750 u47 47)⟩,Z1991,(R Z2993 u124 124),Z5046⟩,⟨(R u87 Z1187 87),(R u107 Z2229 107),(R u128 (R Z3312 u124 124) 128),(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5786 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1480,(R u49 Z2530 49),Z3765⟩,⟨⟨(R u43 Z521 43),(R (R Z7003 u30 30) u94 94),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u107 Z1819 107),(R Z2785 u86 86),Z4690⟩,⟨⟨Z929,(R (R Z7455 u30 30) u94 94),Z929,Z929⟩,Z2049,(R u45 Z3117 45),(R Z5138 u78 78)⟩,⟨Z1279,(R u107 Z2273 107),Z3439,Z5413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5601,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1301 u91 91),(R u45 Z2301 45),Z3456⟩,⟨⟨Z244,(R (R Z5804 u60 60) u124 124),Z244,Z244⟩,Z1504,(R u113 Z2553 113),Z3830⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1841,(R u87 Z2820 87),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R Z934 u86 86),(R (R Z7492 u30 30) u94 94),(R Z934 u86 86),(R Z934 u86 86)⟩,Z2055,(R u109 Z3139 109),(R (R (R Z5162 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5644 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1335,(R u45 Z2333 45),Z3589⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z5841,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,(R u27 Z1578 27),(R u113 Z2616 113),Z3884⟩,⟨⟨(R Z613 u80 80),(R (R Z7248 u30 30) u94 94),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u109 Z1924 109),(R u24 Z2853 24),Z4982⟩,⟨⟨(R u24 Z1006 24),(R (R Z7701 u30 30) u94 94),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u72 Z2088 72),(R u128 Z3186 128),Z5203⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5740 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1361 27),(R (R Z2457 u16 16) u47 47),Z3675⟩,⟨⟨(R u65 Z437 65),Z5868,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u87 Z1618 87),(R Z2680 u124 124),(R (R Z4241 u60 60) u124 124)⟩,⟨⟨(R Z665 u78 78),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1975,Z2946,Z5028⟩,⟨⟨(R u87 Z1083 87),(R (R Z7787 u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R Z2203 u105 105),(R u128 Z3292 128),Z5290⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5766,(R u72 Z180 72),(R u72 Z180 72)⟩,Z1430,(R u113 Z2514 113),Z3737⟩,⟨⟨Z499,(R (R Z6851 u30 30) u94 94),Z499,Z499⟩,Z1772,(R u22 Z2750 22),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7401,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z2006,(R Z2998 u124 124),(R (R Z5054 u60 60) u124 124)⟩,⟨(R u87 Z1192 87),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3325,(R (R Z5370 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5611,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1307,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3465⟩,⟨⟨(R u72 Z286 72),(R (R Z5814 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,Z1509,(R u113 Z2557 113),Z3866⟩,⟨⟨Z565,(R (R Z7178 u16 16) u80 80),Z565,Z565⟩,Z1858,(R u87 Z2828 87),Z4732⟩,⟨⟨(R u87 Z969 87),(R (R Z7537 u30 30) u94 94),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2063,(R u109 Z3147 109),(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5651 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1342,(R u45 Z2337 45),Z3614⟩,⟨⟨(R u87 Z346 87),(R (R Z5854 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u27 Z1585 27),Z2647,Z4098⟩,⟨⟨(R Z617 u80 80),(R (R Z7262 u30 30) u94 94),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1943,(R u128 Z2868 128),Z5004⟩,⟨⟨Z1018,(R (R Z7737 u30 30) u94 94),Z1018,Z1018⟩,Z2092,Z3211,Z5240⟩⟩,⟨⟨⟨Z139,Z5746,Z139,Z139⟩,(R u27 Z1371 27),(R u128 Z2475 128),Z3683⟩,⟨⟨(R Z455 u105 105),Z6717,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u128 Z1658 128),(R u113 Z2712 113),Z4294⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1984,Z2978,Z5035⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),Z7833,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,(R u43 Z2213 43),(R u128 Z3299 128),Z5299⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5776 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1456,(R u113 Z2518 113),Z3758⟩,⟨⟨(R Z506 u78 78),(R (R Z6937 u30 30) u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1779,Z2772,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7434,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2020 u47 47),(R u107 Z3037 107),(R (R (R Z5070 u60 60) u78 78) u124 124)⟩,⟨(R (R u87 Z1198 87) u88 88),(R u43 Z2246 43),Z3357,(R (R Z5394 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5625,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1315,(R u109 Z2325 109),Z3553⟩,⟨⟨Z318,(R (R Z5829 u60 60) u124 124),Z318,Z318⟩,(R Z1515 u94 94),(R u49 Z2588 49),Z3875⟩,⟨⟨Z589,Z7192,Z589,Z589⟩,Z1885,(R u87 Z2833 87),Z4931⟩,⟨⟨(R u24 Z990 24),(R (R Z7599 u30 30) u94 94),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2078,Z3158,(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5722 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1349,(R u109 Z2357 109),Z3619⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5858,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,Z1601,Z2664,(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R u45 Z631 45),(R (R Z7293 u16 16) u80 80),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1959,(R Z2889 u88 88),Z5014⟩,⟨⟨Z1031,(R (R Z7770 u30 30) u94 94),Z1031,Z1031⟩,Z2096,(R (R Z3236 u47 47) u64 64),Z5258⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5751 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u27 Z1386 27),(R u113 Z2506 113),Z3710⟩,⟨⟨Z471,Z6779,Z471,Z471⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2719 113),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z7372 u16 16) u80 80),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1988,Z2990,Z5043⟩,⟨(R u24 (R u22 Z1111 22) 24),(R u43 Z2224 43),(R u128 Z3306 128),Z5303⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5782,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1464 u91 91) u124 124),(R u49 Z2523 49),Z3762⟩,⟨⟨(R Z511 u78 78),(R (R Z6992 u30 30) u94 94),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u43 Z1789 43),(R Z2782 u86 86),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨(R u22 Z894 22),Z7448,(R u22 Z894 22),(R u22 Z894 22)⟩,(R Z2046 u111 111),(R u45 Z3108 45),(R Z5117 u78 78)⟩,⟨(R u24 (R u22 Z1216 22) 24),(R u107 Z2269 107),Z3433,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5634,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1322,Z2329,Z3572⟩,⟨⟨(R u72 Z330 72),(R (R Z5836 u60 60) u124 124),(R u72 Z330 72),(R u72 Z330 72)⟩,Z1572,(R u113 Z2604 113),Z3880⟩,⟨⟨Z599,(R (R Z7218 u30 30) u94 94),Z599,Z599⟩,Z1889,(R u24 Z2844 24),(R (R Z4949 u60 60) u124 124)⟩,⟨⟨(R u24 Z996 24),(R (R Z7603 u30 30) u94 94),(R u24 Z996 24),(R u24 Z996 24)⟩,(R u72 Z2084 72),(R (R Z3182 u30 30) u64 64),(R (R (R Z5187 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5732,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1356 u94 94),(R u109 Z2363 109),Z3653⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5862,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,Z1608,(R Z2676 u124 124),(R Z4167 u78 78)⟩,⟨⟨(R u109 Z659 109),(R (R Z7305 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1967,(R u113 Z2928 113),Z5022⟩,⟨⟨(R Z1040 u88 88),(R (R Z7778 u30 30) u94 94),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2177 u41 41),(R u128 Z3241 128),(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,Z5757,Z176,Z176⟩,(R u27 Z1418 27),(R u113 Z2510 113),Z3719⟩,⟨⟨Z484,Z6801,Z484,Z484⟩,Z1754,Z2731,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z764,(R (R Z7384 u16 16) u80 80),Z764,Z764⟩,Z1992,(R Z2994 u124 124),(R (R Z5048 u60 60) u124 124)⟩,⟨(R u87 Z1188 87),(R u107 Z2230 107),(R u128 (R Z3313 u124 124) 128),Z5308⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5787 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1489 u30 30),(R u113 Z2549 113),Z3767⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z7004 u30 30) u94 94),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R u107 Z1827 107),(R Z2786 u86 86),Z4692⟩,⟨⟨(R Z930 u86 86),(R (R Z7456 u30 30) u94 94),(R Z930 u86 86),(R Z930 u86 86)⟩,Z2050,(R u45 Z3119 45),(R (R (R Z5145 u60 60) u78 78) u124 124)⟩,⟨Z1286,(R u107 Z2275 107),Z3451,(R (R Z5415 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5605 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1302 u91 91),(R u45 Z2309 45),Z3458⟩,⟨⟨Z247,Z5805,Z247,Z247⟩,Z1505,(R u113 Z2554 113),Z3842⟩,⟨⟨(R u107 Z551 107),(R (R Z7139 u30 30) u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1849,Z2821,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨Z936,Z7526,Z936,Z936⟩,Z2057,(R u109 Z3141 109),(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5647 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1336,(R u45 Z2334 45),Z3591⟩,⟨⟨(R u72 Z335 72),(R (R Z5850 u60 60) u124 124),(R u72 Z335 72),(R u72 Z335 72)⟩,(R u27 Z1579 27),(R u113 Z2617 113),Z3885⟩,⟨⟨(R Z614 u80 80),Z7255,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u109 Z1925 109),(R u24 Z2856 24),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨(R u24 Z1007 24),(R (R Z7703 u30 30) u94 94),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2089,(R u128 Z3195 128),(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5741,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1362 27),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3679⟩,⟨⟨(R u65 Z440 65),(R (R Z5869 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1625,(R u49 Z2693 49),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z676,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z676,Z676⟩,Z1976,Z2965,Z5032⟩,⟨⟨(R Z1093 u86 86),(R (R Z7791 u30 30) u94 94),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R Z2204 u105 105),(R u128 Z3293 128),Z5292⟩⟩,⟨⟨⟨Z181,Z5767,Z181,Z181⟩,Z1450,(R u113 Z2515 113),Z3739⟩,⟨⟨Z500,(R (R Z6852 u30 30) u94 94),Z500,Z500⟩,Z1774,(R u22 Z2754 22),Z4592⟩,⟨⟨(R Z776 u111 111),(R (R Z7402 u30 30) u94 94),(R Z776 u111 111),(R Z776 u111 111)⟩,Z2012,Z2999,(R (R Z5055 u60 60) u124 124)⟩,⟨(R (R u87 Z1195 87) u88 88),Z2242,Z3339,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5614 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1309,(R u109 Z2315 109),Z3467⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5815 u60 60) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1510,(R u113 Z2558 113),Z3868⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1862,(R u87 Z2829 87),(R Z4911 u78 78)⟩,⟨⟨Z972,Z7557,Z972,Z972⟩,Z2066,(R u109 Z3150 109),(R (R (R Z5175 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5652,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1343,(R u45 Z2338 45),Z3615⟩,⟨⟨(R u72 Z380 72),Z5855,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1588,(R Z2650 u60 60),Z4100⟩,⟨⟨Z618,(R (R Z7263 u30 30) u94 94),Z618,Z618⟩,Z1950,(R u128 Z2877 128),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨Z1019,(R (R Z7739 u30 30) u94 94),Z1019,Z1019⟩,(R u72 Z2093 72),(R (R Z3232 u47 47) u64 64),Z5243⟩⟩,⟨⟨⟨Z141,(R (R Z5747 u60 60) u124 124),Z141,Z141⟩,(R u27 Z1383 27),(R u128 Z2478 128),Z3684⟩,⟨⟨Z459,Z6726,Z459,Z459⟩,(R (R (R Z1672 u80 80) u88 88) u94 94),(R u113 Z2713 113),Z4296⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1985,Z2979,Z5038⟩,⟨⟨(R u22 Z1105 22),Z7834,(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u43 Z2214 43),(R u128 Z3300 128),(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5777,(R u72 Z186 72),(R u72 Z186 72)⟩,(R (R Z1461 u91 91) u124 124),(R u113 Z2519 113),Z3759⟩,⟨⟨(R Z507 u78 78),Z6954,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1780,Z2774,Z4624⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7435 u30 30) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2021 u47 47),(R u107 Z3042 107),(R Z5083 u78 78)⟩,⟨(R (R u87 Z1199 87) u88 88),(R u43 Z2247 43),Z3382,Z5395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5628,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1316,(R u109 Z2326 109),Z3555⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z5832 u60 60) u124 124),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R Z1516 u94 94),(R u49 Z2591 49),Z3876⟩,⟨⟨(R Z590 u16 16),(R (R Z7193 u30 30) u94 94),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1886,Z2834,Z4933⟩,⟨⟨Z993,(R (R Z7600 u30 30) u94 94),Z993,Z993⟩,(R u72 Z2079 72),(R Z3179 u64 64),(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5728,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1353,(R u109 Z2358 109),Z3620⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5859,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,Z1602,Z2670,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u45 Z633 45),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1964,(R u49 Z2902 49),Z5015⟩,⟨⟨(R Z1036 u88 88),(R (R Z7772 u30 30) u94 94),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2155,(R Z3237 u47 47),Z5262⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5752,(R u72 Z173 72),(R u72 Z173 72)⟩,Z1413,(R u113 Z2507 113),Z3712⟩,⟨⟨Z472,(R (R Z6784 u30 30) u94 94),Z472,Z472⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2720 113),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z7379 u16 16) u80 80),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1989,Z2991,(R (R Z5044 u60 60) u124 124)⟩,⟨(R u87 Z1185 87),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R u128 Z3310 128),(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5783 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1466,(R u49 Z2524 49),Z3763⟩,⟨⟨Z512,(R (R Z7001 u30 30) u94 94),Z512,Z512⟩,(R u107 Z1815 107),(R Z2783 u86 86),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z923,Z7451,Z923,Z923⟩,(R Z2047 u111 111),(R u45 Z3111 45),(R Z5122 u78 78)⟩,⟨Z1254,(R u107 Z2270 107),Z3434,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5635 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1323,(R u45 Z2330 45),Z3574⟩,⟨⟨(R u72 Z331 72),Z5838,(R u72 Z331 72),(R u72 Z331 72)⟩,(R u27 Z1573 27),(R u113 Z2605 113),Z3881⟩,⟨⟨Z605,Z7238,Z605,Z605⟩,Z1890,Z2846,Z4950⟩,⟨⟨(R u24 Z1000 24),(R (R Z7688 u30 30) u94 94),(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u72 Z2085 72),(R Z3183 u30 30),(R Z5188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5735 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1357,(R Z2381 u78 78),Z3654⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z5863 u60 60) u124 124),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,(R u87 Z1612 87),Z2677,(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨⟨(R u109 Z660 109),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1969,(R u113 Z2934 113),Z5023⟩,⟨⟨(R Z1041 u88 88),(R (R Z7782 u30 30) u94 94),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z2178 u41 41),(R u128 Z3242 128),Z5279⟩⟩,⟨⟨⟨Z177,(R (R Z5758 u60 60) u124 124),Z177,Z177⟩,(R u27 Z1419 27),(R u113 Z2511 113),Z3722⟩,⟨⟨Z488,(R (R Z6839 u30 30) u94 94),Z488,Z488⟩,Z1768,Z2734,(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z7388 u16 16) u80 80),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1993,(R Z2995 u124 124),Z5050⟩,⟨(R u87 Z1189 87),(R u107 Z2238 107),(R u128 (R Z3315 u124 124) 128),(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5793 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1490 u30 30),(R u113 Z2550 113),Z3794⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z7005 u30 30) u94 94),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R u107 Z1828 107),Z2787,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R Z931 u86 86),(R (R Z7457 u30 30) u94 94),(R Z931 u86 86),(R Z931 u86 86)⟩,Z2051,(R u45 Z3121 45),(R Z5146 u78 78)⟩,⟨Z1287,(R u107 Z2277 107),Z3452,(R (R Z5416 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21874 ok21874)
