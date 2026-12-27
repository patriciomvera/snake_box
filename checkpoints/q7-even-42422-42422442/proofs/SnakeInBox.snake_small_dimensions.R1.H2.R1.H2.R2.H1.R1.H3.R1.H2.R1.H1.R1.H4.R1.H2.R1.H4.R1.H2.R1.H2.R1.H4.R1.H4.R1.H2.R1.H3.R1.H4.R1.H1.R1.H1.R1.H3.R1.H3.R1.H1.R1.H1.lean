import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s39913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 1099008060980822030) (lf 57349)) (node (lf 125905692598437) (lf 1144026468625399884) (lf 8781695121958818873412) (lf 125905692598437)) (node (lf 1144019871287656606) (lf 8265006123018195828766) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843421) (lf 918844283468480584) (lf 1843421) (lf 1843421))) (node (node (lf 110512261111943) (lf 3342691) (lf 1153022670682914852) (lf 110512261111943)) (node (lf 96218878664843) (lf 783705508321542160) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485877828) (lf 7600977385056530694184) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1062972118612672548) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842271574514024582) (lf 864780748853870616) (lf 1153022671085568042) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 711652312329994264) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717199) (lf 139649654702126) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696787118) (lf 8560027915313891016712) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84628054252196339615170568) (lf 878307492130979886) (lf 1153025970157371442) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 918817894920978456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 109964048269376) (lf 1777875) (lf 1777875)) (node (lf 14093884496544365527102) (lf 134151827439628) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3522869) (lf 134150351093780) (lf 1335443)) (node (lf 6715398561535624495238) (lf 5829855753602429288464) (lf 8781713156148537688168) (lf 6715398561535624495238)) (node (lf 106115624304824) (lf 8265069173412979130398) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 927853681746493516) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 8781713118765142343716) (lf 7379454317793767399556)) (node (lf 59927477723179) (lf 123154966773776) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769540) (lf 95669054717996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 127557509644336) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398537) (lf 10940039198) (lf 936846584397054000) (lf 44533509398537)) (node (lf 3288703017) (lf 7822194189957278826520) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395977) (lf 918829989817319470) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 140746615554056) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 107214598537270) (lf 1098982775031578680) (lf 1269907)) (node (lf 8120705081) (lf 1143997876692549656) (lf 8120705081) (lf 8120705081)) (node (lf 5973385289) (lf 116561923440716) (lf 5973385289) (lf 5973385289)) (node (lf 17249059040) (lf 846777889042399244) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 13221666949) (lf 3490121) (lf 1099008061383475220) (lf 13221666949)) (node (lf 31339370061861) (lf 86871082516496) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 95668786282536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1144027563506466894) (lf 1892515) (lf 1892515))) (node (node (lf 9887797121270128132100) (lf 734173610343907344) (lf 1153019372282200102) (lf 9887797121270128132100)) (node (lf 103365704237220) (lf 900799098633388048) (lf 103365704237220) (lf 103365704237220)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 1062965523153518652) (lf 16846250155) (lf 16846250155))) (node (node (lf 5704425491) (lf 878297596123529256) (lf 134153035546672) (lf 5704425491)) (node (lf 3825623061) (lf 7600878297068635340824) (lf 3825623061) (lf 3825623061)) (node (lf 114912724066449) (lf 116560447045686) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 1153049057083326472) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031887) (lf 17046986878) (lf 1153051259327840312) (lf 105014032031887)) (node (lf 864792845495894168) (lf 774706005648179230) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778333) (lf 139653010145376) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 140751447654412) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 828752495148138532) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 8264898028930557345808) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 116559507521576) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 122606955347980) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431687) (lf 1008895936393117712) (lf 828755793683021866) (lf 113809185431687)) (node (lf 61026184060943) (lf 9371954874934276915216) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062963875027697860) (lf 1008900882853265452) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307430383788) (lf 639585914816921608) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10268893319) (lf 11544059948) (lf 1071984262045827120) (lf 10268893319)) (node (lf 105015777091763) (lf 7527136356769936703512) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544200349672429731860) (lf 9371846809433940754486) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1693419987324829752) (lf 828752495148040204) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1297071879068254224) (lf 927851487487967304) (lf 1099008064067829820) (lf 1297071879068254224)) (node (lf 34638307647519) (lf 819742001653530654) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728715) (lf 8265069192104676802624) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 855761998687109134) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 6272631656766815633428) (lf 1106053)) (node (lf 1026913085091496068) (lf 1008922877850550356) (lf 1099008064604700740) (lf 1026913085091496068)) (node (lf 35738356260921) (lf 7600959365160463040542) (lf 35738356260921) (lf 35738356260921)) (node (lf 794719) (lf 927851482454802504) (lf 794719) (lf 794719))) (node (node (lf 92919001325701) (lf 3441009) (lf 1153024869706203172) (lf 92919001325701)) (node (lf 8633859947400709554314) (lf 7527091316375616405520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 918826691282436136) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 122606686961702) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 918841536568459288) (lf 1098982774092054570) (lf 26939175854093)) (node (lf 855780147877691534) (lf 92369177608216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125297806) (lf 8265006131814288850990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976881) (lf 8560036922513145774088) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715094446217) (lf 1008901984982138926) (lf 1099005864373452850) (lf 101715094446217)) (node (lf 4362543159) (lf 927825094175735832) (lf 4362543159) (lf 4362543159)) (node (lf 1777815) (lf 123158187999296) (lf 1777815) (lf 1777815)) (node (lf 141304358985919) (lf 103358119936012) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1153019371074240532) (lf 872488965)) (node (lf 8486322024707295297670) (lf 83572547584016) (lf 140753864818792) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 954849990474891294) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 954875279510765644) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3416479) (lf 140753864261668) (lf 2885804043)) (node (lf 59926672416805) (lf 7379562399781945344016) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 7822239236948668891180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 16375341104) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237384) (lf 900809546275553310) (lf 846777889042399280) (lf 114358941237384)) (node (lf 3288670225) (lf 9371720692151699734552) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395921) (lf 8265096203806836424750) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846348531) (lf 8560117987306438590472) (lf 16846348531) (lf 16846348531))) (node (node (lf 12684845205) (lf 13423108168) (lf 1098986073566511160) (lf 12684845205)) (node (lf 35737953443865) (lf 7084306415907579953182) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967257) (lf 139651667968076) (lf 8120967257) (lf 8120967257)) (node (lf 17248813248) (lf 134152767078412) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 747687701318516772) (lf 1006706695)) (node (lf 57728185999397) (lf 7600770206279531741200) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 100066832859176) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 116556555026516) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 878297594512916496) (lf 1153022670817132582) (lf 43432789811215)) (node (lf 1062952877763674276) (lf 918813496874467344) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 9371846803936382615596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 134154580164676) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295408787) (lf 918826693899681832) (lf 1062953972912341040) (lf 14295408787)) (node (lf 4094107685) (lf 819738703387082776) (lf 4094107685) (lf 4094107685)) (node (lf 941365585509941392) (lf 139650191573046) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 78068546912268) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552427150) (lf 918839888039215168) (lf 8707718990081450033212) (lf 999903581552427150)) (node (lf 8389140541) (lf 7084333437505344225310) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 7527172407557188288576) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 134156257165324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 936838887815643172) (lf 40134926016521)) (node (lf 828755251310133384) (lf 6715389541134645952528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503843527) (lf 139649252048936) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 129756532932620) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 107212048400400) (lf 1044928579018031146) (lf 96217938911371)) (node (lf 61027123585067) (lf 6198817661073102192664) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 7084369475098456277038) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 855758700151930888) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 134156257165360) (lf 10671546503)) (node (lf 105015777091751) (lf 864774699392434200) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 918834387863830582) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 1044925280483049484) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 109964249989192) (lf 8560172060188781084734) (lf 303139)) (node (lf 106115691372719) (lf 109961766567966) (lf 106115691372719) (lf 106115691372719)) (node (lf 1663131) (lf 8265096213702441074752) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 140747018207246) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1153011674492731412) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 123158389522528) (lf 8707908152260916215888) (lf 88859811084653856798556166)) (node (lf 4362575929) (lf 900806795214782494) (lf 4362575929) (lf 4362575929)) (node (lf 1843423) (lf 9371900862525073948744) (lf 1843423) (lf 1843423))) (node (node (lf 110511187435657) (lf 3252619) (lf 8781532974780047196196) (lf 110511187435657)) (node (lf 26941055131685) (lf 819734305072136208) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 8265096200508301541416) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032777) (lf 140752455024682) (lf 8121032777) (lf 8121032777))) (node (node (lf 44533509398543) (lf 107212585238552) (lf 1153035865225297962) (lf 44533509398543)) (node (lf 1071961176664227982) (lf 8264898033328603856920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 7600959373956556062766) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315726417) (lf 1153014972222357512) (lf 7315726417) (lf 7315726417))) (node (node (lf 828746454143238280) (lf 12215148598) (lf 1153052358436831282) (lf 828746454143238280)) (node (lf 35737953558569) (lf 954846691940007960) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827015) (lf 112163608428616) (lf 1827015) (lf 1827015)) (node (lf 140204578824383) (lf 129749620228108) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8707709960891962720276) (lf 1409392645)) (node (lf 22542605918217) (lf 7600743184681767469072) (lf 140753864867950) (lf 22542605918217)) (node (lf 1630403) (lf 1008893186271871006) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1144026463994839116) (lf 1892581) (lf 1892581))) (node (node (lf 11476885643) (lf 3359103) (lf 8707628905994274553894) (lf 11476885643)) (node (lf 33538124849165) (lf 864770301345923088) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 105564659515436) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 140752455090226) (lf 7181262891) (lf 7181262891))) (node (node (lf 13959831688) (lf 954852741804097566) (lf 1062950674377408560) (lf 13959831688)) (node (lf 133602945163411) (lf 8264925054926368129048) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223377) (lf 1008901982096457774) (lf 6510223377) (lf 6510223377)) (node (lf 134706416615636) (lf 8707709954294892953608) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 120958896783508) (lf 14228414548) (lf 8781587028970692018232) (lf 120958896783508)) (node (lf 106115288719529) (lf 756691607138664478) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901657) (lf 13825441870) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 134153035546636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 765702099828031524) (lf 10134560903)) (node (lf 57727649128457) (lf 711647914283483152) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840311429) (lf 7822239234749645635624) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 139646433460344) (lf 1876069) (lf 1876069))) (node (node (lf 81604190059559036492267526) (lf 9664225296) (lf 8560145025396877279270) (lf 81604190059559036492267526)) (node (lf 34637904994347) (lf 927820696129224720) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082885) (lf 7822347323339725979692) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1062977062656868435) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408773) (lf 1008898686447255592) (lf 134153572483120) (lf 14295408773)) (node (lf 1387141674337337364) (lf 112160387203096) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 696403) (lf 8265006136212335362102) (lf 696403) (lf 696403)) (node (lf 17114783927) (lf 765693303332175884) (lf 17114783927) (lf 17114783927))) (node (node (lf 6509813785) (lf 1008911880586788928) (lf 1098986073834946620) (lf 6509813785)) (node (lf 12886450348) (lf 7822203200455068467230) (lf 12886450348) (lf 12886450348)) (node (lf 1007643) (lf 900825486912454720) (lf 1007643) (lf 1007643)) (node (lf 3326221) (lf 1153002877996924942) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 140748494602276) (lf 79791760605864921497911300)) (node (lf 1044936279962468488) (lf 774698308798349328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453701) (lf 864783495753891880) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 950360685974847502) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 7674647268860702900266) (lf 113810124955783)) (node (lf 61027123585039) (lf 86871619387416) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465358) (lf 105564793733166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485231) (lf 639585917098639368) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 107213927415852) (lf 17181868080) (lf 1253401)) (node (lf 135802102669479) (lf 7600959361861928157208) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 954863184614424630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436586065690684) (lf 140748494503948) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1351843) (lf 927853686511222860) (lf 1153049060707205182) (lf 1351843)) (node (lf 140200686117039) (lf 123155906297886) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321749) (lf 1008911877701107776) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 8707691943194918322190) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1153014973027663892) (lf 1597575)) (node (lf 100616656707719) (lf 13087244408) (lf 1099008065410007120) (lf 100616656707719)) (node (lf 106115691421881) (lf 918821193455861790) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 1144024264971583560) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 1153035864822644772) (lf 7379382255801213173892)) (node (lf 33538124898341) (lf 109960827043856) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 9371954888128416448552) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 122607894986800) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3288473613) (lf 774708756708950046) (lf 1153051258388316202) (lf 3288473613)) (node (lf 3288719401) (lf 6715389545532692463640) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 7600977388355065577518) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260479568) (lf 1044909887320358920) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 972878684850667656) (lf 954870335600754742) (lf 8707709980683172020280) (lf 972878684850667656)) (node (lf 66524279136297) (lf 1008889887736987672) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 13422755912) (lf 2023575) (lf 2023575)) (node (lf 9445881521099197104318) (lf 936846584397053964) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 1153035863748902932) (lf 10000343173)) (node (lf 57727649128487) (lf 9371630615761105649680) (lf 57727649128487) (lf 57727649128487)) (node (lf 55531042054213) (lf 1144001175227432990) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 9371900865823608832078) (lf 1876131) (lf 1876131))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 1044926379994775590) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 7600959357463881646096) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772246155) (lf 116559775957036) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 134152767299640) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 107212987891742) (lf 855787287454646320) (lf 12013707411)) (node (lf 133052920774802) (lf 100065759117336) (lf 133052920774802) (lf 133052920774802)) (node (lf 123709085573321) (lf 105565330604086) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 1153025967338799112) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302559) (lf 1335416) (lf 1099005864776106040) (lf 1302559)) (node (lf 864792845495894168) (lf 7527046288075924013086) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 14228095060) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 140750239547404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 8707628904894762926116) (lf 11208351879)) (node (lf 128104447402149) (lf 7084306408210998558736) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9371765736944066543656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 134149546172424) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387275) (lf 900827137522073616) (lf 1099008062591434790) (lf 96216999387275)) (node (lf 26941189316623) (lf 954842293893496848) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 8265096202707324796972) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233580) (lf 134156258009196) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3691192343) (lf 1144021519011135528) (lf 1071971067906097200) (lf 3691192343)) (node (lf 34638441930791) (lf 10201530392) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 7600959378354602573878) (lf 1728659) (lf 1728659)) (node (lf 1693419988264484920) (lf 140747420631052) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 4362280977) (lf 105564056027200) (lf 8707908141265799938108) (lf 4362280977)) (node (lf 69823350956087) (lf 7379517371482252951582) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 8265060184905422045248) (lf 1810635) (lf 1810635)) (node (lf 3178773) (lf 1153011674090078222) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 7674674287159932289060) (lf 92918464454791)) (node (lf 10994466657705893576714) (lf 95667175669776) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874309) (lf 8265042157312772997160) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1004396186398179364) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600770206283894702214) (lf 819744752580083736) (lf 7674674290458467172394) (lf 7600770206283894702214)) (node (lf 131403384971431) (lf 7600770210677578252312) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967751) (lf 116559910174766) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 1153002877594271752) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3825410069) (lf 819750800632234030) (lf 1153022671622438962) (lf 3825410069)) (node (lf 135802505322663) (lf 900803496679899160) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 9371954895824997842998) (lf 974919) (lf 974919)) (node (lf 1711436585126035516) (lf 801734195516096524) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1351717) (lf 112158239719459) (lf 140753864474686) (lf 1351717)) (node (lf 140200551833759) (lf 7379562407478526738462) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 1144019866925105216) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 1098992667817803790) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 1153051256509267982) (lf 90117)) (node (lf 774711505958748292) (lf 954876383787122766) (lf 1099005865581412420) (lf 774711505958748292)) (node (lf 1144019871287591070) (lf 864777997927317534) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832804045) (lf 9371864833728054919240) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432581) (lf 3285391) (lf 8560136017098110894116) (lf 84122371432581)) (node (lf 129204361732267) (lf 100065222246416) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135164195684672269221896) (lf 7822338313941447966760) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 134154579902500) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 878307490654584856) (lf 8707709972986590625834) (lf 1187857)) (node (lf 131404458746023) (lf 9371657641756916432920) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 7379562416274619760686) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712428351662) (lf 1153011673687425032) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84122774184073) (lf 900827139535339566) (lf 8560226096787239862322) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 918817895189413912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827033) (lf 112163071557696) (lf 1827033) (lf 1827033)) (node (lf 14093884494345342271550) (lf 140748897206284) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597587) (lf 3359031) (lf 140747420860436) (lf 1597587)) (node (lf 8486322024707362447522) (lf 6198790635077291409424) (lf 1099008067020619880) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 927828392710619166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 9371873843126332932172) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1138699) (lf 3219847) (lf 1099008062457217060) (lf 1138699)) (node (lf 59926403964941) (lf 9664659472) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 783720901215895596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 129756532932656) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436219409) (lf 13087522846) (lf 1062947375842476080) (lf 5436219409)) (node (lf 4362477613) (lf 8264916047727113371672) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 9371864819434403758126) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1098976174740488200) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 1144021519950659638) (lf 1153025970560024632) (lf 1269899)) (node (lf 3825541145) (lf 6420223629252828135454) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 123158993305676) (lf 8120901717) (lf 8120901717)) (node (lf 17249059008) (lf 936849882931986444) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 1153051256911921172) (lf 13221798021)) (node (lf 26940786647049) (lf 7084261372214724771856) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 7084333443002902364200) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1008922872817385556) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121270329483268) (lf 878288798419763216) (lf 7010591501604692099110) (lf 9887797121270329483268)) (node (lf 1062952877763674276) (lf 9371846788543219826704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 8265042159511796252716) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1062972120223285308) (lf 15772246187) (lf 15772246187))) (node (node (lf 5704458261) (lf 819747502097350696) (lf 140750105313328) (lf 5704458261)) (node (lf 4094058533) (lf 7822239225953552613400) (lf 4094058533) (lf 4094058533)) (node (lf 123709085556881) (lf 123157516910646) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 1099008060578168840) (lf 8121147495) (lf 8121147495))) (node (node (lf 999886538786652302) (lf 17047249022) (lf 1099009163311038520) (lf 999886538786652302)) (node (lf 105565532782744) (lf 9371720695450234617886) (lf 105565532782744) (lf 105565532782744)) (node (lf 761939) (lf 1015928) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 1062977062656868364) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3359063) (lf 846766893926055972) (lf 1122313)) (node (lf 128105521160357) (lf 756683910288834576) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 123156577386536) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 14160363532) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 1008913528579162128) (lf 846770192460939306) (lf 96217938927759)) (node (lf 34637770743847) (lf 79173159682064) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815690) (lf 94566322470956) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1957999) (lf 74770012012552) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 13087637548) (lf 134155988697136) (lf 12282175639)) (node (lf 101717107957927) (lf 7600923333064909127704) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 7600977392753112088630) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056315) (lf 846766893925957644) (lf 2056315) (lf 2056315))) (node (node (lf 1297089471254298640) (lf 954873085252239432) (lf 1153051259596275772) (lf 1297089471254298640)) (node (lf 69823216672815) (lf 819742001921966110) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056403) (lf 927847084408291392) (lf 2056403) (lf 2056403)) (node (lf 3522841) (lf 1062927584633159694) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 738671705970737172) (lf 1138821)) (node (lf 1026915284114751620) (lf 116561319755860) (lf 1153051260133146692) (lf 1026915284114751620)) (node (lf 4362592317) (lf 7822320294045380313118) (lf 4362592317) (lf 4362592317)) (node (lf 778319) (lf 8265096218100487585864) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3457393) (lf 1098982773689401380) (lf 110511187370117)) (node (lf 1053936882281627786) (lf 7600878292670588829712) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147973) (lf 9371864816135868874792) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 140752454991910) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973577) (lf 927848735823216664) (lf 1153025969620500522) (lf 1140973577)) (node (lf 1071961176664260774) (lf 7084306412609045069848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125265038) (lf 864786794020339758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449944145) (lf 1153012773199069192) (lf 7449944145) (lf 7449944145))) (node (node (lf 119307280490633) (lf 1008913530592428078) (lf 1153049059901898802) (lf 119307280490633)) (node (lf 3825655849) (lf 927825094444171288) (lf 3825655849) (lf 3825655849)) (node (lf 1728711) (lf 12885884992) (lf 1728711) (lf 1728711)) (node (lf 141304358953199) (lf 104457765781516) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 8707691946493453205524) (lf 1409359877)) (node (lf 1384489) (lf 7084234350616960499728) (lf 1099009166800699500) (lf 1384489)) (node (lf 140750441906360) (lf 954849990743326750) (lf 140750441906360) (lf 140750441906360)) (node (lf 876645) (lf 1008918475039309900) (lf 876645) (lf 876645))) (node (node (lf 10403045515) (lf 3441021) (lf 765703199339659302) (lf 10403045515)) (node (lf 33538393350157) (lf 7527136352371890192400) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443753096) (lf 819749698234925100) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 17181696048) (lf 7315742763) (lf 7315742763))) (node (node (lf 114358941237384) (lf 900827138461597726) (lf 855785088431358000) (lf 114358941237384)) (node (lf 4362477585) (lf 6715398552731947221016) (lf 4362477585) (lf 4362477585)) (node (lf 5436448785) (lf 954858786567913518) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832607381) (lf 13423370312) (lf 1153029269094957112) (lf 14832607381)) (node (lf 66524816023593) (lf 7379454321087469649950) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288921) (lf 116562057658446) (lf 6510288921) (lf 6510288921)) (node (lf 3195139) (lf 140749836845068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 6789149506826970382372) (lf 2617319431)) (node (lf 57727112224777) (lf 7822131135164449013776) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 7084369471799921393704) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1144030862041350228) (lf 1990819) (lf 1990819))) (node (node (lf 43433863553039) (lf 819734300642795536) (lf 8707709970787567370278) (lf 43433863553039)) (node (lf 129754989961380) (lf 918813497142902800) (lf 129754989961380) (lf 129754989961380)) (node (lf 100344827885064449117683724) (lf 7600977387255553949740) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 140752455237700) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268876933) (lf 918841537642201128) (lf 134153169780784) (lf 10268876933)) (node (lf 4094107669) (lf 9371765728147973521432) (lf 4094107669) (lf 4094107669)) (node (lf 1008921229322190992) (lf 7379562420672666271798) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783987) (lf 1044913185854963724) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 918841539252813888) (lf 1098982775300014140) (lf 8191210140077751713934)) (node (lf 68723839311917) (lf 7379481342685233922078) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007699) (lf 7600959383852160712768) (lf 1007699) (lf 1007699)) (node (lf 3244301) (lf 140753326931980) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 1044925280483147812) (lf 40134926082057)) (node (lf 1044936279962468516) (lf 94567664025616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893165191) (lf 7822284270745919422504) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 16376291340) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955787) (lf 1144003925214478352) (lf 1062942977795948586) (lf 113810124955787)) (node (lf 61026049810447) (lf 6346391613663047041048) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 7527091332868290822190) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 882780298318807048) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282224791) (lf 954857689941966892) (lf 140753326932016) (lf 12282224791)) (node (lf 105015777091735) (lf 864774699660869656) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 9371864823832450269238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816747) (lf 1062939679260966924) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 109964250021960) (lf 1098992671039029310) (lf 319523)) (node (lf 106115691372703) (lf 112160789856286) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 954868682172563520) (lf 2056347) (lf 2056347)) (node (lf 3522847) (lf 1098976175143141390) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 765693303735009300) (lf 1138823)) (node (lf 100617059377319) (lf 123158389555296) (lf 8781695128555888640080) (lf 100617059377319)) (node (lf 4362575921) (lf 9371846796239801221150) (lf 4362575921) (lf 4362575921)) (node (lf 1827023) (lf 1008916276016054344) (lf 1827023) (lf 1827023))) (node (node (lf 110512261177481) (lf 3375481) (lf 1153029267752779812) (lf 110512261177481)) (node (lf 33538393350187) (lf 819734305340571664) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 954855488033030184) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032745) (lf 116010422517808) (lf 8121032745) (lf 8121032745))) (node (node (lf 1140957193) (lf 89620399226904) (lf 8707908131370195288106) (lf 1140957193)) (node (lf 26941189365777) (lf 756688308335345688) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412365) (lf 8265042160611307880494) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726385) (lf 828737101985349640) (lf 7315726385) (lf 7315726385))) (node (node (lf 972861642219094152) (lf 13087719478) (lf 140753864376370) (lf 972861642219094152)) (node (lf 35737953558553) (lf 954846692208443416) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 113263120072776) (lf 1826967) (lf 1826967)) (node (lf 140204310388927) (lf 130849266073612) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 1098981673104015380) (lf 2483134469)) (node (lf 57727112241189) (lf 8264825971336519286800) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 9371954882630858309662) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1144026463994871884) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3383707) (lf 1153014974235623462) (lf 13624500363)) (node (lf 59927477723173) (lf 864770301614358544) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 109962706092076) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1044936275599712312) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 954870333990141982) (lf 1071957873766367280) (lf 3422724115)) (node (lf 100067571941522) (lf 783709906099617816) (lf 100067571941522) (lf 100067571941522)) (node (lf 114912858317001) (lf 1008901982364893230) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443654372) (lf 1098981672298709000) (lf 16443654372) (lf 16443654372))) (node (node (lf 14765490330) (lf 14228676692) (lf 1098992670636376120) (lf 14765490330)) (node (lf 106115288719513) (lf 9371702681051725103134) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 139651802185806) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 140750105313292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 6567806592340562624548) (lf 11208302727)) (node (lf 57728185999369) (lf 9371657637358869921808) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377182341) (lf 8264961092519480180776) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 1004392885984198664) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370651179753903570950) (lf 13087408144) (lf 1153025969352065062) (lf 81605370651179753903570950)) (node (lf 26941189349391) (lf 927820696397660176) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323595) (lf 8265069181109560524844) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1071984262045827155) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954846693886673028) (lf 92369916461096) (lf 140750642249776) (lf 954846693886673028)) (node (lf 1499191) (lf 113259898847256) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 864791192066850870) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 81367081844748) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362330129) (lf 1008913531800387648) (lf 1153029269363392572) (lf 4362330129)) (node (lf 1564735) (lf 783713204634501150) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162383) (lf 738668407435853838) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 8707664933691781955620) (lf 79791760605869320014209030)) (node (lf 1044936279962452104) (lf 774698309066784784) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 7527172394363048755240) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1004403881503293454) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113811198697607) (lf 774708756306296856) (lf 8707664936990316838954) (lf 113811198697607)) (node (lf 91277957943850287122169870) (lf 7084261376612771282968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 109962840309806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407411798191) (lf 1152999579059339272) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1677910025) (lf 107213927448620) (lf 8560118010396182773810) (lf 1677910025)) (node (lf 105015642841255) (lf 7822320290746845429784) (lf 105015642841255) (lf 105015642841255)) (node (lf 778329) (lf 954863184882860086) (lf 778329) (lf 778329)) (node (lf 1711436586065559612) (lf 765703198936973324) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 1368227) (lf 954875284275494988) (lf 1099008064202047550) (lf 1368227)) (node (lf 140200686117023) (lf 10604183582) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1008911877969543232) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 1153022669206519822) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 801722100888240148) (lf 1204363)) (node (lf 127005875314855) (lf 139648916504696) (lf 1153051260938453072) (lf 127005875314855)) (node (lf 141300197744829) (lf 918821193724297246) (lf 141300197744829) (lf 141300197744829)) (node (lf 12986944728738600517712) (lf 1144024264971616328) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454313395251101828) (lf 3473785) (lf 8707908128071660404772) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 112159850332176) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668971721) (lf 92367299215400) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 116011093688368) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5435957261) (lf 878296495940796446) (lf 1099009162371514410) (lf 5435957261)) (node (lf 35737416622097) (lf 94568200896536) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523123217) (lf 7822338317239982850094) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657385143260282928) (lf 1062924286098276360) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 972878684850651272) (lf 100066497855542) (lf 1098981675519934520) (lf 972878684850651272)) (node (lf 66524279136281) (lf 9371954879332323426328) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 13422788680) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445881518900173848766) (lf 1062947375842476044) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 8707908119275567382548) (lf 11074084997)) (node (lf 31338833174537) (lf 6198817656675055681552) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734143692805) (lf 94569274638376) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 1008919574550937678) (lf 1925351) (lf 1925351))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 1062940778772693030) (lf 9887797105876965343236)) (node (lf 130303739125925) (lf 7822320286348798918672) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 123156845821996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 134154580066360) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 89620801880094) (lf 1044938474622779440) (lf 12013756563)) (node (lf 1089971177395601554) (lf 7084369463003828371480) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 109963377180726) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443539668) (lf 1153029265873731592) (lf 16443539668) (lf 16443539668))) (node (node (lf 4228112411) (lf 1597560) (lf 1153049060304551992) (lf 4228112411)) (node (lf 105565532897448) (lf 7600833264370896437278) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272217) (lf 139652204838996) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 1062957271447273484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 1098971778572959780) (lf 13355835527)) (node (lf 101716168335497) (lf 7379454313390888255504) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 105564391079976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 140752454746120) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431691) (lf 918841536031588368) (lf 1153051258119880742) (lf 113809185431691)) (node (lf 61026184060967) (lf 954842294161932304) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 954857687056285740) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 17181868115) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691241495) (lf 783720904101576748) (lf 134154377887792) (lf 3691241495)) (node (lf 34638307680295) (lf 10201563160) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 8265042165009354391606) (lf 1744981) (lf 1744981)) (node (lf 1693419988264353848) (lf 765702099425329164) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 6509764625) (lf 107215269625920) (lf 1099005865044541500) (lf 6509764625)) (node (lf 35738356146207) (lf 7600878300367170224158) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 918839885153534016) (lf 2056413) (lf 2056413)) (node (lf 3375385) (lf 747675606690611214) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 8560118002699601379364) (lf 110510650499207)) (node (lf 10994736874783114616866) (lf 7084333429808762830864) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535120437257) (lf 900812292504485928) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 116009482977316) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600842263877932630150) (lf 878301993096364056) (lf 8560118005998136262698) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 7822131139562495524888) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 123156980039726) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696983758) (lf 6125057697579801018376) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31337759285257) (lf 878301994572759086) (lf 8707709977384637136946) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 9371846792941266337816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 100063880609846) (lf 581655) (lf 581655)) (node (lf 2089087) (lf 828755793682972684) (lf 2089087) (lf 2089087))) (node (node (lf 3020234789) (lf 112158239719491) (lf 8560226106682844512324) (lf 3020234789)) (node (lf 140200551768223) (lf 7527136360068471586846) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369933) (lf 7600977402648716738632) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 8707908115977032499214) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 1099009160492466190) (lf 90119)) (node (lf 1026915284316102818) (lf 113262784872526) (lf 1153049061109858372) (lf 1026915284316102818)) (node (lf 1144019320927797406) (lf 864777998195752990) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810645) (lf 7822347338732888768584) (lf 1810645) (lf 1810645))) (node (node (lf 92918464454789) (lf 3342703) (lf 8707709969688055742500) (lf 92918464454789)) (node (lf 783720904639398026) (lf 7084369458605781860368) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99135754527527676485877768) (lf 8265060171711282511912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 140752454975524) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 900809545872900120) (lf 1153024870108856362) (lf 9346855575561)) (node (lf 131403384938639) (lf 6420223625954293252120) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 7600923345159537033262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976937) (lf 747672308155727880) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715094462613) (lf 918841538044854318) (lf 8781587025672157134898) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 9371864807339775852568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 113262583201856) (lf 1777863) (lf 1777863)) (node (lf 141304358985975) (lf 97859890708492) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 8707664924895688933396) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 6346364587667236257808) (lf 1153051262549065832) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 927828392979054622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 8265096220299510841420) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3375485) (lf 1153051257985663012) (lf 1006739467)) (node (lf 33538393350181) (lf 9664692240) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560226109437932765320) (lf 100067101294636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541313192) (lf 16375242800) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 114908697059465) (lf 864780749256523806) (lf 134152364376112) (lf 114908697059465)) (node (lf 3288702993) (lf 774702706844860440) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 7822347324439237607470) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846332147) (lf 1153019370268934152) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579283) (lf 12886237248) (lf 8560172056890246201400) (lf 10671579283)) (node (lf 8120639529) (lf 6715371534432717832222) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 13691191372) (lf 5973385241) (lf 5973385241)) (node (lf 141304291655872) (lf 1044936275599491084) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 882795696851320965) (lf 3391821) (lf 1153052356423565332) (lf 882795696851320965)) (node (lf 57727649128485) (lf 7379409277394614468624) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840344261) (lf 8264925063722461151272) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1008922873085821012) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 774708755769425936) (lf 8560118003799113007142) (lf 1171471)) (node (lf 129753983303844) (lf 7600977371862391160848) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928820162573) (lf 900814491527741484) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 140751649865788) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 13087604776) (lf 882809985133166640) (lf 10182981044251920580612)) (node (lf 4094058517) (lf 8264961083723387158552) (lf 4094058517) (lf 4094058517)) (node (lf 123709085524113) (lf 12214796342) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 1153051256106614792) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581552459926) (lf 900825489529700416) (lf 1153052358839484472) (lf 999903581552459926)) (node (lf 1548349) (lf 6715398556030482104350) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 17046683768) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 140753058463756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 855774093315014692) (lf 22541666230281)) (node (lf 128104447385737) (lf 756683910557270032) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 11275272232) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 116010422517772) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124972175) (lf 89619862323216) (lf 855777391849898026) (lf 113810124972175)) (node (lf 25841409253391) (lf 1143993478646005776) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 1144008871808794668) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927759) (lf 828737101985054728) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671546515) (lf 900814494413422636) (lf 140753058463792) (lf 10671546515)) (node (lf 101717107957911) (lf 7822284261949826400280) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 8265060179407863906358) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523849851) (lf 882795691481792524) (lf 8523849851) (lf 8523849851))) (node (node (lf 1297089473536049168) (lf 1008916278633300040) (lf 1153052359107919932) (lf 1297089473536049168)) (node (lf 69823216672799) (lf 9371765731446508404766) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 927847084676726848) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 1071934784022118414) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8707601874500905631764) (lf 1204357)) (node (lf 30239724216359) (lf 116561319788628) (lf 1153052359644790852) (lf 30239724216359)) (node (lf 4362592313) (lf 8265042151815214858270) (lf 4362592313) (lf 4362592313)) (node (lf 1040479) (lf 954873080219074632) (lf 1040479) (lf 1040479))) (node (node (lf 110512261111941) (lf 3482023) (lf 1153025969217847332) (lf 110512261111941)) (node (lf 1053937981793255562) (lf 7822239221555506102288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 110514274869385) (lf 927833890537193512) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 122606955397162) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854089) (lf 1008913529116033048) (lf 8707746001783609655338) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 7379454317788934766616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 864786794288775214) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449944113) (lf 765686706665242632) (lf 7449944113) (lf 7449944113))) (node (node (lf 119309428007061) (lf 107214061633582) (lf 1099008063396741170) (lf 119309428007061)) (node (lf 3825655833) (lf 9371873814539030609944) (lf 3825655833) (lf 3825655833)) (node (lf 2023635) (lf 12885917760) (lf 2023635) (lf 2023635)) (node (lf 141304358953151) (lf 107756703318028) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1098979474080727060) (lf 2483101701)) (node (lf 26940786663461) (lf 7379382255796850196496) (lf 1153052362329145452) (lf 26940786663461)) (node (lf 565315) (lf 9371900839435329765406) (lf 565315) (lf 565315)) (node (lf 876647) (lf 9371954907919625748556) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3473789) (lf 6567806593440074252326) (lf 11476787339)) (node (lf 59927477755949) (lf 7600923328666862616592) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 819749698503360556) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1062972119552196658) (lf 7449960491) (lf 7449960491))) (node (node (lf 13959831694) (lf 918823944785068062) (lf 936849882931986480) (lf 13959831694)) (node (lf 91880723694654925561987088) (lf 95667712540696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510223433) (lf 954858786836348974) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 1098979473275420680) (lf 16846315699) (lf 16846315699))) (node (node (lf 12617728148) (lf 13691805772) (lf 8560226100085774745656) (lf 12617728148)) (node (lf 66524816023577) (lf 8264898036627138740254) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 123159127523406) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 1044938474622779404) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 8560036937906308562980) (lf 2617368583)) (node (lf 31339370061833) (lf 8264852992934283558928) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377247941) (lf 7379517376979811090472) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 1144030862041382996) (lf 1597603) (lf 1597603))) (node (node (lf 43432789794827) (lf 819734301515366416) (lf 1098981674311974950) (lf 43432789794827)) (node (lf 1433647) (lf 9371864802941729341456) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 918828890037256236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 1062965524495695952) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295441557) (lf 927833893154439208) (lf 140750239547440) (lf 14295441557)) (node (lf 3825508373) (lf 105563317338136) (lf 3825508373) (lf 3825508373)) (node (lf 1008921229322158224) (lf 7527136373262611120182) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880247) (lf 140747017928716) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579601) (lf 954868685058244672) (lf 1153025970828460092) (lf 2080579601)) (node (lf 8389107757) (lf 7527055295275178770462) (lf 8389107757) (lf 8389107757)) (node (lf 1007691) (lf 8265042170506912530496) (lf 1007691) (lf 1007691)) (node (lf 3260685) (lf 17181868044) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 1062939679261065252) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 7527046280379342618640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 8265006128515753967656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 17181696012) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697611) (lf 1144021517400522768) (lf 134151827488810) (lf 113811198697611)) (node (lf 61027123585063) (lf 6420178589958019465240) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465414) (lf 8264961095818015064110) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 1062924286097981448) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 134156391399472) (lf 12282159239)) (node (lf 135802505339063) (lf 9371810764144247308312) (lf 135802505339063) (lf 135802505339063)) (node (lf 8117540287063797563540) (lf 927841587118587958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654823035114) (lf 1071946878649925644) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 352291) (lf 1144024267454660680) (lf 8707908142365311565886) (lf 352291)) (node (lf 140200686117047) (lf 113260301500446) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 954868682440998976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211553) (lf 1153019370671587342) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 8707628896098669903892) (lf 1204359)) (node (lf 96218610196615) (lf 1144037461594194016) (lf 1153049061915164752) (lf 96218610196615)) (node (lf 4362543153) (lf 7600977379558972555294) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 9371954905720602493000) (lf 2089183) (lf 2089183))) (node (node (lf 110512261243017) (lf 3408249) (lf 8560226089090658467876) (lf 110512261243017)) (node (lf 26941055131661) (lf 9371765723749927010320) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9371900844932887904296) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 122607492284464) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175837705) (lf 107212585271320) (lf 1153049059365027882) (lf 26939175837705)) (node (lf 3288719405) (lf 756688308603781144) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 900815591307804718) (lf 5436465229) (lf 5436465229)) (node (lf 7315529777) (lf 846751500763267080) (lf 7315529777) (lf 7315529777))) (node (node (lf 972878684850667668) (lf 878307492667850806) (lf 7010609525898806263864) (lf 972878684850667668)) (node (lf 66524816023607) (lf 9371900836136794882072) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 116561655005256) (lf 2023623) (lf 2023623)) (node (lf 9445881521099734106334) (lf 16374956044) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 1153024868632461332) (lf 4630618117)) (node (lf 31339370061863) (lf 684626316250775568) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 86869741076510) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 954876378753957966) (lf 1990885) (lf 1990885))) (node (node (lf 909820593553129611) (lf 3408255) (lf 828753594659766310) (lf 909820593553129611)) (node (lf 59926403915789) (lf 9371810759746200797200) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 112161729380396) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1062950674377629752) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 134152767078448) (lf 10134659219)) (node (lf 133053122240674) (lf 783709906368053272) (lf 133053122240674) (lf 133053122240674)) (node (lf 123709085573325) (lf 9371954891426951331886) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443654356) (lf 1153024867827154952) (lf 16443654356) (lf 16443654356))) (node (node (lf 120958896783508) (lf 15033720928) (lf 1153035866164822072) (lf 120958896783508)) (node (lf 101717107875993) (lf 6715389548831227346974) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 123159530176596) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 1044939574134423564) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 6789167521225479897124) (lf 13355786375)) (node (lf 101716168335525) (lf 6420223621556246741008) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 819747499211669544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 1004393985495842824) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723237347941498886) (lf 864780748316999696) (lf 1153029267886997542) (lf 81605370723237347941498886)) (node (lf 61026184060971) (lf 9371873810140984098832) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 927836089292013612) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 134155989573736) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 107213658980392) (lf 1044949469739221040) (lf 1237015)) (node (lf 34638441930803) (lf 116558433779736) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 864791192335286326) (lf 1728707) (lf 1728707)) (node (lf 1144050111280365750) (lf 1062930883167813644) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6509813777) (lf 105564055994432) (lf 8707800054874742849596) (lf 6509813777)) (node (lf 35738356211759) (lf 100066161770526) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827037) (lf 7600977398250670227520) (lf 1827037) (lf 1827037)) (node (lf 3211535) (lf 8560027918612425900046) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014209028) (lf 3440993) (lf 1098976176619536420) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 9371720687753653223440) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7600959370658021179432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 140752454844436) (lf 1892455) (lf 1892455))) (node (node (lf 113811198828687) (lf 878296495538143256) (lf 1098976177022189610) (lf 113811198828687)) (node (lf 105015105904807) (lf 7379409281792660979736) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967755) (lf 112161863598126) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452463) (lf 8707529810309797806088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759301641) (lf 1144008874291871788) (lf 8707691962986127622194) (lf 31337759301641)) (node (lf 135802505322675) (lf 8265042148516679974936) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 1008906380142968886) (lf 729159) (lf 729159)) (node (lf 14020088513050138345532) (lf 91262686642188) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 1008918477656555596) (lf 1153051259730493502) (lf 1400995)) (node (lf 105015642808479) (lf 10604216350) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389402717) (lf 9371954901322555981888) (lf 8389402717) (lf 8389402717)) (node (lf 3195173) (lf 8707709957593427836942) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 828743699055116308) (lf 1335435)) (node (lf 100617059360903) (lf 139651063988344) (lf 1153052360450097232) (lf 100617059360903)) (node (lf 141300197744825) (lf 9371864810638310735902) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441489) (lf 8265069198701746569292) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7379454317793297612932) (lf 3506553) (lf 1099005863433928740) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 113259361976336) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 1144006672785571880) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108541542600) (lf 116011630624816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44533509398541) (lf 878297595452440606) (lf 140753864310826) (lf 44533509398541)) (node (lf 4362477615) (lf 7527046284777389129752) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 8265060175009817395246) (lf 6510223439) (lf 6510223439)) (node (lf 1657385142991847472) (lf 1071931485487235080) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1269787) (lf 107214598504502) (lf 1153024871048380472) (lf 1269787)) (node (lf 4362543145) (lf 83571206193176) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 139651399532616) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 134152364376076) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 1099005862360186900) (lf 13221568645)) (node (lf 57728185999399) (lf 6346391609265000529936) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 774711502937882664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9371954909019137376334) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 734170311808974864) (lf 134151559053350) (lf 81000834017446539126980612)) (node (lf 130304812884139) (lf 8265042144118633463824) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679437) (lf 11543707692) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 140751649833016) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 107212987924510) (lf 1062952873400696880) (lf 7748434236364146507923)) (node (lf 4094107699) (lf 7379517368183718068248) (lf 4094107699) (lf 4094107699)) (node (lf 123709085573265) (lf 112162400469046) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 4228112399) (lf 1335420) (lf 8781713129760258621496) (lf 4228112399)) (node (lf 105565532897432) (lf 7822194193255813709854) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564270233) (lf 15033368672) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 140750642249740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 1153014974101405732) (lf 11208417415)) (node (lf 128105521160359) (lf 7527028265980833103888) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 109962437656616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 116009482878988) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 927848735286345744) (lf 140753864278054) (lf 87420906365063)) (node (lf 34637904994319) (lf 1008885489422041104) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 954857687324721196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833036972) (lf 17181868243) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10268893331) (lf 819749701120606252) (lf 140751447654448) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 139648178307096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200349672429731908) (lf 900819989085880374) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13872496543862660726840) (lf 90163174998028) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6510092313) (lf 1144019869408149568) (lf 1153049060572987452) (lf 6510092313)) (node (lf 69823350956079) (lf 7822239229252087496734) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810587) (lf 918839885421969472) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 765690005200125966) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 8707691955289546227748) (lf 92919001325703)) (node (lf 90068884478223274941366282) (lf 8264925050528321617936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 900812292772921384) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 122606552743972) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842271574581174410) (lf 10939990040) (lf 8707691958588081111082) (lf 7600842271574581174410)) (node (lf 131404458746027) (lf 8264852997332330070040) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967695) (lf 11677925422) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983726) (lf 738665108900970504) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410057) (lf 11678277678) (lf 1098981675117281330) (lf 3825410057)) (node (lf 9076653869361651925158) (lf 7600977376260437671960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 1144014369366933558) (lf 974871) (lf 974871)) (node (lf 14093884496544902529118) (lf 846770192460890124) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 112163273244748) (lf 8707800059272789360708) (lf 88255274378863047984037892)) (node (lf 864796144030826654) (lf 7600923336363444011038) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 8265060189303468556360) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 8781695092272004923406) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 140753864081422) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 113262784905294) (lf 8781713136357328388164) (lf 8412490009117514285188)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 8265069196502723313736) (lf 1810637) (lf 1810637))) (node (node (lf 110510650499205) (lf 3375473) (lf 1098981674177757220) (lf 110510650499205)) (node (lf 1053937981860438178) (lf 7379517363785671557136) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 99135754527527676485861384) (lf 918826691014000680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 116009617195046) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 900827138058944536) (lf 8707718980185845383210) (lf 1140973581)) (node (lf 131404458745999) (lf 6715371531134182948888) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 7822284274044454305838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976913) (lf 6789149491433807593480) (lf 7449976913) (lf 7449976913))) (node (node (lf 101715094462601) (lf 954870335063883822) (lf 1153035865762168882) (lf 101715094462601)) (node (lf 1515577) (lf 7822347312344609701912) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 116561118134336) (lf 2023641) (lf 2023641)) (node (lf 141304358985967) (lf 101158828245004) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1098976175545794580) (lf 1089541)) (node (lf 8486322021408760414342) (lf 6715299469142098378768) (lf 1153052362060709992) (lf 8486322021408760414342)) (node (lf 140750441922748) (lf 8265096195010743402526) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564909264) (lf 954875279242330188) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 2885787659) (lf 3391869) (lf 1153052357497307172) (lf 2885787659)) (node (lf 26941055082509) (lf 139647641436176) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 7600878308063751618604) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108407095464) (lf 16376291376) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9731948680) (lf 878307491057238046) (lf 140749434142768) (lf 9731948680)) (node (lf 4362477609) (lf 774702707113295896) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 8265069182209072152622) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 7010591485112017682440) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 13087801408) (lf 8707746009480191049784) (lf 10671579275)) (node (lf 8120639513) (lf 92369580261406) (lf 8120639513) (lf 8120639513)) (node (lf 6510288969) (lf 13691224140) (lf 6510288969) (lf 6510288969)) (node (lf 141304291655872) (lf 1062950674377408524) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1105927) (lf 3457357) (lf 140753864130580) (lf 1105927)) (node (lf 31338833158153) (lf 7526983229984559317008) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713432342661) (lf 783718702192640040) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 9371954912317672259668) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 783715955024183312) (lf 1098979475288686630) (lf 25840603766799)) (node (lf 129754989961386) (lf 8265060158517142978576) (lf 129754989961386) (lf 129754989961386)) (node (lf 59928551661581) (lf 900814491796176940) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 140752455188542) (lf 8389501035) (lf 8389501035))) (node (node (lf 10268876947) (lf 900827139132686376) (lf 1044939574134423600) (lf 10268876947)) (node (lf 3422855189) (lf 819738703118647320) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322191048) (lf 12214829110) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986896951) (lf 140753864032264) (lf 7986896951) (lf 7986896951))) (node (node (lf 999903581552459918) (lf 900827140743299136) (lf 140753864425528) (lf 999903581552459918)) (node (lf 4362575917) (lf 95668115193886) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 17046683772) (lf 1007709) (lf 1007709)) (node (lf 3178765) (lf 1071986461069115404) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 882795691481890852) (lf 40133852274697)) (node (lf 128105521160329) (lf 9371702673355143708688) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512007) (lf 11275305000) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 116010825220108) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198713999) (lf 107212048367632) (lf 882798990016774186) (lf 113811198713999)) (node (lf 61026049810471) (lf 1143993478646038544) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298815684) (lf 100067235512366) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8523735119) (lf 846751500762972168) (lf 8523735119) (lf 8523735119))) (node (node (lf 12282159251) (lf 918828892922937388) (lf 1071986461069115440) (lf 12282159251)) (node (lf 135802102669491) (lf 8265006119719660945432) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 918834387595395126) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615731) (lf 936838887815544844) (lf 8389615731) (lf 8389615731))) (node (node (lf 1297089473536000016) (lf 1008916280780783688) (lf 140753864458300) (lf 1297089473536000016)) (node (lf 69823216607263) (lf 105563719991326) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056395) (lf 9371873836529263165504) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 134149948440590) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1098968478964285460) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 1144030866671910996) (lf 140753864523844) (lf 88859811120685952419553314)) (node (lf 4362592305) (lf 900806794946347038) (lf 4362592305) (lf 4362592305)) (node (lf 778271) (lf 954873080487510088) (lf 778271) (lf 778271))) (node (node (lf 92919001391241) (lf 3506545) (lf 8560172045895129923620) (lf 92919001391241)) (node (lf 1417261) (lf 8264961079325340647440) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 9371873823335123632168) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 134154579951658) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 89620399194136) (lf 1153029268155433002) (lf 3288473615)) (node (lf 1071961176664260750) (lf 7600815246673852039192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 9371810776238875213870) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 8707628889501600137224) (lf 7449747505) (lf 7449747505))) (node (node (lf 119309428007049) (lf 1144021519413788718) (lf 1153051258925187122) (lf 119309428007049)) (node (lf 8120639543) (lf 8265096191712208519192) (lf 8120639543) (lf 8120639543)) (node (lf 1728663) (lf 139650862661696) (lf 1728663) (lf 1728663)) (node (lf 141304358887615) (lf 127550328537100) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 1153022669609173012) (lf 4630585349)) (node (lf 31338833174565) (lf 7526956208386795044880) (lf 140753864851564) (lf 31338833174565)) (node (lf 1614019) (lf 1008893186003435550) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 112158508515404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3506557) (lf 8560054953404329705510) (lf 13624270987)) (node (lf 59926672416781) (lf 8265006115321614434320) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 9371765739143089799212) (lf 5302231115) (lf 5302231115)) (node (lf 8255266859) (lf 134154580017202) (lf 8255266859) (lf 8255266859))) (node (node (lf 114358941237384) (lf 918841536971112478) (lf 1044936275599491120) (lf 114358941237384)) (node (lf 11289920813158002606098) (lf 7822203197156533583896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436416017) (lf 9371900848231422787630) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 1153022668803866632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14765211796) (lf 13826023502) (lf 8707800052675719594040) (lf 14765211796)) (node (lf 66524279021593) (lf 756691606870229022) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 13825409102) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 1062952873400696844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 1153012775078117412) (lf 9597689991)) (node (lf 57728186064937) (lf 711647914015047696) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747289221) (lf 7600878305864728363048) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1144037459111149664) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863667727) (lf 10939924496) (lf 1153024869840420902) (lf 43433863667727)) (node (lf 26941189349415) (lf 8265069165716397735952) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 9371864818334892130348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 140751650029648) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235077) (lf 954870334661230632) (lf 1062957271447273520) (lf 117108257235077)) (node (lf 4093943829) (lf 109961363914776) (lf 4093943829) (lf 4093943829)) (node (lf 1008921229187940496) (lf 7822284278442500816950) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783975) (lf 738671705165299724) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362330137) (lf 954870336271843392) (lf 8707746011679214305340) (lf 4362330137)) (node (lf 12953559213) (lf 7600842271570151194654) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 900825486644019264) (lf 614427) (lf 614427)) (node (lf 3293453) (lf 666610813397794830) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 134151424835620) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 7600833256674315042832) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 864783495485456424) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 116008006582286) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 734173610880778264) (lf 140748897255466) (lf 96217938911367)) (node (lf 61026049777679) (lf 6715326495137909162008) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 819750798014988334) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361574202983892762670) (lf 140746615259144) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6715326495144419672198) (lf 94568939716652) (lf 140753461166128) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 7527172385566955733016) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 8265096208204882935862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065690716) (lf 134151424737292) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 417827) (lf 1144024269602144328) (lf 1099005865178759230) (lf 417827)) (node (lf 106115691307167) (lf 116558836432926) (lf 106115691307167) (lf 106115691307167)) (node (lf 1810525) (lf 9371900858127027437632) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 8560117990604973473806) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1098971777499217940) (lf 1335431)) (node (lf 127005338443943) (lf 10939760760) (lf 8781713142954398154832) (lf 127005338443943)) (node (lf 11806208975238779568176) (lf 8265060166213724373022) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 109959485259848) (lf 1826975) (lf 1826975))) (node (node (lf 6198790635083801870468) (lf 3424633) (lf 1098992669294198820) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 105562780467216) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 1008898683830009896) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 116010825220144) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 1099008062859870250) (lf 44531361882121)) (node (lf 26941189333009) (lf 9371702677753190219800) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412361) (lf 9371846805035894243374) (lf 53331750412361) (lf 53331750412361)) (node (lf 7047094321) (lf 855758700152225800) (lf 7047094321) (lf 7047094321))) (node (node (lf 7969822186296669536392) (lf 900827140072210486) (lf 8560136028093227171896) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 1008889887468552216) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 123158724870216) (lf 1630359) (lf 1630359)) (node (lf 9445881521099733975230) (lf 17180262412) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 1153025968144105492) (lf 4630814725)) (node (lf 26940786663433) (lf 684626316519211024) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 1144001175227400222) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 954876379022393422) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3441023) (lf 855775192826642470) (lf 42334217707533)) (node (lf 59927477723149) (lf 7527172381168909221904) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 113261241024556) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1062972119954849848) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 89620801847326) (lf 140749836845104) (lf 10403094675)) (node (lf 1089971177395601554) (lf 9371729699350954491928) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858316945) (lf 95665834098734) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706416615636) (lf 8707718961494147710984) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14765490324) (lf 15033983072) (lf 8707908139066776682552) (lf 14765490324)) (node (lf 106115288604825) (lf 94568603549726) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 14228062292) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 1062953972912341004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 6936741473815424745508) (lf 10134610055)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 819747499480105000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 122604673695752) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365067) (lf 878307490117713936) (lf 1153049059096592422) (lf 87420906365067)) (node (lf 34637904994343) (lf 8265096187314162008080) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 9371873825534146887724) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233612) (lf 134156257165395) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080579607) (lf 107213659013160) (lf 1062963868517138480) (lf 2080579607)) (node (lf 31339772796967) (lf 123155503644696) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 7527172402059630149686) (lf 1990867) (lf 1990867)) (node (lf 1693419988264484952) (lf 134150350864396) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6510092319) (lf 107215269593152) (lf 1153035866433257532) (lf 6510092319)) (node (lf 35738356211743) (lf 7084369466302363254814) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 7822338327135587500096) (lf 1810643) (lf 1810643)) (node (lf 3293455) (lf 1098968478561632270) (lf 3293455) (lf 3293455)))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 1153019372147982372) (lf 84122371432583)) (node (lf 25841543503883) (lf 6715398548333900709904) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259986953) (lf 7822320299542938452008) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1004393987374891044) (lf 7047274535) (lf 7047274535))) (node (node (lf 6420178585566483398790) (lf 878297595049787416) (lf 1153019372550635562) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 7526983234382605828120) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 113261375242286) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407143362735) (lf 1098959682065825800) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1677893641) (lf 1144021519279570988) (lf 1098979476093993010) (lf 1677893641)) (node (lf 105015642742935) (lf 900803496411463704) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 1008906380411404342) (lf 974937) (lf 974937)) (node (lf 14020088513050138345532) (lf 93461709930508) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1099009163713691710) (lf 1466531)) (node (lf 140200551833775) (lf 139648580960286) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 105561438748736) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 1153024868229808142) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 1062930883168043028) (lf 1597579)) (node (lf 127005875364007) (lf 139651063988348) (lf 140753864622160) (lf 127005875364007)) (node (lf 141300197728441) (lf 7822347315643144585246) (lf 141300197728441) (lf 141300197728441)) (node (lf 9445746397716005191888) (lf 927853681478058060) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7379454317793767399558) (lf 3539321) (lf 1153049058962374692) (lf 7379454317793767399558)) (node (lf 33538124898317) (lf 116557896908816) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035209) (lf 6715398563727063498796) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542568) (lf 122608700391472) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288473609) (lf 878301993499017246) (lf 828760191729549360) (lf 3288473609)) (node (lf 3288719377) (lf 7600833261072361553944) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 918829989548884014) (lf 5436465169) (lf 5436465169)) (node (lf 1657384043480219696) (lf 134149545787400) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1302683) (lf 100066497888310) (lf 8707718987882426777656) (lf 1302683)) (node (lf 4362543129) (lf 1143997876692516888) (lf 4362543129) (lf 4362543129)) (node (lf 6510288981) (lf 113263388508236) (lf 6510288981) (lf 6510288981)) (node (lf 141304358772929) (lf 140749434142732) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 1153049057888632852) (lf 11074183301)) (node (lf 57727112241161) (lf 6715326490739862650896) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 6715398561528040243240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 113258020143182) (lf 1892547) (lf 1892547))) (node (node (lf 9887797121270329483274) (lf 878285499884830736) (lf 140748628820006) (lf 9887797121270329483274)) (node (lf 130304812884133) (lf 900799098364952592) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 11543740460) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 140752455139384) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 1071960072789655600) (lf 1220629)) (node (lf 3825623077) (lf 7527091320773662916632) (lf 3825623077) (lf 3825623077)) (node (lf 123709085556937) (lf 113261912113206) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147507) (lf 8781695088973470040072) (lf 8121147507) (lf 8121147507))) (node (node (lf 86441664369572064459407374) (lf 1597564) (lf 1099008063799394360) (lf 86441664369572064459407374)) (node (lf 101717040758936) (lf 774706005379743774) (lf 101717040758936) (lf 101717040758936)) (node (lf 1008925627771322520) (lf 15033401440) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227913) (lf 1062963868517138444) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 801730896981262372) (lf 13356032135)) (node (lf 128104447402121) (lf 7822176171160722800656) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 112161460944936) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 122606552645644) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387271) (lf 954870333050617872) (lf 801734195516145706) (lf 96216999387271)) (node (lf 61027123601455) (lf 1008885489690476560) (lf 61027123601455) (lf 61027123601455)) (node (lf 990906280989769924) (lf 9371900847131911159852) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1067481769849749676) (lf 17181868255) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671562903) (lf 878301994438541356) (lf 1062977062656868400) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 7379562404179991855128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 900819989354315830) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543862660726840) (lf 801730896981164044) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6510092305) (lf 918844288233209928) (lf 8781713131959281877052) (lf 6510092305)) (node (lf 69823350956063) (lf 8264961087021922041886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 7822347334334842257472) (lf 1826971) (lf 1826971)) (node (lf 3473689) (lf 801718802353356814) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 1098979475154468900) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 783705508053106704) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874249) (lf 9371846801737359360040) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1062965521542905892) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842271574581174406) (lf 13087473688) (lf 1098979475557122090) (lf 7600842271574581174406)) (node (lf 131403384971407) (lf 711652312061558808) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 11677958190) (lf 113813078204559) (lf 113813078204559)) (node (lf 1076488969238724782) (lf 7231862342004387381256) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5972893705) (lf 13087653934) (lf 1153024870645727282) (lf 5972893705)) (node (lf 9076653869361651925142) (lf 8265060162915189489688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038938879508502) (lf 1144014369366966326) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902398014) (lf 1062942977795899404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95119098552453) (lf 112163273277516) (lf 8707908145663846449220) (lf 95119098552453)) (node (lf 1144019871287656622) (lf 7822284265248361283614) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305037) (lf 918844283200045128) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 1099005861957533710) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p39913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c0af85bb2476188c20d81b2a65f181499746f18de24dda961c75b10474b0c411533ba67606429bdd33111254de623088639166218c2bf53778e961d3c32753758c2a4d541f985990f2d4a562a99294906320cc4185373878a04fc0d85371917221464468850a6df16b4348875ea67f18341f3933ea6db067c99e536b8b4e14b430d53698d021a829b3c03900ee4d9692c81b2a6c703a401253618af212129afc45f09094c2e30b83eb2616013c0e4530b8c2e0fac99e930b034a0092972c55325c91fae41987eaa6bb17fc2a18620a6b704940cc4825913220929acc6cb245d4c4698888b0a6af18541f987970bd607129aac61507e648ea9a9c76b0ed2193a9a8c5570ed21cba9a7c0e50a0d4d3622f859a8adf154c2b7456b888615aa9a5c6070a6e12c426f53498cbe1b629a3c5530ad521e643d88788143119c2cd409f813e002405053458cf64d0e32f86a0a6831bc437a864ea67f1ba43c0533d8c2e0fac0b581c4a67701dc0419258a673067c0d9526b82d249aa99bc1a701ae070a99ac3c926194c6698c8858a6671ae41445331916622c2997c14d03614cb6306874907ca1dfa995c74907b24c6a994c14b028e0092993c46309514c9645488a690b7216c3b9889911554c8e243932190b24c7e454883aa63b226442d531b8c1a1d94986877f114e4c6645488b4a62f216445487dca62b057c0ca531390f221ec44e5311916620a2987c1630ea20dfa986c7650ee51b8630886e0a617069c0e241fd806e07f2984c5b50c0a15b2983c603088615b23fec0710f771ff445087ba8d171a2c344859aa60b1d443cb52c583e61a2c962405f83e60eec1b8859b0d16017a93ec6430c8e49f2981c89d0fc321ec3f052c78cda4b1a980c65f0d3d4bfe33386d8a5fb198434f52fb8d3e4be631e8732a5ef190c39952ef8d024bba97ac6670dbd4bce05885eca59f07dc96752f18c861b62977c0590451220e0fb8882a5db1e3c3d142eb8d5a0bac054827ca5d703dc02b859aa5d304e4199c1f706654b9e05482e504f94b962fe856e80bf017c11252e382a64b8630281b2a5bf10b42638440a5bb07dc3938336a5b7197c36b52d98bb206ca96bc6670e654b563308732a5a7119c01252d1814e030219dc1f70c76190c114801506754b3e009801b045218f419d52cd814a042405c52cb8cc24a92964c5b50b354b1e2b4873aa58b017c113525b8082496a3e4c8a30f914b0e45988929017202c3d79284a583190c37e52b58cf64ad295fc7fd1142204c19647ab8f56001a919c66b0db11f8e36085ec89b707c491944d589b613542f647b98f721f8a40dc81b1122202a104c1f10cca082295ec66b257707c410452b980b6166a22ec42f08b94ade02f859aa56b1e3c37e52b380b20892958c7c911462052957c66f040b07c410252ad91421ff2441c139252122060f880430ce20822400c11901791ebe3d788008f674ab4355880f0c5e1ecc44047f191061fc2281c43100b6140c342846ca55b1aac13d52ab8dae4aa635a86b70bd94a9e0d585eca54b1c9c399528983e24a22951c7ff1013228c404420b83e2002c10552a183e2082a94fc4e70f8d4a7621780430ce2116294dc42f008619c422d480783e2199410244e79142201a270c4e70bb2138294cd25903691f3e43787cea52f16d494ac6050add4a4e3e58837912220da948c72706714a3e05382a30181080e0f88202a51b07c40218671040d1fde44887f6a5171b0c059828aa51319bc3938339001a082a943c6b90dbd1b862fe85b30c411b7636e86330dc14a160f6804d05ca08423f2c8b30fc94a0e33d869ca503198c34e40ff8bd2137a07ec0fd002603fa93dc7270e6d2c1e583852f0a4649ea583cb0724f6145455c4b078a56147c6fd43ab87560e541d68b06a4ff07dc93ec1a1067149ee5628519156d33160258677042130f661e8695198949e60fb9259004a04e40d7527784e209a4332869ca4eb068c05985ec907f02bc2f647b7815a1ae414647b5912e226441646a78d4e2eac3498c0e8af7226c44e87b50f6e20fc3f084850af60602939c89b24e3223441f526f8c2216e42a28620a4db2bd43488afea4d7037493246a78d2a1a445d746a58d4e18c435252698c22154c2d9859a9e0308e41168f00a4cf184429a84b10a0d49960cf81c2a4c7184c924526185f23a7e35f86fe9d3b3a7c74e859aa4bf497c38b8715236d497e89787112261497635d86fa8957069c01244a589561614252525b885e15a4336845c8d7b07c4338820a8d771af435d85eca4b306840d18024a4af16f40cc525590e6494e4548858a4a3069c05a524f896e1432137c1f103e609ba926c6150b361e142f648538f6e214a925c61308c612c42998506a493118c285524788c6184429c8506a48b184429f85ff0c3d490e39683388e073c14789823d1e311c0635f828c83371c0c31d87008323066c2c48190a48302c4145523f8cc21a7291ec5b107361d6a91bc14d185f064c0ca808f07752b7691b923d185e074c56e523d83ae077c5275237980637c40ea8ab08b8317046018df103a22da22e0d237185e073c5cb45738aa215cc2e08560a477067c0e25239a4720e7c1c68d52a4732da41c48b46a46f07740eb8afea46b191c3199233807e082a7b2c139066d3bfe0f481fc9dd73bfc019802d1dd53bfe7b280291dfd) (ReplayFast.packedGroup 6 0x518e25984dea8c31734277545f807a115aa2ec69126c1516e300926e912305b44485459a4aa1572a2bc607271118be31787c6a8ab10dc2af84c928a7211c42e545189e64dc43c05437a86e157a9efc5f7086e4f7c2af544f833e06baa26c4ed0e32214e429888ea63f120498f84c8a89718049c4544988c24e72a23c165004951163a094438eca1dfaa20c6cb0e3550fe2c49264a87b19b422c543ba716157239dc4b10a091cd639d86350e6950e63008620a86f494c439861aa86b17c430d92550ac150ce0cf94318c0a06baa17c165027950b635d86fe90d3494c2af47b18f6221a2a15c7510f2d50a63318458a84f084c1c15421a8421d5aa12c691090d508e35f828a8d7b010c35e54218af21202a0fc6910ec1507625784eca79b010422c533f8962141a985c6e907c61e0a973c6c509c54b7e109837aa46f134c2f64f018dce13b2662c765267d22ce2598024800f001c3e548a98ff21f3c06148a3807200f42b648a182da226602a859a912f17f430f489182ce0092446c5150d961324276884b10851ece0f687b2910b16dc91b487f8bea4f3243ec16b261515ee2d7857a86bf1d241af41fd8cba07f243dc1eb25cd21be32c92de90db08dc7804833847e3312197c1ef065d08460f58210841f07ac107427d83da09f213cc1ed04f109fe0f6827e84f707b413d443d885a10f221fc42d087d110621684408ac715442b144ef8c1613ba2aec5510ab9186e304861a8eff18343bf41bf8c1e06fa3c0c60d0f011df6306877c89e7182c27944ed8c1613b2278c60b09e1208641988208ba721ec2e9486590f62192420c87b1081001e44880068f7f22443df47ab91461eaa41ac8a310691fd645187f4908f2234423457f913215fa435c899112d207e44c881e908b22a4422481d91522072433c8b310cd209e41388849073209c41c47d790de1f5a3e1c86f0f8518be450862e8fa722843e9462f90fa18ba434c87f0c5d174e43685d290cf21ac2e9457f90ce15fa432c8690afd1eb6432857e800f1eb4003536b8c124daaa0dc2870c860a14a0cc01b067115ae2da86030ad5505e0cf941582be07123c1c60d0f0548f63a2923ca6bb18449ae53c58b7a4f12984c55326114bbe0f992ee85d707b417552b383e64aca935c61724d5499630b92648f6f07d43db529183ee4a42930c68724c1493e309924ea48707dc921470183ea1c0222ac42f08a9116e217845a8e5f155c397524183ea490209ec5590279081e0f88206844f07cc113422983e608a2142c1f50509189630886248c431844310461f8c22187a112c1f30449088e0f98222844307cc11045718aa615c22b6c5530ad912ee21984ba88af10bc22b4459885e1162283c6130a0d189e308862688db10c4236428d83ea0a32143c1f5050d0a2e0fa828a851307d414445098c261422282c6130a09142e309850a8a1b184c286479d8c2a1e723cac6150f291e6630a8798867307dc19c433783ee0cda19ac1f706693d960fb8f648393185c0e441c38c2e070a0e2c61703891e5e30a87968f3718543cd53b58b724ed29a8c74b26a14a2e0fa928aa48b16e49225413804a4ca40ae8192a8231804311c6110b72188aa07c09f0d4a3c6207fc0ff2801503601e84dea8170f140d95409827e06baa03c19f02d60fd40e5c617039548ee30b923aa80b176c0d85403827e500630381aea7ff118c29d84a8a7fb12bc26453fb802a054a9fcd3370049071e30b81c6a7ef4dec3ad53f18c2a4fc29fac63d0d3d4fce2fa87650e824f329f8c16b07f248ea9f7c60502a206ba9f6c57d03014fae2cc8194a7d3184c231859aa66f185c99b53e7886a128a9edc6c509c14ed630893da907b4ed441e53e5915e212643d8848a7c7217c457531fa63e21129f0c6650d414f7e990848090b321642be88a90fba06029eec0d701ba00929edc5ff0a7e18829ecc4a50946198433f869ea79b16a49e653d78e8a1d6a9eac37d0ee54f4e30887a30c454f462ff93cf8a6a13729e6c8a70ee54f2e44a87568f6b1ed420b53c98a5a1c72988d311082d4f1e44c883ca78b057c0488192916322cc30688b10efd4d3e30b84630a764d3a9e1c39927831d143af53058c2e0fe498252498c2e03d4924455f8aa2157a9dfc6110c454ef62be875ea40b10dc90253bb88c212129dcc71f276f225c9dac89911111ec6003886f0f61094e1298f02a76706449d8c19302c60eea9d7c4a30b2e064a3efd2710fbd4eb63af86e727474e8c44d485f90f6217a9d5c6110b76188a425c8b310954ea6306874127514cce0fa933286bf0f8c1af53a98dd21c743c193a7a662221a2b5c5530ad54c1e2a99306a74b1a5c2d6806908c2146c24253a38e3a222e446888a8e0742e4129870286bf08341af4811911a2042453c75b06fb0df445353a1a64a20aa9cfd38b0eb54e763488484a737165c2ca837ea73312c42f6538d8bf24e329cbd3030eb50df6454889486f70dec2cc837ca71b1d943a085510b464e329b0d3610ead4e560a681630b6e06522b0c5510ac14e4e235809aa7230314093538f8122495a9c6c56110b2217c454887b112a22d445787570efa1c143b7538ba4a622529c4d259035d4e1e041807700494e1630b819f038649ac06b81252652064a9c1c74126354a5e2a99296a703154421b855ca6ff1d94996482390460d729bec601033e)) (q (ReplayFast.packedGroup 6 0x42a4907911d0e7e1d0c15a865b085a0b443d953fd9b861eb41db813f1b6e2d642fc85a50ac22174423953717e607440e68dbd154618043cf86250c46150c29e850f1b3236946d786cb27f954de09f8dc31b6e17e41db8b590b4a158498e88ab10c220843d687352b2a0e1c1f9819f26aa071c2cc816502a600fca8d8cbd079a0d44a9b8fb1056a1de2a9bc41f26ea1d8c3b5877705160a7415490ecaa370f3c16082cb03661edc2ed82ff0f391eb61db83b12a36370c6e287650f59546ea8d861907620edc09f83872a7236e42d18d7f1a8e371c5ad81590c1a525c23b85f72a6e366a6bfc7450e8235faa9cc13f07620e1ca9d9538aaff16249df553b870e04fc3a0953f0eca0edc1d88d4116aa54ec0cf946f17dd546e1d883b7027e0e1c3ae957f033e546c3a295a52a7254f4a9dc7650e6a54eaad2c75d2a361d146dc956d1b7d568e5fa958f96b607446df557fab46563cabf55a38eba546aad0d5a12b4a568c87182b11eed569614882a7054a3df2ad1c29905363e22ad0d5a120c63d7414f9050ab4356847ad82ab20ad568614a82931ec5567e14882a71f0105be09a816ea7f700249fd559d807e566e33792a0ab33339c1f38bd4ab2f565c1f28bc6ab2f0f841f18bf6ab2b002c00d8152ab272d64ac8c1d117e5546e6a487412a35563e2d487452ada562eac58b54ab1348d4145557f9af256246a18b571b6a2fc46e0957f28dd1d762d495888ac7562c6da44778aa2158c42b886124a6218c3dc8895030211dc3ae551b9a8655b46a047db88c24f7a2b9c04108b9158e2a885730ac6563c0c087db0f72218c44f951aab1f11d423e958d90c6224c3ae558b83a22fbaac4c5a30b622e3a33fc5f70ac1123e24d848f0b3519f633f867d0b35561e37d830cab0b17c42b045ab972216ac72155838bee56069c5856095b3551c56c557f8b8e525aabecbbf2af7074459255798a66137aaa4d0a92a92479aabbc749116322c430d5575968a2f7c0e68a8eaae72fc45ab81cd154155c630b8615080955be3a08745152955b62f89496aad704e40a95569a2e2043c80355678b4655962fb9496aac710dc2af5561a7c64c32aa6cadb2a9a2e4aaafc5f90bf6389aaaec1cd1529556e0e88c2aa7ef1d949fb877eaab31d14a4b55578eb65556989861aaaa71d043a28b4a9af31d043a28d78aaa31cac7b2554f986e0734572427981520b4c13c554d839a30aaaa5cc35039a2b8aaa4c3432325551e0e68c28aa83181c0d947ad9b862d646db85f90b4a521c6e2860d1a8a05642a892530e921eb422f887310ae4cc4aa2819f2a82176430086071b7a36943be861b0a261b8c28785051b5d55166db948710ae4cc46e28d4526fe2fcaaa1c41f277d55066e18b591b6e16942fc9487263a22aca058772aa7f168ca9ec5f9292d54ee3a0813f076e2d5491e85b128de224c44e8bef26621f843bf949507a60f8c0e38cf901c62a7c089811f1f2954e66dd85a30bf2525c3a28d48aa6f36fc9da8da6a80b17aca025535a77e10642c481c4aa6711dca8053fd886e4ff2404c809102954c62f585db035d54be44a93250ee60f140d8552d812a0ed40b19256aa57112c0a89308aa3f547c25048b1916221c2a94c6810451549e005809890cf1684a2a44bf897e219aa92c31f0dd21c72a91c0ad0049548627e854ca4671ae4919551f807a1172a8ec4330bd9546e239875caa3310d426f55178b32072aa8ac7410eb5544e109826aaa231a6434d864eaa1f0fc43cb550d860a1bfaa85d293087954261d786930ec1541e12191368ff720e43fd55058b7653daa81c66908b154063a2838f0eb953fe0d380eb038553f634885ad0e82183425784610dce13b4427885129c222e42e5877ca9f7212c27754f988da166aa7bc601277d53d6455876ea8a71574a2984cea9e71574a78d38b0ead538643593c70afe1d7c2428155070e5382a77c57f116d53b602d846ca9d7198497c923ea9d312cc27247eb8fd6227aa73c7250e6553960b0809aa9c70e3c3ad54e180c60662a6fc4630a0953760b18198a9b701f4a6cc1610325535e34983a50ec1535643593c72841522636594890991534e17f8e9ea9a302440c854cf8b0e16640c954cd8bd2138aa65c461283953262f8859f0a4210dca1b54c781c20092a62c607269612c4a61c45b0cd2138aa60c1cb297f03a40778024a97b181ca2754bb811e0642a5cc15f266e49ac99454b78e92510aa5ad3c710d65172a59c4b10a1952c6338845ca95f057c93254ad8b320662a55c85110ed52a60af8198a94f0584a0954a588c6152aa51d33110961d94373877d0af213ca9c2c15f27095286029826aa93f1654286549d87f20712a4dc3a70eb5526642888b90f054c8e21b85f72646157aa4bd39f0ac152560ac838d0301524e9f1876ea92313b49b8877ca91f03c4932548d8c0206caa45c599038952262e6876ea90f17e40a18560a90b179c27254838ea20fe43ce5481809e0262a3fc76528ef1d04a3b47e990a21fa2050c057014151f62d58143286951ee3748780a8f31d943be54778dce1df2a3ac5cd0ef9225e2d98896a8e71d94a38c7410ef951be996937b247951b62a884a9094a117c21a87ad24a61572a35c039013151a6330923f0c7a1cc2a33d3210ab922ce45985eca7cf4f9c2ae45018d76140425d53c187364f02a32c4630a0d) (q (ReplayFast.packedGroup 6 0x16242cb84a68e7f1504252435d8f5a522c39f81430e860edc23b875d0be21584929889506ba0ec491e875d0be2050c2b088610f720e1c0e8925325860604031889517aa48ec2c4859728fa1d84287868f08fe12a469d52c382aa056491d8bd48e7f1d0ca4587ad076e11dc3ae83b1070e17c459c87450eb6225444e925310f2157430d84350a4e14742988b5116a64d2c514460995e20754514435d883a0f4ca4587ad076e11dc3ae873f07620e1cac5835d2aa62d749fb8b5a86bb0ec439f84770e861eb41db875d2916106420e958b07a60fcc1ae8b3888e7190c39b435d870e1d14578956d0e8a17c42a88609070e056c0ea8a2925860d741a283472b9a218c9cf85f1070e4f5c44e887908e6422413191dc88e710d43478473169e024c252850f0c3557363a295cca5871d1496155cd91261d6aac5c1430e6a411aa45c743076e1cfca4595cd2b15522e3a183b72b161cfc3d68db90e86107c1c383c527e6067ca458dba8f5b1eb46db5591834a05940e247ad8e861cfc1db873516b2050cac8819f0f5a06b2ae9cb25064a28d23a1c4770e8636f2a45d48b035d1d0e23b87431b6957463fd843c8e8711dc1d88d430e8a57440a18477070e1d0c6df542f834a50baae8c3b708ee2d5aae7c735229557360cf81acab971d6c1be8778ab93067c0d855c789fa152aae2c4af09e1570e2f38798ab831b9c3c1544782d2511a780c523095e118478055bf81c6071a432c5ff10c956f636e922eab7714f431253578b4616b45b94e398f3e4d5a697ce390dd634baad8c3ef01c607229abd48b277e161c2c49356aa8b0b2c3db82c0aa6b16e42a284a8a91717742ed83f329160fcc3cb53798c164de2313c5b90a8a189a432c5430c491f6e07a81c688ef0edc39f84772a8a1f6c432539fa73e15723edd5350c020e1c3ed85a30aa21d14add95bd15e2183c0ad875b11262254998886324a64dfc5ae879f0c4a188c5a795b108c214d45a955bd8e8a050ca9f55bb97ea56e65ad95af839a2a923edc601070e49bc3ed95aeab6317e4a43855d169e10dc5a84edb8eca51ba3edc50f0a8614f42d18edb1b4e366c5ad8db10d22050c3ed4edb8e8a17e42d1953f0eb6050c44a8b4f16a2211499284372911219623b95450e8a1cfca9a8601076e56c4937873517de2d546ca8db90c1e056c2d886912a02224c44e933126fe36ec3cf86251db614f443284611b5556de0d084bb0bd956c639f95352b622fbaadac1a1066556c61db95b716a95516aa28db6ab5f189420f81b6aa8b0edc1d8873f2a6a1cd45ac85a52a8a2d640a19046aa8b1e7caa24477876211dc6a25545aa8a370a23bc73f2a6a0ec423b8d40ab5b18040d755358c02067c0d8841f2a69514e2fb843728a511de2d18601076e0ec41c38bd50c1e56b45a4814302ae0734549926f1abe11dc34885791afe1e7c312850f0a864f7c6b455ad8b4618041db83b1070e2ce4a439253039a2254541926f283e34ea72cc86b283d1eb620f90468e7f1eb439f83b11cb22f541d883b71cb24ff69fe8d42ab1f07445a453fd83a22ce272cc3b727fa1cfc09f83871cb2563c6da81d116a9563e1db958f070e5692a99c1d116b539663ae8bef0e8a5694ab68c308f5b1cfc9fe87ad0e6a0ec409f83870c021e7c3128623277e143c2ce95ad1cb2150c29e95330e8a56bca9f8beeab5f1d14307815b2b4a3b6c3ad88931b2a4de46d555339a76350469e95af1a7d174e2e988ae9cb34ff43d6879f076e18049df859d0c461cfc39a93fb076204fca35953317aa0e1c3a28be915e22fbc520815908ee019c72c55338c021eb43cf862327fa4efc2ce83b1027e0e1ca9995b12b6a56de0e68a9eab6b1d140ab860f08ee073454c55b1839a2a0aa99c3b707622ce4307815b076e4fec30087ad0f3e188ca3593fd2b5a4efc2ce8735027e3d1c3a28b55169e15442fc856110ae494c43188952a6556b63d6879f076e18049df859d0c461cfc9fe83b1027e0e1cad68bf516b656c4ad9c1cd152556c6ad881cd15b556c63a281570c1e11dc0e68ac0ab5b1eb43cf83b70c024efc2ce86250a1e188c39f93fd076204fc1c385430a7a56c45ad95ad1836304461595af184956c66b98d5f1ad235b4ad7c6910fb556b60ab860f027e1d146cd84771b7156ae080853d01ed56963a2953ea6eb4dd42ed9338aa370a1414582ff1f631dac3ce473f876e1eb41f9819f038e4d542cc816502a600fca8d93fd0e6a0ec439f8fb12b4a32faad4cf95053643b2ad2cfcd22e20a9c8544fb1a6aa05940a9803f0b32067c1f981c72b2a04fc1c3841f0f3e4ce43ae85db0bde1e747d895a12ab30bfc1424fb1995a556466e473f876e1eb41f9819f038e4d542cc816502a600fca8d80410072009c9fe873507624ba409f838704561cfc300860703561d7436e953b2b4a45f47998fb123a2421c8f081ef02260ad426380c303fa569e3fb87caab4b0f3465c8cb50a4e50d2a9dc7432a731d146a1473f876e1eb41f9819f038e4d542cc816502a600fca8d80410b124ff439a9595076204fc1c39339078a107c9ba93bf0ec61dac3ae828b0e7e54e42fa85f91b6954e63bb88af10be15846da887f2a6f1d146a0473f883e4dd42f3876326aa16249df83c507e6067c0e385992a360e1c36284e50e7e1ece6d186d119751d0ea9f8db48e7f21fc8fc8fcd22e2) (ReplayFast.packedGroup 6 0x58c41e98915122224343b285f50b521d0445856ff885e10cc27256fd812a5bcab7dd21122aa1c2490956f981ce1bf428256f78a82137ab7ac42f0866075446f88e70b4650d4287852709be236ab74d615205a0cfc80756dd8dfa1432b18c18d2dd1245eb6e88e3039a2432485c63f0c8a1bec00f81b9003203e431b869d122e22fcb18890b1ffb1b9c0648ffcadbb07440ea88beaa1f543c3ca563192221a444834efb8be658c2436cefb2dba21b482682431e115bce21784310b7a129ab78c74324ad5bbe0fc905705660a62b76d6eb21fa0aa487056eb85220a7489856e98aaa10c41d981850eaa166ab22d64505855b9e30a855508625b663a896d8adcb5b94289852113c15b964f8851713bd3c162db8f04adc7067c2f656e1885e10c404885bd09455b7e7c38fa7052e3deab6ecefb1e3241ac11890b8adb718142b656d982c6166ab6bc1d112215b5650089ef086e283ab69d6590dae1ad43ca56d18b3e186aa49c5f929261582a20c52b28815b3e2fe856cad9b15a422d56cb864a5b2a3b8c7710b8e1de2b65c6cd0e355b262d49434aab302b4aac4edb99822c6c6528edb19795b1e1f28ca4ad8b07545154b6383a22d8ab61c1d514d55b06004800b02015ad6142828700165ad2b5fc1d116155af622d84de906707ac41956bb842a0182b5cc5930b06064ab5bc1f50516191401256b58c66081ab59c2fb024d5ac674c82af1d6d5abe1b4868104455ab612282a718755aae7558e6d052a3a42b54c66504ca00ec103569984be5a62b53c3df17d55a963e187f8ad4718ec36d56a186121a1c37d569f893e026ab4ec3e908415a6e5ff843717f15a66340969780a6089ab45c6ab04f93a2630b8e571d120f9c5f34e898c2a363a73bc0590441395eb4596969cab0f9c6c74e539ca63a2472b82311cf9394e72a822d046e394a72ace55048639dab4bc6150c2e34041ef8bc6ad2b00e404d477780a60892358c05304411abe082804900d9174e35786b10ba61ddab49c3df07b22f52b48d5a701715a3e3e780b8ad1b0f945f3435980965a0a107c359041d5a2e30a861707ba0f6c5fb56898d5a09f2177c04d05de5a0ab43c05300495a160be806cad0719e410856818d5a2022b3fc6d30c9d59f60568700acf7013c07c567981520b4c404c809065947de34392b2a2370164080434b8d260c641cc912e85d30d2c1a6908685bf0b7c8a590ed05d245b2884d07f2372091489a42df85be47dc16a910885bf0b4416f911aacef060c0b74f3f9e323cfc3848f3caceb02b417b8288ace700d421e9293017559c60168efeaa1b1acc34384fd2a1959be0198efeacdb125494e4809901209f2b35c8390f8959a605382cf04f9599e1f795beaccb16ec9ae566388c2145c27756618dd61474278565f8b760652af9c63d247d543e32295f32a1e1beab2ec34d0682417a8bad175069a0d048395175a0fa0d1c8ba4dfb8a4e37eab2dc5150a3237f26fdc51d0a5a37eab2cc6b30dad595e282850d2cab04942a744998932198c01e845aa8a71684a2956538b4e145c30d5651826e02ac012564f8b4e59362fa861aac9705ac1f581c8917716b434894d48aeb22e445d885110f213b42ba861aa9331b9c7808749293159262db8083029e064ab23c14d2861418e7c49063056a44f2b22c2cb050d590e01e866309321162b20d1af225a1c4c8d6563f8d7219ac15d86daac7b1a4c3488c78ac770aecb075639ac362e5c1c68d74ac370e3c1d38b44abb31d04aec4f05829a15b277ec88b10ed3bee77e82450472094477d4efd9dfa092c1198f049dfb586c77e5637a0e20ac47cb56359926320c6288c91071e58c261ecc3b0d2630f2b19c0390139415eb1990571efa0a747b150578546415ab19cfaf210a0a6c881429985320a7c158905885333dfc14c8f6aac6316a42939556ac5f284434889e6aae7005c00c93768c1355cc30481db03a2290282bc2b520ad58b61ae83beac3f0be4b0f562ba24e44dc1a0833f22e2408cace9070ac53416c851829720dd589e7b790a3055e41bab12d0711ee20abc8525623a5161afcb10d2410bd93ee6885914d052a3ee2aaad5550ebd587e35f8286ac3b022403e8024ac3708fc8245053a0a6586c891829120e5586e14b829d20bd414e87990df0552414ab0cc38f074e2caab0bc1d517e558568bb9075069a409ab09d6131ebe0a447c2561385360a5482f56119ef2437c1539052ac1f19ac102560dab4e3bfab05c5fd0b664efab04c5310a4e28bab03c775078a4ce2b02c5f30c35580e31c96018c961ccaaffc6370c921ccaafec3f327b957ee2f985270c3557e60f981f104d957de01f8570abeb00fc021856cabe718fc32286feabe308a43a786870f3957be0428130abdb18149a355eb8a1e04c2af2c5fb2bc957a62e684ecabcf07242f485970a1957963b286cb28fe578e45a93250edd578639392d6abbf0cd4396872b0f2d4d8eac894332476067c0e3815102d24d8aaeec7330cda15b2aedc7652bb31d6c9bd877ca60f16d498341b78c0a05440db55d78c0a4ce29eed59127b93c3678681772025575632f826cab9b496497053dda7ba12aeac881c9038e05a4255558ba6ee1e6aaa9c0d901be0092a45c1a3034251f60428079004906b60d685dd036d4f5e2a081308f334d4c378c7970de21e62961c63506691eb6072812c8e87)))) (q (q (ReplayFast.packedGroup 6 0x10dc2d8936f0d22225444d925324e2157c0bb8486adff1b2cb7f8770ae171b2c3488523095e1184a2653738b46572c9b9953eae1316e429c8620ae0f17ecb82c437273d5c0e2d881432ac95bfe2d68523115622b4435888b0d961a443b084150e3d5be658081d3146d5bd69f1855cada314f4b6896d58b0a1882b68c0e70df2142ab67d213086a1d849398480ad9b2a9c1ec8a82ad6705ac1fa923aad1b1b9c28a871aacef28940e98aeaacd314f431085850b12141c2f481c2acb717dcab14b0d8d261a445864afd95fa074c0eb8a3295fb2bf40ef8a20ac83037c03c8126ac63497cb2055db8e82576aa8dc0ad2a3554262d89508a647168499153df8b424f7aadfc5a7283d56ee1ec968c9d133a246785599852a59a2acbc51d2cb54c2e3a4930a8b571d742d55577ab321decacb53c18b624f02a4ec6012b75521e2f896d0a8c719b4b664e89859a3a229e8c0512ced4d5e2d89356a79f181ca3152c982d652720fec5a5290d07a60f481fc90df00d4437522b8c1a4e32909c5b32d9d481e1d981632cbd481637395e90f01480e3a0877ea3ff222c38f51fb8aa64b22802c51708c213b2280c5ed015e1402453c741114e4c327fcc055091a11b2446c4af0bf62232782c15f03324cdc9c34917885e192431b8605122d3b4e0cf95be960f067cb334a13879e0b1a507c12d024e024c2a34a03879e10aa3bcca03079e1de40d64a07836618043d04a0394061de4a5d4a038c6e004495089450c8a1b7c21784770c921ce45008a0312e228644fe895503f61b448514a038c6e25143248739140525ce4b489730d9e27fa502d1bf21460d248f04a038c6e004495086450dbe1924011801f140630ec4ab894b0da246fc8b490a3067e0a44145833921e5280e31b801125420e948844a018c7e18dc34f49f1811e1a824a2c6450c6e1b644764779928a26fc09f842f08ee0f344d989f11402158498e88ab0ef21b1436888ed135928062f885f914265994300950513fe49bc3cf91fa93e3167c2d185a1142248044f4485b90b615824a2c9630c8a251431b89f10dae0f3c217860726964ce4b7a4945928a0f3c4b149458c8a007c31f8019140a280414589f1140610841d983b70312089c9808944940b004431b92a1257627c41db842114070fc40b886450c6e1b5cb32963094030b044b149f18022191400f8637079e0b1c165828d25760edc04796b3084127862fd8779132f0f140d649698d961b344b448ed8c0e5bfa46ec59f2aed11de3028f0482e7192431b8733132e05cc46f86450c7e18044f089f108ee1b2c311879f0df6280446e922b11d9280600f81b9003203e4800810f22d127c600f8173037200644cb80f90c8a18fc4748a07039a032448a95050f3e280c50f49e18c02007c0b981b90032265c07c86450c7e27849da862313e2236c3cf80c91402280e37d86e7200927863008173132e237c217843309ca007c0dc801901f2152458389f111b603247fc499791be278431b863f132e1a742178a1d08ee28644f58a0d0d2210dc90149e3885e10cc9e849e18c0226b42178433279d11de2178a1d11be1b2c23b89e9141610dc90449978b7214e4a1c44778c6e18fc34e86cb0bf612f42178a1d02e6237c307922f244648243cf86910d265b5446c9703128e1d940e6813f08ee1dbc483965f114a058c998937f132d05ce46f92050f3e18fc32289ef0df65c1431b92010d3a183cb8389e113fa277c50089f10d221d042d685190dce1184a3f8ed3242622dc30e93c729c215fc9dd81731211278631f86450df618dc34e842f0d962784aff8a1d1416278c5078a030d22281250ec5b30bfa4d1a502c6e72441278632486370ab61cc44f049ef88661914218863f0a7a5be428349e18d9618dc31f869d085e191437d89e1086e47fc9038691143a1b9c50249e193de2784915c6e724555c1e900970113fe47ec5065705885e10cc2ff854309b95c0621786490c6e16cc2fe8916a40310bc218863f0c6e16e42a284a10946024c34f51fb943e286421786450c7e18dc34e89eb0a4610dc34891fb0a7a281c37d86e72401481621786490c7e18dcb0588650c4e1cc434e9701143228344ff89eb0d224812b80d35913fa277c3489228aa1f0a6482b54ef8bfe4efa7fec42f0c9218dc2db89178e664d1a485c54309bd239e3b685ec91bf18dc32286d90dae1b1421784330c7e0f3c30381ad0366137c2f589170a864ed429a88df0f3e4efc2c3950e91bf007c0dc801901f218dc31f869d027e10bc32286fb29de242c78288df1432287c50389eb11d21a447fe48df8c6e18fc34e860f2e06239c4e188df2e02524c3488a0aae07278c4f7938d13d1239e2d085ad1415237e31f86450df6270c00f81b9003203e430788df1ffa28149c68a0291bf239c9c688dea9df18fc32286fb0c6e1a743078157039a23a447688e711b2237437385b10e821a44a3f84611da653ba48bc91703a226da48bc42f0c8a18dc36b860708661b6426f83cf2c62245c9a5854111fe0f3c0d680110c7e18dc00c81b90d3a5bd41f8842103120edc1d992bb044e25164368944adeb0044322801f0c6e006414681010582049c04792ba922f06b409f842f122e3c14b7a89b6ac6310bc32286370dae181c21986d909be143c1e789c30366177cb1881acae031d944df56318c9218fc3d0842b084e) (q (ReplayFast.packedGroup 6 0x2e5421b8b7aafeb1e7c1f6942aafe74104bf8c179237d5fbe3a2874118b15fb63b28c68a33f46dc83e824b1e553bd60bc817d1de93fc68cf81bd1fe15fae1388219042a1012bf4c3a7074a2c42bf3d131236e1c348de4b23897a2c3c36587352f321b749179053164556f61e795bc96472c8cbeb57e5864a45a2be4cb0f0e6951bebe697a696471b2c58784bd2f321b74be48735245d2c3e3028b230b662c3caa181aca7cb2d74815c1cd154d2c3e58781ac8fd716c40ab875b0fd606fa627c5fb099e4f943b74b0f8d960f3c2d9860525ca484c33681af0e661c8c393864b2c160f1425e8553122e5f8c21a86e10a1e1e7c2fd8771115e212426485cd095e40ac308925908b24a84b848467092a124c2cd827302da01744368c8f189e51bc587502b8c0a57d4812d1752056403419f9024afc719b4be68732afc31d443cd57df8eca3702beed137238a1c348dd57dbabc65112becc5830bd95f5e0dc8608afab32ec1928aa0afa71c9cbbd57d18cce19a42b857cd8c6a190c36b57c5a05605dc7954b23837218242fd84bd164616ccb0586e125ca484ca2d850f0a7a10d4336929d0e661164af981b7007a0f1420f82730d961dc445788ab109221ac45d84c9095e2dc4a848c74964712f4bcc86dd0d962c8c82181ad0d965f148e0841922d647d40de90032f9a3d14be7c17716ad5f3625e81251f96486c26187172416590c91257c586820d34917918f25124292591cb2320a7107c0d64b23835a5f3494b930908921ccc391872729ce54acbcc92a10f42185436584bd0dba18142a9841b0f3a588cbe28b2322ea414c815833f20195f3636584bd2f321b742fd97c9070e107c0db97cd2f961d1465d8d97079a16b4ae557cd8d4a58f4101903b23b20d3c84d57cb8762350abe4c4bd2f321b745ab81ad0d96106cbe2c3a72f895f1ea98879caf8b12f4815919f02ee06f47958ff1024a3e9cb1891af2c86130c8d357c38b4616b470557c183f60e9483f4575895e144c37685750f055efe35c8286af7b144cb0257bb8cd64a825c7c75d0ac22e3abdcd74f0eb55ece1e697b32f61531e06d94c6af6f039c09657b5af622c6abd9c1fb1156207c1a857b18da20f343b857af8cde4aeabd6c3870b624fdc6e057ab9b820f9c67d53f78e824fdabd4c6052edb4a5cbb657a78cce1cc2bd2c46b0a195e8e30285ecae070e9cb8157a18c0a5776aee9294af3f02b4188579d81e60092bcdc5210a5228b2a50d4a104e55e661e781acaf2f16a42f99458af2b0f3c165579390d65452bc8c1430cfd5286a508098af1f07540e88a26af1b07540ed8aeeaf1752e49e2578981ca4992bc3c3f301ca071abc2d52d2761529625394a509495e0e3b288b0af0319a42b9577faede54faa71c74529c55df6029809aa8b3148421b94590c355dee3378732aef30f34ae557778a121434231854e9f6359647d886d6aeeb1b449175773843648fabb8c14d03595dbe09f81acaedb4a742b8576b8a1e5cbabb4c5b72e195d9e0a6973d2ecb228c0c95763864e0cac532576187925d4c1be8758aebf36ecb908d9c94b71a443498a5aaebb0f5c6a45693ad262fdabadc3c90ee54e8620b93a10ee1571637595c4a64f16e429c93268ebf4ee43af5759864e0c8c61d575786720e12baac14902a20092ba9c6cb0ee15d463a085fb0eca1b2c3ab974f86fa1dbaba6c1f528955d2e0e68bf8ae930c241878215042e496492e55878c8207d43239586ae8f068c0d95745851618cc9505743886215542cd55b780361564adb5741969a2f9c0e68a96ae7f18e4320869d2bf150ee2d1943aad474c0432f96a2ae7b11dc2db943d2e19529e2c494a6ac53161c2cc8751185d453eb14914f05520a4488b514fa2d20a7487650e7a1ce0abc14a910ca1cf453c15190e6827b057409e53eb8b0e4faab5dc4672d755cee31c86410ae65cea9d8c5bd01224ec4a68573b8d3e1d0a8f8c5e524b2166c320846c9e733ce48f8824b21195ce60d184b701695cde63c8c990e825c12b9acf551e9e0aa47a9573383ee07cc1c05731ae62104420a9142ae6344dc209919ca32b465489cc411081a105489c5195ae6244ac2099194ae63103c20591289403024450096f2ae5f12a425195658cc61172a33c5bd0326065404a83ba891b12348fd4ad7834207dc19b864924b1292e52581d303be309a525ca4b03ae2b5a739c5a30eb539c67398e710b354f9e2de8477029a12540c9448d8b7a11dc0a6848d03252b3e29585270a2a2b3a9d6c741275901d6a33848080e7168cab2875b027e22540c992530b2e4f9a000c073000201d23acc7590aee1d82b96c5230d224c8ab95c7410bf60f2498d57298e821b9c3c193712b895c862fb85a32e415c9e2d183270d264e8e9d194d6ae4b5c7c6ca8db92e470f24b7f571f8742168c2fb971f2e431a4421b943ba8761d82b8fc5f70b460e846cd86cb0792572c3a28d3aae3b11dcb8696492879507e2fb85a30ac255949298745112a507c6b0571b82c6023c1da8198ae33168ca49542787ee1d440b183b5284d5c5e1eb8a82ae2b24ec49e8024ae27058403f8192ae0b16b42fb9704ae232a640e98be8ae1f020c03b944aae1b053494a557f838e07242ee957e890f148c24344738c6611caa32c74107be4c6a4f0c5fb0b52186c43993252d9204fc4f0455f81ce14eca3244878bee) (ReplayFast.packedGroup 6 0x550c3cf959d25ee06cc0d1828b2a1e3b6a256d60b083a18142d995430f3e054436585fb097a1b7475a8a1d0cd2596436b84590d725c2416f82c11102095418593911a010dfeb05879f0c22054430285530d960dfc25685012ef212fc50e8881140912febbc85530c0a0544308960b0f3e0dfc25685010d965ebc16584bd24b617ec30788490eca06cc3b7819d114a58e425f57798aa618140a886112c161e7c1bf84ad0a0212f436e8eb5257a28743349808ae931ae416045018d9612f41e283cf0352106c3b886dd040622ac435850116463f248b490a302320a9c5354501897a1b7436585012c730e941d38b08895b12b41bf96392c155ab633497470dae1164210864709261254bf58024ac731e7c36585fb08420f4cbed93e4aa370e9c9b0c38f169546be1d38b5c9cb316b472c4849a5ee56740d981a30516543c66044ad86fe582c3cf86cb097a0f3c20d86dd095a46fc8b48fc902320e9c51444ad8d960f143b888ab10d622bc42484bd0dba06a4370850f0b66245c30881510c0a154c2fd92f7164656742f684ad2516133428091af2e1212ec00e80af2e924d849c8d3912fb54d861d39360a72357941f38cf6a6c328e405b8b28a35f53aca5045019fe21d64280868f2fcd0dfe25e86cb0aa618140a886112c161e7ca2d86e10a7a11d41bf86a526c246bca2d86a525ee5ebc16581b303460a2ca878c3b187a0e948db5361879e06a410190d922d2488c96ecfc92d5a428a86cd2f7164617b425d8013015e58cc093437f897a054423a945b2c161e7c2d989170292181436585fb06fe10841e997db21b246be50e929d1409436697b8ed72b3a06cc0d1828b2b42330276bc2cb14265d1c0f8828d2c82009223ac6dd1d6a600450e437fa8b6582c3cf86e102a21b2c25e83c5079e06a420d87710dba22bc455884110d60dfc50e91f308b24a740de866320020494139437f897a1b74370853d28b6184430285530d964bdc59185ed097602bc7f8812700c646f41d38b4e83775f5c1bf81bb070e2c3c36585fb08ea0efc76b83d307da5f6cbd68b9a9daf12f476b922f0dba0f3c2134ed7897a3ad40a897af2a3604fc1e7936088eb0dfc0dd8387161e181436584bd076211d41e984191dae48bcbe683350366350c5ab9549033a1d143f5826127213b5e0a481510c0a3ad42b392f725ba478c48b918f068642940f8959d2b9a284cba39641051911d636585fb084e0f3c23a437fafae3b5c58787a10376107420f83870292054409f837f077e1d4430284bd21b246bc2da934711020b2c9b050d98ea21b74be68fb12e8e0ce431986370c7219ac0d98891058217ac1c2828d05f21e721bfc1bb07623b5c20e841f161e05240a886050d9604fc25e833306fe16d448b9347089258e48f991e1231a0d0c6a190a306b6095486c56398dae596432386b905be5734b208cfa9daf5f5c58784bd1d6a06ec20f838702a23b5cbd7951b859604fc9b0cc632f6632ea8d7c6cb0bf658f43ac889511364c94445876f0ec61e7437187190a46365a76bcb0f0ace245c97b84bd1d6a06ec20f838702a21814365813f0bf60ec41bf809308ea0b2c50997470366049c0f8828d01be496223acd4316ae32ec3a285b12ef10dfe1c386cb0bf6183cbe5874502b6365c5ab85ad0d22148c9b797b9112622542bd85cb0b9a218c4228475099106ee36584bd03760dfc2e9d22f14061b721bfcb0f097a3ad436581bb06fe280cace8883214a0cfc8c7437fa3823ad48e341bbafae2c3c8d797e904561e84b1c875107da1b2c2fd84070c1e12f40818421078a0f3c1bf86dd1f9247cc76b9169037606f4800951b222e0a542e982d1014e20221bfc7a12c720fb4bf4842103521d4430a81510c0a154c25e925b0ace245c441837b06fe07cc448936101261d0c09392d5015e1da42f65361afd258e49b086cb08420f141e787712b3a22bc4559773108221ac03191bca6c30e9c5ba51bd8b5a1a442919360a35f5f5c58786050d9612f4c0585b5235e46f48df93470dba220422483cf30130b0497dc6b90dad46f63d086cb097a3ad48de84210f1e5f9c33092faa37b602489851af8b6a245c3d0861502a218142a986cb097a024c8d791bf268e1b7422483cf0dae10840d981270c8e1e340509650a35f024c3d086150aa61b2c0dc84bd1d6a4bdc898980908421e3c3c683ed07e246f4bf3870f235e123c0b7805d002609a41468a132b39602e3d086cb097a602c8df91350dba0f3c210878f23861c348dc980f8cbe1a74c06c63b0dad602e3d086cb097a3ad4898980908421e3ca7597e6b0130f3cace8fa720fa0a9c65d580785960b0421386b907e20a32c02c6a5245212f436e97751879600e25e98011f52131c8d45801879e516c22c929d0cd20b2abffc5870b120dfabb9c2692ee609caa87c6d12a1d5fce392876ca5ef18cc97b57c98c860a3275ad7cd25ad12fe8d38eb5097e3e9a591c7250eda18cca734b0f961e2c8cbe497f2affb2a9c1f28a82812f013c04b57fb8e821d94bdc57f7a716535abf9d7f3035940ee77a96a902f240eabedc7652fb55fce3658601097a0f3c36e97f3083e48babf9c6cb2fe61e7c91757f38d9646fc1e2922f0ee2410420d88a52fe647cc0de834d21465fdc2dc97090c42143c5ae94a316a55fde36584bd26ae4a7490497f72ea25fe63488b4eafef))) (q (ReplayFast.packedGroup 6 0x5f548b4500187060dec3a6833899b336fc20d841f27221cd41e783c5037612f42fd84cf0d961dc48f99169115e06f442f90012f7204fc0a58b8f1f92336414a82a7222e589c0569744af735344a5d963d0d4a488a9c8c1bb2ee212f40dd8c8d08ee0f3c2678881272146bea9597130c0a46babd9c41f2ee139d67428e75068e3ac29c4c14d0c0a3ff48d7c7330c964e22663c14d08ee5cf4bb8803d083e0642646c14d08ee0edc0c88095007a5cf21bfc35d085506ee0dd837f235e331c5ad491394ca32744898c8c998f331cad75583892a124c13994b1808652c266ecadb1c9a244c71b4cc7a8b6331c2d88cdd1b71467e22b804103593376bd9958318f9331ea2d84bd06ba5ee42158a03099e3374bd9919f198d33768cf8cdcaf73516c3cf97b8af8b05e40be972caf735ee47078e1b0e825c0abdccdb92f670e9cb9055838286560ca6b57ad807e4aeabbcc46b00495dce24f86a4ae53024c13856ad85f61edaadcc03f2f75550e31986350ed94e5e09c8338a3ff0a9c7d7519f8d9e0e9c8e0437f83760dfc8d74c958d22325286cc5b1272e58e27f8d29d14393b5e39187330c621d5223ac2210446017434543af875e53ac50e437f8b6618141bf95432b7216cc48b8605097a516c0db8a23029211d47f882cb3002287497b8ed72f5d3fc6a2d84bd197e1b3c7f88a1d23c245a494e82a521453fc6a2d81b714461814ace92f703664904ad04a238b664b94a1e921286ff0dfcadc491381925ca222cc495114611621bfd60b0f3e0dfc6bf84bd03722d6c2d88913027e054423a83a70eb622743f0963900c6288c1e78a130842049c17d8404944732fc36796ac9227516c2d98605097a4b9490997990cda5f8c65f84590d9e228c8ff437f897a16cc37089170c0a06e47f8919f02a25dcc1bf90d92e8e5de450e83af2e920e9c48983a52eaa2c5410c8a2304e15de621083e925ee0a341635749a37e44d438991b886ff05240a8960b0f3e16cc48b86e10c0a3ad436e8a1d0cd20dfc36b88812e915dce25e83cf099e436686c8b27146e1b3cbafc325016e3e4286cd0d90d9e0e9cb56d131237e3e9c153959d20f9467e0d684bd0b66582c2a986050c224b9448b92132fc619b41e7841b0e6606bc32587270e46068c9cd859b112257d4451952b2ee657ccb568b27162a1b3c1d2919ead5b47fc36790d9839a29ca7f8c4bd2c161e7c37086050372516c29e96ad02a211d47f8969d03362d6c1d390d90d9e32fc509974730064bdc14650d9afce53ac8df4ff1ac161e7c37084bd28b614f40dc96ad02a211d430886050aa60f3c0d4841b197e1b3cbaf90d92b3a5dcc0928ff1074e2d6abafd1691f922874153929d2c4d5ab6370945b2c1616cc30284bd25ca484cbcc866d2fc64a7422c8009001600340db88a32522106c093977306f656ac3528305197e1b3c8ff97e7074a2c52b1cc5b102ae0602b0dc0b30519562623391faaa1f4a2c2f64fffa3de06f47ff5455ac7a48a2a14c6b905154f9603c821904d14efe0f881f505814ea61d88272899f0f3c36e44cb8996171426753919976318c36781fb064241b28ffcef52f8946be0dd8dbe9db709cc1348681247d325618f93a8989f0f946a04b218d2631da587d1ff1159299e215842107da1e82511c3af2cda1254a5043af892650a21bfc6dd079e5ab210ec21d070906ee58781bb06fe1cd462786010d9612f41d7879f277e188c9178587300a5b4c1e797470cd6601a1d7c5fb027e1b2c1d783871446183c3a08765271a5ee42d88b5494470ebc1c38c4f27ca4fec365813f28b64d5cb198a6702625c642878c95172a3844349950900d615ea1d7c735189e1b2c09f83af245e46fc3cf860f14450ebe25e85fb0d961cd45908c4f027e1b74501879f0d9617ec21083d32fb63b6c8d797192fda0ebc5ae51af992a0ebc5ca4edb8d964f94a2d93570d4a299c8dc97190d263252511ca23271a2d541d78c6094474f94a2d93571445313e25e85fb0d960d7439a8b21085610843cf85fb0d960f4cbed91af27ca516cbaf4b21827e0f141e787712b2a1b7445791bf1f92217c8b48b8f16420a9c14a90a32b12445a5c7c5a30ac12c861d38b209447288c533c6cb0bf617346dd8d9d0a465152511c6cb0bf65c643b78e11172a22bc455817d108221ac8de437f83762c3c09f85fb06fe1d746da8b5718c61584280d38b2a1112fe32f980d26010dfe0dd8b0f0d9604fc2fd84bd06ba0dfc25687a1097e1b748df85010ba60fb4b0d45d386ba1082280c3c50ee222bc42f83a7171d12fe3d0835d0eba0f3c21083ed0f1e586c89a91c30e1a1d6444a92530ac236d2256c35d0ba50dfe39a81bb961e1b2c2fd84bd0c0a05440dd85b32c161e7c1bf83872a86107425684bf0a0228748f0916923e622040de90a320020a9462780971e86090c08f8a2314ce16c4bfd4c4fa8b660043528c3d244514060a886050a01281653381cd162d1406bd782cb2f5e4bdc0d981a30516543c61d8b1b19821a4c2d89750897f0dfc256960b083a18142d995430dc2143c3cf81510d960ec425f8a1d23c245a48f983cd0a01212627b85ec8a0310d425e8edb30024f94bfe87650232313a25fc37f076212b4b05879f097e0e1c36585fb27ca1d043b297db07ca5ee42d88b38897f4bdc30285b32a86245c0a481511dae0ec4b0586050b66) (q (ReplayFast.packedGroup 6 0x4be632f869c8ffb20cc02587fca5df0c741938c4480c3018401252dd8f521e5a94bc213061147a634885230e390186448821900f2038423580608fd3145406781bf0fd257128d2c7012c36068c2f651898eb24edc38c503d9b120f7c6e04fa587ae350a76cc1bb1b1233860e78b5699bb19bca734c77826213f40934c4fa4fe06ba34cc63125f119fe2da9309252e112448b87330c961c8ca959431034649642cac8912b1112e60e78b9a895b466c1a7907e84df073c6f941bb837612b4a82826f2f661cd420e83b7070e165430085bb0c42143c3cf84b9027e19fc9379709097a313c66e84bf0d31313e2d185f72ace1584bfb97ee8d333184627869323dd19fe39a86a50c1e31dc33f8c4f23dd19fe30797211b364e34a0f44b9aa0a414c13742c38c8e1b5c161426f8b2a18042dd86212a0a1e7c308826f0972051c0a6814b19c249bcb84867f030601fc24a849f0d323b240dc8421080a5d1c01280f91cd532b634582268d331cd425e86988cff54143cf859504de12e40a686110c0216ec310850f0296338493797090332058433f84bd2e7616ec0cc81610c0205ccba394128cff163c39a813f097a0f141e7841b099e06a41018ed90d1e337433f85a30bee1d8c2b085ed24a64c7494588951156453ca80975319593b662c78735097a1d0c2b986312a86089c2f6886d2516453c61d4ce18c1e54143cf84b9029a04fc13785951f4a052c67086010b764ba4ba38c770c22060c35281471db13ed6318980c9db33b2439a8ed903e24aec01286310c6a01543aa8ed50b353e96a82879f04de12e40a6814b19c21a942ca92e9027e18042dd819902c25d1c7d2860f18ee1cd476c4fa583e24aec31b94129db346248ed83432139338625e84570d4a1cd434cc3cf099e080c7d244b984de165430085bb0c4206540c8815d066612e424a849f011611dc0d68735097a0f3c267869920424104389903c8d33080c8d244b9835a541413786a5097a331c2dd819502c206441e784cf0972026c01d803d0e6a3e9225cc4bd2a0a133c20d83cf198e1cd413786a50b2a16ec0ca815d06660644031879f0106115c10191a50d3109be2ca86010b7654143cf861119c212e4137809503063b2403e814b04d64d92764c63f0c921d54ba1426f89721654670814b097a18042dd95050f3e06e40cc816104de49bcb84974701f210842028e6b02e6504a735c1f32b0d239e32486450866239a137c5bb033205840a5860104de32349b28d618c72190434e4c8d8c6e18fc34e426f8b7606640b08597029654143cf86010c4209bcba39413084209c42198779080a152418083030a1912e6670814b027e12f464687350b2a54143cf86010b761884308841b099e06a425c8183012a023c03e84570a9209ac25b80630d3235842f68e6b1d92131c76c44b7886612dc9944d618bc64b72397c67d0d391a6630786992e5a5d241c78d5f271a358234ccd95189e1a448f691e9098e3ed225ccce1035212f4a8284cf08360f3c1e2859525d2052c0a3813f191a1cd430085bb0c42143c3cf8611037206642c7859902c24bbcb6e97092b061d0c347869b0d324a8492e826903e608a4ba884b90ec619fe33f8cdc8973007c2f6872f0972544266ecc4f19ba1b2c8f9467f8b4617dc33f885b24a635fc9e54c4f989e36eaba8c0f92d6e0c3ab6ec14b0a9209acb6e92a104d209cc340869cadbb05842c786372a864ca425b85eca5df16ec0cc81610b1e06a4a8283cf02961e7c300861128b61de4093826b265202bc06c85ed2a864a8413492ef04e533862dd819129b6022404a826b19c1469639a961506825d22670c1732895336636589138d9e32fa2cad5050f3e0ecc9ca9207027e46942dd86010c42336421083d30c22058c0cc83e9036656f43a98595034617a40a581470e6a143c670926f2e12127c4894ce18e6a06e425e919f0d4a5b7467085490a1a1bf431986b325760b2c7d256dd897a1de49c3863903e207d432386d714263e92adec1a30bca058cb99974311424ca2489d5bd0b4619fc929889529ae244c36597ed292556f6630869327230e948dc51a58b76541430086210f3e481c66c814b02c60ecc0cc81b9097a54b4b8d807d0a92108413583e9234a06ca96ec67d2a861a728d2c1a324b256ac7b2c63f0862191421996dc99b3052c0a3813f07664e5439a8163033212f41e283cf0836133c800805319b2080c7b28495093e3e9696e8fa5074a30ec36792229f4b46dc7d284c723494b763498c3b0d9e4b748b44f65827e1cd430786a52d2a04947ff8c778d221a4c63b8c7d271a31fa66cc1630332018ca968cd90b5a1a44b968db92ea236ea66ccd950b4619fc98e88ab2ea6366a411c0e70a8d09ae31c864103e607c434e826a895b208c66c9391037612b472295bd0b4604fc33f9253112a535c64b83b7085512b639a84bd0d9612b491797cd08560ecc0d6814b1eca4af4aa457b98b46525a18bc399062e44d2411cdbf272206ec41183b70bf633640d6813f2f715f2e0b1838290471e849c8873519b210841e983ed1b6a168c6a1874502b60e3c8cd875b2a7e0d1441157b99b6a168c5c7925318c62254a6b55bd99b206b2670c04f01ed33669c8873519b236fc25e86cb2b7933669c88735079e12f466c97b919c22b7c26786cf2fc95ee666c93910e6a0f3c25e84cf0d96) (ReplayFast.packedGroup 6 0x11260eb84488377148ca054073ae4601cc2dd8abb029a11dc3008621086a112428781bb1a9606b41e28d8d1b025d4c45d88aa9a9716ec0a684bd08ee180431092e50cda1164217952b0b76064c0b0970c957711246a581bb1b0d297e1d2980888a73b44ac6444987422aec03986012e4616ec0dd84bd14be1124a2684772e7a05349729295253a002401e8453035a1a6434e83c507a25c440e9934d2dfe2a92b88c26d024e0b1417b8228a89b11246a58d950d225d846dc444994be5c8c03985bb0c025134a958477029a4b947fe844929b65c36399864b28955136039860124de352ca264a5f95765c8c0dd84bd0776297cb9295bd88ee5cf40a6803d0321297e0dd8abb07765c8c03985bb0c0218849378a5f08ee053424a8190a89b074c54f4abb874212f403986012e4616ec0b1944d2ece352c0e995bd2e362b6cba08abaab7b5134b9180730b76180425e81632ece352c6dc976116431a44590544d87425c8c03985bb0c0218840b193e72a5a49bc52fcd4b03a6297c56d86932ec14d360dc9710a37b0f9469c4d4b9a965c8c039950503761e8a7f5c437302d352e9a68feb00e65c8c2dd86010c42143c30881bb289a46f4a0594970a8a0e3c6a55497871e2a128dec3870bee168c0b18751237951360dd855b00e65c8c9a68feb0b7618043108a970a8a51329d1c4612b194d361d0934d2e3e4e8c365934d1fd601cc2fb85a30c0249bc54193b98e8a0f24ae553a3ae4601cc2dd86010c424d347f58aa50a8a5c7a9a6c75100e65c8c0b18feb0bee168c2dd86010c224d3436593b9070e06540cc813f2b7a158498e88ab27454ee6b9180730b761804310850f28163fac9a686cb0b464ee4a4b8c5d2e362a62a4bd72300e616ec30086210a1e168c7f5934d0d964ee4937952d14ad4ee6193869327714d362ad87350b761884287940b269a2b04b8d86a518fa0c9c3499162a69b49bc5524feb9fd64d340e981bb071e34e2a05c5f72e194dce1c78d549fd74d340e9855b0e6a502c36581030bee168c2ad80730c025c8c2dd81bb037234e4a2687452e12525c9b995cb1b0a04fc0d181a1068a0324b8980f906663faaa05c1d3037636329a6c1d300e65c8c2fb85a30b76180430881bb02c61d449a68387237b06540cc813f00c656f42b0885d24a64c749388895115646f436593a3a8161dc28dec3a5237a31c4a968dd0a69b06ec039972303a616ec30086210a1e4d3436585a30ab65134a96980118b54d363a881630b4616ec310850f0c225c846e8952d2e1231c46f293a329ae032425786eb0dc6224c68697511096178c9a684ee80e701cc0e99810b02f168c2fb855cab130584ac453b9a7721d82c0acf971e4204147f453a38d260ca49d158018652535c34993b8ae1b10dc3489420ab8319a422a54218b5a5082039c0731541065e0b183b5032d30be2de814d2a565c4c6174c99a9ae318a617c477085e3262039c073185e604299ac7452b9530beb918c2f027e05346da8dbf0bee168c2b0931d115639161e49752985f5c8c0dd84bd1c8a16f404894d1235e4ec4bc28c2f0e6a393e3d4815d208e0ccc8c98345068e479c85483d104c608040ff845d0e8539160dd9723097a38ec1d08db52e42365a71dd629074211dc30285b72e1a5c74b9e9647253a1a640aa816302c2228c0ce85eb03223e941dd8127018a06fc3f3886b0eb21a3c136822906024b72709d2d3094d35e61da94ba99334964b234073ae464cd4c0883a11c2660042de8091235e32647278e450e820f7c2fb8e7300e6224c29d93312b8238ea64cc3a10bf60f24a328e470d965d842d186932b963264a968d78b027058cbb351af88ee18142db814d2e1a3ff433691aeb0032b7cc008ae09c27384cc008e14ae6f00043df87eea66b06ec3d297230b5a60441d097371af21d6c44a93251b7e37042fd9334ae6f0e842d6846f02c6604c39a91c7076a5cdc72298151c8d5cde23785f7086e5cdc34b943ab02712f4c0958158bf60f244535181880240de8c09037068e4232c09c6050b6e5d9ac08c1bb1b1153ce2d194f2ae4706ecb918ed8b01b1ebc3e553df88c24f7ac05c21304d9187e2dc85390c3d50862ae885d24a649c444a9420ae475c8c1d78b5aae475fb40e99722b0131a4c3ac58078e8a2ce225dc6c309755c8eb9183af28b628a2b91d7ed03a65c8ac02c3df28895fde9e38480ae475c8cbf683af169e2d54b9084112dfd5c8ebf683af2e465cb43658b4f16a616b434897f730070f243b85723ae4628b2b7ad6f50ee160061ef972aaff7582c5b257f788c212bc29188a5115e212c42084ef277603140318126afdb0ebc5a657eb8d224f02bf4c6cb0d9e29cabf1c5b325c94b4e21892d2afaf4c943b855638bee1a44ab193df24a615e444a936eafab04fc909551f854e0d42993c60127a5118e29c84630b72547c99357b3863e340a1d7c1cf075d5d463a883f70f395d063489760ae771184b6743af9b1a06e4ba086cb075d5cb629e86e0875f0ebc1d3945b289b361cb908d80875f16c41d384bd0c02516c2d992950dc214f428789172e5a0f14ba381ad036e0ebc4d28d811b0a5d5434884af08c251348db86eb07865904678572d8ee222ac43587612dbb1a446c055878d22372a94aceb5268e4a540209502a83f050c42d53b78f46582a9c6c7651b1d4d963a283950eb5))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac9334adb95b62b0421b8acaa643530c26f52dd811e0664139826902c254a28f7c5430dc13e9631b80249c771d441fb92dc9c530f6c6734b8fafae21ca240c46109012a362e6877293eb0f14442c6cd0ee1112e22588a32bea011239fc511299513b69a09750897317e45c740cd89da03340eb8dbe88931a5c3ac40cd897213b41d0844903720f240e981d7019a60144429465116e168c2d685ef10d61d64347873f14962b1c55e844308ed1cfe2d685a30e7e5f0c8f58e248e7f3ff44fa873f13ca10ea39fc44301221cfa4fad1af1bf903360eb80cd09da370225cc4ed0972075c0e78b988973033427689f50eba22140eb84b893eb27d41e484ed019a06e40eb81cf15fa2e6cc028885116a16b49928b750ee2110c2a093da93eb13b422481d71197073c5bf44ed819a101c46585ff13ea2a3427681b9039e5be2586d3fb28d52a3627680cd080e232c2ff89f5080e4edc9da9357110a074c0e78a38919713b40668449080e180446589f58b764f4a465c1d3039e28ba276c8cb09da232c20380cd0892073c4668b829197101c06688cb0f462192442c3a11109232e20380cd119623363d195049197101c06693b707421124a2d9357039e2e14442c3df27ed1d9e2fc84610b5a1d9c3ac8387032a066409f8063171e4c8424247678bf216b444a889b24a649c45c793bb027e018c0c944398bf21d64a1d8895086a494c26f8b8f0bd2500a066c1d7087203346df443bac8e16dc0a68477034606842278025270e536221cc0cd0742073c0e9844908721cd4300843b15962b6c51b93b50b4616ec56086210a1e14d456986910eb24e8c44d816324e24eec0318199076a5d8c2e1c6a522c510ee22481d3039e03341d084390e6a10ec276c1cf2cca2d6a246c5190e3910ee0e981cf0c0249bc1d084390c1e2e0c7148e010b7615442d186910c4214f47108461087635a43a296d488770e840e981cf087238a4300926f170616ec310853d1c42143cb8d8c892e4e1bacc008d2088731b84287843b159628dc9da8535029a2b0421c8ad288771b8428785fd0b664d74937853d17063804710814d087316b4348973a8283110c2da92d300f6128a066c0cd03ae074c550844903a6075c1d083c9091a03340a084070f521cd48e383bb04560ef48f381b9011e3d1c7d283d123f20a3c1fe8fcd024e0b340148301060e030c86e92310f96012c3d79682828303340eb81d3154211240e981d7039e03340a08407091a2c3444284772ed20584226844f2711050620389f5158e2dfc617814d1c75033624683a103a6112430785c30b7647bc0a093b50bfe59949a686210b5a1a442878535019a1d140ad8a9f27262a720a0c3a103a618043108a9b0c1e516c29e8d3d0e8a056c6d08d9127b2367a066c3c907422a3454588cd11962a1c2d185f90d221184a1d8759087610e444988951136212c929932524e22e3cb8f87712eb64eec0a084ef09da1b1c3b38049019a1b943d853d98b5a1a449c9c4610aa25632973c6910d9a1d6494ac37d0ee147be2e1848d0742074c370850f23de4ed4b328535269a16b4348814d2d9e118454e51ef83a6112454d85fd0b76101c937888508ee5da4ade92952e7a058494e8699247e0eec0c381b72e220f422e1c48d0742073c0e98449080e0ef42e18735238e2d445148543236644d4207870f23421e3c8e1482da73e11c4ac645c3839e11245a886e10742073c0e9860f276a150c29a8a27145a28c43a2815b0b5a1a442308e592b1a22ac2e585c32eb519fe04884a4891b19fc1d081cf03ae074c22484070f5220b42468735238e2d5c1da8ed5154247ae04893d69dab1a94a2a448d889219fc416875107920e840eb86150aa62c340b185b70b363b549ca814d08ee1234c0c83b50326113c9c94ed58b6e058cb8d8ed50ad6110c048854127b13b562db86032c7a1d6444a9819264a12c429b92e70ee12c360e781d716ad20b60eb8da28cff605c39a867f0bfe4ed41e483a103a62c342dd96650c42143c29a8ed507b60c74b9293a1105220ac416884b264a21acb8f87590d221c1455c80cf09e13b560e98a7902c61d441d081d30c2a0fdca1386a514b61d648f78ed5112622540de859b10964c9454e845f2e3e13ba586c67f276a0f241d081cf161a5c94416886b2ff21d62586d8170e6a19fc9da83a1039e074c2038b0d165a0fdc514935d0b12150c2ff93b50ea25b441098383303647ac8a5871723de099c098581b839e103c5a78b530a32456a586c3c3161a1a948dc58178cfe1d4437085b30a8614d4c0b816324d26066bb4814d08ee1a647fc8192b02f073c0e98a288cff074c224867f30320f241d081cf03a62d442dd9725105a21ac3ac97d50d225c6c55b467f8cfe1cd40e98449302e6066a2d8a9ab02f073c5a88cf530030fdca1386a530025f548f75801881e36443489162afab1a4c3488c728cff073c0e98615089216cc2fe867f30262d42b92c3db063a105a33fc6e10a8a19fc51756d582b6563239dc5ff0a6a5b5439d57238a6a1882b90c5450dc11656a9585952ea95c7e2e685c52eb55c4e2fa95578b52555a9d1c5ad0c1e2b6c5498ad30aa21d140ad93a2ae1b1c7442984f2adff3fe4a26d44b02c249a2972c751043919fe0a6867e9da313e42cd44c98bf61dd42e684c89a97222c4564abb886a5f5245dc32b14ed) (q (ReplayFast.packedGroup 6 0x10e64b68b8f03f2150c9da85ff019a0e9cb6e8438971f07e44b6935d0b6645ca4fad25303f925b60fc80cd02e225b24f0c5b107361d14ac6496dafda360a34bc537267d11361f38d0283f307e45c791eb03f21a5c5c789f5089a1cd466397c31b6a17e44b6813f0972215c929884b112a538c64c8d431b2e023c34881270262299c3ab80c50a1e14dc1e285791b5a518442d496d8ef2113439a979913c2382c4b64cc7870e0ecc1db8cc72a76150409f90531da92e3e06686973022368a4fac0cd1b121a5e0fc869723d627d2546c63b0db127d65c7869703f2113439a8a8d13ea1de470296c9027e5e644f089611c1718e40f881f50c8e1b648a74e058ef2143c8cb814b298a14b428e8d9293eb17d42d483870766331c287861b2d92555c439813f0e8a4c94bcc81ad13ea3292663ccc7031204c2546cb8f0d2e07e422685f50b52382c702861b10e221cc43a884b264a21aca718d951a821124630808f0262049c29b80c51b56299cb3183c5151938163bc850f232e052ca62852d0a3a38128cbc607280206444f085e9010618e4b5e4e0b889a17d41c383b31b2a14b48cb4cc7876e0ecc3039401035a17a40d0841f09be0ccc8239193110231761a390a893c34ceca00482d8e8a5dfa34bcb8f03f21a5c2de8091235e20b44f08c5d29a24e3c09f814b0b2e5dacb644c5d870e0ecc62e87451a7931762de85f50b5254fc9cf9557027e10d428793ae93c320b429386cb13c120b662e882d1b41317604885bd0bea16a4a68938f0296165c0b1972f0a1e186c43a886b29c63502416c3b3070e35043a28efa8d2f2e3c0fc8cc70ab61cd462e8697105a364262fc13f297520b62fa85a90a5a186cb648875027e21aca5d844918bd1a5e2fa838707660edc6c88d3d113615442fa85a90c1e34f462f874502b61a5c4164c5d8bea16a4a2c89ab13524a5462e9799027e051cb64850f0a2604c46c98e0b0259317665997b1115e217c25c813f032252ec0418c5d04065f0294ac387076634ec3a294e32ace225409f93252f325ec46594cc7971e07e494a8cc72b7a3682663c5f5198e368294acb8f0bea16a40fc92952b7a149c30d887310ea4c9443597b129c632e46a083cf14cd4a562fa83870766331c6ca8521232f54dcaab4cc7876e0ecc1c3860508ee5da42db96472ee25cf46639767253a19b434c85eb0832002404185990d46089c098879710da143cbf7955699a721ac3ab4b8f83f22e3c669813f0b5203348cb96c90972494c44a94e31a724a54a968a5f18b54a562968d80a32f11348b9c0cd1b0d334e0fc8b8f089a181c2fa85a9019a50040d685e9078a361c76c889d115e538c66997851a713b6643c885f0c361574287951899a717d42d487711b021b14296936b0d22139443a843529a9113630384772ed23ff421d844d2c012e3e0fc80cd171e04fc0a68cd29c9f149c28e8dd49c17036c9c34449874a1122669cd872d92149c6c14c798d9a48ba5c7c1f9019a2e3c6c38cd318f21cd404893b129a2393ca334cd3af0a31e66c185f50b5251646c04b8f8bea11dcbb485b7235e50f4b8e95bd0106058c1c381310a1e555c3a28d3893cb1ae4920489b8e8a555a240d445263212e20fcc1f909022d5a3dcc5f910b512060fc94551db22d443dc85a916aa120409f96c90972143c296925302622d3c44a809327b5120647f88fd0b525e64a0081ad11360f14a4593d70901251630385e9281a496244dcb1b27b60f3436692948f7351540fc8ed916a21ee40a481510bea16a447e88ff11362d3c9b5869110ea21aca8095bf16720e1c53383c5079e120244dc54108864f5c03d93cf00491ee60d683c52f324c1c240c5f516362d3c3668b8f26d511162f481b283f31ee4a2a81d11db2368c22293fb2b2a04fc30383a702ae06e40fc8cbb079e06cc0d08153008200fc01c934b05824f5c093810105f6334cb168420888b5e64a0081ad078a25142f48607090215049eb807b010e138c26f9259088a191c36c44818c0e0e9c2d884810d9a07e43b881431156396470547eb8d221d623dcd45503a23b646d1889b027e18141d38c79079e06cc2f494030fd6018cb1c87b9113e1d64b1786912c7a2794a4547eb9db251540e88da30c0a226c63c83cf036617a4a01819d02a20e9c0ab8127018a334c97491732e7e1fac06f89b724b11fae1d38d4319f61d141f087eaa2e758f435283bf22e6465c8dc83432f5e41ea669c1310a1e049c06283cf036617ac2f4819d14ce0ec4b1e875911261f940df83d3084e1e843a8879d0dc6462436282cb1102139263cc13f197607e61d385b1079a1b343b888af11561f8440f886b2c720d443ac923d29ae018c0fc868f0d224f5c6ad93a918f1330e36296df05460abc870489b9db251540e88da3074e5e6498381ad078a4b9a240ccc30d221d6444a889b264a49c43b886c509c613942878537086a120466952e799764b9c6cb4885879a2212a2ac0cd169a0334a1dc1d11b11507e2fc941ea80715049ecc44309bd3b669ec8ed90b5217ec293861b10e64c940e897b5079e500c1c38a67071e2ce2a01d3d91db216a42fd85270c3621cc99281d12f6a0f3c43a886b2806601c3ad540394ce0ec49edd4d716114f660668b4d03a23b629e9c5232ac54ede2fd9488a74716b4b834b0f961e1dc29c9ce5911114e26371873aa69b) (ReplayFast.packedGroup 6 0x25344a18953129214543a285f32aad607e000981dad4a07a2aaac5a92aa9606e3a29712b033220495d8665094d605e056828cacd7195423e80012cd610f2c09c01f003a004cab65811a57a0b1c10150b7863242da989c5a90d224dac9898756b00f057c9aa4fa583e23e9495d580580760822bcfc0ad05095d96bb291650e164572bb2c70f0e1a48520a7c5b7029e5d92b56c72706695026a048e88825f057c99b81c3025e06949c352518c0a154c30b819f24d64ce458394012eaa0f3c06b84b324a25e742f64835a0ae0b2461d4105809200a4082807090671954419843d106a1ffa831d06305965ab41605063807e4af495d82c70c6602b417d828c9ec7418c7b1519b850e5e7c145417582ea1212107c235041d45de360828a867b0cf483a917d069245da19ec33d210e0cfc8cd433d867a0d0c83f54f1832206640a5858f0b260584a7858018c2e067ca8c57f9829606b2bb1c84b26625d8abf6c79f2c155f161d99394a62b505cae4841926295f0e15c8202af830914b3757b5809a0b6410851ff80a6095c04e507ba0c241ec11c904aa10b067c0e35063a10a418c15291fea0c742147c882b120c5421615982b505523e227b1d0851ec63d7415b90629ec70ab47b15085a0da3dac1559084af631a2ca7c57a5880e0e8491c579d8d820a1abc2c15f24ad5dfe82391c7069a42a2bbcc5530aae1ce2bb5c40703f15d9e3a8879caec713cc278857928e95d760ff826cae771d4414686c10f2959a607296690bb21774b93c5072e4b165c0e1571f87664e3ab86c15f03915c1e33086990d455aee1b496baadbb003400582b90516190c19c56d588fa10f2b67c2bb2f755aee180825504415a4e02b805b0b3606341de565b820653642978dccac5b0764658485b90b615dc98d46c38d860a22b0dc38f293d10963cf8424ac0303ccb0044eda6a613b2ae6d62d0779020604096baab8b1454ae24dd79bae5a4aac2c59f2b094b3e2d497c29d131684b2d4e579cae3a221b9c6c32c350cee1b982f5259e0cec14654e18b5a5382a7ec51529f952d62d094b4aadb06dcae6549f8b4655b23cdd49f0f355af62189778ad070b1c95e82c09ec70abc7b1563d804600440a956398cca136aac0c5692b0148163b287748f071e0c2bc9204872f4f3cbaa435f872e0d7ab00c4b12f49372e2968dcaab7f17d42f88e48ab034bfc27255638032007c21880f70a0d54ee2d4958496770e9c1c78b3aaa6f46ac23e91baa67f1a4499f5425886e5092a9ac3e7288954762d48cff19f217d42b055198aaa5472a80c29f21dd53ce2fa8774a9e349642f654d98a5a14c455454d78bea4c32a6ac8a10135534625885088eb70e843ad53998c264e62179c44f0ad9031e18f80c707ce1ba417954cba60e220c2b554c581da5e72a2ec06728b9530e36683250e3d52b630386d5059619c42725489896214cca6f546d8d26315aa32d48726261122663c519198d518eaa98126a8c353c42b0545581b24ca26e5c51d1b9550f62f481aea81b11a42cd45758be615d2a01c1fb21014f6e2d485f12b02297a9e4c14d03214f0e2c394aca7631a4c9e14487af8a121a2bfc5231e021b9c2578461109e52442e5857e998f0c5466353af842609a29d4c66908b94dce1d383a516154ceea2d933aa67f018c242533b8a8655042f49320a6330104a3152e780e62c72714c3d71c514a5634893c8a35f15b4a1e856e990b01cc6425053807e080a76ac5372989382e09381310a760402225c5bd029e112a702c1270262031428784ee9baf0f7cbae4d799dfa1c72638c07316dd276611b83588ecf1a4c193871c88e300fcbd7443986d21e5a0fcc0cd087207e45b587671bda31c46e884712cca06ec6ee4471819a07e46388dd10d2227646aa874502b61d9c6f6860f1be617c42384c71819a07e44ec8d550ece37b421c8b6b18e249bc2f78e0498e310e406681f916d602444ec8d550e8a37cc9b98efb27ae37724ecc1f9019a1d9c6f6843916d631c4b328ddd0bee27640dd8dd098e310e406681f916d61d9c6f68df30be21ea44ec8dd10d2214b439a96c9245204fc6bc86a493b3058c6f685a3012216f4a96938f032631c41c3813f0d2656043ac4767887203340fc8b6b0ece1864b32889b80e637723b3c439019a07e45b58df30b6e27644ed8605087630bcbb38ddd1ba256f40b185f30a420e1c44d8d5483f31d9c0fc8dd688e3168c2a8875729e6224c44e886310f211c430d4dd7887203345a641f9acca07e23b3c439019a183c0fc8ed51c162d846eb85bb0aa2168ca2d8dc90d221d9c6a6815b0e8a1d5c449886308c2375429e94388ecf1a442dd8163287216ec287853d0ece3752702c0910a8a168c2a885bb0c1e056c3a2946d20a61a3c702519794be22548b9d3252ea5414e048875b0eae0e1c347938f0b2e54d2241c4610a22120a76ac1f908720334370850f0a8a14f47058b611b92375434885ad08c23b546a6838f029a5b3a76ac6e10a8a17f42d998129c1707e430c80729c0b53cc449843510c6117c2514d0380b2089a5c7c5151bc11d863348667268d10e6066815703a210e46f98b8f074e1d82663c461019e32623b0d3b51ba21a449ae85b31bda150c2d881430ec222743f0818100c604c264cc6eb2e191f7e0c087df27752e3e066843903a237cc0b897ed1bb925b697c865f1519))) (q (ReplayFast.packedGroup 6 0x1cd40a785e51f2a40840838183031206a42cd82f1226a1d44a4b8ab0829f16eca8e849508ee124477881452a0a1e7c30081af0e6a060c0c48f49029d0bc630a91950f1a166c74b84111d35053e30a8ea7226a49342cd85e70f1a1d443c5914b029e45b40de840d05e22f22778d51d2a0a16ec300804f024a3bc424884950a7211dc7378735035e060c7a480f9015e3a9c9264f498306185491d878d1d4e166a778c04f2d2a026c4518735204139be055819f01f11a262639672866f1a9c61e86891eba41bc2398337051641b4546c2a320a11a262f286150d122a3415a829d1eee588c5e2c7051f252a367c8829b21d6490423991688d13279434483fd0f1e0c34113897b8c622a32344c689053606f47c54689837a439219bc47325fd053e3ce83110d125a5a0a2c14f2a0a16eca8e8615028a3f943c786f50df21e2c5e2833708ee245c0a6819312f654ac22781270a912f16737951d0b7625e42cd81830fb20cda4bdc16108b25d340f9830892f3124402a846c8fb318042dd8477122e5e844518ff90c96513222cc161289505160a782cd2a0a1e7c2dd86012a3a1b8c4bc8fe70d321cd4aff855b08ee0534bd0866d0e461c9c7ef81451146116429a96fe828b3f3c09981711de24ecc0c8802b045605143ec92ad06b23f6c12a83471fa525e60f981f506190bb677881131e91053e73785bb0c02547430a82ed0ea25b9c19b814d2f42192c0b193e7272a053457e814f076a53540c942ed85da25e40d642edaa0a1e7cc0e8e6f0b7618041768fdb12f617ac0d4847485db1804176897b835e25e60a683378e6a3f9a176d5050f3e60747f085bb0c0254747ee8fe505da5c342f581a903421e743a594cf066e3f7c1ad8ce912f625e45e281d32e1e5c5a7eecfe11cde18543c398230342068c0d487011fba11d47ed982106663f7a23ac6152be2536c23a58239cde06bc35d85ed25d2469427a8fdf1fba1bfc3438fdb30430b8c1ad8ce6b03b5e1493283fcaf0b058c0af83fcaec7051c0a58189012a01f41358025096e12cc2a4572f8e8239ca424c1c1109127d64fa8894ae474f8c25c44ad895a40b202fc47506de017ab8ec65b056a59bab62c6e70a3e1d94a2088872cef212c998941d0af21df2b34c741262559862ff9722aca34ed436e514daca2453420c9136a29b4534b28c41f083644aaa3dc76528f554e698285eb259154762dd9438aa2f05ac91d525782c201fc92b54e5aa2e1e72a52c8a3235d4b162fe88a31445202e405887aa2fb1e3c183819aa10f0bdc34092b2a0eb198c22d46db851e1b6a82bc58906de017213fc0a70d5609fa02ed2c5044e01742cd50278026002c04d434f85765aa21a2c18903590d0e1a2834f20ae0d0c8134345a01e421c1a29074a0af40cc1a7c34f068e45f214cc29920ad20d661d88352dde0a6614c82b705423d6a24dc49b0d49203e017981d00e12016402880f0422001413e407b826204b40d981ad010e01ecb2841418a8254ac9838443279e05240a09754a8130f3c99c47db87de1f6a9d4c54325ba55040d685e90082137a99dc3e529314b768f7933aa2ff4cc442586e72ec606f43c15179a4a65022782c15f03323c1409281a5038540be07a9406a05314f4b344e25a65206ba06ec16101ba070a709c19529ca0642643d76908ee19b40a686050b6e064422c86e0990718543a888a095fb16dc617843b2e392bce0a69432940310641de495386c20cca4a8d67703b2073c51e494d929a0d341a39178929b40bc19f9028929308c412190be928752942a747e995fa2bccb628b668f6f1edc3f49011068a41da3f4c34f068640a23dbd089206a0d1c8bf469b9e6a11f48e9464188ca129a25ac4b50a1917be3868713245917466448c87190648ac64545cfaf32173c1db8a01128606140488127079e052c0a389532d06554c3db45cf928602442de925702c2173c5008e128b9f02440c8813f24ae058c0b085972f0a173c4a1864127ae16f42e892dd040207fc2b9972f0e8615141e7877924b206cc34785ef1b7a1a6c61380731c491a6e2d1953928c1174604893d70c82495c0b0815d2786173c4a18127026203642a295830e861a6c2e881ff136e00922e7c94901224f5c320835d24ae05840ae81552f0a16f44a181310a76173c3f445d184d20c0417b8429129a0b122e7c5a90262143c09380c5032204fc9d483cf0ef2052c4a8925903661084aa986c50bde0f4c30d887110e61f944259253264a06fc2e785d12a3a1dbcb308db0a75304fcb648bee8fd30d745f9816102ba05540938191027e0f3c3bc814b12a210846e195530d8a0f4c6d78db71b4a33f42cf87e90ba2524a7d8c6e72ec525264a180910b7a28044a481611c27049cbcc83cf0296384ca094a1382965e624a4c0910b7a064c0a58a011286190404893d70b7a252450993a9094e119c1e79413024e384e05696829427250c4a9c0910b7a064cbca8a13028e049cc0c80ad25a525465099413015a049a4a4c9490cca197cbca494981224f5c95d89491f6a5e524a6cfb10f41252604893d70b7a064c320857312860f3c0a381272d061a7c0568e12928707c40fa83cf058119060488c2f12925c844a18640929307c40f983b704d119060f881f30c8218e44a8869f10d9250e61781f103e6190431c809127ae16f49e48387076e0ecc34f93ff10da) (q (ReplayFast.packedGroup 6 0x11bca2d85392a5a079c0a2801d0032007c07c401d8c3205c4037822b0b8611bca2d951d0a7254b40f3814501160bac300801d01f908061d0820083cf1cd408585731f2a3c7c0528029020a1ef43e087c90fe202ec0f181e700e608061c48a90803b058430a80f91cde1f1400e81af0ed61da40c295112b065bc207ec5bb00de516c045951d0a7211bc2e1873505d608aca82879f0c0205c430c8615032606640a583870ae6051407e85e70bd61e140d9924d091e0f4424484652bf20a3c9a982011e3e1bbc8a8981f20dd15ce39a810b1f2a3c7c0528029020a1ef43e087c90fe202ec05c81e303ce01cc14783c7037a2b8cbf493a081fb022c115861501fa1f140098017008e028423382150e961e343c5830b097649340d485732ae654448cd820104d915ce23787350c660a0c35c857325423d8c78f86ef22a2203c83747c581f239bc41f45c385d601bca82879f0b761804a8e8615033e505c0af81c3035e4b241fd878d0f120664ba185c328b614e404596930bda19f605780fa8b87057c0cf81c3282e5cfc9c2808b10921522175c06f2a0a1e7c2dd86012a3a185429f973f05d6067ca0b815f038606bc964878d0f1206640a58147029a5d0c045969311650baea8e853f05d6170ca7597688b87547429f950505d63234037973f0f3e16ec30086150e6a3e5478f86ef032e052c83a85c303320584a539259096606cc27292f907a21a0415f82688b8700a4753822b02e2061412e82630cfa42f483792f9009645a403696a52e39065e0c98191032e40840ae826320de0ccc1a3912485d701bca8e853f045605c4175814b029a170c39a86ef9f2a044c78f45c38e6a12f47ca91631e3e00a4b35915109ae116c8b4867120de0ad4454971c85d75414037951d0a6a59943cf85bb0c02536c0d78e6f028a042c551814f9482033454b407f9c522f541ea8bc680df01fca82879f029e16ec1dd819902be4ecc0a68735029605c47ca91351e3e044c1758881257a4544037916885d73e5478f81130c320bac837945b276a091c377406f8052196426385c32ce610f400288390f8a01ba2e1c46f08fa170a0a7c5bb2a0a1e7c03f93b3029a1cd40a3814b029e07c495d8881257a194452d846f30324b4c0518f951e3e45448b481130d11320e94980c08217042c0838ee294b754143cf85bb00fe4ecc0a5814f02c6051c3008a5b2e8e3e94ba392bb0c6a18cc0d9981124fe0a341fb92e494b754143cf85bb00fe4ecc0a5814f2576194431892bd110208240a68735028e5474be18a5b01162014641854908da12f402d81451f2a458c39a80a5020e3c7c8a88e1388fa59ca641c4fb2e7211ac7d24a5b80fe54742dd96650a7a049ca76875102c6201474e8e631d423a8c2638ef0829f16eca82879f00fe4ecc0a68735029e296c0d492c905d5296ea82814f0b7601fc3cf93b3029a1cd430081b3033e0baa41acf8f02263c62175c6a51f2a458c8378f1f0d4e044c1258c6503f2296a0a7c5bb2a0a1e7c03f93b3029a052c300951d276a053cb73875102c6185404581b3100a123c0d18467282618e40f981f50c8e21b416086d71069053e9da945b0ea2058c2dd95050f3e01fc9d9814d0e6a547430c861503524b24045848f1f2a458c8378f1f0496044c377408b8e6a3a9a03fc601029e04fc0d785bb029e04fca8e82eb092a4c2439a808b00fe1244a82879f0bca068c0d08fa5100a0eec199813f2c2a5974413c34720fd201630a96d885e3067c493892524b10bae0a7813f2a3a5dcc2dd82eb2cca4b1440295050b76053c1759665027e4b1404184572a3a04940a28ef10f3e18040d7819f0d4e07e40de82f118ca01dc0d081a32ee63e9439a906f04920d1c884895322490bc67c59145098e4524a37914a85d7053c09f8601035e1794a82879f0b760bac04d8e1319060eea175c2f1028a54140a7813f0c0206bc0cf88270d4e06f43cf85bb0c32228c01e8e9b1de20bacae74e9b80e6319474d8695157d3a6e08381d31f1a0cde6f584371b9d0baea82878f007a16ec30088a3004e053c09f81af033e209c35382f1028a068c2f481ad2a621e7ca8e84bd0a6a139419b82eb03a60324ac38de285d718c431d86d9051e18f439882eb101a1f3c0618f94866f1e343c7803b114600242f2861512f2166c0b19785066e017415e830c85d718c431d863d0db21cc414782bd21da0bac8b6482785e205140a7813f0c0206bc2f2951d2a0a5dcc2dd81710c3218547c781070062029441384bd01761f343f881e3037a451c3c68a5d0136228c4024a5d82c22262413c13f258a201639a91628ddf319451d807314b90bc60a7813f0c0206bc0cf81a30bca5474a8297730f3e16ec30c86150ef6013c73795ab013613a427e853509f60b3401d82f10f1a0bec180859b030e3a6c7a48f8f225e42e48b090e9045e19e4356829b0dde209c4024f498d4e3bc40398c650466092485a4ef1afaa319434a8dfe9d3741ac83090490d4e08f46328bc980e65f52178c13f2a625d443ce83bb27d5053e0a782f10fb31804a8e85bb029a5da4bd088a32e7a1a6439185350fb10bc639a814f1de20514a8e95052ee61e7c2dd86151d4e458c810814b0306062493291350d4e06f48a5878d0b36015404d81f90a7a3194bd8823d2179053e77881452a3a54143cf85bb0c2a516c248849508ee) (ReplayFast.packedGroup 6 0x1954b6a46c7822602e2317d2ad09ce4a14316887a8b87148c28a8d108ae70fec07a879d0bce17ac2868597039513de2fc93828993016417b822088eb0584a474459874e5ee222ad28b0d725882225c54b0ad615321ebc51f27590f1e1eb8d4486ab0cfc8c6408baa3a14fc2dd87352bfe0534045864b2f410c061e48bf485d70f1c1e48bc084031aac05380c1253e09f20c3c5f70b46061a0cbcbdd28162f620c3c6cb2a7e572c09f8996829f17ec2d084370aba217498e81ad108e22ac1e284c8811716ec04540fda4e64e92075c15f0385032e0658c98811711dc0a687d9089e11640c9401daa3a143ca82879f0c020074045814f030e03ac0cb80fc830f053c045801d2a3a54143cf8619276a08046c581871b0508060cf941702be4b241fd946727ce04fc19182eb06021d141c7953f1a0e0c7c54f40eb829e022c00e951d0a1e54143cf860101d6065e29a8197033e505c96483fb04020c8e558831f1a1508061758301040216b4bd98aa886032acc18f8d0c85d72a1418f8ce88403538c44a9253035e04fc0a684b91b0d065e0cb8be683cf1c243b841979b16065c54b831f03ce509c67841e78652316a0cbc60f152e36046c28d390b5a1a440648461071e1d140ad94e32b1a224c2e494fa81d7053c04595050f3e16ec300951d0a9203ac6c5950501161e7c6c186192a0a1e7c045818780e62f9a075c615033e505c0af81c301d61e3407897431c49053e045801d2a0a1e7c2dd86012a3a5994a2d80fd04025994a2d80fd2a3a14f4287814f13ae376c6fb8dcf1bc61b2c2fd84af08c2061c6f585a1086e4c7c386888c830f516cb3286010b76053457e87d9035a05840b193b306020f420a7c1f917fa2fec6028bf9095e118436585fb037616b43488bff263e10d423b40fd801e27144ea89c92e7a06ec4e6408baa3a143c0f3808b0c7207c40fa86470c961cccbb480fd2cca516c36b82c512de25944b5940b12cd03f6045801d06560c7447288c7019a01bc460408b803a022c195831d01fa505c1fd8a7881fb007404595050f3e0cac0a7832b1545022e2dd86012a0a1e7c00e81e72cca516ca8e820105d603f40459759011e590409380d926520f440d640fd8b761804a82879f003a5994a2d951d04020bac30a80fd284e1d44b7383f7030e049c9d980df28a9061e0b1951d0a7a516c2dd8083024a01dcb878187028e0624994900105025ec42f080b481fb007419386190b761804a82879f2cca516ca8e820105d618540cb808f0fb2020c092807701fa061ca25818326520a0405a85e1195a0c343c78308832f516cb3285bb0c32049c06f80d9032e4ecc0a6932901fb03f44a589550376253a0cbc60128b659942dd86190602065ca0980fd064607e44dd4323925e24e40dd8932832f516cb328011029607fc2b984552b82065a180d7692e7a57d434c8eb529d65c42175c2eb2e36023c1fe83010aa60534bb4973d2bea54c423a94eb04d90c0618e830117a62f445e581bb17990c060fc8cfc85d70c741938ba303f2311a100c615033e505c9c287892a31079e191801c830f068c0d08145a70e518a045c971019a246a037c3fb282d007603795050f3e16ec3008615003a022c39a8145030606240c384310aaa192421996e72e86493493f91350f1a06a4892913922960d544ca4187aa0a01bc00e8095028a06241358183028e04fc2dd808b0e6a023c044807d0f3e1804a8e861524b25d8c0d983c51d4e44d42f681870ec61e24921914b224a10341aa8d531a9e35542d187b8830f18542f6924d0f12490c9cd41458b765414037801d01161cd40478095011201f43cf86012a3a18540d781ad03460f440a2944b24f25d3431c81f303e2191c13582c5030e0ed436b85351cde47c43c68309224a43b485e98212295051639a864924fe40848928341226a09841a3906e811702543ec401d80de54143cf85bb0c020bac00e8917029a5da4bd094db035e06b497b8eb50c96068c92c83d12bea112c16294eb051a09b417a82f906010076175806f2a3a54143cf85bb0c32170c00e808b0a7a040c39a822b02e23e5478f802903ce07e40f187ef0fda1efc3e4806d000a02e405d828f0289079e39a8f1f1f2a00a4b8d810303ce37fc6ed8d6713f627e47178e271c3e16841c483c908c230647528ea907ae056c8a5841727421e3c41486c70d9a1b248b6886301861b943a3862e83cf1cd478f971b028a079c8b48fb52b824be48a8916308fa36620f3cf950d8a131c8a8845708aa4a7400481978c62198cb8841459f2a1b748b484c722a20f448cf408b80de1cd4175822b02e2022c0a2810b1f2a3c7c0528029009201b43de87c9017202ec14786dd0d9e45a2045c2012a0a0bac00e951d0a9213f40f384f709f6022c2e187350f3e186437781970f17290c0398aaa832f16ec39a86012a0a0e8489a81972296102c8a08301030a06a49264301a99e5f1a0cbd50500de0074b9f85c30b761cd43cf86012a3a18543c687890b3617b40b08185034649640d681972b560f44180975c840316ec045951d003a0baca82854909f620142e187350f3e1bbc5648ab1149e2a44571820107ae0f2436593a08ae70114a2544899f22044c78d44659f26044c78e41e78e6a18dc3228c8d0dae45b48b1870522d103f64ef89e900e624aa00ec5c300de08aca8e81710c32)))) (q (q (ReplayFast.packedGroup 6 0x209a6f3c2653009359ea0b926507de03ea68dc50f2dc25b92689c6b92ce9343e6f386eb1a1d34461d283a7162d31061538fa8911b118421b888c960b131c7d948dd84c25eba1f5c6ab2b310d7e32197cd2c8904f61f583ef19ce31041af85f5027a0fbc1f983d3160a2cb44b38a791a0233e4298876511b92c16620813d07de2c12620c96307de33ea582c1db14f126262d194e292ff1684348875692c70fac1f783f307a6339c680874919fe33f4a2188b710d6258c679838f26dd258e9da8cf50d9617ecbed45c38b42359c74445119f0e3d841488f7a88af115c0d7413d87d60fbc67383ef19fa0d7c09e83d30b620e6c9fb83ef07e6340209ec3ef165a0fbc67e83f31a020fac673813d0eca33fa09ec15f24ca144420c83b7027a418cbcc45118e8a258c2d183d30a22170c2f888b092c70fbc4b38cf892b71074a8245c382be0fbc93287790b862624a5c94bb2f3204f22e1c5bb26b65472288c15f271e0fbc41285c312b626244c58d131a4e14443e08d1c92b720940af938f07de14b428e8d10904b057cbc445c38a1e057c9c783ef07e61b84b32965f027e170c6918d211a3e48ac68d46b1a5864aea110c19f2a8104f61f7822112fa04f2110c3ef12fd04f61a983ef24d6067c097822102be1f049328afd29724cdcbcf86b10406009409e83350c6a190c36f8735229d1ac6bfc808308320642110c22106bf0fbc67f4221833e0fbc1f9835f07a64fbc110435f87de04bc1af841b0832080c3588b050716500a358c38d210207ec620435f833e0fbc1f983d325c208866808749288622d49298b2d03fa33e2097c12f04420fbc6504221825e0d4c650861701c6599cad882210bca069c2c4859900ba18ec343828b061d0886071966706120c440d39422825f25840978c3b06a60b34106835f04420e2c35883bf21851ac661d835f07160f8c6608e39197e42140728cbb197a32dc2fa87450d26256a1afcc3b025e0f4c1f98b1b198205641af8825116e52dc65f434b848242fa097c9631876057cad88ca1041a4cdc142812f06961ac461ec9612f15256e28e95548d631a9461e90af21ae107486882d121710d2e0af95b106a639dca57412f98760e2c0af95b1194208341a9938f0d4a30f409785bb0b6e1cd41a591bb218a1e841f98220869707cc1a5895a825f057c9c78c3d0d4a56c461d835303321ac409786390c96256c399834b841a0e2c863412f86a6057c0ca92e91fca066404195b1025e4f74afe80e507a61e84266966519420d2c7ed4fe5a31646ec1ab90d6825f3c140974fe184d254a41394fdf8c7e08a493b4fdd8dce59da7edcce519aa52646664f1f88c2146437395e928e137fe117912e99c710ecade4bc18e8a586a5ddc3b329b9214e2308511063a1bac8f4885328391e0e998884b0dce147c3c14a738a2a1b2c3b292050dce2546b3b88a4908701cc53844cd996625446ff93b50c320074300945b2e1213345388a6d14ea29cc53780731e3e28f2266ccb50c32210c5dd84cd19c64df40398bc09777007430c8ce526fa01cc5e144cd8eca1332421c61919aa4df40398bba899b17ec365852b095e1b9cb6296770232210c2664fcf81c60ffa6ffc86312a325446594b2787f63b4a4a8cdff12a22c9a7c9c5a326692c9e9da8b1d19621804a2d9709144a2c7c19586dd164e1b2cb628b29164a3d249f88b19072a0ef489849519bfe16e430086210a1e5c24a2d93b5196258b45398a6d2fd229bc2fd895114ea1d943739677110e2294b46841324092546658895114e617ecbf493f114e229a41d685b127713d260668aea9bff32cc9da8cb51bfe1804b848cbf197a38e46608601196e3c7e3b286cb0bf651fc45a93252c0d37fe2dc93b51bfe2f045dc860129ee17ecb848bbf0d961e7c5dd8bc328fe1d94af14dffa76a3c7c6ff945b039a29b26ffd3b51e3e1864a2d80731bfd3c7e30c8b1d00e62c9278ec5ff27553aa6afa959a85cb43147f782e521f53a9e95b97b080eb168421b851108c201d2749c5f91d253a960b081989d430fa42144e9d87c6328274dc0a50d8d317e62f8c3a8d9300bc3644e97a18a091485a4e938b421582743c54109c539be2f581c49cc70684714c03902a5115e02084569c4f0fbc9b14221844639dc110863f001212aa712c63d0d4534366868a749bff07345384d67a62e0602686c1cd1785341e300862499d3050c39f4cad839e2c9264cd60b06b9313e0e78bbe988f4f0cbe54ba38b6e4d1a419c47d005e1b3c41949c58c062712554d397189d296e01e950293f74bdc36f49f989862ada4f4c19f2b5910fe32e843f0ff71fec0f449df835a54c420f8796939b51ac0d7473f8e7e3a224e2c0432bed265e96485eb29052656071940692df511c2cd451b811e049a279c4610a3613ca4b5c6ed28a121462d4851712d6598c425885110e222e430d85c7240525ae2d487410b9a171445849678c0a05342db931492cb4ca4a3349559d2e3a4c1ab8e86929f1554473494baca61bb4438884b266251d4802473f90ae212c39f479bab861e6a499c5fd2e1124ae2ff853509bd239601d8190918f0abc798457587ba15d2459d60b10f71cd48e34863aa0a00743d1483fa9120c1c92547ef81165da23ecc60728111f16a5381988f83181c0cf94b9035d1d1e21d8c2f2e791bbe27e819a8dcb181c22284e48d93) (q (ReplayFast.packedGroup 6 0x6ec4c144878a2e247421884330c8a18fc37e85050a72260c4b188f70a6a26144c7898d0e82121cb80898692c724744f78019003e3d9407b898b1302258c28b84310866191431f86fd0a0a14e44c18535130a50542ee8ffd131a06ec4c3498b8a2e247421884330c8a18fc37e85050a72260c29a898513de232400c801f1eca03dc4c7842f03b223dc300819f08ee262c4c391791169262e28b861302be16ecba1873d0c02505cc0083d30ec61dfa48ec98b24ee4ab44c0851703ba075c47b882512394ab693b898b0a2e4ab448e92b70a765b840e888f6a56f49dc28b842f2696260c956891d1316261421781d111ee11dc83a8986a55b49dc28b80e5027a421293bc98b119249dc0ed81d511ee2474953c13d282d49de4c588c903be2602921d24313020c7c46b5243863a0cac4645233997e1b2c53650578b32415a8ffc07f19e1412629190489fb717e47ed4e97806e3a5a357c0290d5d1bbe18386eea3ef0ae44d340758bee01d221fc037087d46f62d992c4a0a30a9cbe04141a0a205028d2c5ff25b941d62f990749def197477b49f3852e27ca8a8c2bb246543a63599348a18b0d8419a50b9807647fa85ac25d2d5d41ee39192d48e030bf43804f2388663c8a7b2cf650a2d27be4f7851691bb00ec46e49e5857a279225dc0b309751b0e05986c293c7278c28b504d85ee4acc31d9674a09716b4a2e4ed98b3e3b622bfc60d0afd1f7e2d787de8d7f1afc8d250498b4650927f7c5a328c13f962d193d29fb7168c9cf4f298b62526a433c5f710cd3c8eab185169e130e849b94f0787be46f277bc03708811df63be937109e5087e10f83829d93057cb2493dc88bb181c302845c9d2f1974ae881e89bff16ec3d44d67860a47da519c65b1dfd27ce16980a92d151bbe3c786ee827704ec94842f38c060bca381c54929de153211ed07d055e3d8211dc23b047a1c0c127824d1e1108f611d8f07216a0944862423b847608f411b82391e5108f611d8f13047e44ba11dc235047a08ec78c423393e608cc83d8235047a41aa4f9c9f31d2e090412490b893e7412c824824f209908ce11682331bfd270e0fa9591135e5adc142801901de12aa4dfc6170bda163c0e249af83ea002c00f80ad0955269e10282030c66002c14541c7af3e0a140d381c693473cb477b83411e452666bcd8a330a4a2dd24c9c65b2ce1205e116810f065a205c3fb87af0c533bfc31497b492830bfcb3e48e78c6a4fd23cdc3dd28f515ce37c85728f0b0fec37c80f50f3615cc3c294e491bf07e406688d691a7180cac0455580e627da28bc5170aaa234c46f81730f41237e46985550a2e26ec4d7879f136e237c4db851d0b5226fc2fa861b10ea21ac92194e31325234e28b89bb03f2269c28b81d311a5155647385550a2e26dc4d39505254d239e2aa89a703ae145a46fc1d111fd155628b8173137615544d58691135e14646468fef0a2d15562aa813f137626bc21786490c6e50444db851d0e665b248f489b28aab15544db8517085e192431b81d111be23fc476979908ee25cc428c731245d15560b985179376214447f85b10a2e26dc491819f0c0260043b18555134e0eb447392c9137e5c044c989b30e8a54f42fc8e73027e54ba473c9230a2e3f944db45559246145c4db8601033e185c2aa88e6924f268c915899890a3248c28b89b7003a180431f815f0c2e16ecba186490eaa18840cf815f0c2e16ecba1801f003207140e183f506da03ec09294a88d47213c45b8f1e8a2f248c30b88510a2e1a8c4d585bd033e4542351c517124e11bc0af8617137626bc2178941033e4db423b93550ef245444d985f10d4525066b38516924f145c4a08d668a2f26ec4d7892711fe26ac9b689930e8a0e6c28b89bf0bea1a44aaa4927937626bc47f89bf0bea43a44d9819f26da264c3a2839b2aae5ee4289813f280226b2428c9a724ee248c4d389bb0b5226bc217815f033e11dca0b926513660f4c06285f1124e26acb29885110ea270c43592c926ca264a493c923137616f44f98fdb1d9123c64788926a54f073c47f52858bf249e61e4932a9f7f02dc7df527783ba23fa2bbc5130be615dc2bc861b29565072478c1dd11e149ce37387490ef9256634a93ba929710bc21985430bfe137a4a3c1d1127125060af95b08d47006431f8229002218dc1db818f0d464aec436894712b22504bf7894aa2a34544926c3f32829454699e91509fdf48547f78546a487192401183b307da0ce498751f18a265c4a8b6c2632f59239e71c88e69a3716249aa819f0c2e155430288e6917f077445f49f3a0a216a421784770122346cb79868f074227cc7bdc87510d61d624f9d605290e27ca45fc1df117d24367bd890c9d93007c00c861702be505c932916d1d9147a62da95eca2db0fec07d49e182b227828a8c15f1d91242e300842f0866191431b890b0dad453e0ee8910922b077448a5145a20a450c14b91e2a273038ca5750fb8c063ff2857d0af11ad43a62da8916a1cb484cace8a1ca1a31dcc99293caa17b076c4e950af83b6240a83ac59f28b1414621784330c0e5bda7e7d23b1f9e49927f7c8df11d9108e1f8842285335bbc14c4d6782be359a7f3c1a9254d359e00f80191acd3f9632286490eda1804c004fdb82d6007c00c96b301f649927bdc1d911c539de2d283c9283d209eb0a96e90682) (ReplayFast.packedGroup 6 0x389631a8e24a0fb0edca5d47e98fd2471a83bd6132c210d2e2889403067e3ab205ac5d90bba02d2168c2d1220a0aac7c142d1852a0a4c7d94235846a434c16890b2846b0b3c16b910a845f08d483b9699045e44dc11690c8845f08bc1a54235a10241c412682351e065a648275077a0ee3cbc1208f20a0ef091ca834fa1886210cc28285169efb3df47d08f87055a3e9a7d0c2b7055644c27bed1291f420abc8cc491d8bee24727adcf5b2c6e0a941558f709eb73ecc84482a7228539fe73f8f7d20ee0a547ad50779efa440c1558f7e9efb0ab415782971ef9418631e87532ead407e101803b024d3a5674a901ea0ab5eac5f844aba97e12aa80fd0e120c107ee0fd832120c140060b192df042640041c1813927d52af6101905319f10a7655e829ca03b0a54810501b8076095c1015017855e437a7c0d0ff202e0d0487a4f55a1da3e0415791169d6f3adc14a82a3203d3ade7a982971ea9082e14382850c66082a6fed44d2dba4a82661ccc31bf90a4614882a71f052a3683890ef05363e5a14ed1ff053a0ad4546429d9eba0a747bb4e95adda3a52756cf6f052a416a74ad055052e41f2740ce811d2a397a4a6c94d20ee404274cc2a91f360cfc7d34e959d2a0aa4756833f1d6d3a5674c833f1d293a06b58901b1d020abc73e501b867e0ad4756500ba016406c80e8347223d406e1a6833f2035402e830965d201551667b89071052a4172a2ac23d20c15146157907ca89b18cc31a94190515512e12c8806a88700ec1015427866a0ccc321801b05154386b7590e0a84b12bc433542380a249a2a0ad62505520a9c7e54bab80ce2eaa9ffc7690e461e72345c68b0eed31f63488c7ca7eb50442a453efac1654140a941a78c06185c0d384b319ea17b436997f2a58318f4960537b80e6319264ecc8b0d9632722e8c5d100e62e9a928c03f272e18d495d4a05940a2eca67cc083032133de3d1862499eb180ca744ce78b7a4ffa278c19f27ea2cb42788cf512fa121c92887d919f233fc65081fd27c62212278c13d09e233dc072908489e34dec67d8513095e4fbc67c859f19fa5ef44388875109621ac278898919cd4fbe09e897d090e4f7499ec19f27dd13c609e964b267a03142f584f10dc61b9cbb38d00a6f733f48148cf726f633d471c8d012bca33fa9bdd37b19f9171e2e395d8a8270edcb0e8190a817057c57e540982be064a9fac13d28294e6ea3c93a70e314dee9bd8cf7276a33cc9cd93f51a014e6e2ff8e390f3e4e6c5e38865165a073453c53f58d2216b43a093d599a61a8a9bdc53519fa4f543cf8d0119fe1d0437093b50e7633e467986e312fe4deca3953d58a6a17fc31251ff957a41b4875829b1f2139ce2fc8765075a2c2e3a093d51ce50f1e1e38bf28fd30cfc85443ab8fd24fd41d581db039a30021d5c7e903b24fd21d4d2412a1d01fe03f91ff1a720f845f3439196160eac1d48391168d500e89a9125067e41ba9fcc16b07ea53029e6ca1d279a5f8a9fac7e927ea07740e78a4ca7eb2abc0e88a4281f70bfc02784fd024a03ea7c4c659006a10f207dc0ad01f52c2e7c48b0b07562c4a7c4cf8918960e6c6374f8987260eac62a4d179a2e0f741ef8bca9a2f345c1ed8c128f7713f42a4435980da1eec1ac47bd9f121ef2173c65704963bfa118c0a704620a6c17347fd80521ff29f3c603273129562988a548f33145c37f87990df54f4e12c8d66972f19ac15f84da8b571674aee85ab0eba167c2d28b96a7970bdc09353b98ed21dac9a0958a9d673accac653b3831221b283bd081068241da7f8d77b1fe103760af80dd27f14eb675a91e6a74b0ec4a89539fa3f2468420f91caa05b0e9c0a1902ca7371e7c9d546638cc619849a353958d221f7a9c7c38d1af54e160b1971ea707084c1c25381a70e064a9b9c5b32bb94dc62db95dca6c700fc104535b8cd657520e5c16b01c6072a9aac2fb2f3d4cae08a80c2a63f1f3c08c80c2a62f0be43bb52a384724a8a98ac239301a4a8a107c2d7041d4bb620d92eca613046440452e58d0e0c0c11452e184ae1dda96ec62d2b314b1694f80bca587200441cd68f10190b5616a968090030b54b4446ad85aa1ab413e880d0f9e20023e8c8390fa2030a95bc26304114ab634086650d3d4a8e33b97b4a4ef01c400280b893b30b6c4ec47378cda1cda8bcc5530ab243f60c48e289d1f154c39a8e8ea1c701240868070a0b31984bbc45d78bca175c0d950338aae156419c500f8b025f627fec60709c53e263e480ba9ed7200c3eb80d49eb70a4c7d74f51851e0a5c26d8f509cff39fc7ad8f7705423e227adc2b70546438a73fcf9121d60a7c89e4cc399865b7c14a90fc9bfb330c8984abd957a0a9c157829520b12af64c78f6b05223dfa4c7c29705523d6a4c6c2a7055e39fa4c5d29d08e24d1a4c3c5a52925261633397789307154cbd14981a1ba48a411f8f4681ef006400f80f6923b16849c044ff8c0e4c82256c4ad0a56149c55e44ad956e14c46fe43498c26162c27f85ec85d312b41a482e920650d2625682e90692403a173c6ad05ce24724b1c6ad05ce029c48ec359254609f247bc029022e01c2464c32b063a29f2288c5111192418414a905491930a9c14d90e0890f145c48e848712c6261429a85ff0c4a18843cf85bb1296260447b81d91191258e48e8517131a1804b809709130e))) (q (ReplayFast.packedGroup 6 0x1a4423097f70d4515ce2fd8a72864715cc1914b13880e2c4a1c8c4070721263e157898ea69b168c9fb50578b1e415a60ac3ed18290b9e01682e69f13131c7c441cb87ea072a828c0592d75195e32b9050a683180c9ec504b8a5e412a76cc5f11db13e4e2fc8f929093184c42443af82e20eba6b1cd631b8127ee33389fa8b4b1694a0f445982861162996c0cd1441114e3498452a60b1c9c9b84ef382123bca96fc3d514f147fe331872ea1cb1af487251b787f61382897c6130ea65032894c15f266e4e0288fcc2308c2303a378c43108661722270d3b90de1110e22184e0a0e7582c54f448d8dd612321bbc37707011aee93e86ba8aef4d4464045758dda15dc2ba50058aa61d84955471b8d961c6a782d2a90db13b5e1cf8afe9d671b9c39f4e6f8a2e554a6cfc43723a5358e1ee8cfa9ab300e47f04d2f82c201dc0cc4d2597d210dc5f54d1981e64d32688c0f529a1339e3eb80d08ac355842b04ce38daa59fa669c6cf0d9a38ba665d0751b3115ce18e832b14fd129633484a4811b023413644ab87f615ccac88517095515ce1fd857301ea16640e44ca9857a5efa647c5870b12323a64ec2d12285325600a815d29f1323e737879698ff18f463f4c818df2145c9a048bb863a22ea63fc6430dfd1a5e072869698fb1bac802471b8a4e1c6a078d4ff01e2009263ac0f52495265e29786a3278e16c4033944881971184065450387f205ac3a886150a7e4b244cb81c90bca17ac28193050c3a166a639c6cb1b6530561d9930e82233e5c7a681111f812ece69786e70dd2349259bd7770a9527c654f81d517dd1df6373877c81970c7c065496b8a5e325243eccdb071e32a22e5c09113e108be11782328b93143428b43158b960c522bfc09119cd13be0ec8a9e88a731f464d437985960b043b092fa86ef0ddc1bc8ea6862b1724a48417582ea1b8429e850f23de5c8418a876512d61d0422984ef0afe0e9443e85fb13161dbc63a88ab0b5a1a44669487d8e825f5464086e7273515feb9091ef09de114c0ba831512d61b8429e850f0afe5f548c486e71b3d15fe3b285fb13161dbc455886b1cb2297c63a44ef88a60c544b5874102ea1d94b9091ef0bfa3b2427886e10a7a143cb0597ed09de15fc1db841d076221f42fd898b0ede22ac4358e591e522dc243ec7410eca2cdc2d88f292bb2224c37486e7266234646b18ed326fe3052277c45302ea0c544b586e10a7a143c8f785b32e420e9c1c784ef0d2221f4af28b372e36355a277c7410eca4e6c37384ef0bf61dbc455886b0eae16b443ecd592e362dc2277cb372e36358a229c31512d61d040ba87652e4247bc2fe8ec909e21b8429e85b30d9613bc5d98453071e355c43e8d6288a75c842d991ef0dc214f42fe8ec9062a05d43b2896b0d9613c42778bb30b165fb44f784530d223642229c6cb0eca114c3ac95f511264cc4a3b94451ac60f4c1f293dd18292eceb8d83b1166e16c41d395d90e122df6382912e966f1d045be8b6f10fb16b434893d489df1b2c3a0867d2faa114c1d28c8118e616b49ea44538d961b343b2875911264cc4a3b979519950c560ba83150d9647bcbf68da8862b114c0ba8f052e4247bc2fe8ec909e21b8429e97ed0b660c54b8d83b10afe0e9c5c28b7b171a1a44b8592230dd62cdc1f493a52fa64b7a18ad7210b6617f4b0586e123de5fb42788ec91e0a114c2c589ef0a7a154c308867d062a46f4451887d09de15fcbe28d108aff5d24bf392f70d321bea277c13f00c60e1c1d9841f2c660b2c7b188a116522f0c39e90d8862b5c842d985fd23de19f4b0586e12fda13c47648f0508a614f42878bbb1dae34446458b1718fe323c257869108c239648db884f083a0c5427791ed037a2eca229cf052e4247bc2fe8ec909e21b8429e97ed0b66154c3088ce30cfa3274bf68f0519c63accb9085b30bfa47bc33e8ec902ea162c27889ef0dc214f4b0583bf0afe41cc8948ed718fe323cbf78c59176616b434884610c16056c2294ed78d26457c79e8243213532767598c9d2e913ace1d2838f18b1327697b86991dae1bec02e8233193a31641c797e699c73c14b9091ef0bfa3b240ba858b09e25fb44f786e10a7a447c7598ce3170a2dec5a586cb0d220e3c8db4eb38b620e9cba492f70d321becbf386cb1c4635ac701860b0e8a056434884611d6544a63658da8a23f0edcbf68b5d1e0a5fb48f78619062a36a40398bf69e0b5fb46e24ef786e20dbc7534ec98bfa16cca758663279936ce3b295e3265925ae0ba86e10a1e47bc6d9898b1b49033e1f380cf12d536ce370853d1b5d262e37387650bf61b2cb3b88a50edd05d66e197210b6647bcbf686e10a1e14f40ba467dabea262cbd7976c8b1718e4b0193cc8aff3b2420e8f0482eb371c6cd8db11b4e1d042d686910d4653f4230857f278e39640ba8b5a89e316cc75a876127990c56814858b0b5e2c1c9b68db31b8a13c46a48519074e1a443a2867d079e33046e386cd062a1d7a33ec19f2a822c1c6d98da91b8a13c4375970b1b8d162ea2d8d9c8693016c2c585ed069219f23fdc7fb1ded0d0e0fb81f10685442e79a908904964772589cf09073e0e7458951038bd25c92876cf09247143868b890a904863d1a869c7452aa941ce2db818929490d56839905f05520d52839c33f2c4d1fa63f49192a0bf3d7c82f82af20e5) (q (ReplayFast.packedGroup 6 0x16f4ae3952d27d244bc959836d1a525cc468443e387fe47346b18dc107c63422114c19f0f0a2854114874f1bb108a650a819f0f0a08a4a9c84ad0e9f23248a144ad9aa237c46f98b670e8a0e6c2d894f90bf6572a23acd0914fa07645984229942a067c3c2847502be53fc3a7941707f208a425691d68e9f37649ec9142895b14ac29188e311c22594256422982be505c1fc8475033e4cbca578785142a3b142a795c70b7a4fa439e874f045234a46768d1c9a53433c8f282db228533b66848d3119da34cc6948395030d28567238b07142a4dd4692c19b23ca31c663886e9292531c671e86eb1a6928567238b0724d64db40cf80e52f0e42147b290350a7631c450a8e2d2ada467c69291d2a06b0394bc485970a0e176499c4e478c4e391c8eb9035158e046c7d950358a562a82723d375033e1f6c9b68dc118e247341f18cfa98e304f437491e509fa3fdc0e1816925ca433c16c91428c4f152c8eb8acf0c4d2eae6388b7695d32eac57a806915d12eae0328baa9b3f2d640398b5087830734558439187220f048ce4d259c8e10dc70a4c85990a3192622cd2517dd2c1651a8073145d280e5228691149d244e6cf8de8902f0ef48ce47b380e62b32354c6b906e64bcc146437fa4fa17b2137c26f06fe54145f8437f84de54143544337a962474c01a84c72586478a137c26f066e1ecc1bf8bf08f670cdc137837f0d53368c0398dbc89371b743d991e286ff582ca0894f70b0e126c35491e3301e5b4c40b837f0cd6244a40bd80f06fe205a40ac54f23ad189e563854b1c3a147c8eb4337866e31143138c31102a4eb48f146278c4e582c8cf91d317d6280c58291e29407582c5014c45988a0cdc0fc81cf24661702622c337188a442c6004c45866e442c6ec80731be10cde1d5960b066e232ca088c45206a076457f8afb03762bd281aca4f153e06ec5224c45948e076457b48cb839e074c404d32d14690cde1d5960b066e50448cf9034866f1fd4b059411233e474c03983368feb2d840e68aaa84df09bc40487f52c16189c885937b293a232c622946fa83e30b2622cc4517e9232e60e88cb1832306c27b8da0a6f707e40e792338c4e582c8cf91d316ee2e0421b8b90a217189cb05919f2216474c0fc94a8a217189cb05919f23a6373c6ed84371bd540d6a5491d29de317ec9024c7b97f61b2c6024c458ae62fb2465cda911962faa3fac26f2c161fd4501d46f23cd1fd6b059411233e474c8f187f523c6450c389870923ba479433d869d0cca0b2a489d1dd013e1a9c885937a91970f7c6c148179de24772404c26f1012126e8a1842b02ea0d74313860129ee189424d91dd0d4e3bc40398c6504a2091411c8f35211242e4867480984de1aa48f191432c160dfca08919f301e027c8ee8f350d4e3bc434d825100e631ea3fac7f5197e2b6ca4786cf039a306a3fac6cb0d9a2c7491981cd17711aa6b05837f2822467c35291d323ba2c14778426f84de1fd430486dd084e450c081828f080e5e647d988cb059a205cb1f866b2586441436b97ad00061aa41158808902f0b347d99143051e4224160803305f60bd47fb8817219d232e215842722861b7420283b106d212fc83190cf23ba3fdc11c82d918891fd613791e30fea1eca3f1c3730fc520563658c168f671ecc4898e2a8feb450c8f18a032f2a5e6401f94ee84df0eaca72826f11961b7414782cd02063ecc8a190352f02474c01a92c30582422435c92db23ba091432b87f90fea1f3c40a92cd065a3fdc20782fb239940d68a18fb30dba40d401892c305821ae436b866723cd4b0e36e828f2c7e19ac8829659014e4b0c8f254fba53e2002465c3ab035a232c2b391e691971b749df8605036606dc1bc8761257a1b5cb20864524b109be8f1826f0f66232c8f1826f29f21ecc0db9143059653bcb9854f98d963762a77d2b729db1c4c8ee48cba3c63ecc16594b123a6131c6ec88cb182d53962019055239909be5cc826f186153861928a52a83f507c61b54db943a135c37052f18c6a4bc2a6ac6c10ed9533e3a0876521a151ae5148b5b0eca51aaa60c9af285152ee6c581f917cd52ae6fb81f9180952a6b4d8bfaa9371d942d0949b1649529e3b285a1197a526e3a0869121a12c2e3b28d871616362aa4cc7650b49525e11b904ea9271b9c6935451854e5142943d443040600fc0c84ea9851e4a1a5d1c5b70d7a3aa45d1421f8ea6087aa48cc11062a3092a47c6cd0d9e2e0aa41d3e31fd551ee19f8f84a50f3d8cad08761250d35f61d3838d1af951d6bc988aaa60b4aec165456f8b6e4c142b7546b969e18345a954618d963682682c6e90dce34124c5c171074e48e21f1c3e31a851df63b28dc4889314544c540fd81fa1122306c6910b5a14bc3a0877d0d46118478f93c7021a121218ac7410dce183423083148c1b1d0430686910d461184a70545d87de1f6c07a95e6a8931bec27e8308a843352c3ba541f983a06ec609540d8d96376a9f5c2b522d54f6618e8d1ca7ab086413653b98a2e03947b252dfa5be2a0a9d2c3d519f51e4e30b84310866145cba180e50a1a1e4c0e453818786359c1c14f1f8d223c7a9b2c5a30ac11ed61ca87b526c92c3e28f869101951376348852f284210d426e86c5161d3c7e373871d110e212c9988f1e94e71b8428785fd0b664d1c21a856b26ba59845168a310b5a) (ReplayFast.packedGroup 6 0x1f4c08a80290cf60e447fb8049014a06d4867823705b201b419681cf01a106d633d866524c2096492586a0805b3cd48a18005097a422401681b51f663d6c16e811523a6030c26b87cb23ae1fdc32b91dd23ce09e4173c70f21d2479213cc4d723ae10bc8a193bf0e1e479433d8ce30e4e4b1c3db41b59e6a450c8448243005a001425e91e3055228cc3fc87cf26563eca042c02d2d220b9a038c6590d11011e77e95fa807b0dc42cd4005800a474c023964323ba00f424a91d70e2e450a023c00523a6011c0da804322865b3c1688fb3007a011c00291d3036a010cb679105014e3cd48a18115005211bc04291d70926477405c80710f95021602381b5000a474c021914304f2021422ec71723b909e611592bc810b3cd47d99143022a00148e981b5008600a4023803d08de021413c87cb0f7e23dc02592bd04b2433a13cc527018506d600291d3008e19a48f3925b0f6e1c9c93f81b50c0a1ce2023c00523a600f48f18047092a590c40b91d6808f478c00291d3007a450c02391d7092653b2023cf351f6600f400291d323c609e48a182af0cba3fdc08a867100861174a5881f1005210bc23784c501861f2c3df92bb0d7a08ac16388f7015a011cbaa92988d830a3c35e465d800a474c33880431f6600a401e846f1d361f2c3df810504564aea13ccf35005211bc84482b52286045412189930ff21f3c3e19276800b00f47d980050cba00ec8a186c123c6238401e800508de19747d991430d82478c407849f23ba021430c963f220a2adc01a92cd0f8e139c13c480fa2863ecc8eb880f0986047401a8a5b018618ac32a87c723ba139c1a787d122091b0623786c10cb20abc3a78a5b13f204248eb80a71fee244c882465d800a3ecc01a803d08de021430c90890cba450c7ad8a5b23ae127c8ee86570ff21f3c9668ab78e1a3fdc8f281252b8d296e01a811d0986542c06149f9806a320c21e4913893e03ec8ee870523c9203eb1f8c9c80e309443df870d00e2438c8f2804b1fee543486740059f6600f48a1846f1e6a001408a874f23c600d496147d1814e566413e90cf059a0b4c340825925663fda3a7c035055e131c3e88f88800b3ecc8a18115006a42247ad824303d2203c3fc80052d1d11e601f81ac81a7130cb39403d9f66450c069847923a64a74a2f803d2c8642247ad973d23ba00cc32b87f90f9e4b343a78ff723ae0494a4048e1851e5eea437c0a5254601347b54815824a026a34dd105014e20022d3c69b211111e62d38fb3006a034c8a180850c322054b1f910505a211e48eb854f02064b0a23cc0a7006a04743a784790f8e477427381171002479240acfb3006a450c042861921123d6c34d87f90f9e4b347fb874f2caa475a3a7c11d0e9e030a34dc1e90cae08ac11691dd219e197c9b445a78d36475c7d991e3098e19648a182af006a034c04286190a9e040c09280c31fee06b43e580a5027e20dcb39886f0b4e50d208bc67b022d1a6e8f187152285045e13293e081a7034c8e988e11e6a450c06991d3253a42241218f5b085e045c7d98029022a478c16589930ff21f3c96680b91fee028c0539105035a467c0fa80410292554c14240d39f66450c79a881501a6478c8eb8029022a021430c854709d21a6cb1f910505a2029c05c87c709ce1f4c40091e509fa3fdc02482d301a91a6e21a8fb31e6a00a48a1811521123d6c121865d1dfe1fe43e787c3017200140538071220a1a6c35c92db23b90b767d98029228604548448f5b04861974b0680c281a7475c0148115010a186415784c701861f2c3e388370f7e1f4c364870923ba47942a384e909fa3fdc02480a501a6035416682d905ba433c8e690b5233a09340e886ae902b57ac08bcf35010a186408b881522863ecc08a891308f627e208bcfb31e6a021408b91e2888b1764222447988f2130c32a9672942b194c2638e1292cb0a3c36e4913a3a62386ae081b72a05205e38891dc822f18642a791d7022e13142968ab68e9f131426191e314b6474a252c6d725b61292360c4c5098e475c24a91d28c4f479407d8ff6895b0e8476b444d97f211346e9449b97562bd223acd511a120834636437d86fa5d6a1f1d05303590e4627e94d2866f4bbc63683191a110c9e31997ac84df168c3da41cb81c60fecabf408584de067ca468084816b1b04c0b408584de28540428627016a072c692822981c604b20e5c627164e475c0e59143063a4f6428a8d2683c7565c70385231c39072e5c78dd8816b09bc0cf80850c4e02d40e592c91a4902d6042854704de189c9358517142a067c0f18fcf1a4a05940718e6b0366049c24d8087004a0a0405a41e3810a09bc3138103033e2c9c0f18fb30366450c302849b04524f6419b954483c70214313826f0a8e28540dc94af045211bc08183910456024c79a81e302fa205a0f1d73703c508a650a8d88810b09bc0cf82292f1203942cb92d90a0e09bc11480e52f1205940af926b142a14ec1f19143064e26dc4da8c632ada06b4093808502a50f8e6ec89d113a63734ab6919f122508a6114902f08ea475c50a874f11c108a61148a1508ea475c47084ad07c523866ec87858a562aba23aca1508ea3624256c0f5295e2d5c0ec8aa088eb08a450a819f07c605ac25681c308ea571c8f286e91bea2e6c0ec8ae0895b285411483e302d6153c7629417295e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ca6afc5b12f2133be0e78bea90a7357c6b48d6d10a633ba6fdd45b0c322e0c6fd8dd29ac714ac3678fbe9a5b101c3d186011ac60e845ad884f033e4fc4703945b24d640a45938517035e227c06bc58b2eaa035c093489f9ae61d141e281af027e384cbf5889f106238b420b831d1a42559c6964e2d87aa33fa709ce012ace383a6b9cd5f1ad206ec6b94e079ace2d6a427c3a1080e2e3ca2d81f9183630440dd8c2b2e5a3964612884f095e11847024dfba0522c9c5bc8b8b10a62cd26e9cb8300e62c026b3c1d91549358e5ad81d9154a35462a181309a27344c6e94d4f90be3faa69ac3e5071e4fda689cfeb263a22ac9c68c829137226c6024b0b83f252ac5fc8bff17f61d94689498b96d60f4ca8b898b07362c2c6c185f71b0d34ce1e98b6a9317262c4538d4e96cb2dac5b2485b8eca216a3adce771c190df63b2874106fa1d6a698c4f72e563682694cf1302263e1a693c3a1114e2d52692cb7917265c145c14d13a906320a676c5fb1b412e3e6898cec96db168c2fc856096d71d045c7944496cb2db45b584f716c934760e78c3496632cc451a4d1383b25be2684c601247616243104ced94a2073c51b4c838bf21dca5d5cab1180607345b44b9b8c0250fc3104b8f916e21ac7944b05960a2cc60ec81d315fd2c1651a8ab7839e293a555c1cf14b7294c7398a509467142c28485850bb218824eccb051441229e2fc85a3114d264e7ea8f4b056a3fea4b7c5271555244e95f821088731d4421c403d86de00f221ec68703e61be421e46c98df2145c0fa86c88d7f18543c886be91ef19ac36b41e39bf6078a454c03b257522660cf84009123004ca934837801a0cca40cd7991cc65502010c00f0042054a40bc259093e00ecbbe46298c6218cc3148224902b19ec27e8e9e901f0434b3c480b80a222623e9c5db29091f462ee94cc84bf19242198c8104bd1f0e32e92ea8f7b3c2458983a316d11ede399833c8ed7260c39c46c985fa1382356d4e713051a8623e874e8a6714cc34e4287851e0a1a34dd3f51a0d1a2693283aa8cbb185c4b74655a88e4992316cc6d03aa2ea2248c491093a166a314c0130511189e4c1873487031c94a6a40bf91220e02021c04309c9000e05f80030185178e056834f81f20d3c95c45c98b1a178c3ca45a78ed64d4cac5821b042e0ff2275c3f72fc1131608a8fae88ff1804a8281ad0366582c22ec1a102a50d3e02b80f88577539c3ca429b8552476213cc2f52169097e21885c8805b0a6c0164121805a569c0f441178d560a8c405410581625502060c2b51f6500b601992d0800b450c06091d708ba09e47ad9089228600b48ee80c123ae001425e8120805b42240828117005a0a3c874402da28600140168105022e097c867822d0182475c25e82bb220a3ecc019811d01861f2c3e387f709ce3bfc16ec62b2b31097e33d865f0d6607cc12f93450eee359c925843c8577045c06091d7005a450c00284bd1f6600cc08e80c30f961fdc3d789411fee0aec867822d0c510aee33d825f262d045e06091d722861c3c8f240c1805a0b74082803b11c2041416e866b005a00ec0028fb309ae474c01a9143097a0d3c8f286b3022e477432a82bb220a029c06089f90f9611bc3d7847f219e4a8c7fb812509fa520478e854c88ff00ec0f8805304ae1a1c3bb809b060614dc3cc42bb805a0b741a791e5022e4774082866b007600147d984d723a600d48a182bb01f6081c7fb8257259a4c54867434f820a0b7401680051f66135c8e98035228612f41739105069e1c348ee42e7814e1ab216ec105000a3d6c8448fb309ae474c01a9143097a0b9c8ee82dd0cad0b9e08280051eb63ecc26b91d3006a00b48a184bd093e169c16ed31f0ff104168a191e329da041413ccde7005906d60278814822f127c08b41219f66047401988a90cad04168f1914305ba478c8a190891f660b2c08290cf024253b2082c03322860aa4016822d14661fcc3fc84e70f9e0fac0824121805a127c84491430552014cb4c825f187609048ce836300da1eda082d2cd0e12189c882406d831258ca016d143000a12f479a802d036a01b4147827923ae04847d982d10d720b9c8ee825108fe04147fb95592cea479486782db0ff9041601480a50f7a0412173cf35228600b40da806d051e09e417391d684f30a3c33581f1000a12f426b91d31f660b4401781150d7209e48f295591fee012405280bb0f961f1c41b87d30d924774262867b219e0b6406a84e90f320bf437f42798d721c349a491dc80db06d40168f35228601b48eb827908b90dc612a8d6684f3001401681b522863cd40368fb3005212f48eb812101861f2c3d787c709ce09e41b891050fa218b426290cf009608dc1678210898b19ec359866b03e24f4c12c934524961bfc21ec3030f310dc60da9151005909e67d98f35228647944ec90cf0d3647948a18f3523ae048415d8d131fee04aca6884eb14dd01b600284bd09ae474c7d9802f022a030c3e587c70f9e1ebc41b87bf09ce206436491dd04f2433c025823713b2479403691050fa20b3c316821084f33ecc26b91d3097a1a0412c934308de10f431587d12c7644120dac02d1e6a450c00284bd23c63ecc01482af022a030c3e587c70f9e1efc273881904f244140da82dd8e2a475a13cc2af0d561f44a7641b5855e1c248f294ed00db) (ReplayFast.packedGroup 6 0x245c8f794bb033e49ac06b943081870bb4a2d810303f60074057860102fe186439a87bb0372067c9f883bd1e5a07943f687c9106a115c1e891a9051e00bc7d480b90186131c05391bf057a43fa41ac103097a0f447d4828f00051eee0bf80af29760bb21a4cdeb1b9e342c6f1888d1bb50bb6057817f152e02bc0bf8d8d05da07ec9f8819f003a02bc300817f0c220ef43c585b30692401476b86cb1b050d2617680af03f600749f883bd07a21e2c2d9891706923caa3c5c7351e5512260e6878a88cb1b8408584f11d921eec23242ed82fe02bc54b817f015e07ec00e8b4d039a2f9a085c48902160bb2244c11f021e046477044659a96122423287051069352e08f81191e7e1c4c7764d0f864a1222682cd051a1d3436aa195b699bf0bdcad54bd7815a0bdc88d4b7d9d4626347344493956a124c559446da8b614f42364a738c021844bf194db03524012502ca050232047c7744a059f16044c78b49c39e6e044c7db49bfa9322ffa4a7c5fb1b6520866948119023e3b92249c76509251e2e3c58ab08feb1fd45fd416982d2363a331c6cd0bf2530c6a5920489272a7c2d28a2a83f702bc3d141e7a71a16920b4cf0717ad02be20d841f0f3e0f3c30088212e02439424981e7247605a405797e302a2270c28884cd187611bc3529108815f42140cf9603164650ccbaa80af137d079e1e78821092643940ba8553129e180430881e703f6198c97b8b2325fe0ea474a8d0c8cc73cb489a907f048628120fdcb2903f62c5a0f3c3cf129e20840ba90e50926198c1e2874114e616c466f8f291882576c44a92f70d324bf4371932525fe5f9c0f38b7c99bf32fc0fd8a6594ca07345d84c418b621d0479491352bb63b1444a4a73879e253c410817521ca124c33185530c02184453992f716464bfc1d48e95163529ce0ba8f2b0c3229cc4ec466398822d62249d0e50dc216cc2a986010c22124c3318272988331045df81fb175d31060e68aa28cc7198c50e873325ee2c8ca7592f1075211bc66184cc9043253c78987351042370c6dc83cf197e516c89a881d1c3606ec6a88e32903b0f14b978895103a2d6c0a18c4106a120864a78f1328b61cd41e78f1d26ae3cb489a882110c2337c79a8e1090c33bf465c4821878a229c7a4817703fa21847d488212a3e33027a4cb2916f63cd63668691237e25b48dc4f1d929e0f145ac877d0b4a36da789c735079e0f1479a8f131e393cd61e28dc3226a3cacae98a9f29322b92795cf2d023e44d2789cf2d226a047c54f88a7154d35860e68b9c929f06440a687350c0218440d4894f0b7606640b0814702962eec1e78f1328b64d7426797490d4a3584b1c94631fc13c4e0c8814d0e6a04fc2dd8bbb282e0f3c1e28f1d1e2613343668f2b276a133c8df4f2ba73e3cb47d481132ffa291278eccbf154a0c946944f139e263cb47d48113153d3c4e2d085f91e5a3ea42b08113154d3bf6a3a88849d8b4c940f34eb98a5e1a44033857b26dd124e139826909261a049404e9f977e5b1c6724e9b981e019c5274bd7ab762f5a71ed173109913762fc84dc9c5b2d3c0dd8b54911b1bac4464e0997025dac57b4e05839e2fca696cb59019a2bc267aca6d15452cae36586cd1772033466648f98eca2c6c5aa8b530d9a17e4a108e2c8f870f7c520471fa7261c7a0bfcd2d080e38140bf87a30d5b35442038863033e4b24bd28601078a06bc09f86ad0f861b2c47c8b3916aa3e4c5ac48f98d9617ec74d8d411b6e16c499a47c39b423694ad28d3c8d5b067c30081af2052145c935945b01ad13460cf81af24d64cdc704417f9c0a067c3008d2d080e1e8c43192c92f4a0ef40d7817f0e6a13447968e9f1f51134609f81d9153e2a8cad28a8282ff38140cf84070f464b2443197a50c020f440bf81af1c7a145c9da83bd0c221b840a88349143a13444c187892476055435688f90f86289a47ccb59169e2d4c2d68eb88f872d1c47c8b41167a12ac5878b2a8d5b381420387a310c6067c96497a507a205fc3008e3d0a2e0d241de81d91d890d26370819f0c0206bc9da86112c064c641a486d509a61ab21a4c19f0c0206bc0a884ab0b66154c3088cf50fa6511c32a834924761e343e14ec58dc24ed40cf92c90c22287426889830f1248ec0aa8a8315462a6454e85b11d731d14348860b08c23ae4ac6417f9a5a05fc39a84071c0a1e8c431819f25925e941e883bd0c020f14a2792e91d8a2d443658efd153e289c7c98a349dfb34b4365832b1dae0afca014ed79e56044c7d34ec5878a076454f8a9b1d373a6c0fe417f880e34b470287a310c6067c96497a5077a180430885b3200a05fc5a886cb1e563e9c74fc113145105fe1e281d9153617ec3658f2b02fe2a0c99a8aa29d374f8cba94e05880e218c6968e9b1aa20e7ea2d8407073e12bc0fc8b58895f2bdc2568aff24da5d821cfd45b078a073c098839f0a7a2fac2fd86cb1d3e303c60485b11c8a572c25788a50af2212c7024e9f873e5d045f94e9b9cd6232e4658af09cef3d245924e6b83b22ade55b8a6d819a2902421ca6d108628f2731c16b07fd391e35391b89c7b12c429a96610e7633dc3c3900e9c5b1b9c28f96ca9c271b2c7784e09a00a5d540f881f50589381e09f814e90b717e442d4d6d9c1238d47448e1e9a5b34b420388629ad3073c60c4d2d9a5a370a519c0e70a7a)) (q (ReplayFast.packedGroup 6 0x107c20d80af0c32032465f88c51b8628ac2678a7f0e6a29cc9b68d0914c6127cba48835874e20d2539cdd32a9a0e9c40ec81d226928ae3008611276a298c5158a732a9928ae9da855b16b61cd4586902c918b032420f841b0c32505c4628a2b1592321c6d0807318552b26a8e850f0b764ed43f796611c1e0c5471b4a2b918a5474287841b282e032420f80af0c32156c39a8a2b099e2b2404a849f2e920e94644807317612b2656480731b4d2b2660d8a3983763042515c5bb276a59846cd83151b6123166e180c9879e1e7c20f841b015e0f1406488c5145628e423793b5099a133c3668a7f0e6a5f9454f4a398c021844539873516aa0e9c6204a2b8ab6229c39a8a2b0dba0e9c37e48c58836107c3cf80c9079e02bc1e28a39099e23146db8a7f8c0218442a985b30dc24394433846f092a133450e92f716460ea414e4a398c0218449da8a63118a28e4539c5b321ca219a51cca391721298e300819f247601444e648c5a9322d62064c3cf0c320f14a0b80c9118a133c6438735145636843658a9f00e65f945de4a2b8eca168c2fc8c83299e22943489331099a51cc366870d22d12316a8e850f282e16ec3b293b52cc21fbc1798a9f118a1b343b888a5138645fc6d549c3983e0c5460548c5899a183466840c9879e0f1406484cf190e23140ccc19919b523163668da52ebe2a8a064d51d0a1e505c06487ef1b6d03262dd96610bf20664366920515462fcc6d788a501923ec20ccc5f90ab60662433c8a30aa6027c04c94a100a247fa2e6d1ed228e1b3c1908c8885e717e43b285a31906533c4528691266251dc6c941c7a76a17fc2d982f32fc6484c9b9966101321a647fc8723284505fe6f787651189030e2fd8e8910ce4c742e688ab0ee902be0e380c3015e05fc3d188630fda4fc4a5d49519bf237b46e88de51d663772462cdef1b4223146ef48f997f2300c0dd8bfe83f707ec515489b913637da462c6e712a2384a0e3c0c3015e05fc0e38863074e2d321a7cab3039a30120e3c0c3015e05fc55888630f461fb45b493f1039a0792061c0af078a106c3cf83cf0186516c0ba8d51099e0d3c0e38619118a546ca8b83a2918b1864a0b83a2838f354439a945b070e18640e3951705da4d5c46283a71ba523161d386638eca1d0446286cd22d21dc445288ab266221aca38870d0ead071e6a8945b1386354439a945b0c3223e433190291da658640cd81c705bd198e1d393570cc617e4a678d9f24d923e61c386192a3a505c0c8850f027e2db46d08073071e065a1a7cdc5070e0d3c1768b591b8635441e2877d2abe11946698775114a04c4093850f0a7a0314a5194991c6911962d28cda869f0e1c2328b59271e3544aaf945b078a06646698ef5027e04c4093850f0a7a03141a744659aa2516c1e2951d0322143c29e813f024e03146e1834f8efa557c0cc8cd30eea229445794a310be35b20ccccdb294e1332061c3cf0f3e106c0578199099e030c1d3834f070e1864232951705da21f65818073170911961a783870c324d84a0b93c90e6a21f423784cd08ca1b348b491f31a1e5ff4a70487da82e4f241d1d46f00e636a21a7c3a7070e18641a7846f099a0e8c232951705da374a232c465071e2a4a232cd0f0d9e369a1d1c46f099a0e1c30c86cd0746545c1768d0f13b10e8e1d1887d0d9a343a1d1c387074611921a7c38711f20d3c41a93c913870e3c6b948f98c32545c17689d9118a523c68748c5a5ce2baa1a7c387069e119443ec38f144d11969e48191153e04fc915434f8c020f141d18465069d0e8e1c383c52792064409f8b6d1b42270c43e40c38332133c1e7879f0c02030c2379709099a334c6878ae315922b442248ae4818702bc1c3841b0f3e0f3c0cc84cf01860e8c6be95172a9d0e8e057838708361e7c1e78199099e030c1e288c52a2e0e8caa5949911f22a7c53190e51d9209ca47cc1cd18321b2c5df8e9b064a3c6a061c8f90185270e3658d0e91f30bb45ac40c396b2505c47c8ae31c5e32fc36780c291f3505c5518a0501861b3474f4199879e1e7c20d80af03320e9c20d89c32a2e02bc3cf83cf0332553caa583c508361e7c1e780af070e06644e195170c020e0c53986e10a1e43943be93b5074623e45278abf15a2298c23080cf275e29fa47cc0af08361e7c1e78199078a0e1c4e19517074629cc87285b3276a07345df8e9b11f22eba539c77d147216947254a39a9322b624e1c0af08361e7c1e78199074e02bc20d879f079e06649da8d7d118b4e3c1c383c5118a0e341d185b321ca35745488cab18aa019c47cc3250d9a3b6c5398f1a918b0e34a4c8d7083330e1c0cc93b5078a1bf42d9966116b62d6487285b3070e0e94a358a3916522c5c19286cd1db629cc8b4488d8eca183237ed3b50c020e1c1a78383111a2d6a1c1c6112cc21cec2c085850b0e1624bff926707061aec34383050df922365ae88f914510d3e5ac8663106a0d3c1c78a270a5e2cf241ac38f1691198e1c78b42869f0e3c5138b4b16322cf4348866283334ed430086110b765474a0b93c903224f0c0cc96610352052c2c78517106a4a2c26984b30f8a0d3c0f8810b053a231241ac5ed2a86116c78284e48fdb2cec91c47bba9361332176c5bb29b907ee1d38ab083cb0e9c60140d7ae461dc2061c9c31a1e3a7a057c2ed28b602bc0bf80c30b66) (q (ReplayFast.packedGroup 6 0xf445f585fb0d9645cc41d87dd032e303c88f8c23101216bca4a84850dd62f843538bd328fa0fdc1409296832f16c49f695ca829f0b940e78bf306a2516c0a780af02e24fecb1980c90f460b940e784ad0e6a231401c956b02a604d4031813f0ab2184445684bb0a1e187429e846d226a103c5f591a1032e1e341bb446d8a7a18742ac86010c220ef412d8751070a166c3c4846d0c7656da25dc0af06a205c417281cf095a1cd4462945b28be12ec62291a889770d44a1c85870b0a516c0a780af02e24fecb19885301921e8c17281cf095a231401c956b02a604d403183d12b2a18041e283bd04c2096c47c83852da20f4c976850506e60b143628771274222bc18e884117a22f2c8248bcc829f02bc1a8945b118a0b940e7885302e212b406483d10976303c60c8c290d96148c0a744bb8c0206bca2d873502e212ec261853d0a2e522cbb983c31c8d130e30081af28b6517c39a817112163ea48d991a9098640b46d0490b825a0f0c130948b12163e844a082c4918b0b940e7873502e212b406487a306a2516c057806326ba150c4a5843f0b0e162409f803927f655acaca8ed52c6623e41de88c5236622b46078519184523e6096810107ee4e0a462c3bd17b62f6428c91b2897724b449481bb126102feb999687017d0b9606488530f4605c41a8945b0c0202bc0318611033e270c8148b2727e24bb43c483bd2f4a0f440d7813f118a232c27886e11d92260c09297e709761b2c16290b905ca387c68f86eb063a44ca172c8ad19d6355c34882e4919749acb19826b0072145c0cf959502a619542ac95b7024a18cc31d92a90d3a58c2456c1590b6222b2462c171103b5e948f785430e6a2072429c1cf02e20d440578853095a227ea2d860100c630d46088691113e306c0dd8523185616ccb9694a5184a04fc3ef857b0afa4dba44fcc3528b63044348893d00c6150c8f7843f027e00e43ac8ed50af61464612485382e2207c1a890290a2e02bc0cf945b0c02032403186110f462c9c9f897a507a206bc09f889f0b6613440aa8dc30b62214c456c1812606538a44fc1712f4a227c70b8e3f1c5e34dc72486eb19d1207e1a89029015e270c06491ef0a862e6c8be87a30e6a4fc41de97a5103b44d48d9870f23852026611911f183238f4a0e443fa80220742f4800909fd0d46331801d06a210fc40483511cd510fe1a88663003a076446543518cc6007430080af08ca11bc2dc93b50c4212541a88a290cc602bc300801d08ca11bc2dc93b50c4212541a88063078a10fc55193b527e22a6c36585fb003a5e9472285b1115e572c3f0857d030204fc4f4443f8cc602bc300801d08ca11bc2dc93b50c4212545528351819218041e8828f003a4fc4bd283bd015e18441e281d9118a2d445ac86cb0656067c7229197115622b49d0881f11160f4ca209591038a1b8c2cc879d0ec606bc09f80392e320d440a9843f200a469a462c01d16b5224670380c290b3050c0fe885908b1219e5ca8c2d075e392a40ed4010bd2251400784fe8fd7547409294ae8eaf0a04b9c46fdad420c3a376d4991851198e06487a28b9b2fa45f5970517dd0146028805524d105960d781651c51171e3a083a11a4a36e43a085c72e06114c3768e208b8f5c0c6904465833e119400c89cc88cb067c4e688910012005c027865488a716c43a085c708b10e0e28c94b4836b23e45fd40c98f3e03246e380c9079e1e7c20f83c50706114c0da945b02ea4d5c39a8cc10d9a1dc445788ab10be21ac23284b90b9a133cbf88b5c8b9b18042a180fe88cb2e5470883a70fd503fe2fc84b90aba04fc21a80fe836b114c1e786010f3e107c0578611036a114c1c180c9079e1e7c20f841b078a1cd466086cd08ca133c8b48325154d119639a8465074e2a9c192913488cb4ed439a86fd1e91114e1c180c9079e1e7c20f841b015e018c1e2951d282e143c0c1873519821194366945b011e5994092877128de114cbb98b211ffd1196a8e850f070603241e7879f015e018c1e2873519821b343b88465012a4ed4a2184cf214645a41538fc888cb22b44458453153e384434894c288a722aca5a8d9c870703243cf8dc4836b16cc8728a7f2ca2219a0c1c7ef190d03261e7841f019205d439a8183197e0e0c0da8b5b074e20746dc41b587060f3c0c18cbf015e106c06489c328b6107c04780830b765474b329773157a06d4229850f0a7a133c2e68993037a52421c1cdc3030702bc20d80c9138605d439a945b079e107c30c83c5030611949ab88c50d9a0e0c2678663074e46fa1c1c3c5079e03240ba80af0836270c232818328b64d5c46286cd0e821e7c300841f0a8604b41c18885115621ac3ab8f290d222dca1c1c5f905e65f6c1c180e72aed23163a08765099a1a4486885f9197111960c18765019205d41e783c503321b34232955f240a22bc42f88c4938742140928d08918b2d640fe8db688cb1e7c4f78175015e0f142a1935d025a167402784651b6d1ee601c956a88cb1d943dc9499027e243c4a29400833311945924183819205d4a2d83cf0f3e107c20d80af0c320f1404785bb2a3a5994a0b8abd0a1e14f4267818305e6368403989c283075474047977313de05d40cc951d0a7a01dc2dd8083011e516c30086110d9a0a745be81f525163194b8792590bda08cc0c194d50e523a9a064c3cf0f3e) (ReplayFast.packedGroup 6 0xebe179861900e60bcc2fb874102d202741e283af0eca229c9b28773114a22bc998885f288a3fac1e9941129ee16240bc923b15e90ebe04e94f7079e162465f834f2e062c021a7d36d247620d41e9813d06264532172c155013a02dc17242f385e605540e68b5085e705546d481551b4202741e282f30c0253dc31285810b120d3c57b949918350d3e91d926507a621243b19203116a4c946418da685e7040c0aa809d0d350b963688fcd1f9611cc97a4169813a541404e960b02d205541728ddb1bd60274a088dcf086e2da4033860102060734601819f08ca115c79d42e582d20274172941116be5fec0aa81bb16c10b9604e960b02d20b9404e83c528220bcc6fc8d131bdd0bce0b482e5075e05541e282f31bda262c5ff42f38e8205a4b8182e582aa360a0b4c16903b20554081809d1662079e5c0860129ee067c2d985b908ae1cd45c88b77086e483a0b4c1d916ba0274b0583c51a4e180404e960b0c4605541d08ba10e8234920aac09d0bfe4eac04e88650bfe02749228155079e1894b0585350e6a05a40f38a35145a28dc512869105c9079e04e83c5154a2a8cb058a9f03ce0e9c2d288b30ec65fd4ae642e58d9a48a44b6922e83cf2a7c1798aa682d302740aa83cf248a05a40f3809d2c161cd458d81fb864a45c20f3ce39013a582c39a81cd17e60e9c8e38c99013e2ba47a341698bfe02743128535248a05a45ac946b16b905a62ff809d02aa189429a94f70b3a582c1e79245039a05a41e281e7186e1bb461a41e783ce2fdc1e282f3074e21820f3cc251872265c6084169813a0554a7b858926da067c17281c5140204f418f8f2102fa44da0aac169152e05a4514815502d233d20aac09d29ee16cc68381e70a061cd40aa41e782d2079c04e960b078a2a7c0e78a5b149d079e04e816929ee16cc54f859d033e17fc1e28d670bf22a9c0d7813f0ac107965608abf09ee2b0a0b4c169169a05a40f281d315e202749228d0729ee067c28185350b1216740e29265169e0f4c1fd80c506560f140f38b410f6a2e220f3c32b078a079c59986eb09e6215441897a5082d079e5878b2c83cb0cac0b4809d248a0f140f281fb03ce074c2ff8aff16022be429a84b1112e137457d41fb86560274922851f03ce074c5818f1f15fd079e0e98af483cb05a42ff809d078a341ca7b819f0a6a16242d981c507a607945c48b8b171a13dc5c341e5878a0f4c0cf832b03ca105c0d783a1027e2e745cf885b172107961e988290f062d720bfc3f709c105a60ec816902fe019c29780c9039a300c5ff81e50d22050c2bd8758838f57343f691c682ff0274922974a82d30274a7b85b305ca05a403387351e8d05a604e81d9248a36020aac3bd2f4a471a0a7cdd702d1032604e960a815f0e9c3738452813b0274064814f0cc600745a6409d829e03240bf809d037252ea04ec14f01922f9c1a780c9013a02bc0bf81c70dc2516cb9691bd0cc6180427883d1027e143c76481710b66245c0a780630c22270c9f884d125da1fb41de81552fce50343658dc9272a37520e3c0c9029e198c04e817f28b605c430080af0c2206d40cf89c320524fc43c487ed077a232c0d7409d82fe053c06494bb02e202bc0bf854323de516c4a5843f00724fec04e80c907a20a3c11586630e6a053c27f810313862c9c9f892ed06e61fb41de8fa921fe44d48e180a705a905fe0a780c90c32071c0bf81b9091105fe0e3834f029e03240578063078a05fc2d9866303ce07946018bfb18f65d4c2d885fb115e22acae587e11cb215f45fc8181027e1b8424a96da83cf18042d980af1146071c1a78171029e03240318611033e4fc423286e1200a1fb41de970913d2125424f813f143a580c97b869909561bfc0f386cb2fcd079e0b887ed1bb622b46a6417f869e053c06480af00c605fc0f381e5180612145ff41e782e2018c9f887ed1b1612146c3417f869e071c0b8814f0c02032405783c503f6119467b97090a1e079c0bf43c18bf233b20fdc9bf180d071e0b8814f0c02032405780630f46071c0fd85b311464ed404c80510e7a1d443a587ed2f420f0409f90d883f70d3c0b8814f019202bc03184ad15622a7c0fd8484895b07340e3c0af02e20b941a7814f0192018c6018a4303ca12145ff93b517f214bc34887590af604fc0e344858b6217e442c446d8a7a47f21a7c34f029e180406480af00c63774236945b1ba2148c24285b32e5a228c37091af1bca049409f8df729561a441d3926502aa1f7a242cddd28b637446f681bb1bed11b60a780c9069e37740b88601015e018c30c8df70f46226c9f884651aaa16e41cd87450c421254b818ded2db604fc456434f829e0324057834f28b647bc2a1894b087e00e476a945b0c0233dc6e88ded1bee52ac6f284610d2215449f8860b13c235521a7c0af02e20b940a780c9069d0b9630093b508c9053e0a780c910c60b94696435191222e42172c0c905ca1e8c43180af06a2053ca2d86010c22067c4e1902927e24bb43c483bd2f4a06bc40e88cb09e23b24bf386cb16a10b960648351029e11b443182e488db053c1a880af0fd6207c33183779bf62e72172cb012ed62e720cbc6cb0187050c0614165833e0594932414f90a6073c0b8835128b6180406480af00c60f143d182e5095a053c2d9972d122e47bc2c586e1294a05242878125027e)))) (q (q (ReplayFast.packedGroup 6 0x171e365894e81ef03dc7b2457b918e3c5212fc51701ce097a276caf70af62bd210fc21f09d9170e3a2897e8ac30ca42b0425f8c6e097a2d2d46d1af5160603489588af71484b2741a5834a44a22b9c53112dd15869b5852d0d2a35e2282caa3154e120455244538e0a45620d2c15f0c2e0694a1781c3066a039431e872b08a5140e831812689ff161c3a595dc89e7154c9f344f183fe3f82277c51d0a5a2dc226ec5151fb912161d3848489a31f0c54b44cb84b24ab2261c2fd0d7d12ee11587bc895f042443742e7852a0b9a1d7c2af075d12b6bd287ec89570bfc40a449f80ea1ea2212c0750849124e275973a8913164c82b448380ea4692239c0750359115e2fe84f0834f154c0d344538ab2325221fc3b520010ebe7a8898e873f40cc35d40cb8a5e032a1c1c23f0ff90ddeacf8eac86a303d428b94be869f5684a148f6286931aa41604313a9aa17b2179c1d703950b960ef8ac285235054b1293eb1f2d07ee546829128b1079e9328e632109079654080f515a5072e0ee8af082ff5b0c5db40c982fe032428b41c78c0e4e64a1641b5af12165c34b415587f2505a061cdf3180a075455940af80ea0eaa04ec295223101d60578155013a030c1e797ed0e6a1b7403a8cbf245e1b2c65a407581860f3c0aa86dd015e5fb439a809d038e5dd40e381b5018602bcbf6809d282254140f281cb17162de45c980751739072e04e80af01860f3cbf6873502aa1b740e58cd3245d0796a4e8aa48397027406194111a0e186405797ed1c72143c0da81c700e630ac5288c11186a5274348814327be30920e3c0c3079e0554057809d038e5fb436e873518f1071e0aa8da6836b027406180af2fda1cd40fd40758d2201d2064c6f909d5030e04e950502aa0f1406481e528b6341c28781b5038e37ac6fb8ddb16d2373ca0680c2838f0554057809d2a0a03240f281c7036a0b94683850f28b60f140e58e0916ee1b2c1a841cb819202740f281c7036a0554057950505ca341c28783c528b635a40e786cb181e030c61441b5838e03240f2945b02aa072c0fc81b48397071c04e80c903ca5274a2d87352a0a02bc0aa83c5039603341d091c7077a45c420791f907ee0e7c5f59753063a018c4558bcf17a20e0c5e541cb813a54141d080af019207940aa8377038e07e444f884e838f027406481e5293a516c30080af02aa067c0e581af027e071c0f3834902aa03240f2945b013a527405781cb033e18040d7813f038e079c04e8d0729ee162493281250d5a02ba0f3ce171c7e38bc7248d370dd61cfa0e3c09d0192071c05741e5813a54140f281e7175607940f3809d2a0a2c120f3c1e5013a54140aa861903ce0bcc3fa807303690bce04e950502aa2e3c0668e6b095d079e04e941083cb180404e9505015e0554a7b8d072a72504423285810b12323c1de854924ca21243b18313247207943c58ab083cb067ca08860108ae54140f281e71b4a0bcc3ad41e583ca2b8a189c0af013a071ea9c9505077a1cd40e38735013a0e848e342f385e610dc27742f38e6a46a2172cd1d06ed05a67cb816922d507960ec8b9c832f3bcc77741799e763bbc2638f4482d3131c8a940d7a7c607f2057c09d078a055405780d72c165274a2d8d070a1e54140b48da9173e394472581971c3105a60bc81691b4239242b98e3482f354145c08b9d0ae62e220b4c1692932050c71f8eb31c2d05a6a4c8e2e81af0f1404e8169015e2b945719505146a526483940af81ae0274b058735079e5044a82816902aa0f140f2949d099e05e405782e518f23302172ce1b037638ca0bccda119b248ba057d60b0e6a02bc1e088a716da48bc0bc948f0f7502be3a08cbf015e5c0ca47922e815f2e0c0578e2083cb2a7c553874103ca17dc17288a716da4c340bc88af1a9e28b2172d703146d07965659499145d035e04e960b01ae0274a82816902aa18640f28da910ce01cc529945b283d079606b809d2a0a05a40aa8619078a1d040f2945b03f22c2c1d085cc83cb276454f8aab0925035e0cf8601013a53dc2c481c303ca06bc09f80e3293a16e40aa85b308ae0f1439a82e51b52035c6fc83a105e5035e0cd920f24623f345d984c701ad0bce7268fe51c350b960cf8601013a53dc2c481e5035e04fca4e81c507a616e42d9950502aa0f141728b6512a10b960cf809d29ee16240f281c507a616cc0aa83c51a62067c04e94f70b12070c071949d0b7216cca8281550b8d079604e94f70b12067c0e283d30b72055430085b308ae05a41e28a9f0e6a483c0f28adb086e13dc6d4419982ee120a0b4c09d2c160274a8282f305ca05a40aa83c5079e1df46d28199016e0d3c5c883132a8d0d3e05b86d1013a1804312850f28220ebc18981cd28a6303a189c09d29ee1624a08860102064db4232923b2b9a04f4189834e875f514c5bb434f9a5205f477142f385ca05a404e950502aa38bc04e8b9d1c921804a0883cf0286189470b8cbf1d12143c21b80b710ba211c66984ca85cb0274a82834f05e6040c04e861905ca2e54300941100e6384439a8c2d00ce11947a342e5869e0bcc0b4809d075e0f3c1728cc0875f2e84a089703074e050c70d857d00ce170a1a7c74105e605a404e8619078a0ebca7b80730b120d3c70988a511564cc4435944507a648ec7948afa869f0274a7b8589079e040c65f834f2a99) (q (ReplayFast.packedGroup 6 0x17c46d041598c3a0c7c61f40fd9df62a6a034cdbd17e201cc6d14065879e019407e806926da061c1db8c6481fb056403280fd03021f649b683cf030e067c9b68387076e493464b8c891afe3bea034c22b00d106060c0815980ca056418c4181879e01943ec80fd0302087218cc3cf00ca08769b68187abae57320c0c19f26da0e1c1db941712ce49341e983c12fde58d49a68c6882b3256ca0b40fd84560194034d36d00d20efa036ca8315422a6c29390d280d3505c4b392a7083a1cd418c917080cb01940ac83b118ca01a4032815907620ecc07e83cf0c025d1cbcc817528b64efc0d9963d27f61a9492c806d007e049c09882c119be21b207ec3b30c4901a6032815907661ef2032c0fd00d205641d883b300ca2ec464b81d11629019607e806900ca5e6409f83cf277e05641d985d707620e1c0c38605036e604c0d9968307ae177c2f5821d2f2a1b1435483e9084e1e843a8976704be1b8c4a086f92ada049c09680631142143c2ce818116f22e2c3498719107a4eea0c3c0fd00d20194bcc813f02b20ecc0c385010ac6174661880731c55158e9ed955a8a032e649ed8b9281fb0194bcc813f079e4efc0ac83b1076618640ba860128b65654b1e93fb03661a9492c806d0bd6354401f812702625fd416095ab05ee21b42e8406980d205641d880fd18c607445d340fd80d20194bcc813f079e05642eb83b1070e03f430281b7302606ccb4185df0bd60874bca81818d26060210ec14907622204bd797ad1f4a4944af6863302da161c14683e9043906062d886c50d520fa421387a12ece1b8c4a08127025a018c2878719111e22243f0886b277a06021ebc605277e05042da837911025ebc8f440fd80d25e6409f80fc830f0eccbcc93fb2c7a0f3c9df85d70762550440c86eb0bbe496409885bf0d4a00fc29b8ef710d903f62b18501097101a6032979902b20ec41d9806902ea516c9fd806d1aa21cfa034c15907620ecc58480652f3204fc1e793bf02b20ecc1c3806916ae16a42fa86930eb2227443c95fb26d62d440a08b4e80d30ecc5aa93db16ad01960ac818701fa01a41d88a65030e1a6cbf6815901fa01a42d883b107660e1c5528065039a30e4349832907ae3094499940e8d3705640c380fd00d20ec45328159030e03f403485b1070e2a9403281cd1856050c52f8895113a494c3f08d5f0302306c2be93b51d723042034c3b107662c5451b83290d2618646e993b516f2027c35280691e3103f607e818702b20ec41c3869b2fda1b842d985b10f661d7c0e68ba68ebf143c2d881cd17ee1a4c194874107ae1d7c5f686cb0a6a2faa3d9c61914822a9c03995db15361b9cb308a9c8d3703f40ac83b10f662fbc520869b174d1ece3d981cd14ad1ece0e68a9f13ea542207ec15907662bc40c3861902b20ec41d980730f6616cc5148b0916a24ed4b308b4f01fa2d4a3d9c1870c3201cc0ac83b107660f3c5aa8b0916a2297c9da8895035a2d3c929813f1d25061e0ac83b30c1105660c387b302b21ed40ba87bdab2636f23dac159030e18965ac8aa307c307345f941598f66061c1e783870c4a5e64c098175277e04fc0a483bf00f62f540c38625079e1eccc098175277e5e640a483bf070e04fc9fe807b8c0a06cc0ce81b700f605645fa874517e2248cb89947d2bd505660ac87451e52074486c8893136e018c3f2812728c6031467d83e1037d01ee5ab8b5b0e8a5c4c2fa88ff2626143c03d8b4e8c4b1ecc0c387b50c4a5fb459c8bd52b660e1c2d881cd2ffa4fdc54a46258f6a061c3128a3f2f1a2f7a312c1870c4a1ed63d987b50f7a1f745fa97ed0e8a3ca444993310dc2143c3a2838714822fdca3f8bed126614d45f487df15763ae23efd23d112a4c9442293b717d51f76bf695af0f8716c469a902a8f7b061c57887b32fda18640c3807316b61eee5a88b5d276a34d42d68b4e8f6b061c30447b3830e5732375c6070a8201ea31dc1cd17c113267f28c10841b07345f14187879e5dc41db83cf070e083430c8601003a5414ba3841d030e5e64bfc89ef277e051c0c49683028a049c14683272a89061e39a8187154631946a28bf3099237120c3c735030e2a0c6248d491a8e2f546a0869306521bac03991630dc61b9c69e86a5291234fa0c3c18718ce2a945fa84c91b8d061e3a2863b174e29045fb8bef0d260ca4375818722c61b8c3738beb0d4a52245f6463b905a318454f8dbb09930ca41f2914a841b0edc1e783870f6618ecbcc97f9277e04fc0a381892d06140c0938131015a132428787b518ca26ec6a28bf3041a051467e47b5ad9236e4c0d8d408f670f3c1c3878b9b7e36f46a1882d1b6918ee31d875bac2e2a8a31dc3b7070e1d6c5418c491a8e17d4298863a8f0707545fa475b879e06b409f8bc113e11d2eb0183428e7f38b45a846b1906e1ac2376c6ed07620edc5a246ed96220ecc629453baf9a0cd2043c087024e04c429d96c08d770c641948a7c8d5b1aec3568949292d1bae2d195da8da31d04a9f46bf90fa2e7a35dc6ad1e0608b478546ad9e422524838469b80ca121234bcc85175918ee2d486931ef6186a25fc61d0e6a2a4453b8a890c761b2c25f91688cc71d04794463b8d260c648b14625af1e55d230ec319065229da106c3e1041a42da2e3cb9d0b8e2e02305ca3f00e62a222fbcbe500e635aa2e6c7b314a5) (ReplayFast.packedGroup 6 0xf3cb4e936d08420fb407b86012e8e481c05f826b00f902fe01297c500a6481c0a3813f00ca0bb40b18a13079e5a749b6842107da03dc1e98619017e1cf40c3877d1b8a1dfc45a92531b4a366448e8db6830f0f0403997d51fde36820c1c065079e00949b680532d3a05cc21083d307da014407b8619018e048e0cb8b58818f0f3c300974700ca284c903952d24ae051c9948fa50c7207d4161405181ee1804ba380fd277e06b403e8b592a8217a4a5681ad0c025d1c07e93bf00fa17949da8b5d288a22e4408813f09024efc30881230b665d540b682190e5e09c402887530e9a338c1638275018e2cb20b9c3cf00a60094032842107a60fb451492072f8a04fc04541618c025d1c07e93bf00fb16ec03e9328817f00941e78065204e02fc9cb925106bd03f63039541035a158c2f285df0bd6010401f83490dc9022e2828a9e80d348aca3097da80a70f3c07e83cf004a01941f68420804b0f3c034860126720094029808b0c762a42045c02500a6022c1068a92811701a4029802500ca17cc1e7808b1a661082045d55d17c9009602983cf00d21804ba38065004a35ec4d0899f1692284c2dd81612652053439a925700fa315c2d286a527210096032806900a60f3c3009747030e00944ce899b168e284c2dd81610306053492b807d0e6a357462a86a50d2a0ca48b1402580d2014c03285f30c320f3c01285f70116284c64382e9245604fc0b08173123d0ba66d0807317b90586b2f81610745022e5778073167d00960348053030e17cc1e781ad027e022c915861d004a052c0a88b42804b0f3c9df87652a8206849da86012e8e0ba447d8b3d004a183468c8b4085d30f3c0d6813f276a01942dd87ef124e0c7a045c06900a617cc5a5808b097d061e30c8a91144e182c2dd801d2a3a4ed429a8a950a1e2a1c18a8a8a80a701a430083cf2672014a091cb7312d62cba029c12300a6061c0e68bf4830f014c552412380a60f3c03486012e8e01940918a1714322e7450985bb2a3a17343e2850f190e38bc0318e490306495c0b0807d1c2e597c64d8695027e4c8a0c1d3290745048e029806900ca048c58085cd1836321c615869b1471048e02980690c3201cc6d380530b9a2d6a029c18300a60f84029862500a601a40c181230f3e07345fb4123879e048a029c069030e17cc30c80530d7e0ba42e38afe8a935dbc74442e9830e01a430c8053032f2d440398af080a701a40c181870be60f3c300974700ca184450985bb190e54740cb86930a921a5c0a387351b8a0ccc1e783c11426019417481f10d7600943e2816100fa11ac027805325763194318863507161d547388a5d021e255235dc9fd18e624e234bd65f02c226ec1d146938c025c2492b85170d2e0e8ead6874b24b1065e0c3806900ca321c2f983cf0c321a6c1d18693027e065c1e984811b4201cc5f7469380ca01a41e781870be61a6c1d18c872cbe0584349819707a652dc45b886b131226ca1d1cc870c320e8a34dc065190e0f3c30097472e12495c28b86930d2f051c99483330e6a07c419e469394260f3cad692592e9a18e40f882c283ff07c4b018826830f01a40c385cd16b2019425e83cf035a1a4c09f842107a612045aa87bb03fd1a4e5cf87bb160517361e78069035a053439a84be863f06b40a687352a82068419985e9063d12fe2dd96610a2e0f3caa081a1066606b40a68a130bd24ed4032831fa95a4efc22d92590dca01f495e833c830f0f3c032831f030d060e0348619030617344ec85f30c3212fc5518625879e01941cd85b108420f4c9fb45cd830601940348619079e321c00e83c1097e1d9421083d3296e22d49928a9b0d961dba0c1c065079e060c2e686250e9210841e994b7116e21ac7948aa28c4b2b943e18a528b9b0f3c2e6806883070f3c03481ad027e4ed403285f3154e10841e994b7116a494c5148183153e3a4c2408abe8c3b01940c345f3879e17363cf8122897f173457243178286261a0ffc1ad029a2bc20cbc0650841048e032842a80db60540cb810d022a3d32034c0690c0a0f3c99c806c80d301a41e780fd80ca1e84215406d82461822034c123079e019421083f107e601b40349541035a06849fd815303fe3562034c06901fa1d6a036c3cf00ca1084215878907e218542eb806d0c0e158c0d6803f06920b2a091c3cf00ca10ac18b81230f41108e6db8ccb1b490c5e1e797708247048c18b8dbc873305646bb4317879e350c0acc38f0f15048ec0383170eb503f60ac873502462a0c3a2838f01f90c5e39a980700ca0f3c0d6813f062e2a941cc81d517c50e665e08db8862f0c5c091c12303aa2f52091c5f502450c5e54f8bc1150506061f887a082471d141c7812280db1cd421083f300da1a5c21186bb226901b6036842107e605663c18aa480db01b40ac842107e6585a0acc42107e601b439a818102b244d40ea84271749060621083f300da1cd40ea8ba7062e2f1a036c18114ae12fc5518693073201b22b1c6072a825d1cb4185e9051a1ae4a5693048a0335944c48da0884f0e941c58be088470e941c58d74880b371c5528dc319fe25ac6cd4123a26a048caab43d78fc60a32174c33d25d20ba21dfc1350b3501f603e8ea4863f01943cf842286330e94a8a4247a13e46ec1238f40843b1ba4a9293a728f1061e03a842108561e7c20241818be6))) (q (ReplayFast.packedGroup 6 0x6ec5dc80c703b228f209bc075291901ae65d801d2fda1e7c65c84cd197e2c6c65e8485074e01ac4598c99187504062248cbe819717d4bc140679972032c03340f7a4d655b2033ccb90246019c2d984cd2c161b8407b85432cc228f45128a6f019a0e9c6588e590f3e1a8c53a40f7899a11bc0338cbf00ea186442181750dba3b2465881f90d222cac17591d880cf01d4bb884cd00ce5fb4b168b1a819717f407b4067820232fc2d986910a5e019c5758b290e820874650932711ea23cc713406780ce1a442378101020632fc2fe960b0f46032c36e8ec9026e333c5e186cb08ca3cf209bccbf08de162c2d989170a5e1a4408087650e8208746508e2717720e9c2fd86cb1cb253d2065c5b32cc2145cb0587a30d220404239813f026e265c06589751786389c650413799ae1d041d38eb8820316cc65f8619019a32c403997ed099a048c0809661039a2ca44468b1e824701d4bb84101839a2c7207ec60101ef01d499c40c78c0201d49d4407b80f601f205fd14505260ab488c40a1829a5722043c08722aa457c3839160810f021c388870b22cd021e229915680fb5bec3878715244101ee3868717242d01a615b916a80cb0a8c87740638c0613cc1cf86fe80af19949414055a18e44d41168237047241fc7968de7237100961e78065004a10841f9842b033e281a029c51509ba1b9c443871880a3039c737402580aa01443de805300a25e640a68025084636f2012c0252f320194210842b0f420fb40a687792ff20fc402883d3027e4efc30385632a825d1c9b3851b033a1f14af580c50b3a36f45f995bf0c3621c443987e524a606fc0ad95851ae1014e0128065084210ac3d0878d07e20fb430a97990b9e015c02993fb2b2a01a202bc02500ca10841f8808708561e341f68615277e5e642a9981300f9014e2eb93fb02de014a028c05100ab01940129799277e10ac3cf89ef0c0206cc2f485eb00aa04dca2d81750842054c01f80392f2a3544281980f04e5015630085bb26ce53c2028c051004a0194210842b0f421e343c783f107da1854bcc813f277e175c0318605036e604c0a481b300fa015405f808b01425d54a3e81270262015c02d850f0b361674063883500f62f8a063cbf12c9a21d443594e317a902fe05f81270262151c0708fdf298d02fe2f4948b0862595c28b40a1804a5e64032842108561e841f8878f00a2018c0db9813277e18541f6878d0bae01f402a8605036606740a4813f01165d54a3e812700ae016402d82710b361a3c2ce80a1106a01ecac78d76814300949df808b28fa04c42878127018a019421083ed07a602845ab8157037e1f9c43593c11a8502860e8964d10e21f940df815b1671022e217934b0a2d015607e90630a065a0c0969633051a151c02a84b480fb05242da92d3122e47ecbaa93d10142049a031c08b004a01442eb8065084210ac3d0878d07e20fb430a97990eba4fecaca807d02de014c03480bf0b7e36842cd852708be57ec43a93c7018e018c9ce8d94818f049c09884fb0201022e01280510bae0194210842b0f421e341f883ed0c2a5e6409f855b27f656540b7805300d202fc04580c7106a132460d40c78bf212e4929889510e62fc4276936b247a2f62045c02500ca108421587a107da0fc4028855b2f3218543c685d727f605bc02980bf2b2a01a404595330ba1022e2ad9799027e12e4045925300e6225428040bfaf324fecb1e93bf00ca550440c84f124b1022e0129799027e156c0e896c90a1e04c440c873e80d3024c7054053a0c6140c09684912c650146bcc814d00a236e40128065085610843d083ed2f320534028807d0b9e1e3c1f88bef004a5e640a692cf028e01943bc97f908420f4c9df8d9500a6023c28d8131018a531c287854700d20674aa0407d82b235ba034c5f50c3621c43f281bf0afa4c4a029c14d259e051c9df80fd20c6140c6d0812d00c64e1c03995fb0a4e151c5908875249e4f1c9af4051804a5e640a68065084210ac3d083f107da04fc0288053011e04c428796c90731014e09f80fd20c61744096850f2d9101460129799029a173c9678065084210ac3d083f107da04fc25c885724a61f9444a887300a2014c04781310a1e59340ac8bde80a72e9c213980880a30094bcc814d259e051c03287792ff210841e993bf00a2023c28d8131018a531c28785472c9a55040ce81bf02b6350a028c14d01fa418c096850f2c9a01cc2804025804a4db4029805117e9014e0458065079e014c012969d00fa0144034936d01ee370c1e7806508420f4c30c807d017e5a749b680731a4225ac70081cd018e374a05fce5100e638ca045c3cf00a606b49da8065004a5a7403e805100d24db407b842102c20f4c0458d61017e073459a40bf92d607345bc408b839a2e82034c61915c62a04573807307ce2b2c9da840480a301a40288065004a014c03e83cf26da10841e98bf316d62fda034c051011601940298025079e5a749b6807d01ee10841e98af1018e2fcc9b692072f8a04fc1e0806928dd022e1e78053035a4ed403280252d3a4db403e80f7084205841e98aff14422c0c57a896b15d901f61f6842480a3014401283cf00ca014c9b6842107da06b40e68aa3027e0f4c04585b30b620e9c3d9405182e600941e7806500a65a7430c936d08420f4c1f680510306048c0328053004a) (q (ReplayFast.packedGroup 6 0x7f450f404784d608743718187011626ec06685a90a2e0c740ef81dd008e24bc46d88251211011e023871a84d70874371808b137616a40c389ff2bf6149c18e887711161d9c38e929512ae1a3c4f596fd1229087604589bb02c21bc410e826b03be23a2135c5170022008c00f801901ca07e4b8a421d82c21ea431b81870c8a1b5c3248731245e1b2c4d6418791da1b1404581610a2e10bc219934b0c0e061c10e8a0b1432275c76c88af3005087632486370e6218fc34e81610f5248a434889c711b20cac8b8420d8be217d4506408b82c2282404588e313a60cac32486370e621ea48b8419d8c9218dc39886450dae1ea49ac408b9422145c219808b033a27dc9a781bb13cd0586012801f0022191431b86d900460064b5b816083ff192431b885083fb59a44f541b1836206720dfc1d9120d06c60d881f911e106c6b6b893882b7056c64e419d9422155449a4197832e104c20a9198832f44f42089130830f145c21784330c0e55e20b9d5a7005905be46b90bd12050586012806b002218dc950829c82b70b44a808f9682b339fc16380668287145c2178433125502fe05f914521de0a848b5412f8bd2177429f84de82030b2414c806681ff03fc5e38d0107be33c207fc0ff07b6395207fcbf707ba2f9a033c06700d632c40ef80fe80d701ac660810100ce601c07f81db163503fe07f8a6a8203056407fc06b01fe1814080814d08ee2e8c217812f20fa30ec4b0843b198211dc217814d185e2bf40b995bd0b320f4c4ef412f81fe04040338cb103ae0f440b04101963604bc07f806b267a04046588cc102862584afe4143833e01ac28b978712ed040607f840707a2575a07fc0ff1962040403381dd1635040603380ff1962075c65c8143176e16f403381dd03ae04040af87931879050e6598cb900ce41d407f8cb50286019c65881d7176d050e0cf83d12a810406035806712ee25d45948bc30f825e2c6679075199103fe0358cc1020232e407f93850766019c65e8cb30a5a519462f96c881ff32e4033859f194a03fc65a95fb10ea21ac0b740ff997e32e408080670bea050c652815b0b3e154407f850f0a6e150430d8cb7196621c49bc8745197903fe65f8cb9194a03fc929889502df262465e40ff8c0e32e4033859f01fe32f20a1d807176d040665c806b00ce04045948ce503a2050c5e18bc1030d040639a8cbf02de57340cb810103ee00840ff4197997223d4b1e902d12e105be58d936d025f05bc03341019972329403385f5020257f40cb410180ce0404a43850f0bea04bc0cbc1970e8a116458d412fabde04ba080c87310ea494c43581fd0201065eabe8066830f4db4657417f80a2049a0b0d5d7036e246c48c874682af06dc3a3406b82c232f40bf8cbf0eca019c03583c502ae1d040c1c3a710fd05fe033815702df07445db416180ce055c0ed8a6a80d701ac65c81611962604c302877b033e49ac58381b127722584baa415796360584658806b1972019c4b3815702c232c40358cb92f8a05bcb638a6b02c232c40358cb9029a11dc83e8c3b251a25840b9c14d20fa11dc21797690b6e181421d8c2f0e8e56f4a5281b7083e1064b838f3882df01ac65c81611962259c5db416180d632e4033840703ba077c0eb817302c205ba0b9c06b197205cc47a88f315d628941e880f682e701ac65c847702c610bc0b9891915fa28f20b9c06b197218141e880a082df2ed458c895d12be502c534416180ce32fc2fa9278827b167c2f8837c819713dc208934c80d732f40358cb100ce167c2f8837d197d01ae065806b1965032e09e80cb00ce05841d981632a5a16f49c28195187604fc0ea8a710e820e94a4f4161827a019c0e88b1a827b032c9b68bb68203262459240cb994a01ac033859f0be21d246598cbf0eca032c5358101176e0f940e888b11636143c0488130820301ac659874900ce167c2f88b07025e3a7404988b127ae149c65a40cb8eca1d24033859f0be214c40ea861b01962edc4388e9d033e4cc43ed9273196d01ae03385f126d621cc992806b078a535c65f406b82c230ec035810100ce17c49b588712662156c652930b14d6174c09e815682c301ac08080670be24dac43b888b10ea4f1c296859f0d2a058453495250ac216040ea8c9f0dc6329ca2e8bb482c3019c2f8936b10ea21ac2cf93b1197905660bf806682af07545db4101997e040403385f126d621c4998806b19564c2c9bf8ca3160e2efa035c0670c321dec3d08cbf020217c49b5887126624db45df806b198a0ecc7508ca28203019c2f8936b10ea21ac3a0897e80d755ec033ccbb197e32f40338161027e48ac65d8cbd00ce32fc0b0813f0972494c44a885d24e20564080815719621334035852f0b86412c4bf8caf165215e42dd933f177505862398cba82b332ec26685a10b5a16bc65c8123164904060b08cbb01fa04040ac80731969058665d84cd00d632fc0638a7514e21d043b2806712fe224c43593310d4651c49c48a6e82b332ec2668bbf177206ec03341019976055c65884cd08de01ac65f807519ca29c40638175199a1b748cf8cb90a461b2c080843708da33520abc15902ae101c65d8863195905660ab8bbf01fa32ea0abc06b1982055c1d68cbb197e019c739840b2699055e65d840710c62c6a035ccbb00d632c407e801d1cee313c2668067019a) (ReplayFast.packedGroup 6 0x274131826104bd09d60128167099e01ac20f82752b3a566c944800b25ee0a2c10fccc305260d0410f4275883e059c267802504ea0a846fe829f853e46fa150c025099e0a64035429fa0820d048c64275899e00940358275053345a47e48295222d0a4e8918f9b052a43ca13ac167004a58e491a84cf00ea4a2c105828b015a09d41499777166e061c90b915b0e1a4842149c0750f4201d430a86f90f0e152c0c38ecd1fcd09d60128167246a0a2c056820b2c72414c20d841f00ea0a4c096919b2e5209d42a34293a0364f2a13ac6f90f4109ae917959d251209a68218341231d0276012806b134e027212fc2551f963d1491290db047b046423e82d70705027604e8fca843f3adc80a41f7a0be448c1538f9a82cf00940fb823d284e087c0b384cf004a5134952802503e601aa10fc02507d2506a0fec5d50bbe06ba0b3c01103ee009411e944d284e133c007807503fa107c3d0825f0036059c198821f0509097e012806b2522589a11ec4cf043b009414e806a841b50c439a41f7804a01ac26781f7053907fe36786cd1b4d07de0fb841f03fb0094267829100d507de267802500d608340fe81f7004a4a2c267806b043a06ac92d81a91d0207fc21485ed22ee1c9405689af29aa4b543c3873508ee515411e906d20ca3f4c7ae9067291e06f426383a7183108f6267802500d608f41578f6d0e0a3da211ed0a10e1a426a10ec02500d6402c10e9175055e3d7c1a08f60843b0094035900d055e5cd2106c20d043a0ad4a3d8f86843b448c19f9130841b0a9c74c41fd883207dc012928b099e01ac0fe820d043a3a04313421d8352402c15382a922ea5cd2106c1f703fa009420c841b099e01ac740905f041a06ac808900b068208f2106c02500d6133c0ff92f7075107f6012979d07e20e020fbc025099e01ac0df81f703f907fe73d898d1cb907f6267802500d6107cb1241f7804a01ac26781f383e60a9c15a916883e73f241548f94837f500c1aa94511f5106c65cb88e52f7506761a59076830f2b3c0c3851d0a3e2b1a0c3cacf158a14c470e416fa1560abc7b9416186ee56a483740b7802249ac99b975481330b140334021a90e4954ac2400f8132003c4d240178bea16a41be400f801e26f42fa83c9004202dc4be81df02c20c7446781d71242005c1ea8417105620bc929887926d626a40ee88fd278a04fc0a695851361058618e83dd26221e6a010c00f03be233c0ee88fd2272008205bc3a1137100860eb8920802f270400b8990801f003c4da40178ea207cc0fb83f902d60e12007c16100ea0074007809903e207dcb018021067a0ef400e8017039e067200bc01d0c724fc447781d911825c848f793cc801f026405b88d513a2058400e8901039a007403a80990c9607c4007863903ee005c49282f125920ef43db40b78132274405b80fd124902de04c89d1001e120c05b89c882c302640b089a48043192c31c873900420d0a0b0c9b502c205bc07e8099030e06c446688ee836324dc5b5893a830f073c0c3419d819a243a0c3c9b50132074c0c3976b1371061e43188bc82df02644da80fd127e277450d81f903a623aa0b0c9c1013226941ee83df07b225f449096b31321050e62e9046816f01cc4ea40998c8e18e401286d9004a01ac0fa81f10539022ead0806a808f00440fa95228047583c0ac401f84e258e41344019802241f404781470296518a008c01102c2006421784772e02007c48689d2803f00642178477002222fc00c842f08ee00440b090ae802300440b080190a2e10bc23b89172e021624bc481b08023006448b842f0a2e4d2c87d85892e0205843448019085e145c9a5970121f605840b780470032245c2da842f0a2e4d2cb8090fb02c2007c00880230c9a022c92183510656237c461408b8c6e18fc34e9165117e58ba023c0192e0205843d4401f80325c04508842f08ee244400f89d7128e006468d8916803f00642179701142211dc8a740198a2e011c045949d2a0a004400c86010c3e026431b863f0d3a007c3248731085e48a47a3920f08fa06fc46c408b8116011c31b864502861b5a045c0470a2e19144f1808b191a480429c81871e463e8495a8d088117011c4f186370a2e118c4d5804713c626b44dd81bb1365007e0238517085e191431b801f13b62834012806b033a1b7c4ff808b0f3e25cc4f788e9016e358c7dd8539086e27aa0cec0470c8a18dc36c89e28117007c4ed8025008e191431b86d913c625cc0ff401f803e011c32486370e62191404589ef033a272c36b88db004a01ac192896922d1067602385170c8a18dc2ff89e30a6a1b640128cf68117011c0a1801f008e192431b87310c8a272c36b80250f3e25a4917401f897a011c03a86490c6e1cc432286d7003e061c045802500d625a48f08fc9055645a20c3c6370c8a1b5c02380750a2e10cc29c92471f420bfc0ac401f8c6e12f432286d7008e1924398801f01161b2c900924322d1007e31b86450dae011c03a86490e62007c012806b12d20a248f09117053e3f22045c9d7139e06ec4e3404782c2011c4ed8187033a272a023c1610f5218dc0c386450dae022c02384870c921cc428b843322e248bc19587130d9648a446d855f1919022e0238487030e022c0b086370c8a27fc36b87a903fa10bc0b441fd9432083428b84330c9a0cac474825f0abe))))) (q (q (q (ReplayFast.packedGroup 6 0x5d403a945b018e467c06786dd08da38fa101d2530a91033e0ba807528b6031c8cf802500d61b741e691ce80a7020c291802500d61b3c07e80c702ea01d41018e4b18521b74724876500a638d429e83cd23a9014e291802500d61b3c02984612676033c34a8d711a56324c1d8969c8407020c07e81750c32080c0398c2c84071a44291802500d61b3c07e81750c321d040398c2b0eca4e6c02986e30dd2307c5198bd0810703f4a2d80c702ea18640418e0d1b4201cc6054083a8b6031c00f802500d6080c5b78e011c061b34041420381fa516c00f802500d61b3c1018af51822020c60942038c3201cc012806b0d9e516c00f8e1716ee3864041c765062d007e04183b7003d020e101808318c9080e0418171004a01ac00782470406007c1c383b318a2315c2d183cd110a17e445388af1156316443c885f10d600742ae87590dda10d43478691290e3134287867e840700940358249047e01d4a2d966526fa5fe435286a70dba080c0c0423f8106003c123823f004a092c03542498106003c123823f004a01ac124824b99220e3c64b83cd0d9a3e4a124c02500d601d4a2d96652ff21a9436e82031792060211fc02500d608fc0418c66848f004421d809d02ad08fe2d4838f0e8a0f3436685f52b95007e0088025048e051c0a5800f003e092492c95410dba009411f806a8493007c210842b1a5e16ec0098247029600943d083f1050a0564012806b2f760d3a00fc011049201dc0098247001e052c0a3802500d60514093828500b2007c82980190539092604e8011048e003c99484b3048e06ac0a5814d004a01ac00c8e8709ca4a6c22d9319053a51340df4247802233e40c88077035a02740079456847f3d8c0ac9287008e146a113c02507c5088e01286dc8117091c045824904963cba045c2532101020e0128083045608fcb0783b30116027420f822300d607ec35c89e50db2500411393b2847f020c045841f004a01ac14880830766022c012809d083e088c115806b203e510c10286311a060c8479090bf047e4592111c22b23d61a92045c22b004a022c352809104464f5cb5142238456022c01288070655022e11580250662022a0c0c18121060a6c89d418183020a94159915e8303426c156906a8117022c041822b004a0d14436904d024d022e11580250046022a041c22b004a4a1c0414167a2be44ec15b8f8e8107020c012806b1ec6020c115802512f61b74b328167030208cc5338222830325ec9804167804a1b74b32808308420604215408380220d0c20d800f0456009455e816700d610ec30382c5053a4a2c9aa84e51d0e049c041849908b608cc17a862886870044007822b004a2af40b3807500d610a400c8343046610ec303829d251641342728e87024e020c22d8227289a30543d04343803208ac0128abd02ce00940358607053a4a2c74386a483e707ccb134339984e01cc7214331aff2080a113c6310c660a2c009822686573d8c0354329824e052c0a38050864b01d43d3431f87160e946a942f1ad7e2ea2171cdcb1b9a14646f042df8f4e2532168c66724f50b2603a86150f4e1cd476f42b19e122c4c63742a1a9b209ceb2d8aae8363420474b91aa833b1e9c3f441619d763a0c19f8eae81773afc742833f1d61006601292f1058a02743038aa900324d2435c92d521d2106c035819d172e06c46f382c91f02268c16f82d102ee2cb200cc02525e2027403580190c0e2aa405d851120ee0674150833f0cce4bfc0d486b50d6e1dac15882e31cbd02ee05d802525e202743038aa9003201ac03a83c50d8a1af4bdd866b172e06c4bbd803b0db21adc26f850f1f02268c168817716b61dc445788790b56593205dc02525e202740b086bd172e0ba405d4161804a01ac00c92f1013a181c55492d7033902ee01292f12f4e00640358161004a4bc4bd3806b003201d4bdd8b970362003401d83391f020b44be789a28033009435c86d90cd2194497f89e522a20b1404e84bd00d601d43d086150c0e50a4945944d014602b49e780190ab61d844c185850f0e493c225810328060c7c1538273006a02ec949844084e7423c38690908033009404e86b90db250a416289e50c0e06bc056944d1952106ca6080750f424bfc8a8897b00d6003caca930f05e20064139809528060c7c1538fd72116427408c81bd14050c7e7b783159f520cfc7ce42f1a852004c30a86b9044e466c3c3845528063a0c1538e67067e3992162c02525e24b5c16242eb8bda4e6430a86fa858f3a1473682a71d550b1604e80250c0e0b14978806b03f6279417581ae858b0094978809d22a219ac36c86b50d6e009403596ab0c0e0b1cb1582c5052a3f32176c7e9272e5dfa175d3970fd10ba630192d70ae10b8e14a8e7c854341dc8058511067e0d0415042d1a03a3d5a164d44b06150b1e303903306fd0b1674785ed1fce49fc7c042c3a1fe0cfc87a42b59a2e1132158ce611cf20a9c74642a1a0120a547a7427593322dfa060c0c121123dc415b90a4818309d406091e284eb0acc1588fca83ff0a8c7ca409d804a02740ff806a84d709ac13a8341075e404a13ad0171ef109ae75b829705460d047c2425fa1ce0a548a490bb1e36457c171811304bd08f6875910d220e42c47879113047a3dfa12fc47d0705027601281670d7a133c13a920b04d6470420c916b23ea) (q (ReplayFast.packedGroup 6 0x52bc0ee96088223055c01280d303620c942878075036a12643d680f5158e046c08841b5804a143c0d8807501a60f1437186c5067237cc6fa938d036a300481e87812fae22d20dac1b518ea09ca19cc4b105da03d40cf972685db1154164c07517e1055e0d880d30a1e149c2958523097a1acc37192db2cb20b242fd86670cd21b1403a83c5004a055cbef8dcd155e1dd42bf91e9045222bc5b38df10672217c6af42c980ea00940ab8df2854b0f143b294f3114a4cc43c096a704522a6a0f2cbed04522a720d8c0d3036207920abc6c500ea11541648157054a11841148c30859301d4619822915c10a9622a8075078a3bc445293310f020f4c5508ed317e107963598fb50df506c606986b30df618f43b680d30d661bec03a80250f4e143c15f81b1060e04b4183863d04660fd419a94af0d3228043f441b181a61acc03a8025059a0af437e81b103c608cc17685310a3a0794568801715a908ce03a81e308aa04ac298851d149106c615e80d30d661bf437d86870d0a19ec3418075004a1e9c25e850f057e038c08e86990ad60a9409885bd0b1211bc0128093092e4e041e184ad046606c2152c0df001e1284254844700a2156416482a509a9034e012849f01a50bb603a822f0a3e2a82117c0751b59078e0f18de10a3e2aba0f1c5310a3a2ab2095c4b50a3e1242069c6f90d66143c15f8075004a034c31a839f0cce12940f18187012602441e182ec81a71be40078075004a0ddc1a48307023a034c117850f025612d428f812d092104ae28785310a3a2ab4095809116c508be600851d17f9034e01286f9001e0ddc08e8349060e0324287807508aa08bc25a8bdf0a3e0e2424880d30256024404983b8845f143c298851d149204ac04881dd15f1047603a82e308aa01d408e84b50a32303208ec52d0a3a3022069c6f90d660af415f800f00ea44dc7d59101023a029c1178651073e19a40f191ab08de034a117d081006644dc0648349087a08bc18390c91fe618bc3e392cc894b0e7c25281e2896b01d461084551bc1126603a8c1708aa3762248c075149a1154557448794962a7c5ff81d51bd112165af8a2d03be2dd2241c3c1035d11ee1c483a117c111b61798bf088c7084c186446180ea2b7a22fc36906190186b9c806088b305349b8445583ae01d4229c0cd1b79023e047817e86231004188444d8bf24c32224c6c109c9110610181ae88574bdc145440d874e13921bfc1510aa6094c1be805b06fd05960b28126852717d43a0931b081a4fca147c025017e10aa0ffd43d09c9021e7aa81ff22d101f686f829305463e1203dc08700f61c4c03e4023851e008a21dc28f1bf9019e3ab8066869f0a3c1a74437aa8a019a012c02500cd10ce14792f088630a3c872435f86be019a217c28f2665109e1479442884b0a3ca264423851e58e2105c28f0415069e0d38066883b0a3cb0f441b851e509a1d4c28f0751104e147845488230a3c9aa440b851e50a2203c28f20a5101614789fa87f30a3c95743f3851e5e721f7c28f2f3d0fb6831806687cf0a3c36143e3851e234a1f0c28f2b350f7e14792fe87bb0a3cadc43db851e5d121e8c28f2d510f3e1479558879b0a3cb0743c1851e56721dbc28f28350ebe14784da874f0a3c94543a58da6019a15fc2bf00cd0e8e1479240857b0af403342b98572019a141c28300cd0a061408066840b0a3c1024207851e081a142c28f05090a2e147828a85130a3c14442cb8596019a1cfc6d500cd0b06160806687330a3c1e843799d520de403341a5847e0692190c3f72855069619081a4817f098c1308255051e0d7435e80bf083a0e640d6959d2b72476c7999141219a472c8e891e105ae20ca1ccc3b706ba0a3c87283cd0c0a4ce4ad140bf835a0a3cadc803f0c0a02fcba280b103650e5e14783e2847b0a5411e42c38586416a1c5c02529820fbc6544023ad6a008a0abc7651b7d0046008815681ef004407b43838022531206ec01101b9069600881a4870300442d3437f802219721bec0110ca90dde00891b6828b00440a2435f8022338a078c01101e10d560089412869700449fc4349802213821a1c01128f90cc600887c486570044a63432180225e2a18bc01115f90b16008945685670044a4542a58022251214dc0110b290186008806084a70044baa424b802255b2124c01127b9091e0089510847f0044a5c420380224ca20ccc01126ed060e00893528303004492c41758022193a067c011001e1cd42b483968107009435e8b972c1e006497882e906b901ae3a08765079a060a029c01f004a01ac03a8175018e516c8cf808300a6033c5c28e310d221b7471986cd0332388c29e820306ba0604a34921923c248248b4847b054a3d0cb5490a28303009403592112446060492f959d2075080e012806b0d4a322c190915e8333014c06380cf1c6205d46d08e33004a01ac36686dd01fa307430780830d22007c5c2855128b601d42308cc713c2348c6b583e90ba61a9439a9222819f05d406380531b42020c00f802500d6033c36683c10eca066418b8b8083331d943a0974f12fd033e0638da700a7020c02981bb00ea020c012806b0d9e014c101883b086e148c0ba945b018e467c00f80cf173e0664720853d0dba47f20ccc4370b42148c012806b0d9e0664a1240cf80ea080c4268f01086e148c012806b0d9e) (ReplayFast.packedGroup 6 0x2544418067057e461c84c833f2369058602e8095073e12f403382bd057e003c03a802501de0b0ca01819d0aee4d441af81b102c2425c18a803305ce46c419f918482c301d40ce861502c206a405587890fd103be0d49033272e4ba439680ef064a3b7c055921e81df01d471d4095804a127c04a40ab89b248da04ac05d074a0e7c15e82bf001e009419084d909a6070410992a52efe025431e85570e5a02acada82ea81570d8c06483612891025602e832109b2135c1cf8025057e0af41d281c104264a942b8977f001e01d41af90c50d061a1c33d86f70d0a0c2404a861701c6153419a836501560f0c10b808d0b3615641a840ab801e04aa04ac3350ae201d41b2809501560f0c077980a8157064c092967b015606ba04ac217031e025210bc075078616fc24e980a8427136426b800f00ea25340a187330c7a1c8c39a856d0b1216dc1e183bd0192084c37d83850a6e0fd41d5409584da02520e0c05d0642134c26c84d7073e0af415f8025042e25340a18e75130a1ccc39285ed00ea1cd4983856d2be616dc1e183bd04260a94c05830b038203ba10bc05d0642134c26c84d7057a0afc01282170c7a155c39687270e561e54bbf830706520c2c18780591a060ef412d80452d722b5c2f643298802185cb71421780ba0e7c15e82bf001e00941af87332efe0c1c862821706150c8602e839f00ce0afc84c9039068e487c9529186860f0d8c1b0830a842f085c1dd42c9829e460215dc00f03320aea152c45f061d03b6092830f061a118c0768400842b602c1e141958e6a43840f140ef824a0eaa076c19907021e5202ec02500ce017475a849f243d0366192921e812b21b40f1405d81de017496d86b7012a065415f8075004a03642a58b3701e603b424f800f04064bdc0a140d980ba603c012805d032a0afc0078c2f093e197c7da85cb2f9a003cbd38329028501760ca82bf001e01d4012805d01de1ea475a8307054a050c0c681892f0209b410a8943024e036410142a59d6a5da2077c0ef04eb009407ac2a517ce2bc40ee82c880bb02540ca82bd057e009407a830f061a017413a849f060f3ad43f4427586d20ee202ec095057a03d4186830f032a009413a8dff00b909d675a827480bb3ed403a83250f1a18541fb805d2d2e1784150c127166d09d615f80250fd20da413a40f5832a0afc03a802501ea1ea4119ceb50285078e5d3845518b503d607a807503c6065415f800f004a0a8406c80df04a65f34bd3849f04650a9603a845528762d32150c1a92f9a01d42a5861301a65e9c3d4823387861fa207ac00f00ea051c0a580510706152a04acfb5032a0af415f8075004a1accb2c92db0cd2199c04a950d060e078c27e95c7024a1bec07a8743046609d603a87a907761fa2119c75107090256b2c86671f6a065407782bd057e01d4012823304e61be42a3854b012a1e3c184812701265a5a04ac7e907760ef404a812684e70094117c325045d050e0a19192846759643338195057e00941198273093e050a139d6590cce1acc7da97cd04e60c9437d876d0c2613d476e8fe684675964333823284e706a47da80750c2a1d4437c85470a96034c09389790072024424e81530ab20efa119c49f232508be0a7840123f1078e411854e836319ec340830a832b14ec03382bd057e0094be68fb5272e49fca189531032a0b4424f83212efe0d8c184830b0d661bec27e921e832b0fdc1b083251d6a5dfa07ac30b26b65962077c0ef2f9a5acc19a40ef804a127c0d8806701e903a630b96b3077a12b475e81b4811303a4077800f02be5acc101942f032a064c0448350836b25343f497f31fcd03d607a80e300ea152c75a921e8363009415f8617280e067ca579265210a0fec2c78075064a0ef40ce894d0cce06ac9554157a13240e41a39186811302241dd412b833e078a069c6050b6a4012033c075004a019c0698157036206d4119812b030e126403a850f249203d4a5781d904e904ae11981b502ae115406980670a1e01d4012852f0a3e08bc0959489181908be688822e846706d4069822980ea2a820f2c35106f906d60ab80d3004a06d40ef8233036a034c03a8187036a055c069800f0a3a181c0cf81dd1462078ea5780ef01d211020dac0670a1e06d407a85092206142a0dac1b102ae1154069806704e652242988a468363055c22a80d300ce143c00781b1036a14a40f1926329be492407985d90bd2077451084b7035d078e0da85130a52055c22a850f03c906d60d884bd01a6019c2878075004a14ac2489249030d06c60ab80d300ea06c40da85251b2d06d6069815700ea2a840d8c4550a52144c2908ab9148a03d4a5781dd1459055e012807500ce034c088c15702220a820abc5270f09044608881e3291215ca088cdd92912078a069c0d3022204d601280751b110446069850f00ea11541148bf081a7143c012851d025a039c06984551b09034e28e850f02060792033c0d3036200940888157064a1bdc28782bf001e06d4258835f0c0e137cbdb813529b2115403381af033e09ce298852d1489019e30384b100824c840a4838300ce5af428341358aae181c258800f249620fc9a08447060a03cc1c1818127321ca439687250fd206bc09a8147070a57320dac6e30a1e06d4bdb8572836b143c3628455036a14c460d82a5183906d628787ad01ea))) (q (ReplayFast.packedGroup 6 0x3ad4be69397001e02bc0a48151035606a403a8edf01a64014055858701b201742a3832b024d00b6115802500ea1ea402282bd057e003c25e8141006e02ac098909922ba3f04888825b046a00b205bc00f004a053402283bd011202bc03a87a9029205440d581a90b12164c0b69005028200dc06780ab01b102be0b580b681130114012814d077a01d43d4814902a200f400780af27e205ac91d926501e20db40cd80c90896036408881870ad602244648c7122dd03260078eb50ace4b1c0d3837e815f009405740bd8c2e185472b84031d8d02ae007850f023a0cac096408983ba13ba031c14b040629741984045807a0afc03a80250f52018c3028045011202543f4872325ad0256395939680c7009403a87a9057a0afc39a977f0fd245c476f81a920664e5c39697cd09aa471c88e90a9241e3f3425e82410241011603a87a90c0a011404481a9012a1fa48b88edf272e1cb44c1863d2f9a018c27984d325f2487cbee841505c5025603a87a90c0a02240d48553001e199c75a94e725ae4a942b384f3017631fc4c180ab0f2a12cc0ce837f02390226bbf894d2fa24a92022c0750f520114bbf93071d69011630285b50ec201d43d480450e662aa43f44045829a18142da87610aa601d43d4800f2f9a15aca65814129ce02ec7f384b306fe0eaa016c033005900de26b84bd057a0afc03a80450e6a019c044920f223a42a47e681e9014e00dc74b87f30ff211bc27387cf100202f491881032a4255a2044d0711f2e43bc090915280cf1cd48b88735045642a487082452ee648a2022c4d909ae12f401e82bf0ab601142c18eab1d0a06d49a38243045a08ac34c8e5b0eee3a2a022c553004a136426b803d057e011411583c30b6e15b402f81890d59011626b8025008a11dc1e14045804a134c26c84d7073e0afc033857105d215b498394e70b6e403caf983bd001e01d40cf83ab0566011413682190589019e0a485530ab6009426984d909ae0e7c25e82bd057e003c0a68fe7077a539c9a385850b0e16240448183043641843c8868d04ce019c3fd905d1ee2429c82789631e05022626b84d9073e539c9a385890b0e15ac012814d077a156c1d284bd007a0af415f800f0eda4b04396805d21521fec033ceeb22a6443c90682e71f7901760a6825b070a100c05b8464807b0af415f800f00ea009402e84bd073e0e9404a80ef00ce135c26c84d3007a00e40c49179035202240a9855b093e0ef41e1834b019208ac0da8fe70eda18f41d5934b24ba03b2044c025093e0254077803d0312017403384d3074a0e7c15f80250112058427583bc811304e401280e904e900f602e806709ae064c23b80ef012a064c0c6803d02e6017403384d309b2135c1d282bd001e01d40128089028e052c095817f032a0d7c2ab81990a9a129c2c88fe70ed25fcc11741998296051cb0083832e72080a0cac00f00ea19042a68469070652ca044c2bf057a00f40778307004a01d40c987a9012a0a940c68089076a06520c9c0ef004a0ef40b980ef057e009410a403d81de00940c983c3057e05cc0c9803d10da03bc04a8185031a009402e839f074a019c0b0832509ae003c1dd81c106be1bec2ab874d0331070601286f70c821c0c4ca81e2836b3a143fd8eca8333184c768416189a6003c30a8c810dea060c2ab8fe6807b03bc04a818d00ce01741d2839f001e0094181868706be05842ab861309f200f41dd419382e6019c077809500ba0e941cf82bf001e01d4012980b04da0c0c343830506be155c0c9818d030a1ea40e4843d0f32184c27c859b0e4609ca0c9c0ef004a0ef2016c0a7005a1f2c3e387f709ce3bfc315827c82e70174012839f074a0254077849f02e6019c15e819903260c1c974419380ba0e7c1d28067004a0254077849f02e6066415e8193077a0f0c12e830b07ea09d20c9c2bf004a0174077849f073e0e9404a817300ce066415e8189031a064c1da82a50d3e022434086ad03c5066633d85330df5064e07780250776097402e849f073e0e9404a8173031a0af4186830b011210020b9c00f0c2a032497483bb077a05340c681850e6a15dc9a885c9048e1cba033c0ef012a01741d2839f00ce0af415f800f004a181c0d48173093e064c30a81990192487c06786990e6a48fcac483bc8327127c25e80d921323f04888915d1d9e5fcc01982e727321a6437d921c82e7017425e8067057a0afc0128193064a42647e0911122ba05cc90a4193812a01740c980ef073e003c01281b1019206d49a88735029a0ef20dac1b1001e01741cf83a50332181c04a806719021e542f384df243e15a4bd341b1804a127a0c9c095027203bc02e83a5073e0af400780250c0e06a4819939725d2254c31e872d060e4e640b0c49f0f3103be04a805d097a019c16682bd057e00940b081930362220c07741b1836241e48968fa321f205cc8d641b183623d9c834909502321054127800325620cb20d8c33f22423e64878918302e705cc32b419d864a487c84c91b511060cfc8c3419380ba02541d28067057e00942698193064a067407787e8833b0c944c288830339064e02e84d3012a0e941cf82bf004a127c0d4800f01920d2497487e90c2a0aec3c8862682c3025402e81a9074a0e7c15f802502c22614441849f0326134c0ce861529ce02aa0cec0bb0369064e0128161093e) (q (ReplayFast.packedGroup 6 0x7de15382a91f4e0cfc0fb421ba0420d04892421985323e5414b8f54842f3e741a08fa8842b01d43d381428427115454b420d8d921e520f6c127021601ae0358455033907ae12a847081934bdc1c380c903d6009420f800d052107ae97b80c9036a1cd403a800f0f520ef41e1815102925acc0f5829101320a041299641075507ae00788dd02fe0eaa0f4c07508fd048e30080750c2206cc2f285eb02a611e409141d587a65d9c03f415385821aa4046412380ea18040d981a108e6218c0a980750245071e0f881f50201036606c85ec836f36240ea8be681575fe40554123a3de17f493781b7001e092c0098457002a288c09185b325c60de40ac867d1fe20acc0bf97c8838b01d416f41c38c660a2a0e0c4d1154d06d60a687348307077c0ee81828363074c0ef8bac834f0e9c18941a5834a0e741d0838918a9069618f8c6f071e312a035c06b156906760358a5283330f1c6c54195a7de068409b419387922d6a0c3d3f10755060e0c180171469060e0358183282e02841e98a9f01962a8a0c1c1d7002e293a0b9c5e502df202c0c0406b80d628a40b78183148105be0b78a8307ca05ca0c1d41707a605ce552816f150608a41e294b7116a4c94a6b406b845205c40ee8a97004a01ac552416f82de2a5c1148aa3002e2a920b7caa5004a05bc54f97c500d708a4514806b154505be114936d078a167ca4c844d114a22ac998886b02de05cc5208a792a6a2a8a0b9c3d314522a8c21f831914ad05be1e2844d114a4cc4a228aa2821b0b4c4f9810d0092339c406416d83d607b40f790ac82d708740b2c41f0031014e3cf805282c355040d1828482af11e41034141835a550401c81808157181c05541398cd600fc1034121850a02c409b411d856e3b8a088c3e707e64bcc1424069a28601a47cb40ff87ba06b2078c0ad085d03be443888f109621e463e85c526d503b6c0880b481d7007cb1440bf817e0092074c2d9095d03761cc802c81b31cb4a6a40d788760ae2050c6050141034e20e8024819f0a7404c40c987be00b205bc28b004902d6ad082c0815f0d9caa840ab830206ca046cf63059502262408b6d08121b42042c00f033e03acaca837c810705641ee95a080c3013c02340438d820f0439a96db0b06181433794e725ee5f4cbbc806100860e1c1d4821f080a0e641c38083043d018603086c500860f0433797d304d501f67cf83411eb1010e1cc800d87f2010c00683c128620d72021c043198601861f0800b0855010e33780430c0e4bdc36d40438906003600684332ef500361f0800d00160fe41e081f107320d541cc83e10bba17a4021813b00761b041fc83c125ee0e8c6618255083e0ec413184191f720214030807d21ce022412f90ea81130a8c0b784c71e1a0d6c59f4085810a3f2c14b8f82810b0abc11e406187c200ec77183c11ea6009c00583f90d823e342168f910cb25dec32187210e4e3e140f7834102663e1c13182551f1e3dd4030804b0cee0b341448f770d5609dc3d8406784c2109a030c8dd0d823b8c4198f8c80bf06a40b596b303860dcc05a8fe6808b12ec158403d8ace1cd201bc115017100b6012849f057e017c01682330c0e513c01282bf007a00b402f8045046640dc0a1866700ea00dc96b94e70e6a055c3918797260e415429682b4808b0afc02f802d0286261473a8045007a003c01280371d6a4b5c39a81570c0e1c8c98380610bd2067c26f83fd023a1594227836b0b3611ac0c04061805a0afc02f820d0285017e0168045007a009481981b100be57840308361218a0ffcab8863d0e561cb4be681c70f29018602f91f900c2505c1de83650389018602f807f06ce01840d7405f8bd606840cf95b50276254c1b3879700bd01862ed86050f2e0b4402fc0ff23f10176b488efe806f00dc022402d80be06c402e802d027e011401e800f004a06240c68061034a04c403f83fd23f200de01b8eb480c300f403a80250e6a45c47e6832302322a7c5508bc111762a1202fc05d005a04fc362802500be018403381dd008a0e1c01e86c500ea33ec03a83c5063a350c6df83d52741019e03a8b57007a2cb40228387078a0c74033841707aa2ce2033c82b24a65612030cb5500ea07746da405f9b0e2d341e28d8d01ae1dc202ec025093e011402f83b5004a0afc01680670e6a017415e8075223a45c48548fcd014e046401983ab017205ac91d87cb0f8e0da43fb84e721ba0b74b37405f804a0afc01e8045005a019c39a805d070e0af43628075078606240c6805f223a45c48548fcd21ba3d1c053832300c2046411880852311017e39a8edf1dba017a033c73504560f0c0c490e080c30cdc52a8531063a296202ec02d035606a4022803d00ea00943d4873500ba051c1e180610262099c07a93f10f5a066cbb2923080c3156401280750f521cd476f92a9008a00dc13a92ab27e205940728d0c80bb00b439a802500ea1ea40d48045057e43f40988127006e019c76f805d02960f0c07a816b01ca48ec2a3836d06d2023476e848e80bb003c0a983b501ba078a016c045057a003c03a8025029a05440a487a9077a0f0c04480af005a01740308141006e02ac0988079019e487a030c615029205440d480751d6a034c2a380ab243d01761958060805b003c012814d008a0ef404480af078601d43d4814902a200f420180b7005a) (ReplayFast.packedGroup 6 0xf0c47384588163003c09583f514010176302855300160ae40128373016201741ff8403033e017c4c1809d01910176302855309860174005802d010e02f60a09227244a1c248b240b18c2e1854201405d8016009404380bd00160ae404a83730aa6009402e826702c20d840588403033e017c4c180c996460852058c00b05720254012826702c20ed43028553010e130c24980ad024e061a02ec3c3003e5da2019c03300b9028e058818a813b0dcc06c83d70bda1da4a0c408381be013c72985e2803f1cd483d83c32e0e0eec23b8163091647ea005c3990106088c4f280870c0e32a4205801b015a027420c838b035e0324051800b2b2a43f41d9801f02160674bfe91f88017028c04189e50446181c205800b2d9e021c2a982c70866069a051c083081602744f282230c0e06bc65480c90832021c00783490cd2197c328838b00165b3c05680a3097a45c4088909f211a3dc48498fd9037a2fcc08c86912ce5044604382a71f99027600c80838106065420c811107d2106c0df82170d82059404e4111876e082c0df4083874e1cd497b85530c0a0e8c145828700364a440e2811113061da4041809c838b010c74080c903f906560e281ab038e065404e41c7810e0a420e2c087085207cc36091f703fe5ea41ae4195874e11220b5c0870fd24ba4bbf4167a5be2a5a083c087020d05863028087077a05342db94090ade041a0a4c02d010e047689b91bb0e26470206bc00f010e0ae417e82fb050204740a4815104a605341be840101ae544c0b040d7801e01d41e180d70755047601682fd05f60ae430281570802059c1b08087023a05048c58347213d059e0439513038a15bc0b0c0452fb9055e04394af07ea28040e296ad2efd05062f7916b0e0a1c4c8b74121807e4ada08ed043208a1c1481f410180ea0234218810082230a2cbf983a725e5040603c807510c6180423c80c1835a11740d9407980f2009403a80c1075e06b2060c0532c161cd402980752a9201d401280c1044610cc2ff816a818301d402980c1004901e6029807908e600fc0ca4079820201e411186350bfe01d40b5410180f2199c02980752a9101e602981012c16180403a85d70e6a01e43394101ac1618043118075233e11440f4407980a6582c31180750c221a941ae842100f20402034c21d00d1041e1fe807f206d035604382c881a73f2c05fc7131f8902de3899114816745ac7cb915321de024e01a80a704fe131c96240838bce1f4ca9883e30e6d01ee02987a480f318cc05b80b10166009408885ed07e2550a029c053010e020c113808c80a702fc043808300a609840464053845602fc11980870106009421080d307a2095c08e82cd05f60bf4083805300f2024c08181c700f604840b381611f223f8c85d9167014a013417788030fae035427481410a8d041e04384210466047417e83e905f602fc0698257004a0f440418f7d0242059c0d692e902ae041c0b0c70502c244fa083cfe31f22448c0838a9306ae42ea0b0c2b71789055e043802502421b347f18f912176448c08383571505048609082af055a1c4c7d6412182420aac11441219f8e1c347e1411d804a08cc10580d3810e020c04640bf810e020c04680bf004a101c04381ac817f021c05f8233010e009421080d30822049a069c1570216021c0128083023a28a40c8842301a504767be817d023a04820abc0250466021c2088420823b05f408e823d05563bb208ec2ad023904862bd8ee681a7034c0438421046609c411d812105f6042c52b4121804a021c01140d3804a021c069866504b2055a069c233010e108417a802502c208cc043842105ea009409082330106034c03d8233010e1084120802505ea0f9c06982a084831044012423d9e3605f48984233810e020c0ac4229a27a476438691de8107021c1118025035a550430385e50bbe17ac209808283ef1c4438b913c82d749fc0d94165804a06ac206408783ee127c01281ab02ca1b040218b97007e021c1ed94e9013905960b2809d093d059624f802502d60e9c11481f70356107c0b284e5258e06fa0b2c165093d08a60fb849f083e0094441801903e507de24f841f003202740128229093e107c012816b03ee0094212813b03e508a636081fe827749ec09d943081b340cc06c4225af5e5dec004863d044908660ef8a4083cb11545f940c3a956030a0c5d27d0519035e1a193d4810f0a6410c82af010d02ee2368be6812b0254119802d01ae02ec3f48661258e5de4a73873508ee3f9c04c814902a2009400783730166079407a4095846606ac016802501ae003c03a92e9110602549cb90330e5a3b7c0c59769013208a402f825305360eac9f28e24831708cc9cb872d2066025444192e9035606a406b8edf0bda08d41b980b300c64ebc4734063801e1ee40c58062846b00b404c423381ae5dfc96580d71299061e03a81870779035e24f80d7004a107c0b28233019e06fc74081f7074e198482c94e71fcd08ce0b282330049035e965849f004a059411a80d703e508d624f8165004a033c119c4230d8208c604e81ff8c0e07fa114d2750131086e94f827e806f00a401b4217853e085c157821b226907de0fb900a842f085c7ab421f8eb24e2ca9d421da82a08747e582ad1f66010c7e6421d855e0aac8f18043245d07de0fb902528aa417c15783412e69)))) (q (q (ReplayFast.packedGroup 6 0x4a3c216804b0266001a054c02d0016021c05b809580520b3c04a4031805a018c00580871e223be47908f0b02f20b3c0188200813b098c0318087013a3c843898f40813b002c0438029013a43bc05386c7010e002c10d90ee813b098c00580870e26435c054911481330e64035802d0066021c7cb809904c6034a04cc39900d6021c7cb802d1f9639b4019808b003e02fa040c033073201ac045802d0016021c12a83bb044a5dec1a98363059a1c840408f831f963d647cf86ab02660cbc40d827a810300cc035825507760e640458225059a0da41b7808719ba10e4bd780271102018c0408099060a07240f64081805a018c00580871e2202047a2409980660e64035808b04aa089416697af004e2204016800b010e0264748911921de443c00f811501390266053809522d648b4a7d8036812b029cb458201101a05a43e78036811700b4031800b010e44747a38fcd22e248bc05380370f8e139c4f983eb1002401c86e8371246102060bc820080fb002c0439115014e3f12019c3990065017e14a9170806701ac01680330016021c02f80b100fa022c04a8099022a020405e834121ee029c01b87c709ce0fac40090c127a6464205ec0990016021c047901881030934016808b0016021c05e8341203202047e840bd8016021c87b8fed01031aac0408455101d02c6019805f0162199409d40b1805a018c0058087208e44747a391711f9a48bc0bd80a7006e09343e587c70f7e139c35783eb1002401c86e93d32461017e016808700be45c49148713245d017ebe9802d00be022c38980948133018c04380991df1025604390230682449a045c08704d1017e0438095207d00ce031800b010e471c7979101073200b48e08fab014e00cc89b80370f8e139c1f589f31002432402f8ff28067021c01691c12102196c4a6800b22023eac05380631e5e04ec0898661011600ca054c6ab006e4a7cacc405fa38a4f4c02f4037814e00da04ec6a12229026603180871e5e0d047924095810e46ec1a0918a811f029c014883904fd0206054810c80db088c4e2835c80cf018c00580871e220a8c7a2406380c6021c033803b1bce3e5c032802d01a5019e0318067010e3eac7b8834d067e3f347ac88831f3d019e031808f010e3f34033808100d901ae005808700d5019e005808700cd023e0058087031202041e18067804a019c0fd40818016021c130806b83f608d2031c00b00c601ac11a406d801e0f0c39a818f0aa65e8430288a3286207f4391816e80d7018c005808703f5018e01d80632f5e01940168087245e018c01d97af010e45c46f3803b00c65ebc04387132451018e01d8065005a379c005808700c6445488c871321dd018e01d806300cb238400d406384ae021c03190bf1bce459433b80a7045601d4016916b017a194c08b87111fd2457409284fd2b8e153425e846f092a27e48a9406384c2018c1158de7010e0a54012802d00ca0b3c20a806b0e261c5c90d8119065a204c3179003024a2a5a035c2cf052a00b40538087244a1aac9844065852a00b412b8de7010e435c38990da80c7002c043913722020a5401680992382379c02f405d84c222a200dc00b010e08748b580651f2d002e00d805d00c6505c035800b004a021c036406b8036545c031c06300160ae401680870101018e047806300ba115400d80870e6a181403587510f2e1da422c81ca80d7017404781dd00c61cd40058025001e02540b1831703be01aa04ac45515e1023e176805c80c7017422a807517e2017400d800b004a021c031806daf4a0ef489b840f2345018e03185f500ba115400d800b0572021c1e2847b03ca0a4c10c808f2eb61dc45fb876300da1e5c0da80ea811f16a4005802d010e22bc455887910d61d64b2687110e2e45aa031c05d08aa2fd403a8dbf00ba077400d941716b5017600d800b004a01d402e80631aaa545c0614063811e018c02e801b001600b40128087078a17d46c58d390b5202543b988af10f24dacafd861b1b02360c2878442812b1d8ca15938c811f002c15c802d010e1cd4040d22f00db42a432d8fcd22e21c4c3848715245248c490f8941200e55a4052803304565dcc8704063801604d202ec00b004a01d46c4805d071a05c41a9800b057200b40128087077a025408e405f8e2646ea02ec3530016009402e8b4d0036002c15c8025001e021ca0b8d870c0a0534bb4856f08ee041c06a866d069101761a9801b00160ae401280870ab60174a0b873523f208bc0cc95df178204fc0a1405d801600945a6401b80ba002c15c8025010e1cd476e801b00da06a40d580811dbe1fa404e805f06ea0a0417d83f700c607b2040c00b0572009402e8735003601b40438edd06d2437476f917100be03d485483b5045a078a036c0872efe0d840a1401b80ba1cd400580250572021c0b5806d02860ccc862833b003618d4321872d0e561c04146820d05f6055c188406d8016009415c816b077657340438edd035206ac76f806d303a02b41eb406d830a052c0a38189035604fc1c3800b004a003c043807505020bec058808f040601b456e8213090e0204501821f1499017600582b9004a021c02e82fd019213ac06b814d077a12b404a814881af002c01286050572021c27f87950ed20cd49b883bd12990326005802500ba035c17d86050572025405881ed04ce) (q (ReplayFast.packedGroup 6 0x2dac5ba40a9813a026c0528017014f07745bd40a595e6505c1e98d97014a032c6ce40a5802e384204ec09b1b2602740aa8d971a7600b41ca874523e23642050c1df1531027604d8d9703ba2d3a04dc0fd17d1025604a81928133019c0058036812f002c104409583ba0f246df4093804a361a047c02502fe048a046c02521d9022e01283ba810f176c2f580528003000406040818002054a03ec001068901e600080fe8047000401140118002004203ac00101ed01c6000844480db00041a7406b800210da034c00102b5019e00080ec80cb00041f640638002465202fc0010495017600092e280af00048e54053800206ca024c00123cd00ee00091cc804b0004012803b000200940298f5a807700ec1cb404380020414205403b80a60a3a01bc001016900d60009540800b00040024033800202aa018c0011eb500be0008068804f0004bb840038002009c00191df23c61e3c015c0530f45009e0008037004e4724018802b00f22a5a015c001081e44f2013c001227a00ac0008027227a000c8ef802901f61314798402b821e3fd2013c0011f5e046c8ea40038002000c01391d4805300040ac40278e1e44f2001c0010052000c798913d0a1e009c0258031023e00d401d803314b2298420781d703ba472451d8a29295e02848288a9f2196167c2f89487008621cc015802f10d100ce000850f000600a401a803300770004798913d023e00c48cc819702fa2abc5148191279204fc54f96c9156100d600080031e6244f408f8029006200d48cc817d10c628a201ac00100063cc489e811f0052009c018803514b2218c51481cf01fa28ea01ac0010067012c3718263045100a6000805323c5000e000804b0dc6000c01283d10451000e00081590002012c01490cb0006000401d82612f5e4782014c00100961b8c01888170451000e00080291f5e44f401987ff0f9200d47fa8109014a000a01ac001009600ec3718031009e08a4132969e8067000489e82db0cf246640138031041e0bbc8e48ff505f6065c08c8a7a80530004025913d07a21c348ec40038002012c05c8003006a12f4b3691ce804f000489e804b004e3cc40149199049e00ca014c0010096009c798805d0002012c37186650451009e00080271fea44f47d7810902b20b84115804b009209341288237005246648ec90cb0cca1a0413c916d040a000481891c9045612240138ff51f5e029402581f10dc600c40128057050605d402f83630d61017e00091c9006223448bd81ef02661eac3ea80d1037207049ff935080af0004a0281c903aa0702013c0010456015c798913d004e056202bc04b000200c4115803b012e013c04d85bd1d823b0c89e8159008e057402b90cb047200ca02bc2f70d150136000976e80630004018808c8067379c8ec4031800244f401891df0e1e08a48ea804d2ee600ca026c265006500c6000804b0062432c0ac868705f249849708c768097000404640318002023401881271bce00040ac800123b2000489e80311fea4a8c40187d705b201340818faf014a03a406884e9037a472417e819b0f1e478a019c12700630004081913d0066049479881590062015c1c884ab0dde0f3c27e92610cea47648e490cb04a2103c02582d71225015e0008033024a3cc47d78029011a44f408191df0452199426590cb008605f40bb919922da40c2021c23700960b6c1ac403f8bf25bd2019c033006f006c0184033800247540fb91d9227a1c3c8ef945b00ae0232018c00123c500b60008220804f000411b82512196421c8ec401f9c9e362200dc0530f5100660009730801b000419e400b800211e2003c1ad000301ac0008025000e0e1c006801a800f000401286c1000e0f0411880190001001e0038001004a002c043805f2239006e00d806500da0f32003c007010e3f32003c06b0002010c0124001800e021c0008fcd00c63bbc0da806b1f2e007c7d5817d082a2d3200fc087000e000406e812101a50006035800101ba001c031800b010e007c7888f4700ce4b1c79d8f210232024a00fc1130002007c003808726c611c4914871322e1007e115839900020374003800b010e007c96380b30732001c000822b003e4b1c01480dd0016021c013804b012a443c263874f08fa000c88a87cb02421efcb429100804f0e6400380010456007c963800b010e009c05390b3221e09643a7847d00f9009e1cc80010016021c013808f2165009e01483990172001c000822b003e4b1c04381eb04b2009ca9b80712355009e3e687f1000e06d403a817d082a28a40f081f90372170200fc00b010e44748b8808b014e00dc8e387cb0f8e05f420a87bf09ce1abc16a83eb200e1c4c91890dd27a648a2000c0dd00c6021c7a2916b000e002c043811500d600fc5cb8065223248bc963803708e2482c3e587c704561ebc3df84e7003e436c0f58259238248940be847d0001007e02582cf003d001e031800b010e0e6401680810132001c7a2911922d6436c01b82cf046e012c3e587c70f5e139c00fd2dd0421001e04c808100660e64035808b005a002c043809d11025ebcbbd8031004e1c9c003811501523a2c85990d5003e029c50a90d681530e64016806b01020264019809d110200c404597af004e5dec39380070016021c04a80a91d22007a003c00b02da021c877902302d2454c85f9127014e) (ReplayFast.packedGroup 6 0x600081f1000e001411f93f101220004003819f00a618140f8823f000a4fc409b801b01de21ea000c001000a2c9c016806b12ca0fbc0674001800201c493285970032141a002c071005a0014b5980e31da603642cb8013003a1432002c19f026e03dc029860501ca001439a819b00f603b4918401d85fa1bcc00e401980320032009c0e30003067c09b802d141e0002002c013000e067c0f8823f026e02540024013805a008c0fa8013019d008e0cf8137000a001c11f80948033067c0298605000e00e40928084802b16f400140138c72191c36b400b81760bcc6704009805e04040048079006d00260218964800302640058007001200e4000801b0032004c0a3814d00c21cd4042956901d20092009c00b0032003c02291371f560464012887b00ea03a2005c00900fa02c2004c00901160264009800d000e002ca8b4013802a0034000800f000e0264056801301ce03cc1018608802b002400680870002003c0038015028e052c0a6818d030a02640568bd7008e016c00982fb05fe05140128a050076008c013858d0116201439a807b1302025c35640278f3a0e1407a402397ae02bc81992510105004e00680070132004c0358327302d0056058800980120034003800b0131004e01180f10095002e208806480130024006800b00b2041462380448017003404c80ad0012003c0038203008900260048063001a003c003805f0016004c10180ad00cd002e41080250262143c0008007027e002c39a8f2d226a41fc12180d101825b2405f401390420094007805f0262143c0318001000e04fc12487bd01265b24059400990420094006800700120054935802701be004c03380a300b9004e4108025001a037c02c80130012018c0078007066200f4863913500aa468416b80aa804f003402c837b004e00940828820804f003402c837b00c600540048001001e001c028807f004e34bc01e81052341009e1bd808d1e4e44ac8618237020e0372006c12700ad000609b80490096003430080ff001e001c01c8181009e00a40368001004d01b607f84d7025e031c04f4029825a18842dc809e801b04dc02481a301fa00a4006806d018e009a036c037004a042c07c89410e76009a006c0490096001c31a93970cce03fc006405782160092006c0b1001900a63008049009603fc00480290003199c33480008053003c09b80290342002404780490bca18042f5800727de009401b86110102042c17d894100961ae402b879d0055015eab9802a8093001c00584712576002c07f86010ce2000650e80008053068c003806d001604e410381c3005100ee0d88102804b2a8c062802514d9009e02592fb006d00960628025004e2a9401d81dd030628a4024802d159901265798a9f02be0d4c55183952ade56949d1813f01a6000a01dc027154a00ec1ec804915e628a45b58aa280934a1454f403b81fa2b82013caa500764fc4062802703062a9a013c027018900ee064803b022a28a201dc0c9154a03fc5478183152a0324012c0251545009e0878aa0804b03ac01293f102220122012c0eb154200940138aa500761cd4084811700ae029c54f83a115061d14ad28f932e263f6c09f84c1297a2a6a088c1d727e22902075c0cd022101260668a4c8077075c01d96b3148100ee30c811300f6077451496cd022e00ec07596470e6a012208bc3c91549044e089806f004904560ee80fd151d044e0eb8a40822303f4520410f81fa03fc55b8a28821b16e4001402583ba28a200fc025003d04260128166820f009417840bb804a02ea082c0250349040e012862c81ff009443140fb804a06da022c025008903de01281e681eb00940a740ef804a12b2076c0251a0903ae012889881d30094a5d40dd804a11d203fc02500fd03660128fce81af009471d40d5804a4e32069c02528cd03460128c6c8193009454240c5804a2a5a061c0251b0903060128c6a817f009463740bd804a362a05cc0251a7102de0128d82816b00945a640b3804a3622058c025078502ae0128c42815300945f340a7804a0ff2052c0251b1d02860128d8c812300941de40698122000a018c59f286d00be01287a900d200bc8a88030813b00945f383ad15e1026e348831d01de123200ec02911ee00da001c0250006029404d809d17d200745a780a1164e048c05440a1803a2d3c04e81d9153100760528be90136027400e806f15e652bc6cb8cf31b2a0314016859f1b2257ec438884b2b8a364c07280a08007029c04e8d9b0d9a0f2c001802d12c9029e5f480a5813a075c04d8d97003a027405381b9039e365c0528a2c814f074c04e409b804a026c04e80a70156365a053c09b013a0b9404d89ed013a02c46098007047e029a055c86316f6073c07e8c12800b00943d38004814b031c24d409b816600943bd809b0c0233dc431809d016a14d405b80a5019a02ac5bb40b7813a2de40e78c10816b009404d861910c6126c0558be8816703f404dc09d01363662058c1d7013902ae0e7809d804a360204dcd9703be026c0c18ac08137365c0eb80ab013a44e4016815f2f12364c04d8d150aea3802055c0251b2e075c0ee8905090a2bd403a8b73027a2de2054c1dd1b2d027604e8c10814b303c04dc09b17d10276494813d181607740c1801115e9026e04d809d014a02a470a80ab07a60f64a8b8d5a8157))) (q (ReplayFast.packedGroup 5 0x1b8409f953f0125004e00181db0029003600680a1001a000600181d9000600040e78bf4801f0764000400d8056000c0068001001e381400080cd17ee001c09f808917de582c00b8008801f0034000802b000602f405480a5000e04fc91580932c16003a006c00d004202f406a80a9014a000c01680b70d9617ecba78662801b0734001400b800600640e7801f00324fc43a8800302e224845f98beb003a006c003800b026e18040d180130376148c0118bef063a05442d98253178e00c40064023800605c404e86910e3d00860ec8002803f006400181d927e2007c5f9801d000605c400c800b0c0e010c03880070dc2137c0248bef086a0f2c017401f8032073c001401d8d9600649f8800319de00649f8801b0d9a181c3628035019a021c03880070fa2012401f801d0012035c5f6809b178d006e00181d9003302f4008d3f10152004403980b70012001c01a800300321b840e68042803317a43008003039a010c7fe84df0c42010433480270219004600193f10021000e00c800301fe0022001c0190c32000c0ef80fb003600b405b401b8c32000c0ef80fb15e6024c294948710e6494c0269584803302d400d800901fa006200dc1df0006008a00ac00100230744054400f83a20022001c0ff00120004007801100062fbc00a8bf3000e04fcb64850f00490056001800101fe003c0088bef001200e4022803317d65e5c5f9400381fe00240eb8002801b00f40064003800e052c09f800f002203fc0048093009600a405b801f2992080c00a801b0042000a014c007027e012c008809300e203fc0048607006600a4010c50f004100a602384df007610d4061851d0051007e003813f00120084287801f006e011a025c011012603fc0048039008a00cca6480b68047000417940099b7a02cc025804f1b7e008c6a18009009602cc1e480cd17e201bc5798cfb274a36d418d826e8047008c9f88009809602cc004804f83b22d5a004c00917e22bcc6da941707a637040598dbd019636fa025c00100472fc4004c453016500160ec81cf03ba00045f886010726008c0038071027e00240248beb0bf61b2c02580050b5e0c0499a8bf280971b845f795a517e5012602186e10c42138c26f810d073e0104013402380022fd2001c0032aca008a012c1310049011e0948024803b0074012404580d20092021c543004900fe29b8024807b037c012403b81c2009201cc077004900de06d80248003000401240318bbe05ca017c5a3007d00a62f88030804f11bc22d40038952000a011c4a3000500762a080028037119c00140199a5a02d2008c0110049004e001926f0049001600185450049) (q (ReplayFast.packedGroup 1 0x16003800500050006003800100160032004c007001e000a003c00d017a004400980090142000c05e80b907361d1407e80a900e602dc0e68043000e) (ReplayFast.packedGroup 0 0x38003039e0004002800917a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39913 : (runProg 6 (evenMask 217) (s39913,get4 s39913 0) p39913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h29 h56 h58 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R Z7168 u58 58),(R u1 Z3 1)⟩,⟨Z922,Z4648,Z7824,Z922⟩,⟨(R Z1621 u93 93),Z5272,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5794 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z177,Z3774,(R Z7452 u64 64),Z177⟩,⟨Z1071,(R Z4824 u126 126),Z1071,Z1071⟩,⟨Z1858,Z5390,Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z6336,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z352,Z4082,(R Z7596 u64 64),Z352⟩,⟨Z1191,(R Z4935 u126 126),Z1191,Z1191⟩,⟨Z2038,(R (R Z5541 u29 29) u93 93),Z2038,Z2038⟩,⟨(R Z2837 u120 120),Z6788,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z589,Z4384,(R Z7711 u64 64),Z589⟩,⟨Z1410,(R Z5033 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2226 107),(R (R Z5708 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3235 u64 64),(R (R Z6969 u58 58) u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R (R Z7236 u58 58) u88 88),(R u65 Z31 65)⟩,⟨Z983,Z4734,Z7843,Z983⟩,⟨(R (R Z1672 u80 80) u88 88),Z5293,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),(R Z5821 u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z193,Z3866,Z7483,Z193⟩,⟨Z1104,(R (R Z4854 u29 29) u93 93),Z1104,Z1104⟩,⟨Z1884,(R (R Z5420 u29 29) u93 93),Z1884,Z1884⟩,⟨(R Z2677 u120 120),(R Z6474 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z372,(R (R Z4210 u29 29) u93 93),(R Z7637 u88 88),Z372⟩,⟨(R u56 Z1214 56),Z4960,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2060,(R Z5564 u126 126),Z2060,Z2060⟩,⟨Z2893,(R (R Z6828 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4508 u126 126),(R Z7746 u58 58),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1426 26),(R Z5056 u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2244 43),(R (R Z5726 u29 29) u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z6992 u70 70),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R Z7288 u58 58),(R u65 Z70 65)⟩,⟨Z1000,(R (R Z4773 u29 29) u93 93),Z1000,Z1000⟩,⟨Z1756,(R (R Z5329 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z5851 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3982,(R Z7521 u64 64),(R Z272 u14 14)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4874 u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1955,(R (R Z5463 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z6586,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4260,(R (R Z7658 u58 58) u88 88),(R u26 Z469 26)⟩,⟨(R u26 Z1310 26),Z4995,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2088,(R (R Z5657 u29 29) u93 93),Z2088,Z2088⟩,⟨(R u43 Z3005 43),(R Z6877 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z764,(R (R Z4550 u29 29) u93 93),(R Z7765 u64 64),Z764⟩,⟨(R Z1464 u124 124),(R Z5220 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z5746 u29 29) u93 93),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,(R (R Z7026 u64 64) u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z139,Z3715,(R Z7424 u88 88),Z139⟩,⟨Z1029,Z4794,Z1029,Z1029⟩,⟨(R u43 Z1789 43),(R (R Z5367 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6052 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z333,Z4030,(R Z7568 u88 88),Z333⟩,⟨Z1158,Z4897,Z1158,Z1158⟩,⟨(R Z1992 u70 70),(R Z5501 u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6713 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4326 u29 29) u93 93),(R Z7679 u88 88),(R u107 Z547 107)⟩,⟨Z1387,Z5013,Z1387,Z1387⟩,⟨(R Z2178 u58 58),Z5679,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z6936 u70 70),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4596,(R Z7792 u58 58),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1589,(R Z5255 u124 124),Z1589,Z1589⟩,⟨(R u109 Z2322 109),Z5769,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R Z7110 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7189,(R u65 Z19 65)⟩,⟨(R Z933 u90 90),Z4676,(R Z7828 u58 58),(R Z933 u90 90)⟩,⟨Z1626,Z5278,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5799 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z181,Z3828,(R Z7460 u64 64),Z181⟩,⟨Z1091,Z4841,Z1091,Z1091⟩,⟨Z1864,(R Z5395 u126 126),Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z6356 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z4092,(R Z7610 u58 58),Z356⟩,⟨(R Z1195 u88 88),(R (R Z4941 u29 29) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,Z5546,Z2046,Z2046⟩,⟨(R u56 Z2844 56),Z6801,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z605,Z4402,(R Z7725 u58 58),Z605⟩,⟨(R u26 Z1414 26),(R Z5039 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2230 107),(R (R Z5712 u29 29) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3241,(R (R Z6973 u70 70) u88 88),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7247 u64 64),(R u1 Z36 1)⟩,⟨Z988,(R (R Z4740 u29 29) u93 93),(R (R Z7848 u58 58) u64 64),Z988⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z5300 u124 124),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R Z5826 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,(R (R Z7488 u58 58) u64 64),(R u1 Z206 1)⟩,⟨Z1108,Z4859,Z1108,Z1108⟩,⟨Z1888,Z5448,Z1888,Z1888⟩,⟨Z2681,(R (R Z6487 u58 58) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4218,(R Z7643 u88 88),(R (R Z401 u70 70) u80 80)⟩,⟨(R u56 Z1220 56),Z4965,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2064,Z5572,Z2064,Z2064⟩,⟨(R u113 Z2930 113),Z6843,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4518 u29 29) u93 93),(R Z7752 u58 58),(R u78 Z703 78)⟩,⟨Z1430,Z5198,Z1430,Z1430⟩,⟨(R u43 Z2248 43),(R (R Z5731 u29 29) u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z6999 u58 58) u70 70),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R Z7399 u88 88),(R u1 Z89 1)⟩,⟨Z1004,Z4777,Z1004,Z1004⟩,⟨Z1771,(R (R Z5352 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R (R Z5860 u124 124) u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3996,(R Z7530 u64 64),Z309⟩,⟨(R Z1146 u70 70),(R Z4880 u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1964,Z5480,Z1964,Z1964⟩,⟨(R u56 Z2745 56),(R Z6646 u58 58),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4282,(R Z7663 u88 88),(R u78 Z492 78)⟩,⟨(R u26 Z1318 26),(R Z5000 u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2098 u120 120),(R (R Z5662 u29 29) u93 93),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u43 Z3018 43),(R (R Z6889 u70 70) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z775 u80 80),Z4558,Z7772,(R Z775 u80 80)⟩,⟨(R u26 Z1532 26),Z5225,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2306 45),Z5753,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,(R (R Z7032 u58 58) u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z160,Z3722,(R Z7428 u88 88),Z160⟩,⟨(R Z1036 u88 88),Z4801,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u107 Z1827 107),(R (R Z5372 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z6086 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,(R Z4044 u126 126),(R Z7573 u88 88),Z340⟩,⟨Z1163,Z4921,Z1163,Z1163⟩,⟨Z1996,Z5522,Z1996,Z1996⟩,⟨(R u56 Z2796 56),(R Z6723 u70 70),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4340,(R (R Z7683 u58 58) u88 88),(R u107 Z556 107)⟩,⟨Z1391,(R Z5018 u124 124),Z1391,Z1391⟩,⟨Z2201,(R Z5685 u126 126),Z2201,Z2201⟩,⟨(R u109 Z3143 109),(R Z6941 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4612 u124 124),Z7798,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1603,(R (R Z5259 u29 29) u93 93),Z1603,Z1603⟩,⟨(R u109 Z2326 109),Z5774,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R (R Z7117 u64 64) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R Z7201 u64 64),(R u65 Z23 65)⟩,⟨Z959,(R Z4700 u124 124),Z7833,Z959⟩,⟨(R u16 Z1637 16),(R Z5283 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5806,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z185,Z3854,Z7471,Z185⟩,⟨Z1096,(R Z4846 u124 124),Z1096,Z1096⟩,⟨Z1870,Z5403,Z1870,Z1870⟩,⟨(R u56 Z2645 56),(R Z6448 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z363,(R Z4112 u124 124),(R Z7622 u64 64),Z363⟩,⟨(R Z1199 u88 88),Z4947,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,Z5552,Z2050,Z2050⟩,⟨(R u56 Z2852 56),(R Z6817 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4470 u29 29) u93 93),(R Z7731 u64 64),(R Z612 u80 80)⟩,⟨Z1418,(R Z5044 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2235 107),(R (R Z5717 u29 29) u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3252,(R (R Z6978 u70 70) u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7261,(R u1 Z40 1)⟩,⟨Z992,Z4744,(R (R Z7852 u58 58) u64 64),Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5305 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5836 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,Z7497,(R u65 Z237 65)⟩,⟨Z1112,(R Z4865 u124 124),Z1112,Z1112⟩,⟨(R u109 Z1918 109),(R (R Z5454 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),(R Z6532 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4230,(R Z7648 u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1296,Z4974,Z1296,Z1296⟩,⟨(R u56 Z2069 56),(R Z5578 u124 124),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6852,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4530 u29 29) u93 93),Z7756,(R (R u78 Z720 78) u80 80)⟩,⟨Z1444,(R Z5206 u126 126),Z1444,Z1444⟩,⟨(R u43 Z2252 43),(R (R (R Z5736 u29 29) u93 93) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3325,(R (R Z7007 u58 58) u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7411 u88 88),(R u65 Z116 65)⟩,⟨Z1008,(R Z4782 u126 126),Z1008,Z1008⟩,⟨Z1776,Z5357,Z1776,Z1776⟩,⟨Z2522,(R (R Z5872 u124 124) u126 126),Z2522,Z2522⟩⟩,⟨⟨Z321,(R (R Z4007 u29 29) u93 93),Z7541,Z321⟩,⟨Z1150,(R Z4886 u124 124),Z1150,Z1150⟩,⟨Z1970,Z5488,Z1970,Z1970⟩,⟨Z2754,Z6673,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z503 78),Z4294,(R (R Z7671 u58 58) u88 88),(R u78 Z503 78)⟩,⟨(R (R u26 Z1333 26) u58 58),(R (R Z5004 u29 29) u93 93),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5667,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3044 107),(R Z6904 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z784 16),Z4570,(R Z7780 u58 58),(R u16 Z784 16)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5229,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u45 Z2311 45),(R Z5759 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3380,(R Z7052 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,Z3758,(R (R Z7433 u64 64) u88 88),Z164⟩,⟨(R Z1040 u88 88),(R Z4810 u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,(R Z5380 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6130,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z344,Z4056,Z7582,Z344⟩,⟨Z1168,(R (R Z4926 u29 29) u93 93),Z1168,Z1168⟩,⟨Z2020,(R (R Z5532 u29 29) u93 93),Z2020,Z2020⟩,⟨Z2828,(R Z6736 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z565,(R Z4360 u124 124),(R (R (R Z7687 u58 58) u64 64) u88 88),Z565⟩,⟨Z1395,Z5022,Z1395,Z1395⟩,⟨Z2206,(R Z5695 u124 124),Z2206,Z2206⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R Z6945 u64 64) u70 70),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4624,(R Z7811 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1607,(R (R Z5263 u29 29) u93 93),Z1607,Z1607⟩,⟨(R u45 Z2330 45),(R Z5780 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3472,Z7133,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R Z7226 u64 64),(R u65 Z27 65)⟩,⟨Z970,(R (R Z4724 u124 124) u126 126),(R Z7838 u58 58),Z970⟩,⟨Z1652,(R Z5289 u124 124),Z1652,Z1652⟩,⟨Z2435,(R Z5815 u124 124),Z2435,Z2435⟩⟩,⟨⟨Z189,Z3861,(R Z7478 u64 64),Z189⟩,⟨Z1100,(R (R Z4850 u29 29) u93 93),Z1100,Z1100⟩,⟨Z1879,Z5411,Z1879,Z1879⟩,⟨Z2664,(R Z6456 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z367 16),Z4194,(R Z7629 u64 64),(R u16 Z367 16)⟩,⟨(R u56 Z1208 56),Z4954,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2055 56),Z5559,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6824 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4492,Z7737,(R Z616 u80 80)⟩,⟨Z1422,(R Z5049 u126 126),Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R (R (R Z5722 u29 29) u93 93) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3261,(R Z6986 u70 70),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7282 u64 64),(R u65 Z63 65)⟩,⟨Z996,Z4750,Z996,Z996⟩,⟨Z1745,(R Z5312 u126 126),Z1745,Z1745⟩,⟨(R u113 Z2510 113),Z5842,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3884,(R Z7507 u88 88),(R Z268 u14 14)⟩,⟨Z1126,Z4869,Z1126,Z1126⟩,⟨(R u109 Z1936 109),(R (R Z5458 u29 29) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R Z6561 u58 58),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4244 u124 124),(R Z7652 u88 88),(R u65 Z440 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z4991 u29 29) u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2080,(R (R Z5653 u29 29) u93 93),Z2080,Z2080⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6862 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z724,(R (R (R Z4542 u29 29) u93 93) u124 124),(R Z7761 u58 58),Z724⟩,⟨(R Z1460 u90 90),Z5214,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2273 107),(R (R (R Z5741 u29 29) u93 93) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3339,(R (R Z7015 u64 64) u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7419,(R u65 Z126 65)⟩,⟨Z1019,Z4789,Z1019,Z1019⟩,⟨Z1780,Z5362,Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z6023 u58 58),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z329,Z4016,(R Z7562 u58 58),Z329⟩,⟨Z1154,(R Z4891 u124 124),Z1154,Z1154⟩,⟨Z1983,Z5494,Z1983,Z1983⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6694 u58 58),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4312,(R Z7675 u88 88),(R u43 Z522 43)⟩,⟨Z1365,(R (R (R Z5009 u29 29) u93 93) u124 124),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5673,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z6916 u64 64) u70 70),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4582 u126 126),Z7787,(R u16 Z794 16)⟩,⟨Z1579,Z5249,Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z5763,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3412,(R Z7081 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z173,Z3762,Z7447,Z173⟩,⟨(R Z1063 u29 29),(R (R Z4815 u29 29) u93 93),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1849,Z5385,Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6300,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z348,Z4074,Z7591,Z348⟩,⟨Z1187,Z4930,Z1187,Z1187⟩,⟨Z2028,(R (R Z5536 u29 29) u93 93),Z2028,Z2028⟩,⟨Z2833,(R Z6763 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z577 16),Z4374,(R Z7696 u64 64),(R u16 Z577 16)⟩,⟨Z1404,(R Z5027 u126 126),Z1404,Z1404⟩,⟨(R u43 Z2222 43),Z5701,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z6960 u70 70),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z883,(R Z4637 u124 124),(R (R Z7817 u58 58) u64 64),Z883⟩,⟨Z1617,Z5268,Z1617,Z1617⟩,⟨(R u45 Z2335 45),(R Z5788 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3495,(R Z7161 u58 58),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7169 u64 64),(R u1 Z4 1)⟩,⟨(R Z930 u90 90),Z4652,(R Z7825 u58 58),(R Z930 u90 90)⟩,⟨(R Z1622 u93 93),(R Z5274 u124 124),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 Z2360 109),Z5795,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z178,Z3823,Z7456,Z178⟩,⟨Z1072,(R (R Z4838 u29 29) u93 93),Z1072,Z1072⟩,⟨Z1859,Z5391,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z6342 u58 58),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z4084,Z7601,Z353⟩,⟨Z1192,Z4936,Z1192,Z1192⟩,⟨Z2041,Z5542,Z2041,Z2041⟩,⟨(R Z2838 u120 120),(R Z6792 u64 64),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z593,Z4388,Z7718,Z593⟩,⟨Z1411,(R Z5034 u126 126),Z1411,Z1411⟩,⟨(R u107 Z2227 107),(R (R Z5709 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3236 u64 64),(R (R Z6970 u64 64) u70 70),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R (R Z7237 u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z984,Z4735,(R Z7844 u58 58),Z984⟩,⟨(R Z1673 u88 88),(R Z5295 u124 124),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R Z2484 u80 80),Z5822,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z194,Z3868,(R Z7484 u58 58),Z194⟩,⟨Z1105,(R (R (R Z4856 u29 29) u93 93) u124 124),Z1105,Z1105⟩,⟨Z1885,(R Z5428 u124 124),Z1885,Z1885⟩,⟨(R Z2678 u124 124),(R Z6478 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4212 u29 29) u93 93),(R Z7639 u88 88),(R u16 Z373 16)⟩,⟨(R u56 Z1216 56),Z4961,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2061 56),Z5565,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2921 113),(R Z6837 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4512,(R Z7747 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1427 26),Z5194,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2245 43),(R (R Z5727 u29 29) u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z6995 u70 70),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7289 u64 64),(R u65 Z71 65)⟩,⟨Z1001,Z4774,Z1001,Z1001⟩,⟨Z1768,Z5330,Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R Z5854 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3984,Z7523,(R Z273 u14 14)⟩,⟨(R Z1143 u88 88),Z4875,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,Z5476,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6588,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4266,(R (R Z7659 u64 64) u88 88),(R u26 Z475 26)⟩,⟨(R u26 Z1312 26),Z4996,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2090,(R (R Z5658 u29 29) u93 93),Z2090,Z2090⟩,⟨(R u43 Z3007 43),(R Z6879 u58 58),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4552 u29 29) u93 93),(R Z7766 u58 58),(R Z772 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5221,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2298 45),(R (R (R (R Z5750 u29 29) u93 93) u124 124) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R Z7027 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7425 u88 88),Z141⟩,⟨Z1030,(R Z4796 u124 124),Z1030,Z1030⟩,⟨(R u107 Z1815 107),(R (R Z5368 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R (R Z6054 u70 70) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,Z4032,(R Z7569 u88 88),Z334⟩,⟨Z1159,(R (R Z4901 u124 124) u126 126),Z1159,Z1159⟩,⟨(R Z1993 u70 70),(R (R Z5506 u124 124) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2787,(R (R Z6719 u70 70) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4328 u29 29) u93 93),(R (R Z7680 u58 58) u88 88),(R u107 Z548 107)⟩,⟨Z1388,Z5014,Z1388,Z1388⟩,⟨(R Z2179 u58 58),Z5680,(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨Z3105,(R Z6937 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4600,(R Z7793 u64 64),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1590,(R Z5256 u126 126),Z1590,Z1590⟩,⟨(R u109 Z2323 109),(R Z5771 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3439,(R Z7114 u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z7190 u88 88),(R u65 Z20 65)⟩,⟨(R Z934 u90 90),(R Z4684 u124 124),(R Z7829 u64 64),(R Z934 u90 90)⟩,⟨(R u16 Z1628 16),Z5279,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5802,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3829,(R Z7466 u58 58),Z182⟩,⟨(R Z1093 u93 93),Z4842,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1866,Z5396,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6400 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4096,(R Z7611 u64 64),(R u16 Z358 16)⟩,⟨(R Z1196 u88 88),Z4942,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R Z5548 u124 124),Z2047,Z2047⟩,⟨(R u56 Z2846 56),(R Z6805 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z606,Z4404,(R Z7726 u64 64),Z606⟩,⟨(R u26 Z1415 26),(R Z5040 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2232 107),(R (R (R Z5714 u29 29) u93 93) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3242,(R (R Z6974 u70 70) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7253,(R u1 Z37 1)⟩,⟨Z989,Z4741,(R Z7849 u58 58),Z989⟩,⟨(R (R Z1677 u80 80) u88 88),(R Z5301 u126 126),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),(R Z5830 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3876,(R Z7489 u88 88),(R u65 Z231 65)⟩,⟨Z1109,Z4860,Z1109,Z1109⟩,⟨Z1889,(R Z5451 u124 124),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4220,(R Z7644 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u56 Z1221 56),Z4967,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2065 56),(R Z5574 u124 124),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2934 113),Z6844,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4520 u29 29) u93 93),(R Z7753 u64 64),(R u78 Z716 78)⟩,⟨Z1431,Z5199,Z1431,Z1431⟩,⟨(R u43 Z2249 43),(R (R Z5732 u29 29) u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3319,(R (R Z7000 u64 64) u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z7401,(R u1 Z91 1)⟩,⟨Z1005,Z4778,Z1005,Z1005⟩,⟨Z1772,Z5353,Z1772,Z1772⟩,⟨(R u113 Z2519 113),(R Z5861 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z310,Z4001,Z7535,Z310⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4881 u126 126),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1966,Z5481,Z1966,Z1966⟩,⟨(R u56 Z2748 56),(R Z6652 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 Z496 78),Z4284,(R (R Z7665 u58 58) u88 88),(R u78 Z496 78)⟩,⟨(R u26 Z1319 26),Z5001,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2099 u120 120),Z5663,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u107 Z3037 107),(R Z6896 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z776,Z4560,(R Z7774 u58 58),Z776⟩,⟨Z1534,Z5226,Z1534,Z1534⟩,⟨(R u45 Z2307 45),Z5754,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3375,(R (R Z7033 u64 64) u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3733,(R Z7429 u88 88),Z161⟩,⟨(R Z1037 u88 88),(R (R Z4802 u29 29) u93 93),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u107 Z1828 107),Z5376,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R (R Z6094 u58 58) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z341,Z4046,(R Z7574 u88 88),Z341⟩,⟨Z1164,Z4922,Z1164,Z1164⟩,⟨Z2006,Z5524,Z2006,Z2006⟩,⟨(R u56 Z2797 56),(R Z6724 u70 70),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4346,(R (R Z7684 u64 64) u88 88),(R u107 Z557 107)⟩,⟨Z1392,(R Z5019 u126 126),Z1392,Z1392⟩,⟨Z2202,Z5686,Z2202,Z2202⟩,⟨(R u109 Z3145 109),(R Z6942 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4616 u126 126),(R Z7806 u58 58),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,(R (R Z5260 u29 29) u93 93),Z1604,Z1604⟩,⟨(R u109 Z2327 109),(R Z5776 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3467,(R Z7126 u58 58),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R Z7215 u88 88),(R u65 Z24 65)⟩,⟨Z967,(R Z4704 u126 126),Z7834,Z967⟩,⟨(R u16 Z1639 16),Z5284,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5809 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z186,Z3858,(R Z7473 u64 64),Z186⟩,⟨Z1097,(R Z4847 u126 126),Z1097,Z1097⟩,⟨Z1875,(R Z5405 u124 124),Z1875,Z1875⟩,⟨(R u56 Z2646 56),(R Z6450 u88 88),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4114 u126 126),Z7623,(R u16 Z364 16)⟩,⟨Z1204,(R Z4949 u124 124),Z1204,Z1204⟩,⟨Z2051,Z5554,Z2051,Z2051⟩,⟨(R u56 Z2853 56),(R Z6819 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4472 u29 29) u93 93),(R (R Z7732 u58 58) u64 64),(R Z613 u80 80)⟩,⟨Z1419,(R Z5045 u126 126),Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R (R Z5718 u29 29) u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3255,(R (R Z6979 u70 70) u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7263 u58 58),(R u1 Z41 1)⟩,⟨Z993,Z4746,Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5306,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5837 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z7500 u64 64),(R u65 Z239 65)⟩,⟨Z1113,(R Z4866 u126 126),Z1113,Z1113⟩,⟨(R u109 Z1925 109),(R (R Z5455 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z6549,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R Z7649 u88 88),(R u1 Z414 1)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4976 u124 124),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2076,(R Z5579 u126 126),Z2076,Z2076⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6854 u58 58),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4532 u29 29) u93 93),(R Z7757 u58 58),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1445,Z5207,Z1445,Z1445⟩,⟨(R u107 Z2269 107),(R (R Z5737 u29 29) u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,(R (R Z7008 u64 64) u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,Z7412,(R u65 Z117 65)⟩,⟨Z1009,Z4783,Z1009,Z1009⟩,⟨Z1777,Z5358,Z1777,Z1777⟩,⟨(R u49 Z2523 49),Z5972,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z322,(R (R Z4008 u29 29) u93 93),(R Z7545 u64 64),Z322⟩,⟨Z1151,(R Z4887 u126 126),Z1151,Z1151⟩,⟨Z1972,Z5489,Z1972,Z1972⟩,⟨Z2770,Z6677,Z2770,Z2770⟩⟩,⟨⟨(R Z509 u90 90),(R Z4302 u124 124),(R (R Z7672 u64 64) u88 88),(R Z509 u90 90)⟩,⟨Z1360,(R (R Z5005 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5669 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z6905 u70 70) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z785 16),Z4572,(R Z7781 u64 64),(R u16 Z785 16)⟩,⟨Z1572,(R Z5232 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z5760,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3382,(R Z7070 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z166,Z3759,Z7440,Z166⟩,⟨(R Z1041 u88 88),(R Z4811 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1840,Z5382,Z1840,Z1840⟩,⟨Z2574,Z6132,Z2574,Z2574⟩⟩,⟨⟨Z345,Z4062,Z7584,Z345⟩,⟨Z1172,Z4927,Z1172,Z1172⟩,⟨Z2021,(R (R Z5533 u29 29) u93 93),Z2021,Z2021⟩,⟨Z2829,(R Z6747 u64 64),Z2829,Z2829⟩⟩,⟨⟨(R u16 Z570 16),(R Z4364 u126 126),Z7692,(R u16 Z570 16)⟩,⟨Z1397,Z5023,Z1397,Z1397⟩,⟨(R u43 Z2211 43),(R Z5696 u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z6946 u70 70),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4628,(R Z7813 u58 58),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1608,(R (R (R Z5265 u29 29) u93 93) u124 124),Z1608,Z1608⟩,⟨(R u45 Z2331 45),(R Z5781 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R Z7136 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,(R Z7227 u88 88),(R u65 Z28 65)⟩,⟨Z971,(R Z4726 u124 124),(R Z7839 u64 64),Z971⟩,⟨Z1655,(R Z5290 u126 126),Z1655,Z1655⟩,⟨(R Z2456 u64 64),(R Z5816 u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z190,Z3862,Z7479,Z190⟩,⟨Z1101,(R (R Z4851 u29 29) u93 93),Z1101,Z1101⟩,⟨Z1880,(R (R Z5415 u124 124) u126 126),Z1880,Z1880⟩,⟨Z2670,(R Z6458 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u16 Z368 16),Z4196,(R Z7630 u58 58),(R u16 Z368 16)⟩,⟨Z1209,(R (R Z4955 u29 29) u93 93),Z1209,Z1209⟩,⟨Z2056,Z5560,Z2056,Z2056⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6825 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4502 u124 124),(R Z7739 u58 58),(R Z617 u80 80)⟩,⟨Z1423,Z5050,Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R (R Z5723 u29 29) u93 93) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3262,(R Z6988 u70 70),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,Z7283,(R u65 Z64 65)⟩,⟨Z997,Z4768,Z997,Z997⟩,⟨Z1746,(R (R Z5316 u29 29) u93 93),Z1746,Z1746⟩,⟨(R u113 Z2511 113),(R Z5845 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3885,(R Z7508 u88 88),(R Z269 u14 14)⟩,⟨Z1128,Z4870,Z1128,Z1128⟩,⟨Z1939,(R (R Z5459 u29 29) u93 93),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z6562 u58 58),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4246 u126 126),(R Z7655 u88 88),(R u65 Z449 65)⟩,⟨(R Z1306 u93 93),Z4992,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2082,(R (R Z5654 u29 29) u93 93),Z2082,Z2082⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6868 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z727 16),(R (R (R Z4544 u29 29) u93 93) u124 124),(R Z7762 u64 64),(R u16 Z727 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5215,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R (R Z5742 u29 29) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3351,(R Z7018 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R Z7421 u58 58),(R u65 Z127 65)⟩,⟨Z1023,Z4790,Z1023,Z1023⟩,⟨Z1781,(R (R Z5363 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R Z6028 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z330,Z4020,(R Z7563 u64 64),Z330⟩,⟨Z1155,(R Z4892 u126 126),Z1155,Z1155⟩,⟨Z1986,(R Z5496 u124 124),Z1986,Z1986⟩,⟨(R Z2783 u120 120),(R (R Z6709 u58 58) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4314,(R (R Z7676 u58 58) u88 88),(R u43 Z531 43)⟩,⟨Z1371,(R (R (R Z5010 u29 29) u93 93) u126 126),Z1371,Z1371⟩,⟨Z2155,Z5675,Z2155,Z2155⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z6933 u70 70),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4584 u126 126),(R Z7789 u58 58),(R u16 Z795 16)⟩,⟨Z1580,Z5251,Z1580,Z1580⟩,⟨(R u109 Z2316 109),(R Z5765 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3432,(R Z7083 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z174,Z3763,Z7448,Z174⟩,⟨(R Z1064 u29 29),Z4816,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1850,(R Z5387 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6302 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z349,Z4076,Z7592,Z349⟩,⟨Z1188,Z4931,Z1188,Z1188⟩,⟨Z2029,(R (R Z5537 u29 29) u93 93),Z2029,Z2029⟩,⟨(R Z2834 u120 120),Z6779,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z579,Z4376,Z7701,Z579⟩,⟨Z1407,Z5028,Z1407,Z1407⟩,⟨(R u43 Z2223 43),(R (R Z5705 u124 124) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3211,(R Z6961 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u26 Z894 26),(R Z4639 u124 124),Z7818,(R u26 Z894 26)⟩,⟨Z1618,Z5269,Z1618,Z1618⟩,⟨(R u45 Z2337 45),Z5789,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3496,Z7163,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7170 u58 58),(R u1 Z8 1)⟩,⟨(R Z931 u90 90),(R Z4664 u124 124),(R Z7826 u64 64),(R Z931 u90 90)⟩,⟨(R Z1624 u93 93),(R Z5275 u126 126),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5796,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z179,Z3825,Z7457,Z179⟩,⟨(R Z1089 u93 93),Z4839,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1862,Z5392,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z6348 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z4086,(R Z7604 u64 64),Z354⟩,⟨Z1193,Z4938,Z1193,Z1193⟩,⟨Z2043,Z5544,Z2043,Z2043⟩,⟨(R u56 Z2841 56),(R Z6794 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z594,Z4392,Z7720,Z594⟩,⟨Z1412,Z5035,Z1412,Z1412⟩,⟨(R u107 Z2228 107),(R (R Z5710 u29 29) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3238,(R (R Z6971 u70 70) u88 88),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7244,(R u65 Z34 65)⟩,⟨Z985,Z4736,(R Z7845 u64 64),Z985⟩,⟨(R Z1674 u80 80),(R Z5296 u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2485 u80 80),Z5823,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R Z7485 u64 64),(R u1 Z195 1)⟩,⟨Z1106,(R (R (R Z4857 u29 29) u93 93) u126 126),Z1106,Z1106⟩,⟨Z1886,(R (R Z5443 u29 29) u93 93),Z1886,Z1886⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6485 u58 58) u88 88),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z386,Z4214,(R (R Z7641 u58 58) u88 88),Z386⟩,⟨(R u56 Z1217 56),(R Z4963 u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2062,Z5566,Z2062,Z2062⟩,⟨(R u113 Z2924 113),(R Z6838 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4514 u29 29) u93 93),Z7749,(R u109 Z657 109)⟩,⟨(R u26 Z1428 26),Z5196,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2246 43),(R (R (R Z5729 u29 29) u93 93) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z6996 u70 70),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3672,(R Z7291 u64 64),(R Z87 u70 70)⟩,⟨Z1002,Z4775,Z1002,Z1002⟩,⟨Z1769,Z5335,Z1769,Z1769⟩,⟨(R u113 Z2516 113),(R Z5855 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3990,Z7526,Z300⟩,⟨(R (R Z1144 u70 70) u88 88),Z4876,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1959,(R Z5478 u124 124),Z1959,Z1959⟩,⟨Z2734,(R Z6598 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4272 u29 29) u93 93),(R Z7660 u88 88),(R Z481 u14 14)⟩,⟨(R u26 Z1313 26),Z4997,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2093,(R (R (R Z5660 u29 29) u93 93) u124 124),Z2093,Z2093⟩,⟨(R u43 Z3009 43),(R Z6880 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z773 u80 80),Z4554,(R Z7767 u64 64),(R Z773 u80 80)⟩,⟨Z1519,Z5223,Z1519,Z1519⟩,⟨(R u45 Z2299 45),(R (R (R Z5751 u29 29) u93 93) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R (R Z7030 u64 64) u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3718,(R Z7426 u88 88),Z158⟩,⟨Z1031,(R Z4797 u126 126),Z1031,Z1031⟩,⟨(R u107 Z1818 107),(R (R (R Z5370 u29 29) u93 93) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z6058 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z335,(R Z4038 u124 124),(R Z7570 u88 88),Z335⟩,⟨Z1160,(R Z4902 u124 124),Z1160,Z1160⟩,⟨(R Z1994 u70 70),(R Z5507 u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2793 56),(R Z6721 u70 70),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4334,(R (R Z7681 u64 64) u88 88),(R u107 Z551 107)⟩,⟨Z1389,Z5015,Z1389,Z1389⟩,⟨Z2195,Z5682,Z2195,Z2195⟩,⟨(R u45 Z3108 45),(R Z6939 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),Z4602,(R Z7795 u64 64),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1591,Z5257,Z1591,Z1591⟩,⟨(R u109 Z2324 109),(R Z5772 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R Z7115 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7198,(R u65 Z21 65)⟩,⟨Z941,(R Z4688 u126 126),(R Z7831 u64 64),Z941⟩,⟨(R u16 Z1631 16),Z5280,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5804 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z183,Z3830,(R Z7467 u64 64),Z183⟩,⟨(R Z1094 u93 93),Z4843,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1867,(R Z5401 u126 126),Z1867,Z1867⟩,⟨Z2626,(R Z6404 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z359,Z4104,Z7614,Z359⟩,⟨(R Z1197 u88 88),Z4943,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,(R Z5549 u126 126),Z2048,Z2048⟩,⟨(R u56 Z2847 56),(R Z6806 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z607,(R Z4412 u124 124),(R Z7728 u58 58),Z607⟩,⟨(R u26 Z1416 26),Z5041,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2233 107),(R (R (R Z5715 u29 29) u93 93) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3244,(R (R Z6975 u70 70) u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7255 u58 58),(R u1 Z38 1)⟩,⟨Z990,Z4742,(R Z7850 u64 64),Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5302,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z5831,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,Z7490,(R u65 Z232 65)⟩,⟨Z1110,Z4861,Z1110,Z1110⟩,⟨Z1890,(R Z5452 u126 126),Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z6520,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4222,(R Z7646 u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1222,(R (R Z4968 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u56 Z2066 56),(R Z5575 u126 126),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2937 113),(R Z6846 u58 58),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4524 u29 29) u93 93),Z7754,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1432,Z5203,Z1432,Z1432⟩,⟨(R u43 Z2250 43),(R (R Z5733 u29 29) u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3321,(R Z7004 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,Z7406,(R u1 Z100 1)⟩,⟨Z1006,Z4779,Z1006,Z1006⟩,⟨Z1774,Z5354,Z1774,Z1774⟩,⟨(R u113 Z2520 113),(R Z5862 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z315,Z4003,(R Z7537 u58 58),Z315⟩,⟨Z1148,Z4882,Z1148,Z1148⟩,⟨Z1967,(R Z5485 u124 124),Z1967,Z1967⟩,⟨(R u56 Z2749 56),Z6658,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4286,(R (R Z7666 u64 64) u88 88),(R u78 Z498 78)⟩,⟨(R u26 Z1321 26),(R (R Z5002 u29 29) u93 93),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2100 u120 120),Z5664,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3041 107),(R (R Z6900 u64 64) u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z782 16),Z4566,(R Z7775 u64 64),(R u16 Z782 16)⟩,⟨(R u26 Z1537 26),Z5227,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2309 45),Z5756,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3376,(R (R (R Z7036 u58 58) u64 64) u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z162,Z3739,(R Z7430 u88 88),Z162⟩,⟨(R Z1038 u88 88),Z4805,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1833,Z5377,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z342,Z4048,(R (R Z7576 u58 58) u88 88),Z342⟩,⟨Z1166,Z4923,Z1166,Z1166⟩,⟨Z2017,Z5527,Z2017,Z2017⟩,⟨Z2807,(R Z6727 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z558 107),Z4350,(R (R Z7685 u58 58) u88 88),(R u107 Z558 107)⟩,⟨Z1393,Z5020,Z1393,Z1393⟩,⟨Z2203,(R Z5691 u126 126),Z2203,Z2203⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6943 u70 70),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4618,Z7808,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1605,(R (R Z5261 u29 29) u93 93),Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R Z5777 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3470,(R Z7127 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,Z7223,(R u65 Z25 65)⟩,⟨Z968,Z4706,(R Z7836 u64 64),Z968⟩,⟨(R u16 Z1642 16),Z5285,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5810,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z187,Z3859,Z7474,Z187⟩,⟨Z1098,Z4848,Z1098,Z1098⟩,⟨Z1876,Z5407,Z1876,Z1876⟩,⟨(R u56 Z2647 56),(R Z6452 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z365,(R Z4116 u126 126),(R Z7626 u64 64),Z365⟩,⟨(R u56 Z1205 56),(R Z4950 u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2052 56),(R Z5557 u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2856 56),(R Z6820 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z614 u80 80),Z4476,Z7733,(R Z614 u80 80)⟩,⟨Z1420,Z5046,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R (R Z5719 u29 29) u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3258,(R (R (R Z6980 u58 58) u70 70) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7264 u64 64),(R u1 Z42 1)⟩,⟨Z994,(R Z4748 u124 124),Z994,Z994⟩,⟨Z1731,(R (R Z5310 u124 124) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z5840 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3882,(R Z7502 u88 88),(R Z244 u70 70)⟩,⟨Z1114,Z4867,Z1114,Z1114⟩,⟨(R u109 Z1930 109),(R (R Z5456 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z6553,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R (R Z7650 u58 58) u88 88),(R u65 Z434 65)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4977 u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2077,Z5580,Z2077,Z2077⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z6855 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4534 u29 29) u93 93),(R Z7758 u64 64),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1447,Z5210,Z1447,Z1447⟩,⟨(R u107 Z2270 107),(R (R Z5738 u29 29) u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3335,(R Z7011 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,Z7413,(R u65 Z118 65)⟩,⟨Z1017,Z4785,Z1017,Z1017⟩,⟨Z1778,(R Z5360 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z5976,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z323,Z4010,(R Z7551 u64 64),Z323⟩,⟨Z1152,Z4888,Z1152,Z1152⟩,⟨Z1975,(R Z5491 u124 124),Z1975,Z1975⟩,⟨Z2779,(R Z6682 u58 58),Z2779,Z2779⟩⟩,⟨⟨Z512,(R Z4304 u124 124),(R Z7673 u88 88),Z512⟩,⟨Z1361,(R (R Z5006 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5670 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3047 u124 124),(R Z6913 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4578 u124 124),Z7783,(R u16 Z786 16)⟩,⟨Z1577,(R (R Z5247 u29 29) u93 93),Z1577,Z1577⟩,⟨(R u109 Z2313 109),Z5761,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3384,Z7077,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z167,Z3760,(R Z7442 u58 58),Z167⟩,⟨Z1042,Z4812,Z1042,Z1042⟩,⟨Z1841,Z5383,Z1841,Z1841⟩,⟨Z2575,(R Z6232 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z346,Z4064,(R Z7586 u58 58),Z346⟩,⟨Z1185,Z4928,Z1185,Z1185⟩,⟨Z2025,(R (R Z5534 u29 29) u93 93),Z2025,Z2025⟩,⟨Z2831,Z6760,Z2831,Z2831⟩⟩,⟨⟨Z573,Z4366,Z7693,Z573⟩,⟨Z1399,Z5024,Z1399,Z1399⟩,⟨(R u43 Z2212 43),(R Z5699 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3182 u64 64),(R (R Z6947 u70 70) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4630,(R Z7814 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1615,(R (R (R Z5266 u29 29) u93 93) u126 126),Z1615,Z1615⟩,⟨(R u45 Z2332 45),Z5782,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3489,Z7141,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7228 u88 88),(R u65 Z29 65)⟩,⟨Z979,(R Z4728 u124 124),(R Z7841 u64 64),Z979⟩,⟨Z1658,Z5291,Z1658,Z1658⟩,⟨Z2478,Z5818,Z2478,Z2478⟩⟩,⟨⟨Z191,Z3863,(R Z7481 u58 58),Z191⟩,⟨Z1102,(R (R Z4852 u29 29) u93 93),Z1102,Z1102⟩,⟨Z1881,(R Z5417 u126 126),Z1881,Z1881⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6466 u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z369,Z4200,(R (R Z7632 u58 58) u64 64),Z369⟩,⟨(R u56 Z1210 56),Z4958,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2057 56),Z5561,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6826 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z618,(R Z4504 u124 124),(R Z7740 u64 64),Z618⟩,⟨(R u26 Z1424 26),(R (R Z5054 u124 124) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2242,(R (R Z5724 u29 29) u93 93),Z2242,Z2242⟩,⟨Z3263,(R (R Z6990 u58 58) u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R Z7285 u58 58),(R u65 Z65 65)⟩,⟨Z998,Z4769,Z998,Z998⟩,⟨Z1754,(R Z5324 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z5846,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3974,(R (R Z7510 u58 58) u88 88),Z270⟩,⟨Z1130,Z4871,Z1130,Z1130⟩,⟨Z1943,(R (R (R Z5461 u29 29) u93 93) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6566 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,(R Z4248 u126 126),(R Z7656 u88 88),Z455⟩,⟨(R u26 Z1308 26),Z4993,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2084,(R (R Z5655 u29 29) u93 93),Z2084,Z2084⟩,⟨Z2999,Z6874,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4546 u29 29) u93 93) u126 126),Z7763,(R u16 Z732 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5216,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R (R (R Z5744 u29 29) u93 93) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3352,(R (R Z7021 u64 64) u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R Z7422 u64 64),(R u65 Z128 65)⟩,⟨Z1024,Z4791,Z1024,Z1024⟩,⟨Z1782,(R (R Z5364 u29 29) u93 93),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6042 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z4024,(R (R Z7566 u58 58) u64 64),Z331⟩,⟨Z1156,(R Z4895 u124 124),Z1156,Z1156⟩,⟨Z1990,(R Z5497 u126 126),Z1990,Z1990⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6710 u58 58) u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4322,(R (R Z7677 u64 64) u88 88),(R u107 Z542 107)⟩,⟨Z1383,(R (R Z5011 u29 29) u93 93),Z1383,Z1383⟩,⟨(R Z2176 u58 58),(R Z5677 u124 124),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z3076 u58 58),(R (R Z6934 u70 70) u88 88),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u16 Z796 16),Z4586,(R Z7790 u64 64),(R u16 Z796 16)⟩,⟨Z1581,Z5252,Z1581,Z1581⟩,⟨(R u109 Z2317 109),(R Z5766 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,(R Z7095 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z175,Z3765,Z7449,Z175⟩,⟨Z1065,Z4821,Z1065,Z1065⟩,⟨Z1853,(R Z5388 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6304 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z350,(R (R Z4078 u29 29) u93 93),Z7593,Z350⟩,⟨Z1189,Z4932,Z1189,Z1189⟩,⟨Z2032,(R (R (R Z5539 u29 29) u93 93) u124 124),Z2032,Z2032⟩,⟨(R Z2835 u120 120),(R Z6781 u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4378 u29 29) u93 93),(R Z7703 u58 58),(R u16 Z582 16)⟩,⟨Z1408,Z5029,Z1408,Z1408⟩,⟨(R u43 Z2224 43),(R Z5706 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3232 u64 64),(R Z6962 u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z906,(R Z4640 u124 124),Z7819,Z906⟩,⟨(R Z1619 u93 93),Z5270,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2356 109),Z5791,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,Z7164,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R Z7172 u58 58) u64 64),(R u1 Z18 1)⟩,⟨Z932,(R Z4668 u126 126),Z7827,Z932⟩,⟨Z1625,Z5276,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5797,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z180,Z3826,(R Z7459 u58 58),Z180⟩,⟨(R Z1090 u93 93),Z4840,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1863,(R Z5394 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z6354 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4088,Z7608,(R u16 Z355 16)⟩,⟨Z1194,Z4940,Z1194,Z1194⟩,⟨Z2044,Z5545,Z2044,Z2044⟩,⟨(R u56 Z2843 56),Z6796,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z599,Z4400,(R Z7722 u64 64),Z599⟩,⟨Z1413,Z5036,Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R (R Z5711 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3239,(R (R Z6972 u70 70) u88 88),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7246 u58 58),Z35⟩,⟨Z986,Z4739,(R Z7847 u64 64),Z986⟩,⟨(R (R Z1675 u80 80) u88 88),Z5298,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),(R Z5825 u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,(R Z7487 u64 64),(R u1 Z200 1)⟩,⟨Z1107,(R (R Z4858 u29 29) u93 93),Z1107,Z1107⟩,⟨Z1887,Z5447,Z1887,Z1887⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6486 u58 58) u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4216,(R (R Z7642 u64 64) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u56 Z1219 56),(R Z4964 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2063 56),Z5567,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2928 113),Z6840,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4516 u29 29) u93 93),Z7750,(R u109 Z659 109)⟩,⟨(R u26 Z1429 26),(R (R Z5197 u29 29) u93 93),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2247 43),(R (R (R Z5730 u29 29) u93 93) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z6997 u70 70),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R (R Z7292 u58 58) u64 64),Z88⟩,⟨Z1003,Z4776,Z1003,Z1003⟩,⟨Z1770,(R Z5337 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z5856,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z3994,(R Z7529 u58 58),Z308⟩,⟨(R (R Z1145 u70 70) u88 88),Z4878,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1962,(R Z5479 u126 126),Z1962,Z1962⟩,⟨(R u56 Z2736 56),(R Z6628 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4280,(R Z7662 u88 88),(R u78 Z486 78)⟩,⟨(R u26 Z1315 26),(R Z4999 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2096 u120 120),(R (R (R Z5661 u29 29) u93 93) u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u43 Z3015 43),(R (R Z6883 u58 58) u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z774 u80 80),Z4556,(R (R Z7768 u58 58) u64 64),(R Z774 u80 80)⟩,⟨(R u26 Z1530 26),(R (R Z5224 u29 29) u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2300 45),(R (R (R Z5752 u29 29) u93 93) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3372,(R Z7031 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3719,(R Z7427 u88 88),Z159⟩,⟨Z1035,Z4798,Z1035,Z1035⟩,⟨(R u107 Z1819 107),(R (R (R Z5371 u29 29) u93 93) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6062 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z336,(R Z4040 u124 124),(R Z7571 u88 88),Z336⟩,⟨Z1161,(R Z4903 u126 126),Z1161,Z1161⟩,⟨(R Z1995 u70 70),(R (R Z5521 u29 29) u93 93),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2795 56),(R Z6722 u70 70),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4338,(R Z7682 u88 88),(R u107 Z554 107)⟩,⟨Z1390,Z5016,Z1390,Z1390⟩,⟨Z2197,(R Z5684 u124 124),Z2197,Z2197⟩,⟨(R u45 Z3111 45),(R Z6940 u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4604,(R (R Z7796 u58 58) u64 64),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1592,(R (R Z5258 u29 29) u93 93),Z1592,Z1592⟩,⟨(R u109 Z2325 109),Z5773,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R (R Z7116 u58 58) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R Z7200 u58 58),(R u65 Z22 65)⟩,⟨Z958,Z4692,(R (R Z7832 u58 58) u64 64),Z958⟩,⟨(R u16 Z1633 16),(R Z5282 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5805 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z184,Z3831,Z7469,Z184⟩,⟨Z1095,Z4844,Z1095,Z1095⟩,⟨Z1869,Z5402,Z1869,Z1869⟩,⟨Z2628,(R Z6442 u58 58),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z361 16),(R Z4110 u124 124),(R Z7617 u64 64),(R u16 Z361 16)⟩,⟨(R Z1198 u88 88),Z4945,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2049,Z5550,Z2049,Z2049⟩,⟨(R u56 Z2850 56),Z6814,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z611,Z4420,(R Z7729 u64 64),Z611⟩,⟨(R u26 Z1417 26),Z5042,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2234 107),(R (R Z5716 u29 29) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3246,(R (R Z6977 u70 70) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z7256 u64 64),(R u1 Z39 1)⟩,⟨Z991,Z4743,(R (R Z7851 u58 58) u64 64),Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5304 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z5835 u124 124) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,Z7496,(R u65 Z233 65)⟩,⟨Z1111,Z4863,Z1111,Z1111⟩,⟨(R u45 Z1892 45),Z5453,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2699 49),(R Z6526 u58 58),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4224,(R Z7647 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1280 u29 29),Z4973,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u56 Z2068 56),Z5576,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2942,(R Z6847 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4528 u29 29) u93 93),Z7755,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1433,(R Z5205 u124 124),Z1433,Z1433⟩,⟨(R u43 Z2251 43),(R (R (R Z5735 u29 29) u93 93) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3322,(R Z7005 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R Z7410 u64 64),(R u65 Z115 65)⟩,⟨Z1007,(R Z4781 u124 124),Z1007,Z1007⟩,⟨Z1775,Z5356,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R Z5868 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,(R (R Z4006 u29 29) u93 93),(R Z7538 u64 64),Z320⟩,⟨Z1149,Z4884,Z1149,Z1149⟩,⟨Z1969,Z5487,Z1969,Z1969⟩,⟨(R u56 Z2750 56),(R Z6670 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z500,Z4292,(R Z7669 u88 88),Z500⟩,⟨(R u26 Z1324 26),(R (R Z5003 u29 29) u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2101 u120 120),Z5666,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3042 107),(R Z6902 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z783 16),Z4568,Z7778,(R u16 Z783 16)⟩,⟨(R u78 Z1559 78),Z5228,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2310 45),(R Z5758 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3378,(R Z7041 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3756,(R (R Z7432 u58 58) u88 88),Z163⟩,⟨Z1039,Z4806,Z1039,Z1039⟩,⟨Z1837,(R Z5379 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6122 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z4054,(R (R Z7577 u64 64) u88 88),Z343⟩,⟨Z1167,Z4925,Z1167,Z1167⟩,⟨Z2018,(R Z5530 u126 126),Z2018,Z2018⟩,⟨Z2813,(R (R Z6730 u64 64) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z559,(R Z4358 u124 124),(R (R Z7686 u64 64) u88 88),Z559⟩,⟨Z1394,Z5021,Z1394,Z1394⟩,⟨Z2204,Z5693,Z2204,Z2204⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R Z6944 u58 58) u70 70),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4620,(R Z7810 u58 58),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z5262 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨Z3471,Z7132,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7225 u58 58),(R u65 Z26 65)⟩,⟨Z969,(R (R Z4722 u124 124) u126 126),Z7837,Z969⟩,⟨(R Z1647 u64 64),Z5287,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5814 u124 124) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z188,Z3860,(R Z7477 u58 58),Z188⟩,⟨Z1099,(R (R Z4849 u29 29) u93 93),Z1099,Z1099⟩,⟨Z1878,(R Z5410 u126 126),Z1878,Z1878⟩,⟨Z2648,(R Z6454 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z366,Z4120,(R Z7628 u58 58),Z366⟩,⟨Z1207,Z4951,Z1207,Z1207⟩,⟨Z2054,Z5558,Z2054,Z2054⟩,⟨(R u56 Z2859 56),(R Z6821 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z615,Z4480,Z7736,Z615⟩,⟨Z1421,(R Z5048 u124 124),Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R (R Z5720 u29 29) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3260,(R (R (R Z6981 u64 64) u70 70) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7271 u64 64),(R u1 Z45 1)⟩,⟨Z995,(R Z4749 u126 126),Z995,Z995⟩,⟨Z1742,(R Z5311 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z5841 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3883,(R Z7504 u88 88),Z263⟩,⟨Z1115,Z4868,Z1115,Z1115⟩,⟨(R u109 Z1931 109),(R (R Z5457 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z6556,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4242 u124 124),(R (R Z7651 u64 64) u88 88),(R u65 Z437 65)⟩,⟨(R Z1304 u90 90),Z4978,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2079,(R (R Z5584 u124 124) u126 126),Z2079,Z2079⟩,⟨(R (R Z2996 u90 90) u124 124),Z6859,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4536 u29 29) u93 93),Z7759,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1456,(R (R Z5211 u29 29) u93 93),Z1456,Z1456⟩,⟨(R u107 Z2272 107),(R (R (R Z5740 u29 29) u93 93) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3337,(R Z7012 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,Z7414,(R u65 Z125 65)⟩,⟨Z1018,(R (R Z4788 u29 29) u93 93),Z1018,Z1018⟩,⟨Z1779,(R Z5361 u126 126),Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R Z5984 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z328,Z4012,(R Z7560 u64 64),Z328⟩,⟨Z1153,Z4889,Z1153,Z1153⟩,⟨Z1981,Z5493,Z1981,Z1981⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6693 u58 58),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4308 u126 126),(R Z7674 u88 88),(R u43 Z519 43)⟩,⟨Z1362,(R (R Z5007 u29 29) u93 93),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5672,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z6915 u58 58) u70 70),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4580 u124 124),(R Z7786 u64 64),(R u16 Z787 16)⟩,⟨Z1578,Z5248,Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z5762,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3388,(R Z7080 u58 58),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z172,Z3761,(R Z7443 u64 64),Z172⟩,⟨Z1045,Z4814,Z1045,Z1045⟩,⟨Z1847,Z5384,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6296,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z347,Z4068,(R Z7587 u64 64),Z347⟩,⟨Z1186,Z4929,Z1186,Z1186⟩,⟨Z2026,(R (R Z5535 u29 29) u93 93),Z2026,Z2026⟩,⟨Z2832,(R Z6762 u58 58),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z576 16),Z4368,(R Z7695 u58 58),(R u16 Z576 16)⟩,⟨Z1403,(R Z5026 u124 124),Z1403,Z1403⟩,⟨(R u43 Z2213 43),(R Z5700 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3183 u58 58),(R (R Z6959 u70 70) u88 88),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4632,(R Z7815 u58 58),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1616,(R (R Z5267 u29 29) u93 93),Z1616,Z1616⟩,⟨(R u45 Z2334 45),(R (R Z5786 u124 124) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,(R Z7144 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7234 u88 88),(R u65 Z30 65)⟩,⟨Z980,(R Z4732 u126 126),(R (R Z7842 u58 58) u64 64),Z980⟩,⟨Z1664,Z5292,Z1664,Z1664⟩,⟨Z2482,(R Z5820 u124 124),Z2482,Z2482⟩⟩,⟨⟨Z192,Z3864,(R Z7482 u64 64),Z192⟩,⟨Z1103,(R (R Z4853 u29 29) u93 93),Z1103,Z1103⟩,⟨Z1882,Z5419,Z1882,Z1882⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6468 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z370 16),Z4208,(R Z7633 u88 88),(R u16 Z370 16)⟩,⟨(R u56 Z1211 56),Z4959,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2059 56),(R Z5563 u124 124),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z6827 u58 58) u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4506 u126 126),Z7744,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1425 26),(R Z5055 u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2243 43),(R (R Z5725 u29 29) u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3300,(R (R Z6991 u64 64) u70 70),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R Z7286 u64 64),(R u65 Z69 65)⟩,⟨Z999,Z4772,Z999,Z999⟩,⟨Z1755,Z5328,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R Z5850 u124 124) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3976,(R (R Z7511 u64 64) u88 88),(R Z271 u14 14)⟩,⟨Z1139,(R Z4873 u124 124),Z1139,Z1139⟩,⟨Z1950,(R (R (R Z5462 u29 29) u93 93) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z6568 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4250,(R Z7657 u88 88),Z459⟩,⟨(R u26 Z1309 26),Z4994,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2086,(R (R Z5656 u29 29) u93 93),Z2086,Z2086⟩,⟨(R u43 Z3002 43),Z6875,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z750,(R (R (R Z4548 u29 29) u93 93) u126 126),(R Z7764 u58 58),Z750⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5219 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),(R (R (R Z5745 u29 29) u93 93) u126 126),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3353,(R Z7023 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R Z7423 u88 88),(R u65 Z130 65)⟩,⟨Z1025,Z4793,Z1025,Z1025⟩,⟨Z1784,(R (R Z5365 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6044 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z332,Z4028,(R Z7567 u88 88),Z332⟩,⟨Z1157,(R Z4896 u126 126),Z1157,Z1157⟩,⟨(R Z1991 u70 70),Z5498,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2785 u126 126),(R (R Z6712 u58 58) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4324,(R Z7678 u88 88),(R u107 Z545 107)⟩,⟨Z1385,Z5012,Z1385,Z1385⟩,⟨Z2177,(R Z5678 u126 126),Z2177,Z2177⟩,⟨(R Z3077 u64 64),(R Z6935 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4592,Z7791,(R u16 Z797 16)⟩,⟨Z1582,Z5253,Z1582,Z1582⟩,⟨(R u109 Z2321 109),Z5768,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3436,(R Z7107 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z176,Z3773,(R Z7451 u58 58),Z176⟩,⟨(R Z1067 u29 29),(R Z4823 u124 124),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1856,Z5389,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6334,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z351,(R (R Z4080 u29 29) u93 93),(R Z7595 u58 58),Z351⟩,⟨Z1190,(R Z4934 u124 124),Z1190,Z1190⟩,⟨Z2035,(R (R (R Z5540 u29 29) u93 93) u126 126),Z2035,Z2035⟩,⟨(R Z2836 u120 120),Z6786,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4380 u29 29) u93 93),(R Z7704 u64 64),(R u16 Z583 16)⟩,⟨Z1409,Z5031,Z1409,Z1409⟩,⟨(R u43 Z2225 43),(R Z5707 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3234 u64 64),(R Z6967 u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z921,(R Z4644 u126 126),Z7823,Z921⟩,⟨(R Z1620 u93 93),Z5271,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 Z2357 109),(R Z5793 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,(R Z7165 u58 58),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39913 ok39913)
