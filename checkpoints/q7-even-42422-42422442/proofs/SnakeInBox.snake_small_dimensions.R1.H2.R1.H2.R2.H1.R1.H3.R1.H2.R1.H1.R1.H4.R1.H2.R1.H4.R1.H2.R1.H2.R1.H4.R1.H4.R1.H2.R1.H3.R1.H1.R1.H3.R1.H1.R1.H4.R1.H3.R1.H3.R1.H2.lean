import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s37755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 1044938478783889446) (lf 57349)) (node (lf 10671579275) (lf 112161729380380) (lf 10671579275) (lf 10671579275)) (node (lf 106115557187765) (lf 1098994317488193556) (lf 106115557187765) (lf 106115557187765)) (node (lf 843877) (lf 6124958620587021942796) (lf 843877) (lf 843877))) (node (node (lf 22541666230281) (lf 3228003) (lf 9002893911361545863218) (lf 22541666230281)) (node (lf 6912532487) (lf 7084387480700872769566) (lf 6912532487) (lf 6912532487)) (node (lf 125908377215173) (lf 950373881725190182) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047028777) (lf 846767998940528654) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401540) (lf 864790095440904244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812884133) (lf 954865382027067450) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 1098994319904112696) (lf 130306155323595) (lf 130306155323595)) (node (lf 1990771) (lf 8781713109969049321492) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 711652306021744664) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447589) (lf 1004384090159480844) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 7674512142180183867400) (lf 64327135043605) (lf 64327135043605)) (node (lf 208915598835820) (lf 747687701318516772) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1204359) (lf 3178801) (lf 828760191729549360) (lf 1204359)) (node (lf 105014166282391) (lf 900822184887795740) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244511) (lf 122608298491966) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 103364831576076) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 3228021) (lf 8560145035292481929272) (lf 92918464454789)) (node (lf 57728185999399) (lf 94569275064360) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 950373881993625642) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 87970862727188) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892722831) (lf 7526956208386795044880) (lf 13892722831) (lf 13892722831)) (node (lf 16040386703) (lf 9372081002112122585152) (lf 16040386703) (lf 16040386703)) (node (lf 1504246261309030414) (lf 1004417078864248894) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 16980549875) (lf 936839992696242214) (lf 16980549875) (lf 16980549875))) (node (node (lf 117110136316053) (lf 7527028270378879615000) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825623079) (lf 1004417075508805644) (lf 3825623079) (lf 3825623079)) (node (lf 1777863) (lf 6567779555349635563528) (lf 1777863) (lf 1777863)) (node (lf 17114816703) (lf 1044925280483147812) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 107764756545584) (lf 4630618117)) (node (lf 864779649745617040) (lf 954873077803057180) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1144019871287689374) (lf 1004396186398179364) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693637) (lf 103363488645132) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 79171280199696) (lf 1062953978281427006) (lf 1006739467)) (node (lf 128105521160359) (lf 954855486422417448) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 122608297689136) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307497500845) (lf 7674611227969055965204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175837705) (lf 6862900443329807499280) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 1004379691844468744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1712209) (lf 1062965524495695952) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 828760198708920370) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546503) (lf 7822284261949826400280) (lf 10671546503) (lf 10671546503)) (node (lf 11511056563710483300376) (lf 950357387439915022) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510288921) (lf 103363220209672) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 8560118002699601379364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1099008059235991600) (lf 1006706695)) (node (lf 99517413531813) (lf 138546787385372) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559225) (lf 1071972720797663268) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 1071960074803331084) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 116559171977244) (lf 9003056047545201262654) (lf 81000833945388945089052676)) (node (lf 10994736881380117200906) (lf 1144026467081896012) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 950373882530496562) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718415) (lf 7674674278363839266836) (lf 17114718415) (lf 17114718415))) (node (node (lf 114909770817677) (lf 837748701971038224) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987412501) (lf 116011094310920) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 846753704886501384) (lf 5436416017) (lf 5436416017)) (node (lf 1908953) (lf 127555966599272) (lf 1908953) (lf 1908953))) (node (node (lf 101715631349909) (lf 954849988058529820) (lf 101715631349909) (lf 101715631349909)) (node (lf 105016045559987) (lf 950350790772703252) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056347) (lf 882808890184990728) (lf 2056347) (lf 2056347)) (node (lf 3244303) (lf 8781587017975575740452) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 103365501911082) (lf 155655)) (node (lf 837756402512576650) (lf 138550008840220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021037) (lf 122606687879206) (lf 139100906021037) (lf 139100906021037)) (node (lf 876647) (lf 7674485122781442850828) (lf 876647) (lf 876647))) (node (node (lf 79790579942186610048679940) (lf 3342697) (lf 9003056040948131495986) (lf 79790579942186610048679940)) (node (lf 127004935774343) (lf 7822284265248361283614) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 1062965521677123622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608430249) (lf 882783596853985294) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961376916589078724614) (lf 918839888039215168) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1062952877763674276) (lf 7600959383852160712768) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871693) (lf 116011631607876) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 801730904363253796) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 837753097467166744) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 1004393985764278284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 747685508200841224) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980549869) (lf 7231871364596804927524) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1335435) (lf 3162419) (lf 1062947375842476080) (lf 1335435)) (node (lf 8191210140627843104918) (lf 102261024309276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 122609506451536) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 1062937482385784844) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111941) (lf 3187075) (lf 9002893914660080746552) (lf 110512261111941)) (node (lf 57727649128485) (lf 7527136365566029725736) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 1062965521945559082) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 882793497827508244) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 94567663894544) (lf 10671480967) (lf 10671480967)) (node (lf 130853293572238) (lf 1135017065582428232) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405666967755) (lf 1062972120357503038) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664576181) (lf 828755800662409258) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087250813074) (lf 810742501127651352) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544570589206) (lf 1071979316256817164) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2023635) (lf 7674584199774221926408) (lf 2023635) (lf 2023635)) (node (lf 140204578889919) (lf 6789203550022498926628) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 130854501072944) (lf 9463472261)) (node (lf 352291) (lf 927853678659469340) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 950360687451242532) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 1062926485121531916) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 107212585041944) (lf 1044942878306795588) (lf 10403029131)) (node (lf 128104447385737) (lf 837768498280611892) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 127557509644336) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 103364025516052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389073414974177288) (lf 711647912404434960) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213598867) (lf 122606285029384) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465225) (lf 1062977070374420584) (lf 5436465225) (lf 5436465225)) (node (lf 2089207) (lf 1098976176351641650) (lf 2089207) (lf 2089207))) (node (node (lf 10330428896601853558792) (lf 918817893310365720) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973658265) (lf 950363984509779982) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564368537) (lf 1044909887320358920) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 855787294299766820) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 7674674294856513683506) (lf 9597689991)) (node (lf 125906229469349) (lf 7084306415907579953182) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 950352991003951142) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474236461060) (lf 138549404860444) (lf 8707908152260916215888) (lf 9887797112474236461060)) (node (lf 102815948431499) (lf 7084387492795500675124) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772262603) (lf 1098994319501459506) (lf 15772262603) (lf 15772262603)) (node (lf 7449976881) (lf 855787293226024980) (lf 7449976881) (lf 7449976881))) (node (node (lf 936836693155233932) (lf 7600923328666862616592) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987297813) (lf 950367282642059272) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858284177) (lf 8707493781512778776584) (lf 114912858284177) (lf 114912858284177)) (node (lf 1108019664322756792) (lf 936853186835775550) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 119309428007061) (lf 94569274605596) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399648939) (lf 950357387842568212) (lf 103916399648939) (lf 103916399648939)) (node (lf 1024097) (lf 1071960074534895624) (lf 1024097) (lf 1024097)) (node (lf 3522833) (lf 828753594659766310) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 9002839863767970807850) (lf 548883)) (node (lf 157232243326990) (lf 900818886352863260) (lf 157232243326990) (lf 157232243326990)) (node (lf 864795044787683500) (lf 14966587440) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 942147) (lf 6567707499954620760076) (lf 942147) (lf 942147))) (node (node (lf 79791760605869320014209028) (lf 3342701) (lf 855787295641944120) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 900806793335734302) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 122606955397162) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638012073) (lf 936852086116188174) (lf 15638012073) (lf 15638012073))) (node (node (lf 9961593097067773902854) (lf 116561319559252) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819194023) (lf 918839883542921280) (lf 12819194023) (lf 12819194023)) (node (lf 130305886822541) (lf 127557510332520) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 882795697656070180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 927825091356753944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 950357387305697292) (lf 134702322458773) (lf 134702322458773)) (node (lf 729159) (lf 103364831543304) (lf 729159) (lf 729159)) (node (lf 1139548161054703804) (lf 6567806592340562624548) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 855785088431358000) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 918839882200645660) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 129757338665068) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 7231862344203410636812) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 3359103) (lf 8707908139066776682552) (lf 110512261243017)) (node (lf 31339370061833) (lf 9371810772940340330536) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 1098994318964588586) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 6567779561946705330196) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 900799095143366672) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 1135019264605683788) (lf 4362477609) (lf 4362477609)) (node (lf 113813078204559) (lf 1099000917376532542) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 12617777200) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 7084360455804573614104) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 116009215311886) (lf 3825639465) (lf 3825639465)) (node (lf 1826967) (lf 6567788562548890320904) (lf 1826967) (lf 1826967)) (node (lf 2072769) (lf 7674647265562168016932) (lf 2072769) (lf 2072769)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1044942872669356080) (lf 10000375941)) (node (lf 1400995) (lf 1144026463994478620) (lf 1400995) (lf 1400995)) (node (lf 175926222979120) (lf 950363985986175012) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241445) (lf 9002812825677532119052) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 11544059932) (lf 1062963873886077008) (lf 11476787339)) (node (lf 1044928033423917192) (lf 98967590010932) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 134154579509296) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1098959680723877908) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 7600815242275805528080) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 1004393985495842824) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395977) (lf 1071986467847127148) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 936849888300892216) (lf 2023669) (lf 2023669))) (node (node (lf 10330573028832560971784) (lf 1134990677303361560) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 1044957718626762766) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 8560090965708674318344) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 1071960076413943844) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 855787295239290930) (lf 10134610055)) (node (lf 125905692565637) (lf 9371702681051725103134) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 950357389050527782) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 103364831592462) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 864780749256523806) (lf 8781713156148537688168) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 7822338320538517733428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 950363987328352312) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315726417) (lf 8560145015501272629268) (lf 7315726417) (lf 7315726417))) (node (node (lf 3422724115) (lf 7527172381168909221904) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 1044957718224109576) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912791167120) (lf 639585917098639368) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980598971) (lf 1062963872007028816) (lf 16980598971) (lf 16980598971))) (node (node (lf 119309428007049) (lf 954855485616750620) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911211163) (lf 950363984912433172) (lf 105015911211163) (lf 105015911211163)) (node (lf 696349) (lf 8707800026287440527368) (lf 696349) (lf 696349)) (node (lf 3473689) (lf 1062940778772693030) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 7674701312056231444522) (lf 1204357)) (node (lf 88521357615255) (lf 98962489376796) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135011022429913260) (lf 122607895838776) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1990885) (lf 9002677717688710758412) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325703) (lf 3457393) (lf 1062952878501363768) (lf 92919001325703)) (node (lf 31339370061863) (lf 1134993975838244894) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 122608164356138) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 8781587005880947834894) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 139651063988320) (lf 9731956871) (lf 9731956871)) (node (lf 16040583339) (lf 954868680561950784) (lf 16040583339) (lf 16040583339)) (node (lf 1062962225558880396) (lf 130856045215854) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724936101522781798452) (lf 1071946882005975076) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108257235091) (lf 1143997876691763224) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 122608164110348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 974871) (lf 1062937482117349384) (lf 974871) (lf 974871)) (node (lf 210015244632126) (lf 801730896981262372) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 1062950674377408560) (lf 2483101701)) (node (lf 864779649745617040) (lf 1135012667535654940) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12819325087) (lf 134155385176180) (lf 12819325087) (lf 12819325087)) (node (lf 7852597349) (lf 9002749775282748817420) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3473791) (lf 9003074058645175894072) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 918826689403387944) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 122607894986800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127639725) (lf 7674584206371291693076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898509) (lf 79171279880208) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1144027563506270286) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 1071972722945146948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664461525) (lf 127554087092272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893331) (lf 7084387477402337886232) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 950350790370050062) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 8560036922513145774088) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3195139) (lf 9002812838871671652388) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 1071971067906097200) (lf 13221666949)) (node (lf 10773348927599102173218) (lf 1144027563506122780) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115691389089) (lf 1044951123033391140) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443547845) (lf 882808890453426188) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 102265520603164) (lf 1071984267280367720) (lf 7453250302387237781643)) (node (lf 58827831861259) (lf 105564659777600) (lf 58827831861259) (lf 58827831861259)) (node (lf 128107668906121) (lf 122608164421682) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943823) (lf 8707664924895688933396) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059465) (lf 918828891647868944) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 122604673695752) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 5239505895649074839560) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007273) (lf 1098979474886524984) (lf 2007273) (lf 2007273))) (node (node (lf 88520954929289) (lf 810734797835190300) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115755) (lf 1071979316391034894) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 7674674271766769500168) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 7674728330355460833316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1098981675117740082) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 94568603975710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 122608164323366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 6567779558648170446862) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 112161730093132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059277) (lf 7600923351756606799930) (lf 103915460059277) (lf 103915460059277)) (node (lf 7315529805) (lf 1044951124375568440) (lf 7315529805) (lf 7315529805)) (node (lf 1657385143260479568) (lf 9002947938064399990804) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12013723795) (lf 927820694518611984) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460787) (lf 1098994316682887176) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990867) (lf 8781289765007005958152) (lf 1990867) (lf 1990867)) (node (lf 16846315707) (lf 1071984265401319528) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 98967589650460) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150620029082) (lf 1044957719029415956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 9003056017858387312648) (lf 1827023) (lf 1827023)) (node (lf 3473695) (lf 846777896155938854) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 1062952877293404198) (lf 90117)) (node (lf 12550660251) (lf 113261241024540) (lf 12550660251) (lf 12550660251)) (node (lf 106115557187757) (lf 116009483894820) (lf 106115557187757) (lf 106115557187757)) (node (lf 876645) (lf 639588116121894924) (lf 876645) (lf 876645))) (node (node (lf 40133852274697) (lf 3309923) (lf 9002947954557074407474) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 837756398552432670) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 1004417077253636134) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282128667113555558440) (lf 7231871352502177021966) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 98966986031156) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 1135009369001033786) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1099000916973879352) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679219) (lf 9003074038853966594068) (lf 7852679219) (lf 7852679219))) (node (node (lf 46730922074131) (lf 756688302966538264) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916265447573) (lf 116009215295500) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 8707529810309797806088) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980599029) (lf 6567788577942053109796) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1335431) (lf 3211569) (lf 103366038798384) (lf 1335431)) (node (lf 105014166282383) (lf 918836583665713180) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956091) (lf 116011631378500) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 855771899526365196) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 3277173) (lf 8707718987882426777656) (lf 110510650499205)) (node (lf 57727112241161) (lf 810740298346299432) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 1004417077522071594) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 801728704534691860) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 684626314640162832) (lf 10671480971) (lf 10671480971)) (node (lf 16040583311) (lf 7600977402648716738632) (lf 16040583311) (lf 16040583311)) (node (lf 1504262754050629646) (lf 1044951124778221630) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 16443662549) (lf 1044926383753330726) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283269) (lf 7822176175558769311768) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228325415) (lf 1044951121422778380) (lf 4228325415) (lf 4228325415)) (node (lf 2023641) (lf 6789140484234552836104) (lf 2023641) (lf 2023641)) (node (lf 17114783983) (lf 1062939679261065252) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 114361826410544) (lf 2483200005)) (node (lf 105563922038928) (lf 109957605818396) (lf 105563922038928) (lf 105563922038928)) (node (lf 1581121) (lf 122606552743972) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 855760899175481356) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 89620398440472) (lf 1071961177536184382) (lf 2885787659)) (node (lf 128104447402121) (lf 9371900844932887904296) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 116011630624816) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127393965) (lf 9002776801278559600660) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 7084261372214724771856) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816485367955) (lf 1004380791356112904) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 1062972121565462608) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 103366039699506) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 864774697781821464) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288703145) (lf 950360685974847502) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973286937) (lf 855758700152225800) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 8707691955289546227748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 846777896961245234) (lf 2617319431)) (node (lf 95119098552453) (lf 139646433230876) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559201) (lf 1071979317867429924) (lf 12953559201) (lf 12953559201)) (node (lf 7449944167) (lf 8707745985290935238668) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797105876965343236) (lf 116561319460892) (lf 9003074061943710777406) (lf 9887797105876965343236)) (node (lf 12550774955) (lf 116559776055380) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769480) (lf 1044951123972915250) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983758) (lf 8707691946493453205524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817673) (lf 9371783738148436525072) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339638464533) (lf 122608164077576) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 7010393326728413020168) (lf 6510223377) (lf 6510223377)) (node (lf 1908921) (lf 129754989854828) (lf 1908921) (lf 1908921))) (node (node (lf 119307817394325) (lf 86867861291036) (lf 119307817394325) (lf 119307817394325)) (node (lf 105016045559979) (lf 950352989795991572) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126021966727823514) (lf 936852085713534984) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3293455) (lf 9002947946860493013028) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 6789203553321033809962) (lf 548871)) (node (lf 1946329101) (lf 139649520484380) (lf 1946329101) (lf 1946329101)) (node (lf 106115557138605) (lf 116009886548010) (lf 106115557138605) (lf 106115557138605)) (node (lf 843843) (lf 8781289767206029213708) (lf 843843) (lf 843843))) (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 8781713126461723738162) (lf 79791760605864921497911300)) (node (lf 15503515783) (lf 864777996316704798) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 1071972720931880998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 936826793187737614) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593089371192508422) (lf 105564055797824) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1062944631225090188) (lf 900825485033406528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 122608701374532) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846348531) (lf 828752502127525924) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 864774695634042904) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 950352989259120652) (lf 103915996881045) (lf 103915996881045)) (node (lf 972894631594852500) (lf 87970057420808) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980549821) (lf 7674593222366639472676) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597579) (lf 3195187) (lf 1071954575231434800) (lf 1597579)) (node (lf 8191210140627843104910) (lf 1135009369000722460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 127557510103144) (lf 4228341791) (lf 4228341791)) (node (lf 1925283) (lf 6125057699778824273932) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 3219847) (lf 8560226100085774745656) (lf 92919001391241)) (node (lf 31338833158153) (lf 7822284270745919422504) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 1062972119015325738) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 1044923084413141012) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 810727101253779472) (lf 113810124955783) (lf 113810124955783)) (node (lf 130854635782286) (lf 1144024264971386952) (lf 130854635782286) (lf 130854635782286)) (node (lf 131405666967751) (lf 1071972722542493758) (lf 131405666967751) (lf 131405666967751)) (node (lf 134706483601589) (lf 103365502828586) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822230218758660702340) (lf 918828892184739864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544167936022) (lf 1098994316951322636) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1728663) (lf 8560027915313891016712) (lf 1728663) (lf 1728663)) (node (lf 9408965512754617893054) (lf 846774597486788644) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 936853181466918960) (lf 10000343173)) (node (lf 417827) (lf 954875276826345500) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 1004403882979688484) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 1071933684510490636) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 89620801110044) (lf 1062957276816310340) (lf 11476770955)) (node (lf 128105521160329) (lf 864790096044884020) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 127558314950704) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930401964) (lf 1044916484390125588) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035389090457605750796) (lf 9371657637358869921808) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 837768498751226002) (lf 950349690455752712) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510223439) (lf 1071984268823871592) (lf 6510223439) (lf 6510223439)) (node (lf 2023655) (lf 103366442352696) (lf 2023655) (lf 2023655))) (node (node (lf 10330573011789929414664) (lf 927825092565123096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416622761) (lf 1004407180038225934) (lf 12416622761) (lf 12416622761)) (node (lf 1777865) (lf 1071931485487235080) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 936852087592583204) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 8560118010396182773810) (lf 10134560903)) (node (lf 125905424130181) (lf 7527028273677414498334) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 1004396186532397094) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 9003074034455920082956) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 138551552344092) (lf 8781695128555888640080) (lf 95117487743115)) (node (lf 129205167038635) (lf 837768493180338228) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980235) (lf 1099000916571226162) (lf 13758980235) (lf 13758980235)) (node (lf 7449944145) (lf 936852086518841364) (lf 7449944145) (lf 7449944145))) (node (node (lf 936836693155233928) (lf 864770299735310352) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363446580124630417428) (lf 950373879711924232) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 114912724066449) (lf 720654014831771656) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114833147) (lf 1044942876427747396) (lf 17114833147) (lf 17114833147))) (node (node (lf 101715631349897) (lf 864783491727163420) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399648923) (lf 950360686377500692) (lf 103916399648923) (lf 103916399648923)) (node (lf 794653) (lf 7674701293364533772296) (lf 794653) (lf 794653)) (node (lf 3227925) (lf 103365233475622) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 936852087995236394) (lf 77978150488493595035746308)) (node (lf 157234323775510) (lf 918833285130780700) (lf 157234323775510) (lf 157234323775510)) (node (lf 9298023808194401697964) (lf 116010423418930) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 106994141370981130044981282) (lf 6789068428839538032652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432583) (lf 3285391) (lf 882808893406216248) (lf 84122371432583)) (node (lf 31338833174565) (lf 918821191845249054) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 950357389318963242) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 1044938477173276686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 138549404860512) (lf 87420906365067) (lf 87420906365067)) (node (lf 11476983951) (lf 9371864829330008408128) (lf 11476983951) (lf 11476983951)) (node (lf 1062963875027697860) (lf 127558315638888) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007157) (lf 936838893184614436) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 954846689523630104) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6936804533563976614036) (lf 950360685840629772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 974937) (lf 855771899257929736) (lf 974937) (lf 974937)) (node (lf 2089087) (lf 6789167521225479897124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3408183) (lf 882806686598234160) (lf 1089541)) (node (lf 106113677910169) (lf 927847081589604380) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 130856044986478) (lf 12953575611) (lf 12953575611)) (node (lf 8929278100447367282850) (lf 7674584201973245181964) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 8781695115361749106744) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 7527172394363048755240) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 1099000916034355242) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501005) (lf 6789140490831622602772) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 918813493921284112) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 1144026463994642508) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 1044951125180874820) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443547861) (lf 104464342564912) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 7379508360984463310872) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 122606285078542) (lf 3825639449) (lf 3825639449)) (node (lf 2023623) (lf 6789149491433807593480) (lf 2023623) (lf 2023623)) (node (lf 17047716032) (lf 8560090981101837107236) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 1062957271447273520) (lf 11074117765)) (node (lf 1466531) (lf 954876376337989660) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 1004407181514620964) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443613413) (lf 846777894411108364) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 13087637532) (lf 1071971073140834384) (lf 13624270987)) (node (lf 1044936279962468488) (lf 918836590108311610) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668971721) (lf 950360688390766642) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735119) (lf 6789203541226405904404) (lf 8523735119) (lf 8523735119))) (node (node (lf 88520417992845) (lf 756683908678221840) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089973376418857106) (lf 950352988990685192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436448841) (lf 1099008065611399276) (lf 5436448841) (lf 5436448841)) (node (lf 2023657) (lf 1044936279357980728) (lf 2023657) (lf 2023657))) (node (node (lf 88520954929301) (lf 1143997876692320280) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416524441) (lf 1062965520066510862) (lf 12416524441) (lf 12416524441)) (node (lf 2056415) (lf 8707664918298619166728) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 1098981674178215972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 936852088532107314) (lf 11208351879)) (node (lf 125906229436549) (lf 810742501530304542) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 950360687585460262) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 936836692953399310) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 918841537642201128) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460059301) (lf 954862083492184116) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1004407182856798264) (lf 1679437) (lf 1679437)) (node (lf 7315726385) (lf 8707745989688981749780) (lf 7315726385) (lf 7315726385))) (node (node (lf 10134659219) (lf 900799096754339856) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 1062965519663857672) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912656949392) (lf 846754804398145544) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114816755) (lf 1071971071261786192) (lf 17114816755) (lf 17114816755))) (node (node (lf 6789122479188201341064) (lf 92365419511836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610987) (lf 1004407180440879124) (lf 138001528610987) (lf 138001528610987)) (node (lf 1024077) (lf 8781587002582412951560) (lf 1024077) (lf 1024077)) (node (lf 3391773) (lf 6789203551122010554406) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 8707800044979138199594) (lf 1335429)) (node (lf 88521357615247) (lf 1135006070465789980) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135012671898681516) (lf 14161510560) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 738678309214519308) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370119) (lf 3482023) (lf 1071960077756121144) (lf 110511187370119)) (node (lf 26940786663433) (lf 1144001175227203614) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 950363986388828202) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 8781695092272004923406) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431687) (lf 684626310076760080) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040419471) (lf 9371900858127027437632) (lf 16040419471) (lf 16040419471)) (node (lf 1062963875027648652) (lf 130856850522222) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13724904574675183108148) (lf 1098968479770247204) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 711652310450946072) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 950363984375562252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1540295949652901910) (lf 1098966279136378888) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 1720444884563640382) (lf 828752495148138532) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630585349) (lf 3227961) (lf 1071957873766367280) (lf 4630585349)) (node (lf 88521290481808) (lf 1144019866924613660) (lf 88521290481808) (lf 88521290481808)) (node (lf 17114325179) (lf 950350791846445092) (lf 17114325179) (lf 17114325179)) (node (lf 7047258181) (lf 846767998806310924) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3506559) (lf 882809993186279486) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 9371864816135868874792) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 14161510448) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 9002749779680795328532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854089) (lf 1134986279256293392) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959857203) (lf 1135023662652194900) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297806) (lf 1098994320709419076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664461493) (lf 129753110380592) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671562903) (lf 7822257240352062128152) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542185) (lf 1004393985898496014) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 9002758780282980319240) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 846777896021721124) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 1062977062656868400) (lf 13221798021)) (node (lf 10773348921001831055364) (lf 116554675683356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575609) (lf 1044957720103157796) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 936852085981970444) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 107214866432028) (lf 1071986466303623276) (lf 1155085)) (node (lf 1342104577679573002) (lf 918844286689706056) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8560262142083443769540) (lf 950363986925699122) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773452495) (lf 9002812830075578630164) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114909770817679) (lf 6862999522521609830416) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864371) (lf 950357387037261832) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448785) (lf 720652915320127496) (lf 5436448785) (lf 5436448785)) (node (lf 2007257) (lf 104466222415934) (lf 2007257) (lf 2007257))) (node (node (lf 101715631349911) (lf 837756396002066460) (lf 101715631349911) (lf 101715631349911)) (node (lf 1414164371814629418) (lf 116009215361044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1728667) (lf 8560117987306438590472) (lf 1728667) (lf 1728667)) (node (lf 3326221) (lf 8560172045895129923620) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8560145031993947045938) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 1144008873956327454) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 950363986120392742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 7231862345302922264590) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 112161729380419) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884139) (lf 7822284280641524072506) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162573) (lf 1044957721445335096) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385143260282928) (lf 8707908119275567382548) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013756563) (lf 954842292282884112) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1099000913752653832) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 6567707497755597504520) (lf 1728659) (lf 1728659)) (node (lf 16846250171) (lf 1099005863165591656) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576584) (lf 102266124582940) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227824150619963546) (lf 1062965520469164052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089183) (lf 9003074032256896827400) (lf 2089183) (lf 2089183)) (node (lf 3490079) (lf 7674674288259443916838) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 8560226090190170095654) (lf 155653)) (node (lf 12550627475) (lf 116559775957020) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665325) (lf 122606553661476) (lf 103916399665325) (lf 103916399665325)) (node (lf 942181) (lf 846754804666581004) (lf 942181) (lf 942181))) (node (node (lf 40134926016521) (lf 3342691) (lf 8707908135768241799218) (lf 40134926016521)) (node (lf 11342766215) (lf 9371783745845017919518) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 1044951123167608870) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 103363622862862) (lf 15638257865) (lf 15638257865))) (node (node (lf 17043571204103) (lf 864793393975787578) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304812884109) (lf 1144016568389992506) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 116011228954686) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 747687708834709540) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496389) (lf 94568200765464) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702859493557) (lf 122606285062156) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307415701) (lf 9002677715489687502856) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980599021) (lf 6789149506826970382372) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597575) (lf 3244337) (lf 855781789896425520) (lf 1597575)) (node (lf 105014032031887) (lf 927843783054671900) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 122608701145156) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 936836692819181580) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325701) (lf 3252619) (lf 9002866893062316474424) (lf 92919001325701)) (node (lf 31339370061861) (lf 7084387486198430908456) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 1044951123436044330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 828750302298963988) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 711647907975233552) (lf 113810124955787) (lf 113810124955787)) (node (lf 104465014505614) (lf 918844281589432392) (lf 104465014505614) (lf 104465014505614)) (node (lf 12322920481182758518798) (lf 1044957721847988286) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16443662517) (lf 1062940782262845478) (lf 16443662517) (lf 16443662517))) (node (node (lf 810731505810817156) (lf 756688306724732952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228276263) (lf 1044957718492545036) (lf 4228276263) (lf 4228276263)) (node (lf 1777815) (lf 846766899026231304) (lf 1777815) (lf 1777815)) (node (lf 17114783935) (lf 1071946878650023972) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 127555966140464) (lf 4630683653)) (node (lf 303139) (lf 1135017065582231580) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 950357388916310052) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 882782497342357516) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 864780748853870616) (lf 1098982775300456510) (lf 2885804043)) (node (lf 101716168319113) (lf 1134999473396383784) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 116012436029488) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598604) (lf 801722100888240148) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44533509398541) (lf 7379409277394614468624) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213615283) (lf 950340894362599432) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465229) (lf 1071972723750453328) (lf 5436465229) (lf 5436465229)) (node (lf 1040503) (lf 936846589766008882) (lf 1040503) (lf 1040503))) (node (node (lf 1253401) (lf 9371810764144247308312) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 116011094360078) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368585) (lf 882780298319101960) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 8781478931584518651940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 7010591508201761865778) (lf 2617368583)) (node (lf 125905692598437) (lf 1144052852273938460) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526433) (lf 1098994318561935396) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 8781587004781436207116) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474236461066) (lf 10939531292) (lf 8781587035567761784900) (lf 9887797112474236461066)) (node (lf 11611234443) (lf 138550008840288) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 1062965522482430002) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976937) (lf 8781478922788425629716) (lf 7449976937) (lf 7449976937))) (node (node (lf 720655664502898824) (lf 7379562399781945344016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864357) (lf 950363984107126792) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858317001) (lf 7231754255613330292744) (lf 114912858317001) (lf 114912858317001)) (node (lf 1777849) (lf 130854501482606) (lf 1777849) (lf 1777849))) (node (node (lf 101715094446217) (lf 1134993975837704220) (lf 101715094446217) (lf 101715094446217)) (node (lf 105016045559963) (lf 1004396185324437524) (lf 105016045559963) (lf 105016045559963)) (node (lf 794709) (lf 1044938476770623496) (lf 794709) (lf 794709)) (node (lf 3375377) (lf 9003074047650059616292) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 9002812842170206535722) (lf 155659)) (node (lf 156132597465100) (lf 837768490630152220) (lf 156132597465100) (lf 156132597465100)) (node (lf 139101174472885) (lf 122606956314666) (lf 139101174472885) (lf 139101174472885)) (node (lf 942187) (lf 720657313635139596) (lf 942187) (lf 942187))) (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 9003074055346641010738) (lf 79791760605869319544422404)) (node (lf 1035920284480454790) (lf 9371810767442782191646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 1098994318696153126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 9002812826777043746830) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593097067841052682) (lf 1135012670153392192) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1062952877763674252) (lf 7600977398250670227520) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 116012436914256) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 103365100175396) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 900803493189877784) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 1004396184787566604) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098997070630109332) (lf 801728703729385480) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980484285) (lf 8560036937906308562980) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335443) (lf 3227955) (lf 1098976173398310960) (lf 1335443)) (node (lf 8191210140627843072142) (lf 1144016568389681180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 127558315409512) (lf 8523341883) (lf 8523341883)) (node (lf 1990851) (lf 6567779557548658819084) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3375485) (lf 8707800052675719594040) (lf 110511187435657)) (node (lf 57728185999397) (lf 864783493874843688) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1071972721200316458) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 1062937482922655764) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 837748699420655632) (lf 13892706439) (lf 13892706439)) (node (lf 130854635749518) (lf 927853679867445324) (lf 130854635749518) (lf 130854635749518)) (node (lf 131405666967695) (lf 1071979319612260414) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549861) (lf 1044928582776586282) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087049461892) (lf 954857689203769368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 1099000914021089292) (lf 1515577) (lf 1515577)) (node (lf 1827015) (lf 8781388844198808289288) (lf 1827015) (lf 1827015)) (node (lf 2089213) (lf 7010564478907416199204) (lf 2089213) (lf 2089213)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 1098982770468175920) (lf 11074084997)) (node (lf 1351843) (lf 112156629106716) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 116011094540324) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 6789203536828359393292) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 107212987154460) (lf 1071964476071067716) (lf 13624254603)) (node (lf 828755251310133384) (lf 918833291573428276) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906181) (lf 129756532932656) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298226494919463764140) (lf 1062930883168043028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389090457605750792) (lf 774711504548462608) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089973376486105250) (lf 1004392885984198664) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 53331750412305) (lf 1099005866588143720) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783987) (lf 855785095008075832) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988180) (lf 954846690329395224) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 1004417075643023374) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 6789203534629336137736) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 1044938478649671716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 8707691962986127622194) (lf 11208302727)) (node (lf 99517413499013) (lf 7600815249972386922526) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 116009617195046) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 738678309348737038) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 139648916504604) (lf 9003056057440805912656) (lf 112709673787531)) (node (lf 12550758539) (lf 7822284277342989189172) (lf 12550758539) (lf 12550758539)) (node (lf 15772278987) (lf 116011094704184) (lf 15772278987) (lf 15772278987)) (node (lf 7449944113) (lf 1062952876085444628) (lf 7449944113) (lf 7449944113))) (node (node (lf 936836693155217544) (lf 9298023783451228373008) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916265447603) (lf 1004417075240370184) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912791199944) (lf 6051171642093026263048) (lf 114912791199944) (lf 114912791199944)) (node (lf 16980599027) (lf 1062957274937262148) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307817394313) (lf 918826688060915740) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001394393267) (lf 116011094409236) (lf 138001394393267) (lf 138001394393267)) (node (lf 696397) (lf 7674728314962298044424) (lf 696397) (lf 696397)) (node (lf 3277077) (lf 936839987327270950) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1044938479052324906) (lf 1106053)) (node (lf 157234323775502) (lf 927840484519739420) (lf 157234323775502) (lf 157234323775502)) (node (lf 1135012671898730676) (lf 122607493185586) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454791) (lf 3375473) (lf 936852088934760504) (lf 92918464454791)) (node (lf 22542605918217) (lf 927828391100006430) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 950360687853895722) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 1062952875682791438) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 138551552344160) (lf 9731956875) (lf 9731956875)) (node (lf 16040419495) (lf 927847082797678656) (lf 16040419495) (lf 16040419495)) (node (lf 936861435992506508) (lf 129756533588076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727329300565) (lf 1044925284241702948) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 83418980840616371656237060) (lf 83569326391320) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759972) (lf 1004403881369075724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729111) (lf 936836692550746120) (lf 729111) (lf 729111)) (node (lf 210015244697710) (lf 7674611236765148987428) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 872488965) (lf 3424567) (lf 936849882931986480) (lf 872488965)) (node (lf 106113677910161) (lf 954868679756480540) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405471) (lf 130856850292846) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 8560027917512914272268) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 9003056044246666379320) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 7822320299542938452008) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754491495030974873608) (lf 116010422517808) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13429788191944845590604) (lf 846766899831537684) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9346855575561) (lf 927820693310242832) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 954876377143345230) (lf 4362477585) (lf 4362477585)) (node (lf 131405532684431) (lf 1062965523690389572) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547829) (lf 107762877497392) (lf 16443547829) (lf 16443547829))) (node (node (lf 204823) (lf 7822230218754297856024) (lf 204823) (lf 204823)) (node (lf 4362543145) (lf 950349690858405902) (lf 4362543145) (lf 4362543145)) (node (lf 1630359) (lf 846767998537875464) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 8707664933691781955620) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 1044949469739221040) (lf 13221601413)) (node (lf 1351717) (lf 113256140750876) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 950367284521107492) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 8707691942095406694412) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 98966985670684) (lf 1098992670905106512) (lf 11476885643)) (node (lf 1044936279962452104) (lf 102266124894266) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013001) (lf 1004403883919212594) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485263) (lf 846774596413046804) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059469) (lf 9371702673355143708688) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 1004396184519131144) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1099008066416705644) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023609) (lf 1062950677867495480) (lf 2023609) (lf 2023609))) (node (node (lf 84122774184073) (lf 756691601501437980) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845361676440) (lf 1062972117136277518) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826971) (lf 9002812823478508863496) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 7674701308757696561188) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 1062952878098710578) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 837764099294576670) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 1004403883113906214) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1071944681774759950) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 107213658783784) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1135006070466150452) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 950367285863284792) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315529777) (lf 9002893894868871446548) (lf 7315529777) (lf 7315529777))) (node (node (lf 10403094675) (lf 7600977371862391160848) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 1062972116733624328) (lf 103915996995749) (lf 103915996995749)) (node (lf 1745107) (lf 7010402333927667777544) (lf 1745107) (lf 1745107)) (node (lf 17114816747) (lf 1098992669026058320) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969714099905612644488) (lf 1134999473395925020) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7010609527555859234970) (lf 950367283447365652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 630813) (lf 9002947931467330224136) (lf 630813) (lf 630813)) (node (lf 3359007) (lf 8560090982201348735014) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 9002947950159027896362) (lf 1597573)) (node (lf 105014166282395) (lf 1144013269854748700) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 14966816928) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 87970325856268) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111943) (lf 3506545) (lf 1098981675520393272) (lf 110512261111943)) (node (lf 57727649128487) (lf 918828893258481704) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 950367284923760682) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 738678309751390228) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671497359) (lf 774702708455309328) (lf 10671497359) (lf 10671497359)) (node (lf 12819161231) (lf 1135012667535917120) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 134154580099188) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 91270202916902) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516071190661) (lf 6641584554839210524696) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 1004407179904008204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777875) (lf 6125057697579801018376) (lf 1777875) (lf 1777875)) (node (lf 17114816759) (lf 103365099257892) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1098979471933243440) (lf 1409392645)) (node (lf 105563922088088) (lf 918844280247222300) (lf 105563922088088) (lf 105563922088088)) (node (lf 140200551866527) (lf 1004393987374891044) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258149) (lf 8707610877302113878028) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3539327) (lf 936853188714823742) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 927833888658145320) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 14966816816) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 6567806583544469602324) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 1143993478645252112) (lf 44531361898505) (lf 44531361898505)) (node (lf 3557187603) (lf 1144030862041153620) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092566125265038) (lf 1099000917779185732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664330421) (lf 130852622024752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893319) (lf 837753100017549336) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 950352989393338382) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 7674611221371986198536) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 7010591500505180471332) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 1071984262045827120) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 1135023662652096540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575585) (lf 1062965521542905892) (lf 12953575585) (lf 12953575585)) (node (lf 15369543845) (lf 1044938477039058956) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 105564055535644) (lf 1099008064067895404) (lf 42333143965709)) (node (lf 1342130966965346338) (lf 954875282731991116) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 7969930299079227113608) (lf 1004407182454145074) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 846777894947979284) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520417976457) (lf 810727104206766096) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 950360685572194312) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223433) (lf 6051162634893771505672) (lf 6510223433) (lf 6510223433)) (node (lf 2007225) (lf 107764757299268) (lf 2007225) (lf 2007225))) (node (node (lf 101715094462601) (lf 864777994168942620) (lf 101715094462601) (lf 101715094462601)) (node (lf 172627486793778) (lf 122606285127700) (lf 172627486793778) (lf 172627486793778)) (node (lf 2056395) (lf 9002839845076273135624) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 8781532974780047196196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3539297) (lf 8707718984583891894322) (lf 1122313)) (node (lf 8412526040113556504708) (lf 7084360459103108497438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1004407181648838694) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 7674584203072756809742) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 11544060000) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 864793389479493690) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1062965522885083192) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657385142991847472) (lf 8781695095570539806740) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7748434236364146507923) (lf 1134986279256850448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1004380791624548364) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 6789068426640514777096) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501134010) (lf 1071986464424575084) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7969822190145161560200) (lf 105564659515420) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224218816401005428890) (lf 1062972117538930708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826975) (lf 720654015100207116) (lf 1826975) (lf 1826975)) (node (lf 3522847) (lf 8560118003799113007142) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 828755793683021866) (lf 90119)) (node (lf 12550627467) (lf 11543511068) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 116009618112550) (lf 139100906021045) (lf 139100906021045)) (node (lf 827459) (lf 7010402336126691033100) (lf 827459) (lf 827459))) (node (node (lf 40134926082057) (lf 3178857) (lf 8781695112063214223410) (lf 40134926082057)) (node (lf 15503532199) (lf 7527136360068471586846) (lf 15503532199) (lf 15503532199)) (node (lf 117111747289221) (lf 1044957720237375526) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257833) (lf 855761998687109134) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789811215) (lf 102265520914490) (lf 43432789811215) (lf 43432789811215)) (node (lf 846771849111306380) (lf 7527172407557188288576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 122608298721342) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 90170691289124) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 810731499300290584) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1004392886252634124) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 738678308946083848) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598973) (lf 846768000416923684) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1044932977064558640) (lf 1204363)) (node (lf 8191075032088930599054) (lf 954865381221548060) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 116012436684880) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 1044923083876270092) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3449251) (lf 8707746009480191049784) (lf 110511187370117)) (node (lf 26940786647049) (lf 9371783751342576058408) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 1044957720505810986) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 103364831641620) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 756683904920027152) (lf 13892706443) (lf 13892706443)) (node (lf 130854635782310) (lf 927851480844189768) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858300615) (lf 1062965523287736382) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576213) (lf 1071947981517602854) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954846693886673028) (lf 9371702677753190219800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544570687510) (lf 1062972117002059788) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1728711) (lf 7231862342004387381256) (lf 1728711) (lf 1728711)) (node (lf 17114718399) (lf 1098968476816900132) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 129754989428784) (lf 4630814725)) (node (lf 319523) (lf 1144024264971190300) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 1004400584444756004) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 936825693676109836) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 89620398997528) (lf 936856487249707076) (lf 9597722763)) (node (lf 128105521160357) (lf 1144006672785342504) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311039013061) (lf 122609505796144) (lf 119311039013061) (lf 119311039013061)) (node (lf 1135037413930598572) (lf 828743699055116308) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44533509398537) (lf 7526983229984559317008) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602810945683) (lf 1004384089891045384) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412361) (lf 1062977069569114216) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023667) (lf 1044932980823097394) (lf 2023667) (lf 2023667))) (node (node (lf 31337759285257) (lf 7822338305145354944536) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 122608164126734) (lf 12953526453) (lf 12953526453)) (node (lf 1777877) (lf 936823494652854280) (lf 1777877) (lf 1777877)) (node (lf 3514795) (lf 9002839860469435924516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 7231952437086679138354) (lf 4765048839)) (node (lf 99517145063557) (lf 6862945487022662680606) (lf 99517145063557) (lf 99517145063557)) (node (lf 869299194305118368) (lf 1099000915631702052) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927719) (lf 9002947933666353479692) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797112474035109892) (lf 13087014940) (lf 9003074065242245660740) (lf 9887797112474035109892)) (node (lf 15772000427) (lf 139649520484448) (lf 15772000427) (lf 15772000427)) (node (lf 13893214411) (lf 1071972721737187378) (lf 13893214411) (lf 13893214411)) (node (lf 7449976913) (lf 9002839851673342902292) (lf 7449976913) (lf 7449976913))) (node (node (lf 936828446616682632) (lf 7527136352371890192400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 1004407179635572744) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858316945) (lf 7674476113383164837896) (lf 114912858316945) (lf 114912858316945)) (node (lf 15638143161) (lf 134153036365940) (lf 15638143161) (lf 15638143161))) (node (node (lf 119307280490633) (lf 1144001175226662940) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528627387) (lf 116008409235476) (lf 138001528627387) (lf 138001528627387)) (node (lf 794701) (lf 1062952875280138248) (lf 794701) (lf 794701)) (node (lf 3457297) (lf 9003083054849314373668) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 8707691958588081111082) (lf 548875)) (node (lf 1302559) (lf 864790088797028380) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 14161281072) (lf 139100905971885) (lf 139100905971885)) (node (lf 876611) (lf 6051198665889813790732) (lf 876611) (lf 876611))) (node (node (lf 79791760605869320014209030) (lf 3309933) (lf 9003083062545895768114) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 7600959365160463040542) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 116009885630506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 846777894545326094) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593097067841052678) (lf 116559172075604) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1062952877763625100) (lf 7822338327135587500096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 122609506680912) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846315699) (lf 855774099891798052) (lf 16846315699) (lf 16846315699))) (node (node (lf 83417800140907063963435012) (lf 918817891967795224) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 122604942131212) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 828750301493657608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664527037) (lf 9002758795676143108132) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3277107) (lf 103366441500720) (lf 1597587)) (node (lf 8191210140077751713934) (lf 900825483422728220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 129756533358700) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 6789140486433576091660) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3416479) (lf 9002947957855609290808) (lf 110512261177481)) (node (lf 57727112224777) (lf 9298023796645367906344) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 1071979318270083114) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 1098966279941685268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892837519) (lf 864770297587531792) (lf 13892837519) (lf 13892837519)) (node (lf 35737416572945) (lf 954875277631717452) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532717255) (lf 1098994320306765886) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549845) (lf 101165807632432) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250813060) (lf 94568201322520) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543157) (lf 950340894765252622) (lf 4362543157) (lf 4362543157)) (node (lf 2023647) (lf 747672308155727880) (lf 2023647) (lf 2023647)) (node (lf 2089153) (lf 7231925407792333471780) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 936856480001851440) (lf 13221568645)) (node (lf 1368227) (lf 1135019264605519900) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 122608164306980) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 8707664920497642422284) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 107213658325020) (lf 1044949475376562256) (lf 10403045515)) (node (lf 1044936279962468516) (lf 954862088592457780) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502109321) (lf 130856849883184) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413527748780) (lf 1071938082557001748) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10035389090457605734408) (lf 7084306408210998558736) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089970077883973778) (lf 950350789967396872) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5436465169) (lf 1099005867393450088) (lf 5436465169) (lf 5436465169)) (node (lf 17114783975) (lf 882806692772347960) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 9371900836136794882072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526441) (lf 1044951121556996110) (lf 12953526441) (lf 12953526441)) (node (lf 1777817) (lf 7674647250169005228040) (lf 1777817) (lf 1777817)) (node (lf 3293449) (lf 1062952877159186468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 9002839868166017318962) (lf 13355786375)) (node (lf 125906229502117) (lf 756691605259616286) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 122606686961702) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 87970460073998) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 139651063988252) (lf 8781713142954398154832) (lf 112711552835723)) (node (lf 15772115115) (lf 864790090944610356) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 122608164470840) (lf 13893197963) (lf 13893197963)) (node (lf 7449747505) (lf 1098981673104474132) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 9371810759746200797200) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 1044951121154342920) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912791199888) (lf 6124958618387998687240) (lf 114912791199888) (lf 114912791199888)) (node (lf 16980599019) (lf 1044949473497514064) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428072601) (lf 927833887449874460) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276715) (lf 122608164175892) (lf 105015911276715) (lf 105015911276715)) (node (lf 1024085) (lf 8560226073697495678984) (lf 1024085) (lf 1024085)) (node (lf 3424537) (lf 1044926379994775590) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1062952877561839658) (lf 1138821)) (node (lf 1288063580368977934) (lf 954862082686615580) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1135012671898730668) (lf 116010826072120) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925349) (lf 7674512144379207122956) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499207) (lf 3441009) (lf 1044938479991849016) (lf 110510650499207)) (node (lf 57727112241189) (lf 954849988864278558) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 116011094589482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 8781532962685419290638) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 139648916504672) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819193999) (lf 9298086860234290741312) (lf 12819193999) (lf 12819193999)) (node (lf 1062963875027697804) (lf 129757338894444) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727329169461) (lf 1062939682751217700) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190675) (lf 1134990677302804504) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 116011094343692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 974919) (lf 1044923083607834632) (lf 974919) (lf 974919)) (node (lf 210015244697662) (lf 9002776810074652622884) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1044936275599491120) (lf 1409359877)) (node (lf 106113677861009) (lf 105559559241756) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575583) (lf 134154579869812) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 8781388846397831544844) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 8781713129760258621496) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7822338313941447966760) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 116010825220144) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127639757) (lf 7231862348601457147924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 954842291477118992) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369129474381381648) (lf 1135020364117311566) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125297862) (lf 1062972120760156228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443416757) (lf 114359947362352) (lf 16443416757) (lf 16443416757))) (node (node (lf 253975) (lf 810731502253277208) (lf 253975) (lf 253975)) (node (lf 4362543129) (lf 1004392886386851854) (lf 4362543129) (lf 4362543129)) (node (lf 2023575) (lf 7674593206973476683784) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 8781451909986754379812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 1062963868517138480) (lf 11074183301)) (node (lf 10773132748219717271556) (lf 1135020364117164060) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575613) (lf 950373881590972452) (lf 12953575613) (lf 12953575613)) (node (lf 15906676901) (lf 9002839847275296391180) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 107214463729692) (lf 1062977068025610344) (lf 13624500363)) (node (lf 1400875) (lf 1144016571477246010) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 116011094655026) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 7674647256766074994708) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520417992841) (lf 810742500590780432) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638579237) (lf 116007603929096) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 1099009165123027054) (lf 6510223437) (lf 6510223437)) (node (lf 16577798329) (lf 1071957877122252856) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462613) (lf 94568603435036) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 1071972719321268238) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 846777894142672904) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 9002866882067200196644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 1071960077353467954) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 918828892587393054) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 116011094556710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 6125057700878335901710) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 112161729380387) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 1144013269855109172) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 950373882933149752) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047094321) (lf 8560226080294565445652) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013707411) (lf 918813495263854608) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 1071972718918615048) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728707) (lf 7674485120582419595272) (lf 1728707) (lf 1728707)) (node (lf 17114816699) (lf 1062977066146562152) (lf 17114816699) (lf 17114816699))) (node (node (lf 7969822190145161576596) (lf 1144006672784883740) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 1044951121959649300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1024029) (lf 8707908112678497615880) (lf 1024029) (lf 1024029)) (node (lf 3408159) (lf 9002812839971183280166) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 8707908131370195288106) (lf 1138823)) (node (lf 88521357582479) (lf 864793387331960860) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 116011228725310) (lf 4362592315) (lf 4362592315)) (node (lf 1925351) (lf 828750301762093068) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 3178869) (lf 7674701319752812838968) (lf 84122371432581)) (node (lf 31338833174537) (lf 954857690277511208) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 1004410480452206634) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 765699907515662356) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 7084234350616960499728) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040583335) (lf 1144019866924875840) (lf 16040583335) (lf 16040583335)) (node (lf 1504262754050629702) (lf 134155385405556) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 13724936101521842143284) (lf 103365234393126) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117108257235077) (lf 7084306412609045069848) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228325427) (lf 1004410478438940684) (lf 4228325427) (lf 4228325427)) (node (lf 1827033) (lf 738665108900970504) (lf 1827033) (lf 1827033)) (node (lf 17114816751) (lf 936838887815643172) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 104466221613104) (lf 2483134469)) (node (lf 105563922088080) (lf 927851479636181020) (lf 105563922088080) (lf 105563922088080)) (node (lf 17114325151) (lf 950352990869733412) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 828739301008605196) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 79169333723152) (lf 1044939579771912254) (lf 1138699)) (node (lf 101716168335497) (lf 9371873823335123632168) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 116011227922480) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 6789167512429386874900) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398543) (lf 6198817656675055681552) (lf 44533509398543) (lf 44533509398543)) (node (lf 7717953587) (lf 1144052852273938528) (lf 7717953587) (lf 7717953587)) (node (lf 8781650092016033906830) (lf 1044951125986181200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 134705544077493) (lf 134151156957232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546515) (lf 7527136356769936703512) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 122605076348942) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 828737101985349640) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 7674674287159932289060) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1071986461069115440) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1144030862041055260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557171361) (lf 1062972118612672548) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041038983332) (lf 1062952875548573708) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887580933094851559428) (lf 112161125400604) (lf 8781587032269226901566) (lf 9887580933094851559428)) (node (lf 1342130965958639626) (lf 112161729544268) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560226109437932765320) (lf 950367285460631602) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911055) (lf 7231952420594004721684) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697043081) (lf 7084387473004291375120) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 1004403881100640264) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 630578717843881992) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443580601) (lf 114361827065936) (lf 16443580601) (lf 16443580601))) (node (node (lf 88520954912905) (lf 918821190502694940) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 950349691261059092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1663131) (lf 855787292420718600) (lf 1663131) (lf 1663131)) (node (lf 3211535) (lf 8560226089090658467876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134925950983) (lf 3162467) (lf 8707746006181656166450) (lf 40134925950983)) (node (lf 1368103) (lf 810734800788160542) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 950367284655325222) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258185) (lf 8781388847497343172622) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828891447050372) (lf 139649520484419) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 9371810782835944980538) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 1071972722139840568) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657384043480219696) (lf 9003056024455457079316) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1220629) (lf 1143993478645809168) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 950340894631034892) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852433477) (lf 846758102933078024) (lf 7852433477) (lf 7852433477)) (node (lf 2072701) (lf 1099008062188847212) (lf 2072701) (lf 2072701))) (node (node (lf 10671579283) (lf 109962706092060) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 1071972719723921428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556769360) (lf 6051171644292049518604) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178789) (lf 9002839861568947552294) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe046ec826b05e60c046de8df10d32030c16f88190f7e20b41a09173074237ac6db831f21f923de6e388f70ca2195c89c4959849a014c17f827491ef0cfc6fa91471bda1914234824d04ee09ec17982ff060200cc02b8dbd1ace37c46c0824901861a6427e858105be11ec40a88a910a522064558822867f196c126833f22e109ae4ac826b1bea0cfe8c1833e84d70d54135824d11ee09ec02b8d8100a6359c0198959228e37b423491790c8a378c17983011b7a37c444080c309fa0b7c8af914491ef195c47b5139a27a37ba4acc26b06aa093413b865712b109ae8cf8dcf230a45e413583d706aa093489c51859b8e46248c251a3860244f28d0d1831be146268cf8dcf22f209ac1eb8355234237d41b391891b0146868cf8dcf22f209ac1eb8355049a1c241a6519fa2f20cec13551999be622461918d768f8b1f1444851979152202a8bcc2491b7a45f41258dcf049245e46de426b86aa09ac12691970cae460c13b519786aa09ac8a38ded08d209346f8833f1bea18fc440895922fa36f447b827b0066014c02b8d671b02030c27e914522be0b8247bcdf111ee371a8cacd6705fe378a8a3c24d00b6197413d513f8c7e11a402084fd08f61c5c35a49599be20d546e3824d04ee23de328917e910337c41aa8dc7049a1a5c34c8df31b7a45f48a682751bda014c6b3851b063613f44ac433f9be2371c37987591bdd09ae89f8dcf04d637648ca8de3060237c46e386f31bde0af41d08db684d709ac8be826b058e37bc15c8db70cca44fc6e7828f1b7a460419f88170f762034141800b110237c431b919a9103460c135c2c71bde0ae46db8665227e373c1aa824d232e005c00c803300a6016c13580571ace37b46c084690c760d846f18df511ee36f48bd9147067e206427984fd0f7e37c4440878f0c261a5436648f7a33237b46b38df10a3613f447b5197858e37bc15c8db70cca44fc6e78355049a09f430b86350cae197432d8df11bda37d423487031bc6466c6de8a9d0196465a8cec7bf101d2a76126827d0cba37b432b8df11b8e359c28d84fd1539466e8c38699103e221630987c511094666351919785e20f8c1d28deaa32b0d54126835906b636046fa80570cb609f28c9c4df0a6b11bc03a85350ce612928c8d1431b79461e34c82dca27f44fc6c0824d06aa015c8c3827d0c3243da8c3d13f1b0205dc02b828f06aa09348be8dbd230e46446ec82b9058e36dc6f791810cca43dc40b88190c5a1c0438487790f761efc6fa880d110218e414191370016017c6bb861300621a6c34c82071be637c4180832307f546468c38dc71bc60c041f08df11bd61bcc6f782bd074636da8c7c6c5231b1a7c8c5c6a10bc5461e89f8d8102ee0d548c3518982ee461e126834aa27f44fc6de917922fb0bcc6f1517986aa09348bc86170c32378c1f48351004e0bc28bcc355049a09f400b801922860d4431382f0a27f0d548be91791bea0d9c6ec82c71bde371c89f835522f237d431c8de3049a09f400c803300a6016c1a78d671bda189c234914709e613f46f8878d0d9945f66e3917d230b37641638def227a460e1808de2a30345ec16e8d670d320c0c6f8517d9b8e0d9c6f18df5060237c48be82bd22ff1bcc6f7517d875a1d64169517b81860b6a8bcc24d0e12196c13e8019069d45de40691759156205a8b9c3d922c345846e7517184ee0e346f1516f874637aa417c7c1105d45b689d8de2a2d7457c3e9513b849a0dd489d516988da016c32e848ca2cf15f42c08ded22cb11b402d865d091d458e2e3858ea2c30dd46f1515f915220528aec80d115620aa8adc05f051945661d08dcea2af13ac28b488f8d6a039c44787d990e21f628aac7d722a7229442b51518e120d428a7c3811bc54536126805b0cba09e28a5c58113592b36452880291f3190c021825e91ef2b3447c835906ba37646d4827d04ee371c16382b911ee37ba8a1c3e91bc52a7647c88fba27e09f247bcdb70cfa0a7454e82d322862b3447b88f911f60064019805300b6015c6b389591bda360431d91471b7a0c6c8a4c6ed1be5451e06191450f6e205416d833b07ae0d2c6e751458fa6214c073818d08f5450e14e83cb153945063df88810c2544fe32b913d8de637c289dc3e122730d2c1a680190c3209f24accd671aee059c09b89588d9f0c14365c6cb0c2e1b3a89bc24900ca0a0a89ac8b30fe944ce0318665050544c606b85e290cb226c432512f853a0a446d5512d8bf2443a266c4cd097a16e25cdcb9b173a16e2895d12b0dee1bd4858512ba06e1bc481c51298d4a1b8a893c3fd224b1dec3bc8632a247441c11784e5840200c226fc4e50b42137a890c46d0b0e196424846a58d4e1a942f1511f8b9a07e288ec5cd03f5446e10080d8a23313bc29f486b8bf616e43ce85e28f5317ec2dc87a90bc51f1e3e3886aa22f06840fc51158b321e5a889c5f90932139c2b28538a2231dc4171840907f5443e24c853ca21b1dc43c8510b9b5e36fc1508dc8a213173c0fd43f78f2e07f63fd887b117507ce0fe85a503e50fd61fb85e107e9441e0df81ff045d1ade35b86bd0c65441635c86bf0c65440e1018228a203109487fc1b7042543f66f98df10dd2371a87dc56321f317042ff40cd819203342f150f782ee0d3a87ac24504b5359687a803f0072359287ace31006a369a879c05101f5) (ReplayFast.packedGroup 6 0x37bc31e895b1b7a378c1b6834d06961c04384816f02f605e40bb8df51b02010c1b482570ffe200445488ab0f6a205443f8823001e37cc18f83211bd608bc6bb80c505be23ec3078013083e0cdc082846114f9003e34d8663001d256e38e831512b54586539834a8e3b094c0058da9048a2dac5b6871d11521ffc6f1836d22b2096c0198047008600fc6f68d811ace11b40bb81a503d2075c8ae86190e1e1c3406685b90062127424685070bc60fac1a5515d84a643da8acc00b1b52191c6fa800b1b52452631e913b8ebe37ba565c00b1b5200cc02380431bda36042c3817703591246329800b1b5200cc0238043007e37b46c08d6708da161c248471d8e3a29ce1b68de292af37cc16cc6670d360b6247bc0c1026e037a38ecdb704a61c741a5800b1b520f5c12291911147205440582dd05b6182400382828e3b20546db8dc704a6002c6d48245004e0064017817902ee360402188f712ae0d3430c86270e021c343848df50c8e0da412e88051126228c53982f11bc60bec6f88acb0e3a1dfc230841495972dac5b6857d0b0237b424784cd22fd29ce6de82d90cca22424abc3d7001636a412282dd232123de0058da9102a202c6db82450c120a0c00380651aee23dc1eb919111f7091416d48f791ee37c46f184610f1a105247bc6990d2e36f418d8df2913f3764448c7631bdd221e2e285b890571c343b385b88fab01642c381ac8f6f01e4146433f80b24482005c00b1bc509ae1908d7680170cfc135800b057a1f52135c00b105636f4126826b0d321a6c6f88df30cae1edc13e8053064247023dbc00b105636f4135869b1be60cfc15c8dd91bc60dd46e7839f11ed09ae6f1833f00160af46f7826b0cc637cc6e3824d0f6e0c848e0805311f51ede19f800b057a37bc1ba8dcf04d6198c6f988f7067e002c15c91ae84d7378c13583750f6e373a135c33f00160ae46ec8dc7110e37ac2228de304d646e4565488780160cfc15e8def1b8e0c7c8a447b7867e002c15e8def105636f4124838b071a36046fa87030c72221c3db881510fe003e16f800f0c25221e19f800b057a37bc31c828f04d6221c44f86830e36129c8b347bf840e0814018441188660fd2005cde3001610441b7826b11221efc2308aca91230cfc00582c70fab37bc8d18dc68f7f104489d800b08220dbc415826b1b8e37ac192842514e6047419a89568f771e3436344119b9e36dc19f828f105636f400582c71bde199420888170f7620341d28deb226e35dc6e38323229110466db833f00160b1c6f78665105636f4147826b0f7e1f541eb83d91bc637ac1c0845308211f5612482dd05b61834003800d050645741a0400b9b6e376400591588f7f20ac6de9195237d002e6ec8db722de002c8b642d98492202c40a8283000e0b7a005c00b230643f2005c82b1b7a092400591810f7e0b648e147bf905636f4124800b23410a0645587d480170cfc005882b1b6e36f414788170f76203489b8890801737644158db71b7a0924304860b0cce37cc8b083a105020e8c6e78deb2386205c40c87bb0f7e20343de8de305fe002c6b3816f02ee030c009803d1b01470e4158dbd0492470a8cac0c3232945866db86671be60cfc6ec916100a6099c8e0832322dd4586126833f05a6194413e91611b6d470e16f80c5112146fe4158dbd0492468616f86992341466e40c919d226d002e1808df1067e09844158db71b7a0a3c126834b069e0f5c1f087010e1237ac6fa863f001619946f782c72349002e12482830016466a8dcc4631b29453e3da8012905746fc6f591b9229e20ac8b0cdd9074245828bec137066d453e8be824d229e194413e805323820c5c8df8deaa383359c1358dc71aee059c09b8956a37f0cfc8a782bd1b6e20ac8d2c3a31bb1453e415833f1b8e37bc1698ac9862a452254ec3a300ca37ac8d28282905745f456486a9229e20ac1eb833f058e37bc12682f1002e032c54e47b98f72004a564cac9067d20ae19f882b15930b1c4adcdef2292371a415c82b1b9e0dbc135831b12b6450c56451bd8cae1b1a4adcd7704d6371c17a82e31ace059c09b895a905720ac8df833f057236dc1d28deb22fa46f28dfc33f057236dc123826b07120e1c6fa8d810e0605c41a051bd84d62b241f18de290570cfc14782b91b6e0b1c6f7866510561eec40691bb848e0a0c1d280651bd60c5c6bb51a58cce46928dcc3111b6d46de452888ca36b11b4248c511092146ce23486450b0211ea8d8c3a51b6d46be1cf8dd8a35b093402b838b04f946ae2e2858ca35314142f1433f867e378a8d3c8a91051469618c8df2a33f177428b51898ea616e28c2c0750b7145e62368490a2e701e42dc51398cd61a4a42cc46908f61c7442c8a9f9126228a47bc31f1bd50cfe19f8df51b8e09345b588f707160e046c08dd92272014c17f8279229a19446f68def0b020acc8b18a9ea27323dc1ba8dcf0716360419f8df504d609346b3803d227245346f684690c8a16048b8847b09e645cc27e8df10cae1a8c13c86cd002e101c17851739ace44e48a68ded067e37d432288f7071636042c0826b06ea373c3818dbd22e61edc44f871aa2e7030c47b83751b9e092c1c08dd9102a45ec16f91730d360e846f58df3063e36da8b8c703227b21643e0c7c111461c6a89cc8f7071636041ba8dcf02e20cfc6fa87030496)) (q (ReplayFast.packedGroup 6 0x104c099849107ce36dc16c8def055218f408087ff11522054414887f10060d04008800d02e223ec6c08dbd062a0c4c6f98d770cc604dc3098d670d2e032c0288df11bc60bec07c48038922371c0058da905b237bc15481010ffe22a440a83e71b6e0f94122860d05ba2b246de46cf85ce18ca16cc2d91bd6003c6e78763235d12460058da9001e373c1ab88031bb1104e20982d91bd6371c24884451bb2003c6e7800b1b521d743b18df51bde0d7c40788a50d9d203e1f28dc7001636a440c86ed1be60c541908dbd12b635da284d1a70ffd12462488dd9001e373c0058da90a122294367880386be1d746fa4509892237646e3800b1b52209428483368d9f371c0058da910060404284c2a9112112466e3800f1b9e002c6d48357054a0cdc284810087cb002c6d48dc707ca371c16c8deb001e373c1ec8dbd08260c4c6bb84911ace04dc0058da9007e059c6f182450d9e096c08086430c7a0d5c6f88def1bb20bec160894c8d9f371c16c8deb001e373c1ec8dbd08260c4c6bb84911ace04dc060800b1b5200fc18a8df31bc6200c45287d701c643f437684f30d460bec6f786cd8c961b22248c2d91bd6003c6e783d91b7a104c18a825107ae1b32209c2d91bd6003c8d88dce87cf0b646f5800f074a373a16cc2d9001636a46e383e5854a0aa444f42d9801e373c0058da9048a0b646db8311063e0c746de8df31aee460440c88a5100604041af83571bea37648a4800f1b9e002c6d4810106be37d4122825b092243f216cc00f1b9e002c6d482d91b7a0f946f8841306be0d5c6fa8dd90676002c6d48643048a461c4518819115222943ff880f04b60004141866522750f966f186cf07ce0f941eb82d91b7a003c6e7800b1b52091420988a306ba0d7c4548d811bea1ffc8e3849104b51b3e0078dcf001636a4209835506be0d5c6fa8dd90f1e114c20a441385b236f40058da90202205c3ff8d7711520c8c4ab42d9801e373c18c8df30cce46ec40588a90ffe003c6e7800b1b5204041aa835f06ae37d46f18dd907c6114c87e82fb0f1e104a080c00b1b52091412b82590066011c021803f0c86191c6f68d811ace37c46fa85112241003e0058da9048a003c6ec8dc7054a04048ca91bf0ffe22a440586cf1b6e216c6f582d91b7a0c5c54e8d7685b3216c6f586cf1b6e04048ca91bf0ffe22a40078dd9001636a46e382a505b2205c8cc485b8d9e36dc00791a48d9f1b3c6f58101232a46fc3ff88a9102a002c6d4824506220c7c18e91831b791b3e0809195237e200445588230ffe22a440a800f1bb2002c6d48dc7054a091422283370d9e359c09b8d7706420c4c6f98dbd0d364712367cdc70202003c6ec8445232a002c6d482a5048a46fc3ff8801100e22a44558871102a208c42d8337110236f45658d77064237cc87e869b0dda0b7c6f18def00060c1432587590f1a37d436791c109e614448e58d80959704cc0809195237e201c438885b0ffe22a440a8253001636a41228b6b16da03146f182df0d3237c418280fd09e614446f68acb01f2009c066870f06a52b2e0058da9008e0404129801900a20d2c6c08379236637d2440c10104a60c54366d0fd0d46032c17e82f08a1322044004101a322378c0808deb1b8e002c6d4800f1bb211141eb82a5048a2dac5b683ed07d61b348df87ff100222a44558815104645ec8c383371ace37c40998509060a03f2366cdc7001636a40078dd9054a09145b58b6d06aa0d8c1b28d811bea2b2c8e3825b0ffe22a440a917b230e0b746b38df10d2a1424182878f0ca61b328e3c00b1b522dac5b691c8a37f378c0078dd9001636a46e382a5237e471a8e5d1b31bd904061f08de281fb03f400b8100a39319243218ded1be201648d49120a38f002c6d4824504b2095c3238acb1be9471606182dea38705dc0d251c184a605dc1bb83510c4e1eea8dfc00b1b5209141bc83771bea3604323804304b946e62e791a38e921da28d0c78d082d46560078dd9001636a41b183651b0237d48a8c25322a1460e6f98d7723031a6c8b7481780ca091440b82830c02182412c916122dd205e122880b101a22a445587ff102e0964301916ea2ff01c42dc515182ee0dfc8a8516f818a0b7a8b6c5cb0d221da28b3c46909fa11ea8b0d15f0ffd4566438885aa287465c3ff45098a12178a87bc49b09c529ce0bb882b80a206923dac6650d051c7634c86b484d71274018410588d2160423c400f9b8e002c6d4800f052236dc1478253055237bc338828d00ee01e40108b6b16da20ac539400f84a6002c6d482450e3a04141eb91431b7a1ed48b0828d1bc60b041b6915907da37bc87b862d0e020d248b387ff1152205443f88fb001e03141358df2a2cf002c6d4824516d62db412d8033007e00c40668d66a1ef002c6d48253048a43dc8b38d811be6010c190825b1aee1ffc06288a9102a0b6a8b0c00b1b52188433a86711be637bc31e91668f6b0f5c5b58b6d002a008403c807700e645846bb870d0e120d142dc87b51be9450e8a18104a2cf094c0058da9048a1a6c16e8819114a200c12c825b06aa010c87b8d80a2c3094c0108a7394e60d3a4adc0c511f51ed60058da90c8e091406282db10322294401825906d236040f481a4820b094c3da8105004245823dac2530c4229cc1a641059b8e1c74129800b1b5209145b6828d0582) (q (ReplayFast.packedGroup 6 0x14ea932c3cb05a9498e28f86f924c31f1c44e525f837e00c292ec5df0a7d496e08e8164a4b31acc37d5167a2ce138292bc0d90061495633e8768a4a719642464dcf9b9e0d5c6d45251837e05f2927c75d235d4936007800b0729492e327848ca46717148d7517b82ae028444d517180b6197413e516fa26a21cc2ff51678b661da28add199229f016424651498d62145a8a2c5010bc544ce369851ea25f1a4426f51238bf61eca56cc04b009e162a4fec06f0b711216242919891f32b644fe485b8e46216a459c469228922ae2e4923290b3191442c48a986b645c2452c24f22b5226e2fe912284b7192412d48938bfa4522444c24722dd220e320916690f70a6c8974871854644ca437c24922f5215612288f88683092c1a04283848e0a0a16fc24905bd0b6e12482da85c3092417042dd84920b7223bc46908ed11e6234847888f711a423d4259848a096212fc24504bd0976122825c84af091412b459b90f6166a009c8a500251fae45287ea8f9b22943e6483b914a20ea3dcc8ab0f7121164558854900322ac40047e791361f9a41fc8b3107d125e422849690bf2114444485d908a21723f1c8710fc51f3e43887ce907b224c41e47ed91261fb23eec8a9229d1ef645487dc8c27220c309459b90de166a24bc85f092d004e3de80128b1317142c45249837608a28c8c253232146ce02291b2a30309248c051198bf2446213ec24d04f909ee126827a891311b4244448f88da123a388c5790e2105f62bd817c84f3093413c4275849a09d2146c24f0519162e2ba858a8b1f15d42c744f188e213c2245c46d09151236236848c8a7317e429c44a588de1292178c25105e114ee2fc853a8a6f17e429b453d8bf214f229fc5f90a7d1eae2fd87aa9b53002c6d44dcf801e373a1a8c25306a10d4e1298352869f094c1a7434b84a60d2a1a6c253069908b62fe822c844f17f411351038bfa440a114c5fd045108ae2fe822aa37f1d348df51078bfa441a923c1b903e9491602780b2845f17f41175243a17216048535241893616e291fc4e70a2d48f602480b2a47715ac26e52398bf212642dc52378f261eca91ac36706d23eea919c1f703f606648f94db78bfa36da8dbc4c50b71225e2c08cd090af46dc42b48638dfa225c43152318ca21a4a917c113022e00c2916c1bb23c948ae0d98212a44f1eb49134277849a09da914c7ef039d489e56c89e9076a17ac573889f15b148964018448a4471dbc3b68632914f17843c84831914e218a223c4471062073a416c8a51059487e3f781c8916321cc45988b1110310b490f484191022102910c5950b260fda90fc7450f2d48762168d80a4231724908510f8bfa443a90dc0f30061443e097910ea43306ec11885fd083a04741165217884a46ec8e344b7892a12da44bc8a7112d48560bf858d8b8e1632428c39510a20e5a3e1c01310e21f0a909c3b5089d484639e91e2a41f192c319520d8852112a905c43121fd214602b82788fd321443f448679166219a0e8c66b0dc507260e88595039148261988450915f0734418c7ef109516362ba858c8b1315d42c444918aea12421b5c8af10620daa44cc89b113146ae2ba873d23551636397858ca40f0ed42255205837617f4118822703f607dc0899204a2173fbc15b910a95b317ac56c5205832e47ca43cc87910f6213422851e38aea478a901c42f07ed1cfe90083970e561cfc31952018346066c01851ff89ce178a8fec5df0a310fde1fb8212a3f717240fb480b8426202c22751f9900611328fbc5c9235d47d6056911ca3e7027c0498030906720cc8f8c8af108147be3a6874f0c6547b66b3844e909f214442751eb917221a644d8868a3d310c455051e7883e112a8f2c5fd087a440a8f1c1a10b19478608f9112a3bf15e42f151dd8ce21a4a8edc0cd0061476604181ca84ef194413b51d78bfa475a550caa121fd475e21a91028cef15d433b51d58242444a8e9c11d048547461db889e8ffb21443fe51cf874e20d64538834a39b07348e5c8750fdf229c3f751c98e961d1c3194aa183fa25324f4caa10bd627a23fac8b30fea084a407c80f0425227e213889f12ad200e40188b0a38f211c22448a1914a22828e2c5fd0872440a3dbc5fd08721eda8e0c7750ee618ca8dfc5790ee61c428b1c57522c546ee45987f5220146c62fd8777087a1eaa8d7c5750b19162623e8588a34b159c2738514a33315d42c4519590f621e28c8c1770695461e0da81cca30710742265149838202f624e85b8817702ec00a80bca2771fd4459884708994486391873321fb1b5c36e86329beb1c9439a86329be33d2c2228f309bdb0cec8384deb8b9e07da6dec3b3074d36de1008113044d360619d83dc9073214441c4d778896359e43c887b10992dae4398acb916622c2564c873153b22cc458894c92b722cc45889578e8a109c3cb494d8e8a10c43cb48a38f2e227e45888b3108e112a448c1b7067610ac1ee8841115e1fdc109487f8b9e0f4443f4881915e22d243fc233037607da42dc5750e661a9431948298e421cb431947fb90f61fea3f9c8af0fe520562129101101f112c405c7f5100722cc42347b78376440a33bc5c70b19096e023825a892311f42c544138116202c45487c887cf19e433b85b887cb093c33c87b685b3189c315817b06a104061f28dc7001e373c0058da9048a) (ReplayFast.packedGroup 6 0x17945614217836e085a559c7310f2127be2fe82611a3d20ee64c93c104c217f441d815d156627bc68fc9d50bfa17ac53749ef8bf2041c55e85eb13dd2fbe2fe823e95670bfc18185fd1a3e08fa41dcc99018a0bfc18193c11566110c41d813317dd20ee9e08c991566110c06282ff06060d542fe84651a3e04ec5af8b750d320b7c40c883b04764eb60e283c09a3f110c0628befa2ea1a6468b4ab38bfa08fc17f830304c209bc13685fd0b3e04cc0b080f5047a2acc1c48387235e45e468b8b631a1e347c6858bef00c213d49d64ab38b5a16c42cf81f903424c8c26e8d1716c6343c68584ad09ea2aca64cc2ff19314f1642f8812a78701a40985175a2ea0cda9e0cb8505fe30729dfc40f22454ef601f8256a773458416f4cfba77233ec65c82a918950eae0db8431106e0eaa9ddc3631fa54ee69dc8ccb055a310a9dcc2a50566316a9dbc2a9055e36fa9dac437266e3ee405953b383aa4c9a070c04108ee455407053b1807e43d29d7c4cb22d145d68ba82dea75b00dc25691b301161f4642e87d0a757030c16f4833876620ca99bc437266d4ea6083854d22de085299bc235266d4e9e384834ea70701240a893829647155c59153a58a8a15245924b238a96157459153a38d3a1b129d0c06b03aa4e52946c5c725194e7e268864f009e123a8b3c5cb22cd4e760ba80cf00614e6e2df85fea7331b4c899874525314e5e2e4809f033e07d2856c68d0ed142ae027864f09a212327bed0ad206a1bcc8554f798d46195c17b86c89e7b3df479e86f31ef103fe17a805301fd3b6e1a9839a913322647e08f8d053e36aa44cc89905260aac6dc48999bb60a547fe4877913221da07cc01b005203e26d7cdaf05520a7415a8d9c9b5f3b6c15782971b5d3b6e76d8d9e9feb006407d4dd19b2e3c8c14a8f149b63374415782971b6137467fa82951ba14e5602580b8a7270e749c8c17706a54e3e00b8027034d4e3614b829d1f394e2e02693898cae09e270ac043008e00fc70a506f849e0a3401291049f7308cc1144edb85463e02769c02703593ac67698edb1f720d9c7584edb86ca0d8c76d4ed3a0de3b4c1b48fa8a70f01440d6538580aa4e0e06380faa703032c07d537f849e0934168537d80ae016c2c5537ba2be0b729b8d19926e246ba9bcc12f26594dde101823aa6eb3d843768f64a6e746bc8cc817726e301640d2530185c60c22905c4312602482a9b7c2870cf54db62b884910add4dae8839369045e226c2ef84a10a714da62da81c10a724d9e27780308923171424853658b8a138a79acd8b09623cd29b1c05100aa162a9b0c11902c948be9a5922ea5270fec94983f4a6bf192c168535d850a0c92917d22f09cb4d2c116822b038213929adc115023200c29acc0a1012a00c298dc05326354d5e2c08f7ea6ab18641a65335846a4cd29a9c5dd0a254d46101822aa69f16942da84e0a69b18f487a914305054d2e0ff81bf04510e9e3a283a6a6931b6c23b525183fe49429a3c1bf23ad4d16171830ca68714b42b75341809203ea99fc2e307e94cf6369879aa67708141a753398e1e0d3a92fc1c124bd44ce2a9849522654cde08e822aa43b48748f888b511014cd621b9333823a08b2998c43704594cbe2019314a65b13c42f1532b8eea1eaa994cacd0fad4c9e0b981c2a64b196c13e532380b245e2990c4d3098216e298fc66f0cda16e298ec6e306514c5e98b8f66a637195c181827ca6331c348ae53179e860d7c786531588664c4e17183faa6230b8c183530f85c60ff2986c2eb0c6520e641c88bca39f22043a2842d239d4c2e3a291cfa39e22da419c1b5067610b43a2921d10660e9a8bad175104506be6fe8d6b028239ba0d4c1af003206a2984c12f22254c1e02980f8a60b034401852e7a5ce4c0c2f892e6a37b1a8c8de53038bd62b8a238c4710bc54c060fe879aa5ff179450252fd8b6e08ba97dc66b0c9a18ca41bc8370ff6482a97cc05304f91a3e344868f0c654bde14282cca5eb194c979c69d0c654bc63bb83f8a5df041c29152ed85de0fea975d15308ed4ba63d78a0aa5cf28142f28a06a5cb097c36dc85d10111b5636d86d50c654b8e32a848ca5c308040928226a5bf12942dc5203836e480a96ec717031a3bba96dc4eb0a314b6632782d4a5af1ddc3d552d5893214da969cdb711554b4604c81bd03e94b3e04c81bd255d4b363a38710a597015424552c98b6e07da963c5df0a2d4b1624a851ea587123c32a8516a58308bc95fc123025200c295ed2890f214aee3b884070f214ae6142807aa56f0f4c05581f2a56b06ec95752b38b4216d40fc52b18d1a18ca957c5cf07a607e2956c65d22f14aae7b78f21052e3c4a954c5b703f54a9e4348876a54b06ec0fd52a384ce00c287fc42b21fd4a863a3834ca53f1b4c291529d80da0b3a94dc5dd0f214a6643488b90f354a5e217922aa52b015424652938e1e45728f5c51f23d61e52948cad905a94a3e3a487b2a51b1cbc8cc528b82fe162a944c5dd0a314a1e2e2873309024662942c6910d1a1232941c06901694a0601081a4a4ff21a43fc40bd80e202f293ed2230bc549ee17683faa4f3080c1175277809602d293ac0270349085e2188217129949ce35886fa8a671a9429984f0a4e313ac28a526f809e122a936c43f045d49ae32986c6a4d313a42f1421791761fec10b52678242)))) (q (q (ReplayFast.packedGroup 6 0x3406d83550baa174c2fd88f507f20c3c5ea8cdd18a64ef44028a9f14d21ecc698877f0c8e1c0c38c4bd5884e17ec2fe841f084a2a125e6d32901bd29a62fd87890f6523d62ea85d30bf617f49878440919f2ae42ea85d314d2233c1b7930e919f29a4130826d049a2ae400680db0baa174c5e683fd06f60d0c60e85d50ba216c42fe859f047a08fc5d281f902ae036401888f50bd6233a5e6c2e314d12e962d885fd0b3e08f411f809303f12e7e012863297132ab42f589ea9587055c8f982e501b129a61308a69157217ec2fe84411a0d29a62fd85fd158617ec2fe8b8914d210bc5584b898bf617f4210842314e12d1e218842d15012afe0318a6c957b10ac57f493f8bfa04cc11f8b4891e717f40998137047e2eca0a4c699275502fe06282de801b2ae4479814906aa32f400680bf0072095c3ff9197127e2af41878ba914d62d1c5d24abd829223cc65e800d017e0d5401c82570ffe465c4008823127e0bf455e4ab38ba617ec5594abd8ba617ec55e833708862ace55987b2957b04ec5e3831b1a3524fe03e824506120c1c5c48d1b14d60b4449f869d14d617e42fd86e30cc22afc43886f71906143c60481610add24fe535807d0bf216b42cf8bcd127e03d40a9815509c630a459193a5157924fe49f8b9e979b04cc0a38b9f8bfa17e4063813100be1a742fd86e30cc20a0c641850f26852e265c48d1a817f003465e88f302920d5405f8309060e346c5cf8a6b1a252e7e5b185f90bfa2e245ea8bcd018e2e7a5eac5f90a1e057c2b74bcd8dee328c5e6881719052e2634e85f90bf619d437140bf801a23cc1aa80bf05fa2ea45358ba50c7a09643ff9197168f2d1c18a8b88968f1994141806506362df205fc00d017e32f255fcc87134e2f4205fc5f90bf6345c68d86f30d521b8c3358d12801b23cc65e8b99001a0bf405f8abf0dd22d1c5ba4b6d98f20c446834abf957e1ba45ba4abf82be2afa5a3c5f90dd21bb455f857109ae35225a0c44519dd02fe17e80bf157f1bbc3748d42817f0d5401c8257100e1f3c8ac80cb05fa02fc2538abf168204cc0aa808b0dd201845ea4b418bf215ba55fc0390bf217f427980f50a1a2afc04586e900be01845a04abf807217e42fe813b157e08ec0e2808d0dd2017c5a0c13117a92afe6188c250c8611da05fc5f916da03d42b8400d86aa23cc65e8b99157e05241848b410ffe201c8cb915f22b21f3c0068d0b0c92011c05f8b4717ca12b4687850f16d92f962fc85fd08ee13cc5b68be5026604ec0a38bcd018e04c402f807314da320a5f2c08b0dde001c6518bad8d360b7a5b6c5f90ad92d1e03e85f90b5a167c25384dd0a1e15bc099816102aa022c0308bb2817f342c0238649168e1bbc5d6850f01ea17e42fe8ca316da1a6c8c082df179a02fc9e14bad8bf217f4377856d19462db434d918105be2f3405f8b9f82a24f0a5a3cd0b094e11e42f68476801b2d0402a85110caa12345cf86ed00192d061aa8257168e0962006c65500aa14442468bad0d3646d41aa85fd0ffe20148af87ed05be02fc001800d1682068407d8133066e110c377823d185a42ac2648b6c973f0d543768bad0d3600e45cf916104ad2e7e1aa803904ae201c3e786ed173e2eb665384c90dde328a5cfc4a700aa0b7c05f800701162e0609980fa801b015428891b5091a15f40068b5509a2329a006c5fd05be02fc0068191038a03ec099833708862dee11e8c1c968f191c31e86490c6a00cc01c80431a1614442468b41067e353c8558b7a96832d1c2688bf8957f09144128821159a457c12d825704b2000c01c80430c6a180c31e86470c862afc17e82df193e2f9465985110b0e4c8a55fcabf1a912aee12b82590c8e2eb431e8ba50c922e7c01c804316822aec5c04ba7974e333c18f832318de205c5df4ba78d36460416f8bbf000e0c745368c6e97431ffc8cb831706220c645df8c6f199e2a9e0328a6c80230d04008888494cf17ec2fe8a6708622a9a561caa514ce10a45534abf96ea2ff46aa8d371577161c9cf49a780ca0a0a4aad37b0ffd23ce0a48b8712aa269c4798c6314d60c2455cc40b277d29ae33585f90bf61a7437148f394d62ae436885f90bfa0cac19380c700e623cc0984ab98bf617f46278405088129b6333828294d7102c62749a78292316c62186f3134d27be35d8632934f05245c38c5f060a313a4aac149170e0be4627495180ca199414148f382a630120a4c14905e60bd45cc4149829223cc5cc493f8bf225442a5895291e724fc0a493c104c209bc136824d0baa17442d885fd0b3e102c1808375071a0e2c11e823f174e05f48d780ad0126055c0b1848f01b22e8428b8b9f006213d4479493fa78216c42fe859f127e102c1c0838b0fcd24fe0a48b9890770f3411e47e783f208f20a4c2ff029232f227cc9550bfd05269e082611076052427c87e723d224fa4aac5910a411f9e2fc85fb157e25540b080f502a61f9c55d493f8bf217f4536893f02c203d40a98a6b0fcf150c5e644f9829220ec18193c104c2254c0b080f502a62ae45ea84f91799052641d826113de32640a4842f042a1ff445e8880829317ec56385f9157e15342d8859f085643fc3fc87e7029201f42f28ac31a3e17044d383cd222d347e2fd8ac70bf24ea455f4c9985fe09842ea85d30bf6167c10b8ac7154e0ff41bd837d235e) (q (ReplayFast.packedGroup 6 0x24fe2fd85fd08820c5c1fe42dd90a2110c1aa85fb0bfa24fc5c28b7d171e2e1c5db844115760c5c19183d70ffe2e345d4915f0d360b7249fcb4d007e24fc6088bbf261e2d645a18295063a31ba5a1c35504ae1ffc8cb915f062e2e9c648493f801a17f45a48bb3168624fc4f44b558e060d025a1c2a9054e0a445e88b43173a2eea5a4cb55054e2edc6168b48976f4c3c18e8b5096ab00fc1aa85fb0bfa095c3ff8441232e457c18b8323063a0f5c4378c0d18d632bc9878abf16a92d362fd85fd180a2edc6218441062e0c8c18e83d71882318c61e886f103246749878b4d16a22afa987c5fd240707ac837c1570481353e15489e890a3344c4284a71888629c26a4cb471a0d342e030808919df1f3440c4bef88862fba66ccd4f04b92e561c6876890a3110c6858b951732214264fc759073131e63288d4898b717f42fd844308812e662fd85fd18b61eca428cd0b1732327c32b844317de00342fe885118f20134837827898f316bc2cf911707221da2428ccef193e195c1268443001a29a46a4911706f6214466c82bd074231e288bc5b10bfa167c3f34c4f8502038a5cccd0b19de040c5cc80c108862fbc099800d06aa17e42fe8c4f197a00fc15289e9277a201c3ec80e309e608f4055816705aa1a442b64d498592013413c4c9f88862aca5cec2c3193d2e566a48b9d172a11145c74d49888635245a09117080e2d1a88bc443224535262218d071a92448a837c0ab04793526660813717de00341aa85fd0f1a08f40e2906f16c62d9c6a493bd0072353e0308d4f100d41be69485fd047a17440b180ab1a42145c91384fb1401353e3e780889a9316c42fe859f080e08f40fc838b168e314a6a1c08b1a6f1f3c4034d1f884a275a5eec44306aa17ec2fe838107060db41c28c0517ba305461c803f0c8e097c0b887030ffe469c1a083d7083e32ca685cd0b1a270eb400685fb0bfa205444f8a7a9a17304422185fb0bfa306460e84451842448c62dc40708812b6e27e8ada97cb191c5f24c318baa174c9894b9f85ce0b941458b9f05192dc66188b71054e316a618c2a9186133ce17280308c53289c2168a5e801b18a41e3800c997319d41464c2d851e301414882a91812327c6164b63998233cc1588b6696bf4e8c1954ab995722d7c62182ab16b12d7e15882a516992ae665c8c4b054e2d7a006cab916c6003267dc4d7016d2d8e1478cbd19de0acc15882991a262d8c64f8c788c532ae43148c1c999733cc1528c529967110461046298c5229c61e68a70994700fc0608bcd04bd18a63148cb3157200346518cca999f055c5f74ca3851e17ec2fe8441198233cc14c82b11945332e65e8cef0566344a5ecc23f02ba07e2311cbd918210a2e311828b0061331e6218b59055e332a5d2c67105192dee14683288c532ae42fe862916f52b0e0368069065118a666385d31572175417183fd0686094c006828f0bf217ec2d885fd0b3e333c1bd81f703f208fc5d281571586188c314828d2639333e2e98ab90baa0b8c1fe8345001a0a3c2fd8cfb061231d4338906f0f65331e2ea85d315720b8c1fe800d06de0f342fe823d182230141548763185932ce55c85d50ba610749898b46958717542e8815d1585252e4a5842112c52d1e2fd85fd17aa2af65a38abd1519329e8b0825e98eb31d465c8c43052631ba63acca7187a0a9463a4ca785320a446254ca398fa2d9c64fc671193301b41464c838d320b7a618c2b516992f9601f825e97b3302414c8c1897432d446378b59052a310a5a8cb5105220a6c5a64b5196a20a9c61e4a718bfa08f2479c135119f0184044400d94e22ae400680db119e23cc18382610ba6175498a8bd91a0d29c655c88cf08ba3072479c8f3119e2ae4538845b1a0d29c647982e5119e2ae4006835514e22f946218cc117424ef25f2c44306aa30c422e8be4986317e42fe8c53277a2004411917d066e2f2c0998141026201a45b34be588ce301418b831106324ef45d98c09190630d2538c8f31572233c17b8d07063211746088c310dd230d2533c745240523ce47985fb0bfa299c538842b14cf233c55c85d30baa4c544798a6697b317ec2fe8a67085629c62168a7091e710741728ab9119e09841e1846717b223cc6274bd98bf217f418982cd02ae4f0a479c355001a4ef44008823100a20f455c88cf0786119c13080db061e0b942e985d5262a110c479831517ca0b545ec917d1972333c66593ad0bfa08ec0b186eb198d321e099823a97b32efc5e886ed17b12f961aa93bd1002208c40387cf0fb200fc1618c8717ca2efc5a18141066d2f962fe8be50475321e16185b10b3e07e40cb819d18be1d641ca4be58182036c2fc813302ce0cdc0718b5909e601840458b6d894e15b2479c2cf14d60cb2467cab9001a036c46788f3060e2db41718bd496db233c55c800d01b60d541838be506320c5c68d8c4f178e2db49de8c83a2862a9a5f2cab91a0d2d065a08cbc91e72e245f288cf1572003406d83550bfa0c1c17182e511e62fbc6128c830479317e129828518be4e42641c2530b62167c05581f9059a05dc0ce828506a6317e3168030984b17f449fc3c9047923ce2fc85fd180a30449de880110460cdc099814111e64f0c49f4bf997de30825f2cbe517f22e225fec287059d2fe655c800d01b6233c18783cb14d20e525f2c8cf1572) (ReplayFast.packedGroup 6 0x50068d791630b8a45a2583c55d0aae2c1a9ffc65522f14ff601c864304b94fee0bb93f980ae06b29fbccdd02c92d8e02c8b62a7eb15742ff52538b16494c8d753cf81ea1b0c9e74ccb832e332a9f9c2e306494efe2e6819f277d35de6bb85fea7e31bbc7a853ef84da0c1a9f6c29b157d4fae19889f2a7d3094c12883f4a7cf1cf43c853e586564f8e039828ca7c3336401853df8caa194c8cc53dd80a2069a436c86d0ffa08429edc2e524014f6613082e3080a0c229ebccdd060d45fe03a917ea7ab01a40184ccb840a332a961d2c30a294b2e28692caa7a7024c66e81688c37186c01853d18e561c429e7c4e70ace145a9e6c63d04bd4f2e19889f0a793213c22653c78682181412f53c1819a13c29dfc48315b24d8c9be805ca27744ec109514989ce159c8a4878085df13a417786ae8f8f1f1c29253bb8a5616e29bdc2e306151f1e3e3884c90270f249bd473b967a484457b47298caa1222356c73b0e5218ca237d19d0fad11ae35684f084d711bc1354283850611ac40953b785021f2a209c87100c6104a9d9c56922594eb6250807aa753014c83b53a59f76418c1ae8edca7270f9c14652618c2a4982956c05b25594b66245848922d2013c96c5391870e4e2602b827aa1d3015c874537b84c20e729b3d39307294cae0bb8350a6533bc404e82d4a64704b403d531d849a0944183442b885610c45825315850e18ca987c261060d4b26130830ea497132492552c58caa1a8436252b18cae09ea94ec6a30d89498630f86c4a4b3127404e84e0a48f0a1416851d7820e148285bc069016542c681c90b10dda42da8dac05522f1445e30c86270d8943ae24e84e2a1d3195c13e50e185c64a4a84dc121225941ee17483faa0ef196c13d4fd1894214fa7dcc2e3064d3df609680309de30b5494e80b487870f0c2334ebb80da02da6aac53b0a7e12642b94d49a7464cac3624d3d8bc61a9437084f09a6309341c94d2d95b207d2542c427083e2a12694c33113d1346e214880e901710844054d13999a351c3768d509a1f0bc430b827c9a0f11bc2bb85b899bb03ac078803099b317240cc9246999f41ec778836121c1332e1a18cc0998f16742d581f4998306e40be4cbd8b464b22659c28b051932be0de807a99230464637c49d257131ae327917898c7156c2ab854512f1316e45a91f107b9024647088e30061023e93086fc8003023c000809098a70e741c9870906a5310e21c935098831b4c8f546258c4a093c128862b0dc60c9a61ed12b1ef92e361e18b8c8517093c1454c358a964e92616c2ad276d125e1b393ba88d711ac24b4bd58bf62f525b1c65916c530960dd8fb884b701ac9d940ff819603fa122c24504b5220e020888297f306ec5fc4c15868a46fa608c6d30f3130361ee884323e21fec45a8ba8981314f429d84a126cd2fe611991d6910f15d444345478a8e4b12299c5e301a614ca5f9c06f097e12925f7c2030bfa1dc42f14bdd8406089a5ecc231037607ec6db91f297ab15dc23785cf17a31d242dc4bcba17a111484a4bc7824215b25dfc43308cd2eee0558692976f07542dc4bb3a1d2415437490ea97333ac477383571d7521ee6d78b9910f63e341538db8975310bc5d3c7970b32084a1f8c3f10bc52e666d78dc91f420a547f74b8f8b8e162a5c6c26105a92e1e751835f1d392e1683b909b06ae3f425bec26107292dc62ad925896c7161c2474b59880a0b8c137830696a31a1c9584b4d878e119a5a4c0b10d220b525a1c5fd0475233e09d88ce95671e2436342dd85ba003447c4a7580aa19548da43f9812a4bda16ec3f905ba307241dc25304a20ff21d5c74507550b7622183f91a2629d42cf85af0ed22acc5358d1b05ba2fbc0b08d0f0dde32f21fcc83b07f12b5e357863290e3091c43845098a120d0255dcb71198d0fe622185fb0bfa11041fc4a7594d22aca428c05327110fe655d82dd08860d541fc8bd515ae071453a838b071e068462d8c5310a22d0c5a48133184205740a98b67179600e466c4b498c6a192432386431a7a355402a91b49687332c6604ad7888617f411e8ad696831944029827895af2f5422185fb0bfa32ca53ac5b10bfa167c5ec81f694e3057411f43f988862d1c22185fb0bfa11041c2836d07060e04221800d06aa17f46298bf319ba34c402181710c8e097c40287ed18420fe411e8417038a489c0c7485188862fe23f3c78d0f650b7616e885114e21f9c5d98b851842307453a831d0c4529d660c8355062e0c8c18e8c0d186a302434d93ab10322b349de8c0507420dd460a493fa2c24ef23f3c93f14e20b7442884430fce2e645e547e788861f9c5cc8cc08fcf110c2fe87e702ae08fa3f3c443001a16c42fe859f0fce08f40fc838b14e91f9e22185b10bfa167c3f3800d16c627a41c582cd22460c843c68d2d0dd234a249fca7105ba21442218bc7199e445c68385d50ba62b5c1bd893e95af333c0068a75957227a418e82cc94e30b745a0800d14e220ee22185fb080e1eca16ec851088617f416e883b176529c62fd85fd14e229ec2108ad694e310a42118a7487f3110c61242dd94e20b745ee8b8485bb0fe416e85d50ba62d0c1fd8313183a110c006930f184a32f45a889e896870b7455dc4431a910fe616e84430baa174c1c0836f07f2352216ec85105ba0e045e382dd06de0e0422185d50ba6))) (q (ReplayFast.packedGroup 6 0xd4c1cc5183820604dc8c1822e97972f2c821518980d601bc8c454fd823a310a91cc5cb247153ee0dc8dea81e7177c2b5847f01e6145295ec6c3257953e62e584e2a9ef14349c253898cb64e22a7ac37b232153ce2dc84c503f553c61018777087a0fea444d19722be44dc30488889bdf53c47c582a31bdd53c612a82af1bdd3a6e74d8e97096235e26b2c03b1ac953be32586c4a9db10fc09787ab0bba178429f85b5045d53aea1e915d0e1e178aa74c1b9032e52d2a73c30711f153962b785890ae1538e06480faa9c30d5c84654df8cca1a648cd54dd84a609441ff54db8af20d42a6cc7a70651535e70e81351b1553568aa80e6a9a706f44fe53c1a782178aa68c69927722152a67c4c300de1292a66c24f04a20ca28edc1b923b534f62fd879f1a79532e2e19186a99319b498f84cd298f171c24754c58402089a972c04725ca11da84ed09d1db948d691a835b06ca3eaa91acfbb06be418a84ed2352139530e118922c96e30b045d241db83de076c2dc45978da6153c5b8889510ce2b2c28f85970f2951eea3d822c981b10bc6064c5b8676316c44054c188c2115c818511181624aba4bdc203222124de4bd85eb126d52fe1e5826116a20b3aa5ed2690c65444621c9110a9770c341c5830aa9730eec90454b787a645b2a5ac3cd1bd552ce4018880a96348844368872a95f0ef42e08d76a5fb4bf43d5525395b2494aa56c0ef01ee00c2a55c22923a608ba6f8cdf11eb5466e8cd88888a13180c306850904bd2b5e2bb85790bae176456b54a99d4e3d9c1b38f4aa94f193c24740bf8d3202fa89ec581227a0412a52c35d06c23c6aa51cc21183e16e2795cf5b07b23caa9e3c819159a20b49e351b58c9e46d2a30d46104f5528634c82e0a93f19c4a4ec3e5051a01dc2dc549b86d22152a4cc01f002e02daa4bc2f718f141e67868f3105223c7a7e9d0791d6a3f4c1b08faaa0f341e476a835f1ddd41e61b4835d20f1525609c8e1ca9271c14386839aa92305c40c8548f8c8e0da4021825c9a6f00ec69b808aa91b005c1728278a9174e149c184dca9130edc8f35187876e461a9ccc4312731521e0dd81fb17b20564a42c1ff044d4efe0de8231022e089a938c0ad0b9a11f4248856b277e13740cc826b01da49c25a0c2ff168121662c0870310b1063e0b8818e86ff0dfc8ae548389da14fa94cc545253152060ba8208a8cf10cca33547f8bca51f62f385eb149534de69b8244966317d42fb8b30a8db451c13d865109c151aea35946c8fa318ec25880010fa211da13ad2b1061a09d2a3dc5cf07a207ec0fb806900964e7230dc24d0c3609eaa3cc04d28ef194413d54758af615d40d65331837608cc9984d2d8b92067c69654738e120d329c4c391271151c631d887108ee2114406545f83d602ca8f1c5c923c530a683c8fd306ae4272613cc271852178a75bcb8f0e81343e1ba82f307d2517c1a880271a1d38561c490769c1f385475b8e0f008a38c275bc03d00823adaa37cf9b1f820a747c2546d9e0e3c2c1598f149d673acc1b08fc6a8d751ac15482a51ea551ae79c82ad1e5d51a61f392de87531d141d454678806119a0a5d11302060cd40a5489d912a227443391950bfe164428f546582ea0692a31c5750af21d02915c11d045e059c88381c119b9148e2a6922b10e6148aa30c019002a0d3c310828ca8bf006400b83e905e60bc43138350a8bb190427e88b2a85f04cca128561161548161e6920503fe2f62977c12d286948ae43392ee8a4b21a42c885248a47148c2ff4107a85e21cc08344858e66171c242516fa2de48aa637c09d18dd32460578c90950b109454252c58a0a4b125cfc24f173d00461258010916701044594c5f82ee317a9b4c1bf26d1216e42d8588a89713a435752738e5e16228ebc37d17531c243a0486d959644d45d4459588520856369944a8297052c06d9272820f041c2a685ff0b22085493f91d68a471654083886d0a45516e3a4944ca8b31d24a2bc6e1289951561d7844aa7934f2443e5453a73e013c24786590ed1488691085fea8a3157c9cd4dd9877611426e7cdcf1bb1513e1d78814a39b47342ff544d88764b5aa25cacb0f3151263cc941f8da2507aa23c65b0e81227e1d7889ea88b0c349588306a88702d41695441850e0b4aa1fc6530e813a2e3bc877b16a244943a587689c1338240a08e8aa87b15ec2bc834ea8771b84a0f5439876e2052a1bc2ed01b150d62738fd096131574584543396a20b52a18c08128610fde0d984310e8a0fdaa18c3b9039d50be89a942d820e08529a7c0b1269d359e6b385fea8270f24a09534f8b9a4d3c0fc542b89d60362238c57708e150a60ef82d2a84f158c2ff54258aba158c4b254238a32146c27385709a63094c69854218136447aa0fc1210ace5076273853aa8371b0c3c8541986364b5a94dc51b0a2e161c94d54178af615e41a95415850a32baa09c0b1223d47fe2fc91fea823127c33d529f820e4a7a7bec1271ef94a9e95385fea4e7139c2b2940d0a2e1b44939540f866602146e4540d89ce159496a452190d214828efc633224a477a6f7cdef1fbe0a548024b098a962c228edc5ab037a476aa05c27f0da20ca2a04c49f0b714a6636992990a3d28be2f58a2ea553168c954527b8f7e49ec01854078372065c0fa54058da628caa01c18915d900b600d802d0349) (q (ReplayFast.packedGroup 6 0x1e3caa14c9b99360e8464985790af60d4c1f08c96ab1b15d42bd804b2b19564e0ad8936a587175c2ba92c30915563eac78c0a99370e8c64d559186aa0d5ca1e8c92a7ab01242bb857b018e4f52ac7c5750af656360ef81a6ab1715d42bd93dcab132fc40e38b64ab0f2fb40e38b60aa972f9c0e38b56a9c30d94a7055438ca6518aa11c4fb1a69427624b83e117312c96592855b0aae25ca592c9710ac62c92298c5f90b4e14c42f14eef8bae14da401c44f10061e6224bd09d092e3ad41b28eeea2ef508c2b94abf894e4b8a1f9c69b157e45dc16f43f187e60fc2a92c7b30eb21e42a90c177034d3c3e7878f07088a3c2aa8dc3cb06994bc610192f0a8e300eca3847d180761f4242cc36110b152c621094b09ffb011c7fe48f3806a23caa0ac099282953de0239520a8df08dca8d471d8c861c7223dc64908f546f617b91bc96ab0d845aa4d6580fa35929fac15529ed04163228104966317ac5985365809a5492428c30310a111ae06b846aa653005499453498b7e4fd2885c38b00ae069223dc04708f5401616781eb05a13ff6324934904893fbe02a8a750a224d949714fe9807e13ec09c80e29f0b3f041518f849f3f0a6c14c954a9f1b3e347f48f9f053a3f7a7f4c297052241527c6d0051fda0aa47c54f818c8a44f26dccf811f1a442c15982b11b713e367c08db31fd20ad47fe4f819f023e3414d829d1bb53e367c08dbf054640da7c0c29905420a7c6e44e198eb20a4e70c829328de0a641508fa09c333864aa182a5055a3fba70ccf851f020acc7c6429385220a5c1494e138bfa178c2d582289bbb420c77c8359215d36166ee8d8506b23752708ce131c320d6c7084f3d9e7a5616ac286e90dda3ddaac2cf3b0dca3ce2ab3c35d2acd180687a8601134d560e3de87d2ab03129c252557fa3ca16dc8d854ed8dc253b2abec0ab255d55ee21f86e1025e53b43ce92fca4bb1b840dd843f025e53b411785b324b955e61e885cf04664a92abbc1ad006206f4455557584c20f241664eb183763ac2ab9c3b7238d55c6056911e9b3f0acc1568d9eaa3f10e4621d51f188555aeab58872aadf172c270556d8bca24daab5c427042955a63698546aabf109c60855118d0212da999c0f508db1014a88401d88da007401785c72332557c5c75235858e4e42759c23103763aca8fac231037647d288ac42322293ace21f93329d6308c49994b9997323ac41ad835f1d6530a691a8c28aacf0d8c7a0402b8056239c2fb85f12ac5309621b8c24a2d7038c8b58c8295b308c456c556588463042015c5e90bd61794015556388da24549468910805711b400e802f00560094048928d11d548261df9208aac30cec20f9064aabf1cdc0d244718ee211c25eac1bb17a94b262e4858a88e317f410184709f8f102c9644b999d622e641ac835d1f8d51e61649478aabb17642e985b8aab7058407e55598ca618caaabc6390962041238cc703105e2a7c5aa871907ae1dfc20b51d78cb6475aa92c2c51c2943ee28680fa916322c487d4d5b826e356aa7ec291102d4d561c69076a3f706848fd4885848e199c4425335a6aa09ea97fcda505363e1a56cc1bb2a4920e6505883911f2281c46888d3086e4cd42d28ad925fd20e62138a09140e53f44fd8881116e22ec3f791952aae26142e088390bca461c9fa89f9140a05fc8d589feaaaf53f44fd88d111a6316c90289f8a22b1704225884710962b2c3f79115039920e63a28839110147e68fc8880a38f0cd42138215238d55561e789e884d7138c26f847f04d50a4e1499036aaa706cc68d55518bbe144a6ded2012a1d20e641c8dbca6db110c3d94dd9a4024db26dec1b5067636f2572c32f1bb128265048ae4aa9f06ec11891c4906f06dc41b83a8a53f153c94f5469884a23e2504c5eb14114a7e214929ea85b06ec08e8226a53f4a7ca1654318a664b5a567cacf286147662e191d8a64b4df49924fffa2e651a27f9cfff1f0a0d7c7f9437f8e120dfa7fdd54f206a3fec1488fbeaa9f553c7cf82991f15553e14982a51fd9553638b83b11ffd552e6df8db30522368aaa4c3bd1d49551e06390f2aa8b009401781c31a0d550e7fe82a91fd155062b58516aa7f012c0d55431aa7e27e287fc5c1036a50c23fdc7fb21fd2b3e0c38189159d37b620f8decaa7f062c0c38a04aa7b0cd449b513780ca44dc08487e3102154ee286924aa52b193c94a471f8efe1c7aa9cc249018a01843ee553787ae0d4aa9ac5c9233154ce454953308f50416022810483bb01ac0ee80b2aa6713cc07e4b5582e22d52a98c5811152220aa97c04f25c554b63a3834ea78b4f1434146cb8f1a1b2aa95d19710e1271e27e8581138d3db67bb84b11ed902d625380b4aa530fb41ba870f06a1549e1c69324aa4b02aca8c5213865e484aa91c44b10961fbc8c350e5a57e226a6f9cdf30962439294fc7f910d24a7aa90c64908f21b6e36d8244aa3f090c11f81bb24f1547692f85b8aa33173ca8c551b81560592a8cc3d303f531b665b8cb5074231b2a8bc6e90de6352a89dd13b089a16644238acb0f2d48be00987e102112b6608e922f26c62b640b25515846a119aa89c2030bc554461309310aa1f1cdc33b550d840606ec1188228aa17173c1e681f8aa1306ec21c9278a40b173c9025507814a07e2a82c73723c5540e1e885cf17b1540698f8692a9ff) (ReplayFast.packedGroup 6 0x169c2ce84e109c6143495649218aea15ec9fc48cf894e45922bfc3a11925065602685750af60e1c0f281aa8327064c4da8be28327064c658857f0eba32520c9c8cf032606540ab8c0a8fdb013c9ff41958326010ca958ca50c7a0da412f880722b2233c0ca8c9d020a12ac65081631815065646789210bb6175c2bb857b009e1fb4634824f00da337492b4193808654ac652863d06d2097c0c98c9d032a31a43f6d52b194a199414b88cf009e1ffc8cb892104aa15d464789a7177a1fb424784cb25951fb630e865527aa0c2a0cac8cf009e15fc64a82bf00da4b6405941939242010ca958ca50c7a0da412f880722b220143f687ff232e233c2bf8c9504aa15e42ba857b0b0246cc0828937094e065414782bf18d219944d38bbd195a4a0c0248b8b01ba064c0b88c93069e0db41834cad8afe325446782bf2a5609548028c0a832b13cc2ba8937017652640e2819501ba4d045c549b5919e012cac7499d82be0c2a467cc8f133a328446786ef1959233e4ce8ca1119e1bdc65248cf96a62674650814700720a9caad88070f9e15d433589b5119e093c00d8c6900c6022c25384ad294e32724dac99d19421bd4654499d96a62674ac5952b194926765a98039054e556c40387cf0afe325448e8bbd2b262e2c0a0808b00c631a44da899cab272d4c15380392ab6201c3e7891d177a0554acd9593268632945a98039054e556c3ff91970afe325465693ed18d201cc5b8559b854e00e4aad88070f9e24745de87ff232e1bb4656832110e231a24dac9b5191d562e49082551a9e562c185559389e614347fe8c9cab23192c349558b8aea129c2588c9d0a161ca2aadc57f192a43d4323863d19621d7c652553f8cd6233a6a7c5751a9d54ae2bf87631929523e2c084fd15b90e0e2ba857b07060794a9f5471896251c29fec3852a854bcea958c68a5b307ac60549218afe3254490899d8ec63292490cc8f192e2484504878d135124863bf8c970afe32542308763194a0aa44f483cb083515fe2bf8c96919f15e42bb864b25e515fe6058c8f0afe233c0ae8c9b18d2012403682a50aea26744908ca505864e7c4f480b7193a0c1426b8ffd195213d4650492192424b2e37b8ca0933b326c634806d0092057425380b7058632949fe8c9d09563284490c9211351233e2bf8c8f0aea2d4c4678ca5133a353e25384b1096632749658ca0933b00e4ac882a504ae201c3e78c9b18d21bb448e8cad06422ef2467cb5300720a94ac88c9b18d2093c2bb857b04ae201c8ac87cf119e24745de8073018e00c40288be3133a071cacd499d8aee15ec1278073018e00c40288be30ce22484654864327ea0c8464e8ad708f219342c08cb0923b018409d808a919f2d4c01c9591054a095c40387cf193631a42ba84a7123a2f8cac58051038a529c64e84ad1942248465486e9195a0c844678bbc923b2d4c01c9591054a095c40387cf193631a44ce824f075a16ac2ce817f038e07e4ace8c9d095a328448e813b177a0c8465689210dd232a2490c3050a1e556a48ec4ad194205842bb85750af6022449b891d00c211d42058bbd124208e407b92be8aff323c1529591193631a42ba8b8b007e095c40388010fb21f3c4118d4f25b22d4c0a0948f094e15fc64e864f294e122402c84f317c6038c0e38007011115fe01f959104ae201c3e787d9100a2a7c3f6899d0c9215fc0e38089000e00240718475032115fe5f1838f06ee32c464987030afe1c6aa47c14100020edc19b52d98ce22e2c12a857505864e7c4f48c9d0616192c34984a709ae3ff427b8ca09a9f2e2c01f9591191e0a9412b88070f9e45643ec8c9b18d2093c1d685d7194a4b642318d4f2b1a2f8ca478c9d2b26567c8d98ffd196212ac3c58ca102c608fcad085190ae556862ec85d70af215dc2d385a90ca615c43d986d50a7e088c3d5559f89e613dc65081630ae5564e64e8ca5007e095c4039159094e1bb47fe8105195a13cc27e8cb1195253de3c786532745523e64d8c6900da093c2ed85d70aee15ec0278031136a03629fec04f0aea123c32a89a89a9f32946478b8b007e09542ba8b5305aa05046a7808900020c2c00384a70962038c64e84f30e514b666528c8f133a0eb42d4859d25b22d4c0e38be3071e1da296cc1c51716326c634824f0bb6175c2bb85750af601b49fe92d9193a013c01880d902ae4a0c49b84cb028a328296ccb8b054a326c634857529ee12ac6508163126e04dc96c53fdab1a2f8c01f9591054a095c40387d9193631a40c488f725b32ef44dac6ed064232b24cec99d16a6326c6348b9d191e3294acc954313531bcc654499dab262f8cac88c9b18d2093c1d685790aee15d42d5859d00fa0aac0e381f9133a26d49fe8cb1291e16044038c9d0f9e5664338864f191e5674319959f1716050400089a9094e1aec96c559f84aa0c2c4d4559d8aea0154a53953b094e566e6508147000156661d695978b5216743b453fdab221674ac983ad0b5601f40fc8be3038e0aac4ce8043193631a412a954319524ff440387cf2b2e2ef403080890276323aacbc07d049e17642eb83210d5e15e42bb9432ab2756442ba81a9038a0eb42d5859d0af606b402581fb16a60aac02c8c9d0c9256545c5803f04ba201c3e787d911e62ef42ba8c8f028202240008007095a038c65084752b2556560289474aa87))))) (q (q (q (ReplayFast.packedGroup 6 0x26b464f8c58935b2214688838d1a99221644282bd04c2099c63b9527191922164f48ba504da31dc9aa8c8c870709dc1c182bd19760dd4636438384ee0e0c3288885135a09e402b859d0b5607e42ba8cb717ce552c8a549ad860232ea442c38304ee036c23985d70a3215d42d5859d110a07e45f38cb7199a552c4e34885870609dc44280db2975221632885ab0b3a09e402b81f907162f9c38fc0db08e6175c28c85750b0226b456e81c709fa33f21c5c0db08e6175c28c857516e6523c5a24277870611cc06d86510bae15d438f8519071622145b984fd04ee09e456e80570b022d1213bcb7309fa036c0c980c3061a52ec1ba8b4504ee2d6a442c0db032615d42d5859d0282221418694bb06ea07e458782b115b62fec2c081c713452b6e02080c315b52c3e0618cfd17d6334c27e82778b0209da442c0db08e6175c28c857504f227a402b82b117d6523c67e438b8e3e064c1c1804101861944130888502820e2c67e8adb89fa45aa1c5c65107061c7c13088850aea16ac2ce838b02fe16040e381f913590e2e0c98651057a0984442828f0c8a0104234824d0af215dc1c5866b0c661a5456d8be1235a31da56dc1410186018c9d5917510321f341db8088910b036c23985d70a3215d45b984fd15ba16045a291ad16c11c7e2ba871f04c24b9a1c5c2bd051e064c061888507162ffc5a283f317c1221615e828f0326030c68c869b175a207c56d8b45169e0dec442870316b52b6e06183f318ed1c7e1c1871f156a33b41c1824d2a7e064c38f8ab515b62d840a08041018634645d683f3103231dc3e68671114a5644253808a95b70ac45b04ab587160c045f58b45056227a238fc5750b021c7c18092e68e3f05fc2ce85ab03f215d46768b612b0e0ac44d143838c8a064c0618355049a0b241c18ab52a7e2b6c2c08b0f09e613dc68c8d0d175a135cac8881924c2228438f4b0f818646cc429915f175a346256dcab5070619142348adb09ee0b240c980c304922c3c34d8bad10322fb4686837b09ae335cac887030cc245025a0c31d01b12c3e126953f1a312b6e55a8383059201040c980c315b52bc609b8bb095b70934a9f864508d219441248bed1a320dec34d8cd705be1c0c40c9153228211dc3308ab7894e1a4a55ac38303262ad46768bed06f6335c5ce83a118ed2ad668a85810186220c42988a9a2be320a1c1c2c918f211cc06d85d70aea0e2c1ba8301081614645ce838319a633945f48c71196a13f42c08299156d0e0e5ce83830b022fac1d08be08707036c23985d70a320b240c980c30aea0e0c55b8b0f04ee0cc45f3438389ee13f46a08cfd09ae0e0c2bfc3a119110e0e164827d8ca2477213bc6452366214c454915f190633f20c9c575032630fc64b827704fa31e4a3c939f05fe0c041c6838107160dd464e8b8b195232c464a8be319261914a98427d832630fc13b804d192e175c2bc85750af609f464e857f171626cc6588ab507060e041628be325621604654851909fa2bc41b0834f19252ad60c98c3f192e26ccacb49b58b521da24d9c5790aea196c1c6878b0e8126a602682c528bd25661c087688aff329413e8c9d0c76064c61f8277009a325c17f9527196225641c0838b06ea15fc64a8be3192604cc2c080452a6525660c98c3f04ee013464b82ff2a4e16a42ce895913430b143b4457f832630fc13b804d192e0bfca938cb1194a09f464e863b0aea0d541c5837517c6324c2c080450e0624dc89e815f0956328213ec193187e09dc0268c970cba15fc17f827d25f115fe2ba8193187e459413b84cb0cba4ab40268c970bae145c180917104fb09e41c08375057615fc64a4277992e323c0c98c3f16a609f464a83811366071413b8ca513520ad44d08301171632a40a089b5193a0f4c8a349b589fa1f4213bc193187e325c13e8c9507022d4c64785d70aea19443af82c7177a32c44ac8277228e4e4400a8b8b0602327428c8be3195213f42c08ab705362dc463449b3832630fc64b827d192a0e045a98c8f0bae15d44d986510ebe0b1c5de8cb112b209dc8a3939100662e2c1808c9d0a322f8c0a08ca909fa16044e391b315e221740c387db01d126ce0c98c3f192e323c6528b95135332944d08193187e325c13e8c9507022d4c2d3859d22e2327427084b113664ff48748cb113522f8a4d9cc9d1716175c654851915b526a65a98193187e325c13e8c95070245c464e84b1191e0ad42ba85812aae2ad442982b925e526866478193187e325c13e8c9507024c6c4d4427d96a6325c0c98c3f0b5616741d68c9b17c607e40e3827d194a26845a08b8b00a60bfc4da8d4f2a4e26cc1b38cb09683268413e8ca5032630fc64b8c8f168245c45cac30113512d066478b530282268413e8ca5032630fc64b83ad19362f8c0e3859d0b5607e415885a7193a13843e884b109fa26cc65483672a8632c24d0c27d032630fc64b83ad0b3a16a45ca427d96a6064c61f8c97075a326c5f181c70b3a16ac0fc8c8f056209342eb85790aee15d4328827d16820af433889a30c6626841c68cb10b0232749569165229a132435d851693432e2c64b8193187e175c13b91470602327428c8ca909fa268264dc5750af6015c1c581ac9683326c634427d832630fc3288c9700a60bfc5a0827d057a0dd42bfc57f18d1302e0ab90b6977b0b1ca3b49b58aea) (ReplayFast.packedGroup 6 0x2d9422f81eb02ae090a330c45306462f4c3d387e68c130a4422bc45718f5082e01f83550aea082c15482a7052232145a78c730ebe4e7c6468c7f0e06191c2c0825f0f822012105c03f06aa4ef440387d90415180e0828011007e00141ec83550c0633c468283851a5e191c12f88070fb2082c38a4603820a004418f803f06aa33fc68c83851aae191c12f88070fb20c741058bd6820b004401f8255000a0f6419c80c306aa15e42bb83ad054a18141c983990ffe201c404915f0fb2217c5d68105049e320c16f86950c061824330831f1866354422a86530f1e18cc3388d4b0d061bdc25386c51a8a13cc07181332b4208fa330c24f1a56349c33a86458af215dc97a410581862eb464183a1191631ec64486530f1e041409b845786462ee2082c0c301c613cc9d14011820a004422b83a11875115e0088bdf000a0f64628831f18c200f40618bad103a1f641ec8c51063a20b2008c00507b2198433189ad020a1984331800507b20d541c6881b08ae030c16b824901b6004402f806d063e2fc45b29589007a05c415888f30f92457c44287dc88af04dc1ec83d7018615d45ff8d2b1aae00f4381845705be206440e88a10fb2038c27992ad1a7219142c0871a88af1a646a8830108ae468240dc6610cc600141ec881b06420c74695481b87b22f5c18f8bc88e33088c11e471597920c846954663820a0eb433083a1049a16a42ce8c8b0cc61c4c38a850919111c5616b85750dea1bcc6408c8504ee31fc26491648cc3041400283d901860d545d6881910361fac33083a117c2198c63b8c7b007a301c22a87150dd2322238ac30111f20edc3c6871929221c5450448a584de1b4412682d70b4e16a433d82e106022b5a330c0c3175a2074368800507b21984137826d11fe19c445248ff849a030c16b824901b6176c2eb85790aee15d42bd863315ae1aec18093ff17da3414684803d02e211a43e1805f168200c2330c8ff01862eb440e88190d360eb416b89e9229a0acc158866118f22d845b4838d07062de2330c0c304922fdc6888d33007a05c41c686611a9923fe15e88a5ab320e34170c6ed1a2104160618249020a0b8447f869b175a206440e88a517d633b401e8171071a34044e382bd0dda33e24e3c66119ea453418086e919f922963ec80c305ae092406d857507020e2415c8bed1a3a00f40b886611a124ab48a684f3061a038c28581451a19198638184690c8a1f0c8a08661114923fe00283d911fe0e044d6cd05063e346247fc00507b233c418f8cfe910b183c16f42e1820a00141ec8c51063e0b82417c6ed18b10b866308c490dda09763b18c58820b00141ec80c305ae0b8461d8c49189a2f7c628838508a631940828c61175a206440e919d0fc64fb45a58c0303d609748378328820b05c401e83d918a2041440e87d9064620b65da820b841623da12ec20f044609745da4105807a030c1248c83275631743078609105e20344168c590c9619ac1918bb500ca269c3ee828f0536214c3498b4b094e13440828c54905b0a744a8882c905f00f406182490f720194416c3231769184614e8c5885c300141ec83d705c20e045f68d0502e2184422c8c1a8c230e0463b803d01860b5c30886d1175a20648ce93ed0682306c02682c503d6302c19446119a0a093416b80db0af215dc68c860d04de0c3434e953f0c663444330829d0f4e030c2208323041e2f1409b91368c1b346468280c3049223e43d384410646083c5e2813700ca112c08488470fc22b2c009879911fd0b8612680c30b5216746768c7319e20e341708c83175a33f467f8509aa7e1da2170cced0186206440e919d0fc6305c22a82e108821e9c67f93ed06821bb43748cf919fa0c0463c42e1841e088c5e1825d826e019408440058186001417085090c1a2fac676838d04ba3402306c38107122fb412e8d1c8a1331246268bdf070a0b6c6328819105a2d52170c00501860d5412a803f05c205c43068bea85c314249e382e08c1b030c1aa8bed17be0e1401f8c010c8e097c41787fe86832d741c08b608023093c2ed85d70aee15ec33a8321051a0364951400581860b5c12480db06aa176c2eb85770af6001441787ff0c0a221401e817100222d541a086110c1a0e841cf82e11032004c02f8663049e19d4190828d01b20c7c018826718a1221600283a1073e2f8418f8bf0905f457c16d4005800a030c1aa8bff1a3205c44178c610c0a1ffc8af91a705c218341a0482f81860e346ab825d96aa0046417881b05b500161d680c305ae036c1aa85d70aea2eb440c915f159a2084002801104ba2fb43028bdf071a300413b83a117ea2f849569165273e132415e8ab50a2d181601f82a504ad09764168acd018609241aa803d02e22d541a083a1073e1814308825f0026017c12e828f174a198e63b8c8d071a30ea12ed17d110a2ed461d831d18a100460618bad0dda20644168acd06aa00445fb8d111a9a00f40b8838d0682316430282a521e900465aa86ed17ed00160618bad103220b4566881f0d360b5c1aa825d17da00145fb82b30cc64ef45ef838d180218e43818010800b1f3441683ad06720d542ba875918020e6413b870317ea0d048b2939f076a0edc0028009094e02345a2425d81862eb440c882d159a0eb419c824906aa00f40b88b5506820e841da86050c220974009805f0dda)) (q (ReplayFast.packedGroup 6 0xe0e5e083a117710dd6002831503250dce5fd84fd17e906461d6800503261aa4128819105b60e6418a8105075a004216dc3e9282d08e63c7926a832300140c986a904a20e7418a8011020b15e42bb92fa80230b3c14989e8801315e42bd844506a6100420288f8800b04140028009002206442ce8379075a16a4129850883230d54002810500220dd416b80db061618240c884450c1a08e43028c028473030c3ff915f190630ba0c8c0c318a2349c16d86048023036c08283ad00120b5c1aa8011073a0c1c62686050ffe457c0a48d150d3a194c5594011800a0df408283ad00220b5c2d4859d1a3a08e40c88d08847315d495691650a1613240c0cd150de63442082c005020a06041ba836d18910606002810519da0dbc6264105800a00240c0823917da00fc12a825301860b5c06d83550bb233b41b981052a7e1e44504845707061f5c566885504be191c6a94457866a0cccaaa94e68707038c3598d14820b0dcc01f80c306aa15e42bd810504ef4f3412f86471a9908e60c0803f000a030c1aa837906da3404323825f0ffe201c8af87d9182e118c47c833501c6320c27986cb19f9060612a800504a6002416b80db0b521674183830b06f20db42844011800a00241aa801106ea0de41b6827708aa0e0c22b818119ee1bd467e41818186181415287ff100e457c3ec87cf1906030c2ba8bfb1a82051407181810aa64e7c11c8b7287070e0c6a386f51a7d0e0e16b80db0616094c06185790aee30f4159838313d2197c16786750c661a5422b93b92799115e62e86f518ad115601f803d17bd0e0e12982d701b6176c2eb85770af60acc4f482cf05aa01b402780310642036213bc00500220db41bc8253001216a42ce850880230044105cd0d0dea34520c0c4f72845004668680050012094ca9f86f71a210016004800517d2335c01e80c305ae0044622820b100e1f640c088f701ce037c5e084f3026605149a18ce0830300f416b80c30022311410588070fb215d42d3859d030209dc670814501c613cc27d8ce527fe1ca400d804f2a7e138a105c3550416181466942778302304c16b80c300220d5413b83830d3a19549d1840f0d910e0e62294d119c90b6e45487fe84ef311401e80c305ae036c279850b0616339442a880708c61f6447c833501c5060616b80c30022311401e835519be192412f87ff100e1f648ac87cf030233a41c28cd3054a09dc7fe80e3094e04cc0a2813719c22f04296857084ef13cc27e94f719c906062348c13007a15d42c091b301ba13dc49b8ce102c6056c5ad8bc1054e54e40c088f2802316a42ce8381071a334c674801119be06461c18768802300f42ba92ad22ca13cc253801101c61f5c3e6819116b60ac411cc1c7000106462ba939f0996338c37b8ce0802305140a08ce109962d6a004c00501860d542ba85ab00220b6c13b837507020e346738be918e2334c674869b175a00f4333829910320fcc8cd919d0fd62d6c5e083a314da336c0048c1308aa055c1118239038a06442c08cdf22ca4e7ca0988a513d109de0028cd705b600441be836f01860b5c2ba8c771a323474676829908ae0fcc6888b6104ee4e7c68444539a02160467a42db802200141aa845305b631340088355000a114c16d8459052231da22cc355018615e42bd93bd020b04143ff44538186339c6388c45175a0a4449f42db86aa15e42bd836d05b6312461d83a30c0e314216dc03f05b61ffc3028257052231ca16dc0c30af215ec082d15f2a6e0b6a008c00501860d540088bed17d22ffc0828375175a180c5ef4011800a030c1aa803d08a600441b7837306da34646268d1d175a191c6534011800a00f422980c306aa004422c866106f2355c680860f18c919860618d1919da3134307cbad0c074584302445986fa0dd468e4011800a00f4229824f05ae15e42bb857508b200441ba8d110ce20af4328827715ae18cc68492ad0d764532008c00508b21c4c01e845301860d541ce8603175a2064566860f00223122307c60906aa15e42bd860518063144222860d080a0d4a306c46311f118262bc857b0c0f0f841a94603849e030c2bc857719fe31846a586050ce21ffc8af82df0d2a1a64319864b1aa1116638985a90b3a495222bc6ed1a31114e06182d706aa339c66b8bad10322b341058cd30c0a311422986ed19c5114e1c68ce9049e19c415e865104ee2b5c66f83012299082e1aa8381070a31140088ce8820b0014061835517d22ffc5f58bad06de0dcc40c8bdf18022b345f240118c8e097a002c0c306aa00141ec8011007e04145f68bf104160e14600864704be1ffc8af8bad17fe0c7c5f08291102e0c8c5d7420b820a004412a833901860d545f583990c0a1ffc8af8bad17fe0e845f0824f0cea19146418bfa820b004401f80c304920d540b8810504162eb440c881d159a095c12f828f05520a4430386470f86017c22b845318e62e9467c4453870a114a22bcc77174a3442229cd4d16e23232105c10502e2004401f800507b2030c12483550c06082c67f8d191a56322c2298291277a205c3ff8bd722be4eac3078c330fba088c031920316ed082e1ec83d70416115c67883231785115e01f860902e2095416b80db08ae31dc1838d05183611643064457807e030c1aa93bd0ffe457c0b8824908ae05249d5860f0fba018c3308bc9183e) (q (ReplayFast.packedGroup 6 0x1ba4695423984ba091c00281930b521674351878d05f627a411c86c7079642b212ec341048e097c00281930af215ec13b828706da314c1a9825c86db0b8c4f44341868204142d385a90cf609de123825f04ee00140c986a304a215dc2bc86330ca60e7406d83cb071627a21a0c25f0eb21d8c1ce42e1899649ba16dc25f020a3184417825f05b6041422b42db84be00140c98c4d0c961a8c17d87ba84bf0b6c12f810505c23462176cbfb1aa6160469a42db8b3a097c1c685a912b1097e1238105000a064c06d85d70af216ac2ce825f07de146416d82f31a1e0e341c08c7903f20bb44f482bd06821ba45ff43418682337c67a83a118fd0d062ba84fd15ba26ac2c08453038e2de2176c59d0b5607e406d83ef0aea2fec5b98d3519ca354c67e8581038e268c15e857e85b7097c13bc1051a2a1ba468c425f800a064c7bc84f3237a0dcc3389497048e04142ba878d0f1231dc5b08bed1a3234740a0803527da018c4068811108a1f3c8d98378848f00140c9828f04be0a6414d824704ee0bdc1764277848e097c14d8291053200140c9857508aa2f7c16d8c4916964e7c626836d070a0bec622827718c9091e12f8291020a115c12f829d05360a641238105000a064c06d834106ea2fb46768d151a3234441b783890d2e199c1f78cd71a3a3424381863f0b0211a4309915911050dd6179838118f233e213bc64b0d46315413b88590efe1b1a176d38b0681097e12f82ed191204143748c8a85db0bb412f828f000a064c35182f70cae09e400b82f1237a101c63b42ed84be30ec15282a918e61d8c642425f820a00140c982ed04be19c41ba845f054e2e745bb86e916e5117e338837508af31843748c5c86eb09442bc857706e909de27984fd18ba1a8c17d86cc84bf0bb422b825f020a00140c9845f0c0600f41aa82a5055233e41c28277100e1f6447b8313179d117e176850908ae097c01e8105000a064c1aa85db0bb216a42d58603054a0aa467c8c2b06da0e1422f81eb19c609dc6a687030ffe201432391a7153e2d541eb831306221eac691822f0e362a1421681891389180e4178c6088af0bb422b8671189a0aa468845098a120aa41538b6e8a132d2c15a8c5888af0bb4147828d00da115c626438b8af215ec171838b1db51166505843113ad115e1538b60871709442bc857705ce556418742ed851e0bb464c800503260bb41b9828f08ae11645b08b7905e645341c58b6888b3115c002819305da0dcc12f828f0b56167415882b508b20bcc1c0914d1a0207e438f8cf488b300f406d8d151a3a33b4688836f06260fbc66b8bc51a12092c0b880c100c211a42c087dd10a6220a22bc38d07122d841588cec87df175c2ba92ad22ca132428b437384a215e42bb86a30cae18ca176c67105da0ac415a8cf907023442176c67105da2dbc159834085db18541478005032609442bb857b009a01b4679827884bf0d54002819304be041414782ed168a0ac45f5838117d90bb612880db0bb617642eb85770af616a42d5804d00da00c4189831105da0b94a4687ab045e2fc48a6865706e614645698a77085e2b8212fc2510af215dc2ba845517be0aa41538bf7168a0c4c338939f175e2fd406081370c92097c40387d901c60dcc1bac6a3241d0416002819306ea04145ef83ef0522115a1f7c00503260dd422a810517be0fbc5d786d106aa095c3ff88071002465c3de87d91046116422bc31517c10fbe002831b0325041600281930636041216dc2910c2109763ae839a83230a744a8410586ea1154082800503260d5416d819108ae0fbc62682fb18ba1bcc12e446f80ca091c8cb87dd0c16269a1f7c6d106aa0a4412b87ff100e20048cb87bd0fb2208c22c8bc506da2f041d283ee88b3030409b8065134e038c8be8109021619a4880854524fe147a22bcc4917860a44060813700ca095c3ff88010f7a208c084881522f9064616d837508aa0414002819303220bec22c836d070a0c5461d8c8d18e22ee464480c1026e526c3ff880710021ef48d387d90f9e208c5aa80e31fd213cc27e8c8118fe115c0278b4f06320a9c030917d18f6108408444578aea492c2458c85094e132c154891d169d0b6e1ba8455020a00140c982db03220d5422c836d070a0c546468c711876191c230825f11f21ffc8d38b55083e115a22cc31518e50b6e1ba8105000a064c13f845919da0b6c008cc9f0021116612880db0bae15d422c829105360a746268c5916960e14a9f939f18ca317428c948f18a911661e589e887df0c645e44375800a064c18c837486f3022c4678d0886eb0dd41c0836f000a064c18a837887070a74237895086f3335c68283a518ed0dd60028193020a15e41ba8cf119da343c18a8cd3074a31ca1bac0050632064a0c8c31518ed0416082800503260644179831506320dd463d844511f2118c6034375800a064c354810503220bcc2bc838d075a16a412885770b3a0a644f482690c6619ac3b44191800a064c18a800503260c641ba4105875a00140c9825101b615ec0c88105073a0c3c322867518a60eb41c9800503260fbc1bacc7707463412082c191075a15e42bd840529fe00140c9819105f60eb4354825106aa0de4082837505260e0c62e86f318b10e0e0c982510d52041418d86050ffe465c1c1845918e22544671445987420e7c22bc31918f5) (ReplayFast.packedGroup 6 0x2ebe3d78a5f08622ebc49b8107153a294c43994511482444c0818216975f0f4411b946714092e5607684eb040e0454a1b47c188121f025c5d15f28b92de63688fb896ef03dc9f74b738d760b9c1864b6f8e921eaa5b4c0ed24352d96171927906560c940e08cb896b303d45ac89ef26892d76286830e96ab2d542f58b5b8bd229725aac7b116aa17ac51a91d10f5a297a5aac5eb13252d4e2178c5a965f085c1d5810304fe0c92525cb2f14952d3e21e8777040616d42d985a7286249e2597c5eb165d21e619a88789697255c1db9224968b1134451884b0b32164c9144b41852e36ca587d37d25212bc62178c108db7170c043951088f71b6c23d441184a2094c2084aeb8bfa0d3c1a5943d0e1e544a570c05328ed2b761de93a4873f500c4d8438b873e0e2c4c54adb82d601240b4499f875e0ecc4cf4ad79d8e40f41b0902095a742d484483591dfd2ad62e481e524a52ace65c8324956339ac1b08e4e87fb1dc41fe4aa58962104a54fc2bd14f719c49f14a77a05e3b241ac9022938f0d9c78d49ad8aea178a0f3c1e728ea2eda4d5c021002a06b24d1d2bf09c92566419899492a301440298b98927f2214a4048ff886e1b32454c8a91d7e40441b0900a915322a47618359201922a61b3835b1d79229683e90a306b6438a450c17b0411221600b8ed290b30d6c622485783be215602581a4908751942f1483fa06241341ad9024905f41b41af90b8905b051c09d8e088e9f1b743a7944c9037361c14b8d888e0b1dcc38287aa902f009c7fa47fb9e963d0c1ab835b06b23d9c78693891d4d049609291188fbb0fd499c83fa8f873d2c78683631d4d1f063b8941a8f77015c995861904f51e868488fc90f420d941b190c522a23ba23d0d0911f920d5c838479d846e027c0f9478f837a5082394c771080e49ea390c3450e211c7e2e391988e3715ac361851a8e2b1c5415582b11f411c5681b82a71f811c0e0ae8dea8d9b08cc0dd947b24911b2e20f8d8104ba5152364c5f70bd227ca35ec77707fd1ad6320861310ae1ad234dc3af2ac11a5e0d4952107291a569ba8f308d071af428c46638cc61a0c81683571f4d1a0e1b2835b1f31198e81e8f9b06be4082330c3c92a0d19162d486a5239118fe21e92f08c27190402084768c23184409f81471ad518466c5813d1cdd183e79b8d9502823892306c63d055e43d2305c5571329104e15184128c131c843884413806a104a303c3470e2118162e385b88c07172c26e457f8cae0c048d64577a6e206a2234c497265630a222fcf2b1e85115e1278251064d115600a928088a703d428b4341a7120d02200c5eb15dd0e7e0c6818713810e6600b927487030e646144247870217dc123439983c23f4a123c2470f5e0e042f48a36871b5324349438b831628d21c2c33b144d0e063b58381048e1ebc51c4381848e1dac2f587af1639091e3b582470702286c2f58af48703091c2f485f714310db650685eb15d5091e3b5877708861054123836d0f3e1e843b190c3217e1bb481f436d8ed61ddc2218415048e0db21bad1f303e90dce0c5899484bf19cc2524247883a1dac3bb8443082a1dcc1a68ded048e0dd41d784250eee10743b58443082a17841b98381045e441c0dd93710716178411781bb220e4dc41d787770ee60d343b58443082a1dd43ae8ff90056093c1c283af20c6092c0bf858704be11a4849438b8eee1dcc1a6827f0eba0e621c0c3af06ea091c1b9838d0eee1dcc1a6841d0ed6110c20a85e1043e0e2c13f838107310e2e1d78375048e0dcc1c6821f083a1dac3bb8443082a1dcc3ba85e10bba17642fd879d10d60e2c1c0c38129550e2e6838ff9049e0f9c1f2838b0c650e363bb841d0ed6110c20a85e104524d2c0dd838d26e10e6683183a51ff10e363ae8f4a87171ccc8564385971e46bc9d28659262a451a1c0c1e1249d091e12385ef0eee17dc51343798eba3b721bac5e1083a0dcc22185a50b9e52aa1b9c777048e10942fb89da86db1e841d79090848f1e841234341a28e196c75b433d80ae51da16dc65726bd09de132830706121b0407d42478eee1dcc1a6876b088610546f68777048e1dac2f58b0284bf0ebc74790631dba0cf40d2803300a2012c7298dd7018204d4030922e848f1ddc3b58443082a1dcc515834d083e0cec8388247087e279212ec83f108d091e3b5877714560cec20f83dd0ff6210a11cc57b29b5041621c92c080231d8c16640098446056c11f4005820a08e412e8009000a064c1f1825f0af215ec12380111a25091e12e8009020a00140c983e304be15e42bd951700231d643b194fe801308e4082827704ba00241a0810504720d54123825f08aa0b6c12b880110460044205836d06ea102c2d485d90f56176c2d583cd29562a121b6c5a90bb21eac1b68ab1085a2a921b6c3cb06e9004622285790af60cdc0a0839f07460d4c5ad8ce518e22e74a8b4009868204142d485d90f5608e412e8355048e097c22a82db04ae20044118005032627a41b6837306ea111447c846300120c4c578833680130024008437599fa1ba467f43738bb617642eb85ab08c20f2447c8a85045e474c709436d820a08e413b4341820a0974123825f000a064c20289e907960fa4202840111f216a42ec87ab0bb616ac1cc80110eb20c4c1178341084a109c53d43419a561bb469142779a4e)))) (q (q (ReplayFast.packedGroup 6 0x2cc2241c4830b1d121e21e910304061ddca6e874923620074243472983762f542dc86730a6a216c59844879c2613ac243925e8a4b1494357c7ad195908ae11585f10d5e2bcc5b485eb12b61ca42138745137a2b6455188a2937b26f490e89b692b71ca42f583dc9077256c42343dda4221cbc4de84270e8a228c44083ad134a22d48f883dd06722df44d7472988862da4394858d251a0164101877108e206ec56c8231277e06646db803110761024913472996d2163494680590e5e171c22184710ee2080c08e843918f2441ca6e81c10e524dc266dc19b0796098431483f927b532de2138c59876e16625b4c79326d9035e238840701ad2bce8e8822a81af1cdc10185750bfa1dc406b928d23524432457c3bd0b33228c22585990b2622ba424d1f110912446118942c8d5f17ac3c986af113e2bca357c90f1222481435789cc958f15d49ef918e845708ac56385eb1665035e3b88203080e20ec06b4b338bea2cca06bc5fd040615d43b885e30b1a4a3402c872f0b8e101c64d92bb03364b8c8c693df239218cc449868500621da406b837107f92b760cc8cc0958f1eb456348499092112a563c22b16611206240858e923315b40b346c785721da21bbc24f04a20c92115c5f104560ddc7598cad24222b6493982310b1a0664aa78133041e46442f585cf0e762c145638b2b12321a0419d87631e8d0dde2218eb30f6508ae2f8822b0d8e1eb4656858d24e60ddc2f5817f160a2cac2e18775883e2f92363c5fd08861eb41018771195a15d4397858d251a171c8d492bb26e205cc63c43778bd6274a115cc59045617ac13cc5f7167d08ae2f8822b196e09e41bb44178a82059a1bbc5eb135d08ae2f8822b05e209e62e380f5023a10fc883802b0e92110c3ba85e104021eac3638749087e1eac24285c70aea03d4015811d0bfa543c39b8279082e1c7c12881c121fa16e49e8806f06ee0dec0b3850b061d1dd6015843f0e92047422194ab03821dd43d584570656091c1728dbc8eeb10fc22194ab038204742e3857501ea441c01585fd0f3e178c27584170d8f10549b8931d2241105e015950f04f2094490042f18be21492115d3030bd608ac2e38443082e047421f910700561d242f082010f561b5c1788add04f3171c2ba843f28761d2408e950f0e6e068c2c48325005617f4127925f1ffd08ae24285750886105c08e843f220e00ac3a485fd295608ac36381c119b61eac2ee87750ee6091ca8781a308ae0cb45b486330ce2145c143816304f234a47ce90451b820abc4f44cdb8b8e15d43cf85e319b62b761a593710eba4c94890802d15ba240a66dc4eb2a1e23f49004c598be23162363d18d0d8d32de2f589cc996303d408984eb05d2446a62cc44318b21eca656c5eb167931662218c79005606fc0e08439172a0474101877718b2537401884870a4b17ac2924487890e448438f4c0180564d6a0e4c08703912f8e0dd85fd25c22f8c60080309953176c117495d92ba48744b04ca78e8a482a652c3bd08a132863399128993f2e540184bd986220b3248cc97f122e24645ec8a9a993b06f404981fa99371dc43a383450c11325e0558c7b0c512df62078b7c865f0cbc8fc4c019802534a64ad1c90ed1324e07780f724be4b02647c12f2839323619a842723f1322e1018439262532260979508990b47a44a44c81a966481a63fd21d15e931ee127824d059931e61018439295527be36089ee98e74f947dc4661833a1982638c65509bd31b688293d898d310fc4d1d34b0056268a630cea71eba16047b34c5998b246c262ec43f0659316e21f832a98b310f42db927898ab10f410183fe98a3140c2f14c4d86122b841864c45804206e496f4c4186124ea41864c3f875e26da4d2c3b5134930ee01590fc9867343468886f11a292a8e1da8aa2983f418c7fc83a52121304e2a78ffa95470ebc5514c118bee25f2601c3350662254a600c5db044d11261d7844897ff17dc57a4bf78d922b125f8c7490e6a1c9487e87ab065a0a1c8e046db8a921b6a5acc40516b12fa62fb8a9897cb0edca914be3a5c204ac0184be18146059a03dc11700f52f7e21e8c428d5f474459e44ed89da1aba5ebc2611f8e2f4e9c08308979f06f40fd4bc9833a1e725e1cf371ee21bcc7b74bc18aaa04025ddc04d060d2ee66aa856e8c5309841fc93d6829718a452d814b28f918a62f58628976b220452f4b5b8bba177c9974b3b892a1b4c3a291ea91c71bac82248e188ba40fa0a5c4f3029618a63d88a5b0a4b17dc59d414b949614942f5814a8893107c19d825d0891052e5da83d714be2ee45ad89930c521d1444088bb117a2b2c8ca884f11c228d40a5893715b2481c4f8414b8ac6052ca138a530b223102470cb5b13262ee447088e311fd2d6e52f91d1146a1ec45ad4bb993c2299c52f425d84ba0f725dbc7a71ec92ebe2ee851496ab02b45dd483782823cba3f2c4651eb514965258b550bd6289c3f289e117f2080c0dd954f087228d41178937020604bc5298bb7042b15343a28427042a4cf4369887311721494a1347e5975e28d42128837126e041c529814b153a516452f414b8ac61f94439889528a2052c5204837975e20dc5dbca5f176b1eb45ad4837946a10942e78793153a211c4399207269227c452083d301561a44169856b29f209fc2d988370ed20ebc3d98731142d) (q (ReplayFast.packedGroup 6 0x4ec0a08e04817702dc05d85cf29a501c603881309b6b051c7af4db3844609026c0cd1d1a1216045f64d7f827636426b5cd6b1bca0ac484b4d6b856a0acc6eb4cf98ce21d9c67c4d2b80da01240af8d2a9ab7356c6d282b51f99356e15482a71bc9355e97f82a7052236d26aac4a70919354625384ad252a432a6a7c14702763a426a6c1611ec5352e0dc9392857701b415d8cb89a0b01a46824d4589ae477269cc4d719fd34d60f582429a6700e45e6860c9a5f13248b44d2b83ba02dc26a93929a4f01240af8cfa92e3158c4b84d13800e022a687c04129aa11da309c04109fa184c8aa80e89a0b056405b4cff8cd60b2491849718aae25c2070c4ab09ee18ec07049718aba25c2678ccf10fa531c636294ef18e133e63ab949c99e7030409a80de987f0edc61f4cf1a2be21ba601cc03066a0ccc5564c03980625aa673c049216d338e2e5889299c3501451d4ca7994e107c2138a2c994f287c2168a3a986b26544198a18964f30d45938553165931ce2a98976984b299c4cc4bff94c6278c5f4ca6714512de65148a6714c52b9e5738b1c9283108c4a04b3b9456299453389e495bf2b7c5044b0594c21acc5264ae78d662c4256fc6b315bd1aae355877c95670124778447182ee4e1a13cc27915ce47a423848918f62282213cc27908e247a44484a7f85ca2acc195489195ee2244582427994fe11c413c84030fcb10cc17183f50672329c5bc83aa88bb17c40a542798f6209e222dc45d08b61f92562c7bf0062449483d445d9e9611748484a7f88e200b48f48b1e920f0ccc817447188e21ec4483847188e22ffa464d12518e511c646487b3038a061c2fb8a0915322cfc53f83cf158a11c4201843504064cdc171897d0fba4a4c0408019268e441c6058d7e94ff2cfc0c38a7f08e12b4621b9514937b11944de4a7f840610d420183b321c23b724ded34705c61f724dbc549167526be0b99370919323243d888c9120f00b447c8a8b005a2bbc58f897b136d240e29785b8919300b446488f915ce26bc53c8bf915a123264648be9137a241c43f8c25266255e409489030096245e015939c920f29fc54d921d1505240e4838917243a240a5f4c02d15de2c7c4dbd21d15f923266708be905c610cc20183f5287a30c42088b5b04062fe46458aeb29d623244e889b70ef61de40df8ce302964b748eb87410ca60c22671c5c726e61ccc8ef91c907ce16e4339c6731f7133860168cdb8bee2c725bcc27f16f126f64de89d2901f10944074ad5837e07fca554ad195a2487456a4cb79b8204d4742410584060412656d39727c1326e971830e991b09848024c8183c250a263fd3d302d531be63790e498e74c341fd4c6d80aa43ea62cc0451f0130260158c0885df1dec1774b4f8bf62d3a38dc0f50e3531561d68c28982b1ddc62a4bc9878a2f223ddc37b0f75183601c860c8c2713f430947218ef21c82304c7470c1128d60a58a3498230154a9d4bd58b9a53ca5b4c61529912cf69f4927a966b31eca194b018b62476a571c231290d2b0603e8dee835f06bca6b813b1ab50e3e248838f0b11255e45b89568a4b497c2924a97880a322a4d2cdef020107f60fe8af0811f1b4c0479132933749441ba495da6c64df41854375837608c46db8374921f47043d548c7884e320240ac7bf12b51dd6057912e87bb42947de835f20c90bc6266838c805b00b417885f107ba17ac3d688c70f5a25721eec5eb0efe558c3d6890f133610942c6817f24222a5c89d83350eea0f744d288148eeb32dc49143dda4221dd42c69439135e0f742038cda952f50e44e9499ba42216340bf8a9b196e266a487c7ad0efe558c54b890f084a2cf45338a9d194e2c0442386d10da6326c9038b3515822b8c636874b050e1a1ca084b4b8102363a599c7230d5d2cae19a83b7242d2bd6a25915b235d2a8e1718c72934b0edc4d242f18bd60bc24e6c3f526760fea4aed44f23d22bda463ca7f113e2a6a178c02d17d20bc42fb944f15e9121e39187330d5d0bc62f582f1090e54142fb943913a11dd6a1c88c68e773054357cc3b2899121e0168be88457109c5a540d78e9253b2016c22b0be2121c01686af0bd61cec19a80d68e77257439d8775242232345804775884e1dd42c683dd02fe31623bad1d113991cee49b921123a2248a238cc7f160500b62f886af005a06ec3b8873b08e216340cc819f0a49035e213883b089900b6221873b08e2163494680d7005a0e6402c8aa28e7717ac4bd8ae28d5f2da42434525840610e465644878be2121c29285eb0d5e1eb43ba8b050d961cea3bac5eb0f5a2c144e9858d02fe1dd42e18b2b24e62cca292c48705e24db42f5852485b30b643524af3a37e30ea292c52504562bcca828bd50886497421f85f71606244c59b841f0a9e1d2420a8247217a1eac89094e495e708ac22182430a4a1d2421f94ed005617dc5818913166e107c634854f1eb6005400b8f691bb21052292c22b1821121e2f8852515e6121a656d4dd25812bce2f5858d15e606640dd928d00b211c43d68203122e0412579d28d0b1a016406b8471088600b41cc8aa3a4be31e24adc575090a4494a5e48a38332067c95f485b8e9647248929268890f17c411585250886121c3d94729a3fe1dec89291c92811121e2e38575040617f4221874917be10f43bb91b129ba1ca42218243090e) (ReplayFast.packedGroup 6 0x9a464a519d84ce0e72487c287062a243a851c17f0739115eabf845729e141ee2e490a29283250483d4d2b857e34aa6a2c2c31a8933e61608cf8a30b07249b34c538392314a8bdc02b26d145c6015936aa2d707249264b4987a62d2287dc02d21f52c960998b24a26f072413c4cf3806a33ca409c1c91025444e0e4930e96ef07245bb43c383920f0a4f0c14b13c1339e0a88ce6a20707249f350a58392524a1cdc1c907350e5e0e48396873b07241ce439583920e521c9c1c9072510660e484188837072420d441583921052304c76d0c113e7e0e495429a63072469847298bf21ca2637d5770349216e2d4885a97af07245eb4bf186ee2fc239fc1c90e7d2bd630b8af4988b02548bd408f8a8a023a5dac57b1889079e02581e68c8b16bc32242d984720b6235ac4fd0d692d3613f8f9e954300ac95f4a8d839209b41ce8051060d1dee3bd92ec951727bc1874407886e08d4203440f878e07240bf8189073a103639b814a880f2d340e4c1c9080e10342078a06881b0724206802d1515101e0e48a8d005a103c20389fb154207243d68a8d081e440c0e4840d0f5a101c546802d194e48445da844d081e429446888d3240a299c4eb4aa1954231ba881c02d141531be546802d0392101c63790fd931247445164c6f951a00b40e4840f080e10346538c6f108e2b2c4408a0a98df112c1db8c6e976b211c56585e5176931be0168984974f06eca098197033a4afc6374aa18f5a0722546c1c9081a2a2e20788f894f3299c54c48fd88522e9a425c9e7005a2a321c7c02d1459072687e81c9071e444a205cb3f085a102c5508a988817245448988fe871f212c0e4c1c921fa0e3c8818b1f005a298a1c7c40b071d1b36545802d13c5102e36690fd081647a453c46cd83921ecc89b840b21fa10dc01588fd0d9944de88190fd0bee28dc8e88994a207102c87e85f7140d2e9e423913515962e9a590cb21005a299287ec1c90f6617a4425c40b14111016a829100871f1ecc0e4d0fd0392440c89b41c9a26e00b487e81c91452101450341c9839243f489b802d132a00b4a829170839343f489b802d22d627cc1df920910961fbc2f98a4d22e2543c1c7817f0392290a8b5c02d083e45ac8b8c5ef14b545ae1e5802d0e921cdc8b68a430b862f940bf950ea2c317cc52650fda26e458489b802d21fa17a44f29439132d43f687e913722c300b4a8285e90bca297287ed0fd22b717a4504460b8c16263a87ec405226e00b487e91598bd228aa87ed137005a110c3a494ed0bd2265c55e854b0b8217fc87e887ca0a73b34829858120c11cee3a486af0e4a1cea8a6c5eb2297179451a51418af230ea89ec5e522772c642f58a34a26f1ebc899d133163a17dc51b51338bd644be2f48a38a2272c74881c02d14c144062f2814a8907171424144818b8a120287ec84f291143ee1db83af130d3bc60bf858d0715166621183bd031616622bec57d005a062477850a383be494a58bc02d066d2af652b802d162d218643088670a3d2a165428abca14340c485186f321412a2636f936e94ff065c66045bd8b7a06240e5490986ee29fc01848df921200b446f49e1951200b44f04f33805a276a4afc95f005a24b24a1c943005a24924b2c965005a24c21d9c3b3141d388e1348b3490c71a0443186da997f52947a483691e1114262848cbe9b27362c79c82af1e0d363e7998e230282364a41bcd8f106e387a874c96f20f741ec4a150e1931628ec5078833143d42d6419899688af0c6c9a841fd83fa4a5a177c74f0876115ca268aa30e9a27bc17790b499e338fc8038cf101c942d64f7863304ca4dea856c43f023a496c1bb80f109c942960168335125142460168331066a249a5a5c3bf169525062148940a11310ec35e507b885e257a837c13f028a356274cc1431c0539967328e0b02863a626a1c039055e12cc6a1860c9ccb04f409a8e6492cf155c4b34de3841e08f26f0cde11bc503e688280f8a0cb143c2b9502380da4e4a7fac19b23553eae7d588e49fd300b44a74fc79a6237d27e0c1790695378e8678de30962431a593d2230e224412591cb23164d3ef6026827a9f5700b44854eb7837e52126f7c0190695355e268804f0d264b0c9d08b688d6f37bc65d40fd8b5607e207cc0f90d6e03f214ac2951aae3faa6b5cd6b208a40bc15b8dc09ab7356c7ce8dc1055e41126a7cd4f1d6e37027d3c2bd09ae013475d4f9993564b3a7c0c23f1ec5376611e8f62996f376465b4f7982ba4d027b8c0cb05ea4c1a75bceb7208535fe6bf8f309e8f129c2b949fd80d627f23b3c04d20ed1d5e3ab876703ba46dc05d4f43998247ca14acd57052a3e72627cc4f0f95384e0318e129a0b013469c84d70ae202dc68294349e57451c39e92ac9dff171c2e591649de30e2c4d84edd837608ba76dc5070bc53b5632891389d93561c6764b258ac22c926f0cec9219212cc6f04ed38186343a764c4ab095a379275acec91f560d6475a4ec986ae0d8c76a4ec382e6075c0d546058aea181275fc49929150a5614a8dc0996f32dc7204ebd82e2004a75bc13d1d093a3e0f681d90b71394e2fe951c9c9f497c1174d4f9a9e378c09f8d729aff35fc7384ab395660b52364c6c913e903a6029805b0a310396072800301d101c609880712309384e01a808a9bdf00145cb4dd99bb2358409b8d729bb3))) (q (ReplayFast.packedGroup 6 0x9e453047dda49625345978a608ce7098434b8a8d00962f62312c6f12089118e6149191092d10ae04e90ea882302645e743c5810209841e3839d072a489493b84632a41085e2fb821687871ebc13c4233880610cc99f834508220f1ca33800d0b9e0f141e192cf10261d443ac8735171a32340ec828704650f0e1e39467078a173c2018433267e0d142088261001a077c0e99575171a4bdc143868d0ea608ce68387bf1191085e3d7842b086e085c04083c70c4a09841e182330bd224e45318a29132a220445b87ef0ce61cdc1a04673836a0e741ca918502fe1c348ec916d148518963d7842b042e14fc2f4859794c630d4514453f886e08cc3124463810209841e391850b12445c5eb4431873a05dc1ca442b8f5e085c5ff43ab93c6298c5148b531431085e04083c7080610cc2088b5b267e085c1018bf919161dec3bc802f27b211b41a1802b04ef0984a5f8b5119262cd41438ab30d8a4d046fa9287271e0e72017cc8b0ef21764101877b05c630c48ce87dd0042006401781bf04ee477c5a8828708ba510a10bc3c728ce08ec2018433267e0ce417184110102244c3d7842b06aa4f642368261169241942f48a4313c6298c2b084310756412c80c8fd529fa085a215d33f05c650f48ce84630fba0d3c2f086210c5a14fc59e842b06120c1c07b91168a7f189c3109209050a1b8c7dc4463805e30c499f82e3003208140dc8177069209dc3bd92af119247243398e8e88574fa4132826315890f461e885b50942226a1e8d1190a7e177c72743418bde052a040c6c907a2118c4ac834107a217ac3d78081046629e41dc842b078e241a215c97f24622582040c4370f5e17ac11985fd26ee322c1718b650bb2087c0978923085611740408b3f166e26dc59440818f5e17ac0408c25066625e44db8972885744a455140819916176421b823326ee1dec99f8411078e1ebc2f585fd085623842cb8081077236fa491c12917764ed22cbc02b05c609e44e583430b2e04145bb89c891c3248c4bc83b90da626dc81d89730dc611762e591d2885700ac17189d312fe09e459c83b90686153c082903516ee15ba1a0c95907a217ac1a087af14ae10ac8f48a83066610b4470442b9536309421588e0868325641e8823b08660d0422e4a57990a25fa4acc7af07a20f1c52b823b086e256449c8a63132a02041dc83331b7e40c42168a2905c62d946058bbb99ce2eea4acca570bd224ec4ac899694af0f441198a5713c62de62f489e494af1ebc52b8b79165f47a42f48a6494af1ebc492843305c60fd419c8b2f14ca298421883ab0666158c083827f2096295c192852d064d2cbe21982e307ea0ce43d785e9165e298a1a0d5050681249649d89138bd224e21e8c3d10d9123fe2f489f487a324941e887af11fe0f1c53c83b912253096199897e967744dc2334a798bee2742492c3d111fe26541dc8939078e494a1e8c7af11fe493c2f59159078e249453c83b9086e3cbc7a6842d07a129e62f48996924b0f1c53c83b91e5e0f441fb892494f330944c04913a26e3d2a47fc6c924ae2cec1e385eb122624543d78b3f28ce23fc53c8b02a4af17dc59dc3c724ae23a447594670f5e23fc59d5257a49e1ebc92b81c90bd224e45318a2914320ec421683332981189643f957926624d2c025812f0c4a2a8292bc7af249e0f1c233843717ff17a45ff5255a36e540270cce1907291b265fb85eb0d91494e1998f2ea49f0f1ca33524d8b4216d40fd524b953217ac4f25249953617ac4f351cb8bde27d26f7cdef26690f1e3d883c692b3170487f91cb284d25362f58278924b0ccc49243d1866624f21e3c3d1078e1ebc924827887a349244a68a29078e1ebc1e88a1912b2298a924c94d078e1ebc2f583d1248345642f490b594ca42d450d5231885a116a6c9c5df0a2a0c0c2894ac79b262b1c6c382b51e2925363d8894ca45f0e1ca00428b85c62a8c7dc926116ee0a2a8d6d43d06560c9433a8cb9293a0084a964b5d8a162d728cec207004e46b24dec021069d25364a684350406100c1e389bc929b1ebc20182e3233a25341e38278929b278c21983f50672298c1d6894ca33b17ac3d783d11b1317a453289e507ee265a4a6c1b708624c2c4a64b5f853a3622563cd9305520a9c6cb49cd8a96158c49a437f9f920d7483843418b9230c417183f5139a0dfc38493a7068231042c58205060e144456349cd8b9254d48d7914700b24a4c183919d06111cce20184330822519c61882e304760fd42e393730e461ccc3a88b5f069e2734aa28179224a5574339c2870ce52d7e1718c4106824c4407a815316bd467628894e28d9f3c241ac8f0a88cb0c3c186826f0d9d0f161e28267233a02943ac8464a45355743d552278476519a904c12d24114896026804b0739486e1b28e9c8df321dc37c5217ab06042a8cec19d2339483e39a839ca4170214a88520989425052698c1a1079a34c2901c3110611259e2b18966a3f31d8c43d51eb8a5615c28eec5750e5e4a342668768a3b7094c1268394a36f1d4c8db4bd397a60c3a6d8c7550ec616e41f28db11f663e0c1518da08c37013430d51d7802a008463750598dca41628e9c74b2481119623282d4a35b0ba43ee51a78aea47fa8d0c11d08720caa64dd16919350bc632782f0992b0f2c1ce4a8b81ea2a2a3b6c73107961db43b7918516a2) (q (ReplayFast.packedGroup 6 0x23e468f84f911f20f444c283cf083a049446988d1084e107c0da83b7141627ec3bb811d04064bf493c9107140e55ec36881c10b82280c21b85ff113a21d43f781cf00fa1eb420d83fb167a0c540e683f70e7610d44f482731b5e1bf20e6c4f911f20f3c20f89fb084e282c20e8125023a441c3d6841b0c7e0f444c281b5140e17041db84370bfe21d43f781cd02fe2b3c9d3867687a30f3c09283d1243211621e8c3cf07a2275c3d79468879f0f3c27cc8910bd2281a1e7ca07024a0f3c27c854b140513e62ab855d140247544ff4437824a152c2ab855d140628048f089fe886b23e469488d311a20fde1e587490e76513436b86191c450f3e1e784f914150f467598124879f23e409288d311a20f441e789d723a248144c243cf879e0fdc4c243cf87a2456c90883ce87a327e447c812511a252bc4c283d10b7616fc21a89ff24e2179c50043d18f2604942f483d10bfe2b244eb43d1846220e2092ca07125204944eb853f14162a74439861a879f179421a41258c3a049406b8a0a824b18740978a071252234c468863111f210dc9989107130a1d14316887310ea2b2c3f7888121fe27ec4f49279079e16942da81c125ce1e5436883d1024a520c6de8b0f26e21c8c5a846318c3a04bc221862d10e62b2c440951f13f518b6503861d1252179ca288a01261227fa30ec61d11f24ba44948a03140e1d14369861b10e62b2c3ca461d940624a4503853f141655ac30dc5e50bd251442f38435141227fc9398a008a7f281c27cc7ad22b5119e121822c88af10f422b445b908e2134433919509f110d60a588f9005a28121a0c341068510ce25f84cf0b7110be588802d149910360168a488807240401688d487f3094498643c781da455a1d5c34520aa416c373905c868b0d1437886eb20bd0d1682c905686872ecc37786f521e10d0637686f721dd0a2e90d8ea4846f0d7c7854235862a36e210bc02b26b107f6600832a82a317042df898c805f06ec969400d8f620032012c20705d20ff2006c7af005e0f1c0a8823503fa00345308437167500360fe87af001a44dc0fe81510f5e003420181c9005e298c5148a1911ca239c4198995004a0d020fec7af001a100c0e485eb0bd22994515921d143505460a887af001a100c0e49137075505463d7800d080607242f585e914ca27945158b531435003601783c715a20032012c87f0332540a006c00d1662085c4f187af14c62fa410b89e30f5e1f94531401d8bce293a006c02f001a08dc01281510f5e007454c8b03167e274494b87fd117a2c0c59f8a99085e2bc43cc941f166d00762fb801c804b17ac00ec01d005e003411b8217132a278c0128a290f5e298c94b842f03fa1ff452a88bd2891085e017800d046e1ebc6c44151803a009601780f5263a4ccc2198b95268a4c4499f826d068a0d0c1458c0127e632e433a802516b1007601780f5001a08dc3d7801d129a054410b8a19102628a453189e3181a10bc0fe886d08b62954456835b229105463d7802f001a00744a68237248100760a887af003a09e20cdc47d0ad61dd20a8c02f001a08dc1e3801d14c217bc399814a803b00bc0068237078e1ccc880400d805e0f1c2338151081a10d4219801d04c20fe429f80f501d65204006819b0e6e476c8c2862d19b90036130800d0ce64f743ac87350af60b3c8c792028a7f098498e911305ca0c44167802b0eb24804339401d881a1ebc00e8b311b12293412dc5f314c1007601783c7086a0034206815101ea2dcc98e853f0aea171c0cd81a30e6e00742428c01239205943b4825b24a911b639b871e886b10341e384670f5e10cc4a6861a881b05443d7840d08da06840cc819f129a10d446a88ed11b22d4c4654435805e0f1c2e78c9d0f5e300421a8cdd11de236c4668b5311ad10d6017946f086a0592236c02f078e1ebc23685eb04f253a430e8253049e093412886311c32325c364461d8f5e11b42f5827902a200ac01794e9179230041e3800d0b9e327466e803128de0594172825b060e52ec13783910c3a49849d18b7a8c3b0b945b984eb239203643b485db24a911b60a5910108d905463d7853f02a217aca87827882a314fc2e381510e6e46ba0a8c151081a1ebc30dd2410755054629f950502a114fe0a585e50be211b62f78a6082a300bc1e385cf256e1e740f981f7193a1b2405681b9086a03ac0af81510c3632cc0158c7f0526187489c94cc886b4c74a2282e5081f00ac8f9440d878e2efa205cb2512e231cc4b944058d0e0b4a1e2c687288100be3d8802e84ef17642e9931f244500a650e85eb15ed006e014801b01f64c72119c9330bd625da10bc279132902062e4914726fa41dca9a402f842e101413b85eb010200bc11987af167e09844e8840f12fa06d458183c7110222dc3f791d916521a445c6932900fa0f142de840c84ef08cc2028081005e072410b83c7081610d42f5820327d2245413b440b84660f1c9134233842e10142f5823316061ebc2054405842e29842368a2b127600bc20289970f5e22c4532446d842e1ebc53288eb11d200bc0e48081078e08cc4cb83f713ca080c21a8277952e4cfc9ec846d0ef61de41a18276846700bc1198080805f085c3d7853f0fba10cc201802e8fbb204c2f5823ba16a28aa017c081078e119c11d93e9078e2d6c017453f842e1ebc29f87dc9027) (ReplayFast.packedGroup 6 0x4924bdc97b02490e9e21383a693974e9c1a786190c421d1c349879c879306ec1e4866103ee10440cb8aa11393531401849c7824603624cfc8d3133723b43b44985867628a21b9c37314311dee3bd8f911f2e0d6c7c9495392a617ac493497f88aa4e5213bc6a90c6500ae01582768a4b00ac29243f980560fe2017c02b005d1196015846492fb00ac7be49798056266a4bbc02b295925d60158ba6921f00ac487476d80561db24b9c02b151525c601590ac85df00ac1774909805624224b6c02b164d03e601580f892c300ac7e3495b8056394a4acc02b1c9d24a60158cac902b00ac40a437580560dd2491c02b27ed24560158be2914700ac451491380564392483c02b13dd24060158c9291fb00ac6de485b8056216a47cc02b12b51ca601587288c5300ac31448ef80562fc2476c02b23911916015864491d700ac63748e780564482356c02b0d592396015925e91c300ac58048dd805652fa46dc02b167923660158ae291af00ac74548d580563372469c02b16a12346015927c8f7f00ac3df44e580561392347c02b0d1d1b5601586d4915700ac45548cd8056488a465c02b1be920a60158828919300ac900473f80561cfa45ec02b23dd22c601591c0913b00ac892489b8056226a44bc02b224d224e01591048c6700ac3194031805600c2448c5eb142521fe0dc85b890f306e43ea480f8c9e4d4a3fec02b03ca3d0a3a7c5b50b4a48ea187c30f02490b8e17181248a030d5413c43b18762267a139ca87005a277a006cadf160a00340168ae6820b2c2458585491629012e0258105079e1ecc1e784150e46194c0e4840304e5106e3a492d6845f00ac2dc8e53043e446a025c105009619da082c04b079e106c17d84150392100c3d7822f0bf604143a7843d245a3054a6181bb0a02310c0fc87490ed246c4a9f91b70a6a3a3a3a7c02b020a1ebc2fd822f0392091c02583cf08360c04182841508061d3c1f083eb0a021d243b487ab0c9619aca9f869d274618cc8d483490ffa08fc145c28b101e0d8c4e3480f9eb20da478547fd805619ac3258b5503f201740de8c9e8e9f00ac08287af0bf608bc02583cf08360c0417d84150392100c5cc8f9f287e18843a386cf047e1ff435e8207040a1d648f982d503f252740d882930e9e27ac41c880f13a91b3e43f95670d9d041602583cf08360c040e48105047a21e443f838b2ace43ec785487f9d463a941ab8e9c90f3106c180841503920f842808812820b08bc3d7804b079e106c18082fb082a072460a8501020a21e487d8f591e160da4145487987160a2a082c3cf08360bec20a8c150392091c18083050806090c2fd8749236200ac34e82030ed2192c33594ef2a7e18cc8d48cb10692041434988930062028c02e41058056085c02e925f020908be01587af00960f3c20d8301082a072420185a50b9e1d6c3b0909d045e0b5440991e5188a090a409c23d05160e2c787836906c63d62145c28b1d5d08be1e7841508360c04025875b17320fac3d785a30392091c84e87ab0ec2173c2d2881305260c84117823d28d5204e1e7874f0e9b472c4f845018ca62ea2025c1c90e9a06a42e783cf251e00ac0e4874d135614041e7841b06020bec20a84030f5e091c3b486531752204c3d586bd0f7e012c16a8cb905261d3c436c9f10bca27ca409c43b08291d3e01685eb15591d362e38501079e10540e484030f661d243b48653166514061e787b300561d3c33581c90806192c34e86330e9a4e8c27983cf082a4494535953f08360c0417d83050eb246fc1f591a90e3e515c409850129d5204e0bb81c9035a012c44281a913561d8433588130d26129416685b9064206ec0e98adb035e250c436944f10b121b601685f712d9204e015841507d60f8420d81c90806129c8b68cb9235a204c915886d005a17ac5568b15182625aa436c83910b242447cd9007206640f471f86471da5204e20a83d7026204cc409883919e221649e585e527d521668a58a3690730ebc1d889ea902700b42f58aad16322c7440983b10e2e40f2409caad16322c745a6954c8ef35094a17896a8e9f1d643a783cf082a1ecc3bc874d237e0f843d5474f80560f3c20d84150392100c40989ef0e9e1eca409c64b079e1ff43d987491a911ff61e784150fcb10ec3d747dd8f823124680835f19a51f063e0885918c91f061ab836519d11ebe1e787b28f3b173c3b447998f32395c1af8e4c8f330d5c1b28e508f2b330c44b8be68ef71dec808835720191dee1b2835f2015118623083d48e771cec3bd906d06c242e23bdc73b06ce0d6484647758626059239dcf031db20d6c7714419801a1ec420c47339f623f8c1ad8fbe8d93318c364854b0a9e25da364cc6312ea158c5964675879e19d2201c3cf080619d646e85eb0c5918c601688d88807100c2f4862c8807100c01688e888070f3c20187ad113e18c2334c879284d18fe01688ca8c6300b4476462d879e3eaa30ed31d02490c2618481248c371f04092441780fa105a29fc6a515e913e601582512609116614987670ed10f46011809307a207ca21bd15126561c3c3c8443595de0fde0168a1887a300ac00f91d6879f0034092430d861a0492141cf4b06b63d9a139c7490d5d097620f833b04ba112a134c8fd24190736134920e80cf019c3348282824b049401688f9112217dc092c3cf09f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11960e483cf14fa00b44ec43c7847a3c4a1d9ca0d005a2ba21bcc82d1c1204d4723437595fa00b4514407b91ca01ec018427182262a32133d0fb0766262a079c3790bd603b412685fd023a10fc75986dd28761b5c88383750a02119413886570d860bdc48388bd064a2a342bc826704321bec02680f31daa3ffc3b283c68df71b7412689070af21b0c36b8657117a00c4036949d0eca1d841e3cd6b11fd09c607686dd06ea140407a843f023a1b5c12689df061a0b94138805b0cba451c4ac8c3b116222f42ef954122ca1cac9e887bb0ced09c607686dd06ea03d418682e5087e047412683c701ea146c076846502c61b741ba85010ad63b54186831513be10fc08e910706f217ac126805704da09c43d68b8f0df60d2c57946fb8eba36e43a64465849a31a40268970878f25642ef83c686f30de4232850181da10fc08e91070dba0934131826504c222c4502834b15e61d743ac8501062a0b9410b82d28a032a349ae803088cb03b43d680ed087e04741bc86d70dba09342fe84650cae46f448388bd064a15e4a4e8c990eca1d846b58bf688cb03d4076843f023a0de488386d70dba3acc12689df061a0c54172850104da11944658959237e177ca7a9541078e543c8b2450186960f5460f8c3f07622bba1e3c0ed087e047412680e90a2614640b084e486f303b436e8375839203b421f811d1d66093407a82f306020c9454682670bbe03a428c88e511364d748a34267823a09342fe94ab12b216942d585b704c652720a8ceb7081d03b61e783c70f6603b402d928d00a6469402b8019049a0dd413381c90f1a253428d854110b22b140a8899504c621da0a8c94d02a221f442786fd06f226346528a1086f32534439887d10ce213c2a386d30df5099e12680ed0032015c1ba83c700b6014c8d28379005a17ac08289c3163e2c2c58a84950da6099c55688610db5099e01682670a022bba1bcc7b301da016c94688590f6603b402d8053251a0f1c02b824d00320dd45628379112a218a4c8c5e514810dd62e7837490c7469443185e51325218e37f8a3f0bca294c52089f10da6218a44ac05b00a6469437f8ad904ce179450b89931536329237ec991194a285237dc029194a26621bcc7b301da016c9468057158a1bf402991a5078e225437f8a5b1486097c34086fb13e61ac456c8267251226541b98a190f220ef41bc4ac586622b1456846fd8f6603b402d8053234a4a341e388950dfe1bf45678a3706622b4613189f2959f44f4562c33104c62ace2f289f08dfb1ecc94691a50dfa097c51f86d3154717945294a3f8bca297a44ac895159628fc51b8a632abe295251fc89510ce179452f8a532ad2290243bc6ff14aa290c4f9825f10c51bfe2298a550a92290a229c55d0a9628fa202c6ff10ee17fa1e3c7b301da016c38d425f94c61b4c52a40ed8f6603b42b5824d0bfa1b0c38d89f908a60f1c32e85d709d22394476845d099a1b8c1a040ed84be09342fe928d0d8603d44fc80ed0a32146c94485d70bbe13a427588e515461e4483b875b10521d741f38405042e058c0ac8eb6954710244a68859049a150408e894d11ca2564113841d04622a8c423884d159646540a88a2914c6559452a4aa3a1f6112a0a8c1510bfd2a6e0a88d6681db07243988791114e4d4c944815502c203b44cfc8e5044d23f601683b7132923462f58b18875716742bc899e84bf097c076811306870804172942a84bf45943d9824d11ca097c1d58eff0e5e1b0c07a8343233e440c8a343ab8e5e19dc77f865d049a142c1a1914727220724881874700561da21a1c02104c22b649b8425f849a23948b287b30e5e19dc77f85750cba17f447e803104f607fc0cc81770d8627e430488d1153218cc469899b04be19e41d68a9b09fe0d061d583410de60d0a54dc7b30e5e186c07a86c30a2e150408e832d083a2534870859702a235da468c61f09d2234254cc8ed0c092a5e18c8958951b03b4100942a8cf719ec3194a8b870e0dbc9284a879b323d5471482c705723ddc7b684131e492a0e14f8fea80eb01d401847478e8e1d2c46688930f210496950879c804b0094092445388a604921fcc3f90249006e00d81248ce719cc0924a799b260492535d33f024925de4bb812494cb2f4c0924a5796ba0492526cc9b024925ce4b9812492e325c409242ef85de0492484c909024925b64b6812494934fcc0924a0ba6f604924aec95d0249248e49181249413444c0924907920e0492480c9010249281e5be8124940b322c0924a03989a0492500cc41024918a6314812493ff2dcc09249fb96ee04924fcd3cf02491c6e38d8124933b267409249efa57a049246ec8dd024927a6a5d812493cb3ee409249dfa68a04924ebd3010249235646a812491eb23d409249d3973e0492449c89302491aee35d81248d731ae4092430186020492181c3030249098e131812484db09b40924305860a049217fc2ff02491026204812485eb0bd409242f985f2049217ec2fd024903de07b812485f70bec09242f785ee0492179c2f302490b9e173812485d70bac09242e585ca0492077c0ef02490986130812486170c2c09246c18d82049235fc6bf02490996132812484e309c4092426f84de0492183c307024903ae075812481e303c409242e985d204924e8d41b02491b0e361812481eb03d4092446588ca) (ReplayFast.packedGroup 6 0x1b04430804b05f61f9a180c5f927750bee0e484030bf630ec36e88b10af2451420a83eb05b71d74579422987a606a2025c04b10c209c435d86c10d86072420183cf082a1f9c45e82470d5e1d74966404b90c2012c13886bb0d821b0c17d83cf0ec61f9c3ae841507da0f841f581c9080617ec45e83e30d5e1d942bc91a90e3e224202ecf751ea20d94789404b84e21b0c014805d0ec6012a02ec2710d8600a402583cf04e21d943ae81c908061b0435d87e7117a17ec279822905f60c04182802905b61e7c61d86dd0dc22bcc2bc83c72352451402e883307ae11e202ec321293a50ac15f828500ba137c01881791ffd11e67078f8d0a4a11e431e90f50ffe457c2a183691cce21bc80e45439d82385c06188fa8a4b38cc7ca8eb91fbe3f8c7ec80c310de18e48af88b288f343b41b48ef6878f07241f5817b06950d761ae8eb91fc60d9c7df435d86ba3be41b28ee086bb0d8c1b490ae85df22741ff4271879e1f9c43082710a860bbc114830100520f3c3ae835d08f20f1c0f08f1288f30c04114854304e221843ae87650eaa00a41ae847903c2154223cc029060208a42a1827103921e34430875d06ba445c20183cf082a06a49ef86ae84e309c416dc78d079e1f9c3a4944d082909c63c692610a860bbc11482fb06020c140e4840300520f3c34e93a329de18d432a865304e20c8419188b90a5a4d0c0ad88690232056425386e302660b6c2fd91672ade1e7c23085a7038a105429987bf0066251423c835f21ea201c40487cf10be00046fc87b51b7511e62928d8700021f2c42284791f123f6c2098e3088f3179423c4945928a43d47168f831f6636845528fae928b201c3e780011b1909c63c693a30ca6195434e94ef24c20bbc17d8305079e09c4370856d0ade1e9c3d185cb064a1da44a281652ade0f941e9823c928b02bc64c48b9978e15ca44ac66b0ce20c9a2a1c1c90a860d343c6911690d33e340ac887a90cf0ad438a42db864e0b6c9d1454388120f3c88b81c9069e009ca1e83e107d61f9c69e841a86bb0d747f18fb106c23ae21aec54321060d7477c45519e8a0d7c7ba42ef8f1a0bec1e7855110ce105421c82ee90cf080c20a45518f1a07241e784150872445c8ae834f004e2b54644855090c31e3442dc04b005120ce3c684188d7b3cdc71281371ce5165e2fe82390696009c0ff93791d6d15661ba80290ab200b44e18833163d15660e485968aab227c5314551840617f42bd9251231a0fb4996454386be0da476b440d8bb250f41ff42ef8d7a1f9a114c3cf0a86154421785550aa2103421a82ef045215041e785610a9e1564430940d152115660168c8f14a915562a8840d005a0bbc49c45518aa2103401682ef1399154617782290a821544887812f283a102a2a8c543081a10d4177822910c650342b189468a87103421a82ef045215041e785510aaa15642a1910f1285150e2aa85430ab2103401682ef12691556206802d05de156c49c4551881a00b4177855110b61554521485b85de10342a8802d127115461e785590aa22592206c3cf04520bbc42d840d0ef1216e2ab855b12d5103620686ff281a259a206cb11281a1bfa177c2290392100c1e782ef10b610344338b110d821aec51b841507c609e2433c2ef10b6103411482fb079e10d4434485b85de08a41e784f310ce00b421a85450aa6216c08e8a552766290a42dc54110b6426c5484869882a4684366486785de0f3c43385531615219e17782290a820f3c2a2909b16290f8e45e944c85df0f3c3c6841504520c141f182ef0fcd0f8e014878d00960f3c20a82290a820c1413592610242059c1f182bf1931218e2b1855d128910361e786c3085d08a61148271879e1f9a135c5570a96103443442298d3a150417d83050392100c1e785fb0dc21e343d187a70f3e218c61d93a3045209c413588668a4b29bc21a8aac84d7172c3c681c9080600a402584150eba1d8c5ca8711069209ac05780ad08c109c62a081c9080609c4758811d15aa10540828be10a4908a61e782288dff1bfc58a854f12d51bfe2b1854b12d108a62bc878d0a8200a402584150eba1d943b1871107d646a408284df09b634d42da82290dfe22542f5886190c2153c42c4895939a28da37fc02d086a27344f14105820a00b437f48918352075c1e981e50b72464c8d648638a82072436086530c96218c59186c9015e172c05684610ed121de434885b90b6151443048698aae152c5864867820a10d443388610a922a42433c55d0a962a3a431c6c10d7e31c45914861952a10d458a485b952610d45884859929210d44b5474d805a246a369cae50051147e0cc8030886b513c0144433805a26621f1c32907c60cb21e1c65928a6518c21940298052072421a802903920f0c50c40298bd6072401483cf141d11963d6841888a717048b7441988321052014c02d03921bf423281c9005a179450b87ad0052179c4488453141a108c9398a110a3e28544fc892b0a8f0cd49e494508a3f559436988b910d2151a229d273142216fc946858d00b212142e385750bfa100c101877117de216c8d384eb12b6285422984930da64a9c28f4465839200b422184650e9a283420a88590f5a287242cc02d2962155c2ae87bb8bca284c5089273142d1d360e4802d08121bf62f48a1a8df700b436bc5e90f5a286a280c5e5142d)) (q (ReplayFast.packedGroup 6 0xbb6aca83cf00a6169c2ce82ed09c21a44a3642eda636169c2ce947909b6057c17680b110a7090c6178c0f0de630aa176c5a70b3a51e426d815f05fe32ec98d82ff2752344442993a9263615d4a1e86f3212233945fd82ed06c22bb2429c6f31aa51e3e42989210bae270428c86c30aea15e4429943f0f1e0bdc0c984f3126715d45c18c23186e2f6c06180e690a71e3c2eb89c10a3209342bc890705ee0f3c499856b094e169c2d5859d13f62514a5a868510a613824a2c5750af616a42d5859d034e0e1c1c881fb128a1e723c7c5d7138214641268579120e0f3c499856b0b4e16743c787790d0a13823c7c9330ad60f3c11f85d7138214642bc82f700961b0c2ec85750af61e3ca1f89c70df628141a88bed1a3a0d8466b49d9946e0cd449c49c7805a17ac58e8aef25ba2c623c7c3cf047e090c12685db0bae15ec4fd83cd0f1e271c01849c1926615ac126857b0b4e16ac2ce805312ee270404d84e113b2447ca858bbc93b30bfc2ba857b270e09841e78cbb2122300c01d85eb066627aa4e0c2ff079e24cc2b589938486306a429c243184613cc12685750af601344a281a718562f6c31d804508ee214c8af899306063dc49ea8c2f032602fc5d849938bae14640258c1a9267175c28983030a29052e0a589c1005a264a3f3c5570ac624ca3ccc7e70f3238ba4eacfa9188e000a12dc5f504b50dc61b8932a939b3f042dc499d856e367a4cdc177006124ae49589cd0a9e29524ccc57b02ea46a24c3c5410d9244b4205412d894204b429c492b939a24e241dc9fd01651eee3a9949e8dfb1b2461346fb842a283a36bc4271076113a280c31506110fde2148a9d108e484a1d9c3b723d908560168a19005a1b5c016821513b228741fb83b314222b249a443b387ee00b4280802d07ee179c50992730df908560168215130e0ecc8e88a1c8767110c0168215130e28642e086fb0bfe21f442782670052091c50291e707651bee2ab85630aba152c509892b1422478450a4215805a1bec50e8443042a0ecc44088bb232a28644cc85e726921eea37dc02d0df628624ccc02d0df9085601680292a12553c21c8c89020624ac50a8a19042a2874a7889718636106a4b6ca432466296a46bca5b0b1a2982390c96111ad18be317872088c710c423143ab92c20eaa4b5c961133511a61aa846892d30d5423149678a92482a13ac275060d11860e48460805f08c401748f5879e23d2039c24f00e509de1288276839b0f2c0e64025881200924b1cd31080525868ed84029293094c38486328c53072431449478d7e25b23abc2cb0ead25161648d0491f707244b0482d81ee23aa35ec06909f104f635e813d1bfa0514737413d827e525209cc6111e6e39cc09d8d94801704f4005882d02711c864658720827304e46b848eb84c60c3a2a1c08517810ffe09e810102720ffc6b8413d827a150a468c6c30a3501ce0638073006120b61ff882d00151dee1e2882881fb167407e43ff905a41ba13bc66b04ed036e3988c94807725ac2f5892e8007000c62a83ad1732012c7da80db0fce0be4331877b0dea1ccc1ff86f31f6630447d78da100760ac43748fb7079e0eb478481610486071446883211cf202fc09d8d0a91a30f3c166909117110ffe1e7899d11a1036e62a804b01b60ffc18548d18ef23c22446c64f1aad1f06352863287ff0eb462a86630006012c7da86e91f6e0c6418a8fad07463e0a001cc55075a0d941ab804b29c2190c00187e7007e0ffc8068663054a1ba49d8908f100e200418d87d910463a3447b871d805a45f21ffcc5500960b5c185400398aa012ca70835706ca000c62a83ad17320f3c20a866312a20be41aa84030dea1ba43d99083211e1ddc60a87a7111a0ffc075816102ea23aa001c36506ae315402594e1075a198c00189510f821bd48418787019a03ec0b08f488007315402594e1075a0be43bd86990cc60a9432183cf09e6234420a877f00061c72468cc5506ca0d5c1e780f5111a0be42048c150f65223611f8f489117222c1b2835719d5222e633835b188d1f9e3cc87e685bf340c1af8c4a8007222c446915f159a43d400182de90df348c69285b8890f0f3c243886f0e5e2342243c3cf0392100c3c584150f6623ec51b85e5090e28d247dc4150392100c2f585f1090e2c62468c02d086a22e65bc86cc916710243d948919d563ab43798ea090df00b421a89e310cf17944f0486390c6219c81c902906b23b32433c86710d20d6476786e51d9521a681b86e52075219e81586e5204d218e43186e90de63bf484383592165218e858886306b23bec3768f0090c74214376908a890f1d242434861aafa08fa42fc3d3024921761e9879c9067155401448098b9254d48a791ae8173129c05c47e79c5a0d6c71c47b59f6e0d6c7f3477983be090a0f4cfdd096236b20ebc1d703d20f9a34dc8b10f5518e6147829310f607941ea46358bd60c122a8c2a51b9106ae2e781aa803f007c03c895a86f3258c34d896e827304fc09c8d5e827b04f41bc45439c12051c74c4525979a43d223cc779086a218c36643e3997e2e1c757430593aa10d44f542fb8e2a219c1578f9a848300a4120828a84e308e43ee42379eb208dc7a040e780820f3c8d9858110ba1f6c073802d11a1012e13886bb0d821b0c0e48403079e012c20a83e30fcd012e1e782710d86) (q (ReplayFast.packedGroup 6 0xd5c1d08f8e8483110454283dc81771864328864d123e07240148b99069a50f41a780bb0c960fa418581790c9e1d843a9916304821c0c0fc424180522e641f4830b039250f42048019004e07242018029079e03d440987b3169e256a05dc651005219345cc817900320f3c20487b30bf6106c3b087530d1a1a2c05d81f90b72090429a8466924f1eb4220491f8052072484e834d1731246e27e80e6921b15b45918bca91d703c44754075a4a2256403a895a87e70fcc51946ff925600b437f48e986ca0d6c4ea48c191820d9c1ac902c91833b441ad8ec4917f22fc72883591cad22fe1b383611c9922be8308ecd06c240a2429c3e10835034606880c70615035606a91308f2703fc49e478f955a00b44f9439f805a3bc41cf477d800e34da3bdc331066600ea21bd10d086d110e12682510611075e0eb84428ebf1d54954474d946215145194741879e08fa35bc97d1fa200c2347c97d2231184e56180b28b3b25f460444f59282252c87444a38f061df2225cfe9124d110e2518cae85470a8c782442b84f228da1f9c02d113e296215bc0ff12de00b449e42a185420adc6ce43ef87ae46421c8d0d728e2432a1c3ceb527490d466e08a83205d0bb68208dc1208a51c47f5420b8d521a74184419591d200b448641938e9a0f3c48f418180d200c207fc3cf01fe17ac49780ff0bd606048e8891a830303fc2f58181079e24ba0c0c0ff030210d42218943005a00a421383af1912542449a81030896152c22d418183024874014418181fe17ac49640ff8f2644dc49c40bf915e00a203dc8c10bd622fa022c937066a44ea002c57b0aea00140e4804500b606b495682ff0bae012c28b84cb228e16ac957807b000a011417f804b07de175c2ba92ad2a820f3c1218c2b0de630ba03dc57b0aea00140e4804500b601ec0d6857908120d440148be7196a0d843c58cd080f701142ba92ad000a072417f85d70096145c26583ef228e19742bc85a90b3a1d0407f8768800b00143ac8005008a15d4956824d0bae15ec2ce807b017e1b0c28b897708561cc49d440bf808a15d403d80bf14ea30ca05fc005008a19742bc85750e820e44176407b800a15d4022865d0af201ec05f874080f701ec05fc391008a15d4956850d05d901ee2ba8045255a132c286875d049a451c4ff877a800b01ec3b1804500f615d40c084cb058a451c0ca80bf199234fc00286f5174629d46a340bf8aea011416284cb228e065405f81930de61bdc6a04193998a1bc46664181808a19741e78575255a169c2d5859d09c615ac07f91472722542c4c940ff808a0f3c2ba92ad0b4e1674271856b0a160f4c42940bf94ea0bb203dc59d00f626d417b81930aea0114956824d0af2241c35d8a75273e54fc347867101fe451a03dc0450b52167403d8575008a4ab4286820b197501ee1f78768808b01ec0e48cbb00f60724022838719da02fc15982b10532344463b8b9d16c102fe0c080bf00f609841e7878f07e61acc55443f383021e3c03d8261017e00b435989ec830301ec0e48045070e09840c08ced079e0fcc557802d13e90fce1588b612b1a306a0c0c5d900f601140e483910f2209342bc8893070e1a14acb40bf80f607240c08193017e0c0c68a418180f6072417b8d14817f01ec0228387039233b4126807b008a0e1c1c8818103920b5c4f484a70b52167405f8769049a54fc54f8b9d1a122e5c5b08d19178a010406182b1175a33bc48e41818b5216743b482d713d254fc07f84d7039232ec68c86ef1a1903fe0e48cbb172e31dc5b08d1901860a6c1f94045808a02fe3af807a808b01ec0e484a7049a1adc07f81930c264f54181818109ae2fb46848bc51a2a34340228641017e13d4975881883030c0c0c040ff80f603fc17646b78d6e16742d3875909c11ade03d86b70ebf072465d46b78c2601ec0e48d810d6e1d7c0b08c1a8ebf09342bd85a70b3a1d7c26e46b78aea24dc03d8575079e098435b40ff8f1e03fa3afc09711a91ade19983351555184e03d82ed83921ada03dc24d05da01ec02685a70b3a51e426d861305e626840c9804b13660f3c49085db0bae15ec2d5875f013600c406c89330012244c11f4933809624ca4d0c5db0bae15ec04b815901b200c23afc3cf048624ca309c07b28f20134176824d0af61674309865b28c61d9c92c878900620b94186461380f651e402685a90b3a184c4d092b08c270bb403d804d049a15ec186861301360b940184613879e169c2ce807b28f2136c60d8163048501ee1e7892100f60bb44e0804b05e6064c49989c1009600a4490807b198e16742d384e105da129c3af86910762331c41b8612938316742d384e10eb2248403d859d0b4e13843b18cc7138d01ee2ce85a709c21d6449085ab1382447c03d89c78aea3604764814a938316742d3876309c125169e58a3480f716742d384e109ba2484176878f094e15d401483cf00960bcc0c9807b13c61d7c4fc8409287a25144e089c709fa00342f28a4a93f3012c1e780290af215ec20a83510efe25144e089c70d321ad24f1c029094e16ac88f824302660ec4309c57517d62e4c67e8cf5071600b4309407b879e09342ed85d70af6169c2d58263058e0af488f823d048601ec0ad80d8938f2dfc5d58361172127065fd8d5306c233924a2cd3b17ea0d8466f4933970630bc61184fd1265) (ReplayFast.packedGroup 6 0x48e4266932106ba24ac38d826b0c16296c12f818b1dca0ef43a64531879e005c3ac8763006614a40e48029173208e420c858d0ec202ec0f38deb03f208fc9cf815d24aa058cab888d10bf22c8c1ae452980522e6427ec1c91f810fe601481c90cd60fe45cc823909fa14a47e083788a5300a45cc81c90c4e0d3227ec029078e2e621fcd1390cd610640e480ff0bb617540ba8577078e0fe427d91dd17aa087449f44fb837611021fcc02907f2074c11b43f982ea17542ed8419005207248ee84cd264248e45ea893f270e2344118894d0d92329c41c909e81ff07248c881c9080600a43ee92cd05be1f02019c3cf006622ca071c1bf037615da019c753289a1d8c3d683cf0ea61d843ac801701761e9c01991390406072433580bd081a338c42d80e30a8230540e48403061603fc46a897718863afc36440ff88060d2435740e3840607242068c150bf600a418580d902ee05e4990835c81b30724201802911aa25dc62193432a8e0d7205ec3f907d246fa019c7a701761d8c3d6885b0ea61d843ac8017006501c6366855704e500ce89c81c90bf6100c50582e31876515c57991ad0af20d2406880bd11aa01c200bc3cf039251e417980ff01b2451ca3b801900ae54a400b87610ec603f40fc81f30b6206ec1e38def047e10241f089cb0f661d3c42985332359005e27d83cf006608f40e480d928ee1d4c00b80ff079e0f1ca1e8def08120f843d992d701e634f2019c759039203648a3947700ae458c3b184fb026600cc17f82f328f20f3c025802901c63a947948e1f1eaa3d3c7ac80c31235038e0718eaf1b363cfc1c582b1038e00b44c140e386ce383474f8ead1d52030c34c84fd01c61f5c3ed91530f8a44fa27dc1c901b251dc02b914701fe0bfc02582f328f20f3c05d8029048613ec3ac87630f5a458c20a88532272129c1d888371e52387c7aa8f4f1eb224dc34c87170d6913ee0e480d901fe0f3c3d984091bdd119628d86030b5a126499640d98d22072407f943d078e036413182bd05e651e41e784030ec21d4c34387b30f0e1024a7a834d1f820d2c95786270042009c1bc842b094a16e44ad8b47088208f4a51442b8bf216e4298832886f31b8c2fc89030bc5036613182c7057a03fc17f82f3039251e41e780bb08060de433587a30f4e1d643b087ad0d2210541f5842b287a11941a484fb060214b429480d9006206f4885867712b208f40b281af126e179442c44fb8392100c2b88c0106491196a1e85fb08061b541a7802102f24b7a215c5fb08ca05e40e4840308562a84192442b8392100c2158c0108f208fc79b8f690c1e3d44222803a88cb0724a1e85b90a6a49e4215c1670016250c21a803a81a7034c192437981fe214c232435986f20d6a07fc3cf03920d6402b947701fe105405d92350eb21d843a987b30392100c39087110d5d0e8601a808881ff07241ac805728ee0af4a3a80bb246a012c1799479079e100c3c587870ec21d4c96687ad0d0e1a4446980ff0bfa0d6c95281bb0b720de43528535043a0c921bccaf509da2ed40d6435ba8ea519429f81a881ff0724201805728ee4b34469869108120af491a804b05e651e40148441150a229441f86e90dea03fc38190de81ff0bcc025805708121104542835b0052229441f86f5039251d417f86a701fe459449f85190d4a17e42b68d2081ff1024542844100960664404851701fe08fc0ad832481ff10240e48403005207ec2088d8f0b6200c44d680cf124603fc1bc435b839251d4a3281a9047a2bd461086a486b31d8c17f804b05e600a427d84190efe1e2c1d0873b1152030c215802d0b1a204c6418819103a457c3e687d906b20d6a409c02905fe0e84025873b05e622a40618699103e20bc409888b8d22459240fc041103d20be014804b0e760bcc454869905fe0e8406181c9228e51dc0198813103f190427e888e902742a476f836120cd1c0e0e484030d22234ca2584ed0ad910ae27d841903920f3c3d6858d229a10aa27dc3d70eb20bfc02582f3039251e401483a10e7622a406186992942206440e881f22be454c3e687d90f8a0d641ad8d7d1dce3b1c01a8141227e038c76f84f309f634bc770435b8052012c39d82f311521a6417f83a101860724a3c88c110260d6c6bd82b1006a050438148139b0a00d40a080e309e613ec27e8ddd1a5e3bd21acc02905e622a417f83a10186012c39d81c928f2517401e881311820d9c1ac8dd521020ac40a081c7228e022415e80631fed204e01482ff074200f4025873b05e622a434c80c3039251e44098d85207a42a40a080e309e613ec6978ddc902700f406181c928f200a41b0902120ce37348a38141051e1c0e06f802d22e90e964608ad6874322fc70842df91160b7a11bc23711d23c6c1ab888b0005079e014823d051502ee3b183cf0052193432881c90c3202ec8ae87dd0cc6193c32586150ec21d4c346868b0742079c41787030dea0b7ca4e8ff3074a41a438f81a917120724201802d2122236418243a58f1e0724201802906be2e241d290ae85bf0b7c66a47038fba198c1488ff3173a119e55c949e83cf00a433183a10fba07246258fc3293a3fcc2338b4d274227f44bf81e7094a1ba437a8fc506023fea233c02913aa0724201878f0dea1ccc5c483a5805a424418288d9074a52bc4c143a18fba23a44458003293a)))) (q (q (ReplayFast.packedGroup 6 0x37ac0fa8755009a09ec48a86150c2e1b8c1a09177299e00142dc400f82fe1e3418584090f1607240018029001e02348fb87ad0316451c6f780ff26ae0a2a0c5c85f07a61cea07fc17f005207246f788af128a00b48a68278811b0234073c7b102fe102401481c90f5a1634778839f086a279c4f089db0b322602046c00f0f1a0c2c2fe817f08121ec43c687870f16000c01481c90f5a1634778839f011a039c07f8335056e0d6407690b105b2165a07fd06106ce40e2073c7ad0f6205fc2c680291de20eb420487b103920d2c2ac83571d6e047415b408d8f5a1ec40148ef102fe16343c6878b115e1cec19a818b056e0b1492d400f82fe1e3418584090f62003c046823d04861eb42c680ed01fd02360bf878d00521e2c39d8ab1115e1ec40f58271028202343d682b6811b1e2c3c6802908121ec4118808d0f5a2a1483e836121c5023611884090f62249a007c78d0616003c046878b0812000c0e4885f1bdd02363c5817f0f6208f4121808d06b6458a046c78d00521e2c0bf87b1071600b43bf87ad01da4ab4829835d1495003e0bf878d06161ec43c5877f039202340078239047a090c3d6858d073e03b49568359201e42e485392430186039c1aec5e711ad0d660e48266847310243c5800303920492007c78d061610240e4800f1bde1e2c0e484090006217a007c78b02fe1e34185808d007a003c8b187b1047a090c0c5823911a203cc076815b18b508e63c6830b057210240e487b1047a3f042fe82390f0e0d2c1a683c7004e1884313870d0bc61eb43b284f106f210aa0c5c7b100520e2c01689450662062c4c1400f8f1a1e1c3c5800306b607248a382c5051e102411c81c523ee459495683c7094e003c655901f0bc613fc37b901a801f13cc061835916ea178c27f800f0dee37da1acc141189e0002046c1c9081205fc3d8878d0f16000c0148e6b1cd20d9c72a8def051e0b1415c8d691c7a00dc0318871101a204442287cf06b2398c1ad81c523ee233c046435b8f6208f412187ad0b1a03b49564359aaae35a40f582c507a90d5e01486690b8216ec4e7921d13750b7e79d8e2902823662145d0e71de60d8483f42719bf6360c1b08dd28483047413083cb15b210fc203837715aa18a41728315042e0b320f3c3cf03ce26242e08a1f076e19a20f3c1e7046f179451341e7879e287c19a81e710fa213c11b8ca70f5a456211bc3cf143e113c1d795050df5079ea2885e70bd2288451192731455074e18d8a96833f262c2f589c281c70c4488340d9833e147a05ec0ab268102ee445914680bb21041ed403382ea4e1a00bc40307a22352001c003017a005c20484fc802f000c05e817900661a443b187530ec21d6400b83cf0176105442d87b30e420fa41f580d90b6216ac0e484030616017407188d5012a01dc16640e3805208fc0f3405d805203d4628823f08f2017206cc1790382515c42983e107d607242018a0b12022c8c06c40bd800600cc34887630ea61d843ac8017079e02ec0e4840301c6105489187b307c2214c05e92790a6a16e42bc86ae817b105442981d30179079e23c857300b9074e1f083eb07d21a440e4943d29d616e429785351ffe0c92071c00300661d8c3a987610eb2005c1e781c90f1a1e1c3d6840901c6464405e40e3881207248c8840904e217f42dc86910d0e072420180e3259e07e456c84a5014a074c0bd82010061074e01485e323fe149c205835c81c7163420480e303a60f1ca55811d044e0be4071858d08120c44166939f02c6234407f41d381c60c2c07a80ffa8fe1562071c02904860a2a05ec1e710c237aa001c0330ec61d4c3b08759002e0f3c05d80e3017a1e343c387ad0392100c05e860911a600a43ee82df0b722e6434886870812074c4a68ca700060f74173830b12a20d6c1ac80ff0db2087420884a4800700a40e982df11d2000c1ab8fe500520b7c00183570392099c4c28ad90f26198c2b186e90e6647ac3da41d385be110412040bd80520b7c3ee8b990d221a1c0e48403082a1ecc42d8721017a46fc60a88d3046e08f40ef82cd1ffe1b5427640e38eb21d8c014801717321d840e480e30eb21d8c014801717320f3c11b81d3047908de11b802880671d8c3b08759002e0f3c01481c9006610643d6852906ca16c40b980e30aee13ec1a5824184822a14474800306ae3f5a1b2c0170eb21d8c01982710a5210641e787530ec202ec01481c907f20d9416f838d0a6249542dc8693223a126425e84c1047e1c6c0148663099a00a419888771b9e0a9c399436587f2005c3ac8763006609c429484190f0e0f3c0258761017607240bb932b0aee188423284cd06ca2d5455c4365805208fc61c8c0506ca3062266c6350f1d119699586210d26189c3b187530ec249548ee84cd2642221449f847108c90fe600b87590ec600cc138852901760f3c3b0875308321e1c3d683f9009600a40e485fd129a0e34298869323ba47d4442879324aa2f5491c84cd26421bfc6e7853f265611c431388d108ca086c732947f04bd14fe02581c908064b34319853f05f2512c879453f80521e640a0866284e300a40e482708a6300a40e48621263e4cac3ee438d8aee06a400c857b251a47741c6452981760f3c00b87590ec21d4c3b1803308321e1c3d683f9005207242c68b99047214a429885fd129a495498f81f90d26) (q (ReplayFast.packedGroup 6 0x10c07382b902a21bcc78e415181ce0a3c43886652789052e13182651c520b7c7bb8f251b322a1c20984a7025319dc247400f8086005c00781772215003e00780ff805e121a007c0e7008609942bf800f0392100c0018f3d15e61eca021c0430096005c007841901fe1eca021c00f08320b8c094804b005e00a40218ead06d2121c7bf4043801e10641eb814b0006190c3798eab1e5a1a64021414b80523a841b183691e5e1d7479f404381ce0a3c021895521e904a602580031e0e3c543798f16824b1b3c3ae83e281ff03fc0288a0a81ff07241718a0b28ca29cc84440e7809603fc00b802f047a000c23080e681ff005c1d8802881cf3cbc069cf530de63d52068c3671e5d02fe2e091cc811b169c2bc867a80bb226415682a0805f0174017800f0f661d240e484030006106421e91b124f2441c0e088d5011a32e4524408d887a49e42da85ab0b4a4d44883804b0e9217f40e4840305c63054185826311ca08bc06993a70d8d0176017800f0f662f7c20c402f801e1ecc00b81c90806000c014802f0b4a087c0df8419009602343ae83d500ba215416283e301a20fa44728049061502363a48769274e0b8c60a405d8006003c3d9802f043e10643a491b1064207242018c6904c60b42017c00f002e31e420c4017802e003c0168cdb0bd6005e0078017086a22e4017800f083210e4a848103191229542e782e32a9e080c0dd85fd002e00a40e48833081a091c3a487ab075e27642dc86d10dfe114424987c6805f06ec007804b0832072420185cf00ba00bca8481231912228c04680bf00320d24073849101f6282c88881c904f64d5424040e7801e106464484392a1215d42e781bb0bfa039c7ff86050a6a2792073c00f083254240e484031146048c01785cf040606ec2fe804b0e961d543a888f903f2163c9a09169141502fe09485fd08062a849d3834f090618643108627094a2a62046c2e32a12080c56e895d154100be10181bb0392100c11893bf1b6e5434017892907c21ff202ec5cf001e106410181bb0bfa000c0e487b72a12553c21c82e30252103402e877903c202349c98db915650236171840305aa0f149fd826505dd017600784192a12040c1718c892a9e06ec00b81c9080600a402e8c1524a20adc1f98aa10a9a116c36988ff014a4aba02ec00f0832080c21c81c905c61034a8481030f6e04a464485cf037617f40258017000600a41f6805d07a607ac9c989e50a6623fc43d82ff228e146c2a094b908b62a8a02ec00f0832080c21c81c905c61034a8481291912000c94781bb0b9e07e42fe879d0b720f0c5d48615094a4d3c9c984591565005e51b912f001f1eb4007812508121ec43bf802900ba088c21a801713b626044f380e7077a445202ec12508121ec4014805d0316287a02ec00f08121ec43c6800304e1003e092800f05e60b5c20487b10f16000c01481c90f5a329c0a8805d01fe023405f834b075e0f7207fc0ff0f62102400782d7024a1eb40a5805d994e00a450f8a3b06760174440414b8f621eb40928409194e003c17c81c908060a2c0a540ff875a04943d887ad0812329c00782d70392438407f821710920f6a10bc33b0051054609287b10f5a003c179878d0f16000c18c8311011a054410b846104860b440b18340842f40140f581e110f647dc436415180061ec4204800f05e604943d68311011a0c5c17c878b0392100c0148eb70696085c0a882b7035e07941f1421780061ec4204800f05e604943d68311011a0b940e4840308c2438411c821705a1023614982cf13d602344fb418d9bb630b46d140bf8626441a007c12508121ec4007818c802f00b4014837514c626542118599017e05fc46b400f801e005a11cc7b1005a00a415b8555005a1ec42048ca704f1005e0e490fb081200a43d6825d01fd003e3d6800f011a102401684350f62212c0a58ca7002e09e415b4017881228b4014833b037617f417f81c90806000c118891101d6176c1e381ff11aa005c207924713ee173c6d8414b805a10243d8802906ea4874531400f88121ec43c6830b04aa003c11c802d0f5a0c145318375005a00a44c283af02962202182c7ad0472102418281c921f603fc12e8028860b00b420487b10f1a07242018003194e09c4145c27902a20ada13cc02d00520cd42268847109a2b2c8ca94270b261e5c2248a2c84e300b465384350052276c4f38441075e231c85083d3060905460dd811d046236dc0a8816484731eb4111c22303922532111c4090f6206360148a1f0f5a062e90e8a3a82970dac45a41258bd61eb489b400f8f6200a40078ef1039200b409285e506e504960bf87ad005a16340a591d114bd03fe01690fc811b227c014400f8f1605fc8fb800f08121ec4001802903921eb404680ff07a6049451a8a2714be231c4f84125805200b458d921d15f503fe0bf8125074a1bcc569836106ce41aa046c029031a07243d6800f02fe1e3418584090f621e2c2018003194e0234132885f07a6217407f8863197a110410e8644811b00a40c687b10f5a102465381c90b9e1e2c0bf91f7001e1e3418587870806000c8a38def01fe110427d85fd12f2023415b821d044621b43bd83a50f2a07ac3aa85b90bc60ffc1f2852719420ca207fc17f199e1bcc8268361204902360e491470b9e1eb43c68403000617f40dd925112f2) (ReplayFast.packedGroup 6 0x5bc4a7802d01be039402084f3275e432a009c00305be3a54147808902de411c0098035213200f46f3806102760ad403d90d705ea280c3289235202e0dbc7768249018a460483a803705f500f6044801300a60a3c368816f007a0bd4309403d800600d484c81f1051e05bc044801300a607748238d151a2e00f486b829d2046400a01ec003006a42640b780890026014c68a8d170ead00d6001904705660ac414c90d7007a379a009c003208e00d46f3801321320acc14c90d7007b2e7480140138006022401a8de7009a0b7c74a90471cbe04dc147816f079e0bfc0c5939106aa0dbc7769075002600b401d401382e2092c01e813700f6030447b87d70fd6004c0c7805f038a02ca17fc00301121b44328802e85e726a47b1403580060b7c74a90471cbe04dc186808900c20ac415a829b006a426486b90030ca219c4188923500063bb414782df1d2a397c0608089049a1b441e782e305ce18cc179836f1bdd0bce00190c102de01ec83a824b02e21ee43ef8109041e13d438291be85bf000c16f82f31bcd0bee75e881885e7000c8238003051e0ad414d90d714f6400a16fc003051e0224126816f00d2013405b82df0302411c17d90d709ae000c044828f05be411c126818105f6435c17a82f285f7000c0b7828f009a42dc0dc8069016e173468a8d17053a4e4c80142f3800602240b7804d216e09340c081b900d202dc2e686d11a2a345c3288ae1098a134498f81970b72522caa893531982512c386863285bf0224001816f009a345468b9047061a0c4c801829d0532435c3ab90988113000c7e7808906b60b7c17d8de700d20c3c001828f1a2a345c69390d7052e0ab4179900285f7000c153904685bf000c1ad80891f9e05bc184830f05de0bec801831721820b7c6f3804927ea4e0c86584f31ffa129c94183a303d6426216fc00305f60b7c80142fb80060224189830885bf000c187904706b63f3c9f6914305f509de00183088113000c82382df00063a5482382771bce04ec7e782a70072018411782ff038a02243e5880105f50bfe001816f079e090c7b142fb8006183412290d71822432a179cd2b213109de001904704ee0b7e37790d084ef000c11780490612032c221827700da00c41e7800302de0c448838f8084ef000c13b828f045e3a547e7900300ca29b44068801000605bc12290cb0a1a132c2b94277800608bc18480cb208e3a547e7816f04ee400c032829114da2034400824518da432a13bc003045e012418480cb088605bc68a8d1700da3aec91e803109aa352a10bc4a716c505be001816f21b6411c10b830f0dde3534868421780060bfc823816f042e400c19482df05320a7413b42df80060bfc74a8065208e05bc86d8aa710221f3c3f186ef21a20bd417d80031bce0bfc74a81331cbe059406088f3079e04240e28de284ef0bcc86b4217800605bc01780031a2a345c15e86510ce21a4c2e587ba82df000c0b79003042e09dc15e8ed50006172c68a8d170f7509de00190d7208e05bc80182ef062a0d741864217800605bc280900282df000c0b78f62838f05e40b9839682df000c10b81611cbe058c6f38035208e0a6c17f8e9501820c3418782df00ca04cc13b891d0112129c0e28ed5058e09844759099038e3bb41b08337104211bc0b781a486c3000c1b042778f961f3c1408827162e33ca10bc00305be19ac22182ff1a2a345c1b28167061e0c34026947919fe19443548355094e02b404b84c509b2134413b88ed11961c042dc821705ca239499343658006434416f82ff1d2a411c099815d1bce0a6c07a836506ce3f3c17a8651202e22243e488210002247419b80371dda48d41db909886cf0a6c032803901161f243e59197100218021b2c0031aa10d5e41e83c085bf000c7b1800321ae0b7c6f3904702c60d5a1b0c4450632430216fc003208e0bfc74a819110221f8c3e7829d00ca04cc7b183611cbe03044798109038a083c16f436180060d760b083578dee434217fc00305fe0d5a1adc00306b34344377904686af000c1778153061a4344823831b0dde436a182c02d14790bfe0ad8f6285f7058c7b142f98006057c9d7830e85e71d8c84c42ef80063d8a16fc003079e376215bc3cf00750a8600184568517000c6f0408d8b52023213cc0031ec109c60de89fd03f108e61e6879c845f000c187422380060c3210bc0031dda437462c90ca80bb017410b418d85f6063210bc899042e2d046d14217855e3e120e4d1a927fd060602480c7030107062c381a883170b147de4151807e1492076c23d01da090a0a5c23d0f8505263108619119a2742094d04311c64122087c68d0cbd04361a9834f05d209b401840ff93fa00c2073cca7005a17ac58f842d06e9034e0868007021d034614b8ff080971c9c39c86328087010c37a86248087433c3799042805f411c86b86ed21b500a61bd93fa802f1bc437b9046801f03642e4841080070f3c00b802f047a010c00780030052012c07f889101a6034479f40d381ce0d9c06940e79ef61bcc7bf40438eba010c17982ff01ce098c132804b058a0ae41d6800f000600a40a58151094e04a40a486f31e6905267558f2d1c4e3dac0618b8b0291054602182f305fe039c16282b9051e000c0a88f391e5a389c7918d97028205246778e1282a3010c07382c502a21bcc6c541518c6e))) (q (ReplayFast.packedGroup 6 0x23b4317400380060522094c00302511876001890c8087000c021414b8006052a30bc0030d29110e001844285db000c176435180060d4221bc003086d082e001820a8c27000c416460f8006353a231c00308c5182e0018a048c07000c3a3401b8006006a300c00313dd176e00189d08b77000c5db428380060a0a2d4c0030c3911a600184688b4b000c3394597800625a22c9c00314d5163e00190788b13000c53245818006295a2bfc003149915de00189728ae7000c6b5456d8006356a2acc003196d15560018d7e8a9b000c6da453f8006318229ac003114d14ce0018a0087fb000c1fe4531800627fa297c00314ed14b600187a08a57000c34b452980061fea13ac00304e9149e0018dec8a4b000c614438180060e0228fc0032a49117e001845e8a03000ca7844fd800652a227dc00311b513d60018fd2892f000c24b44ed8006443226cc0032535134e00189de899b000c4eb44a5800637c21c3c003070d12460018b84890f000c47a448380064c5a240c003112d11e60018e3a88cb000c7c344618006397222cc0031a21115e001900088a3000c7e6444d80064352225c003217d112600190c4886b000c72c442d8006424a215c003217510660019040882b000c7ae440f80064322206c003218d10260018d08880f000c3c8440180063a421fdc00321990fe600190d287eb000c82443f3800637a21f6c00321b10fae0018e6087d3000c86143e380063d921f0c0031f910f760018f0c87b7000c6d243d180063eea1e3c0031d4d0f0e00190728783000c65d43bd800640fa1d8c00321790e9600190628747000c838439f80063d6a1c8c0031dd50e360018b608717000c676437f800630721bcc00307f50dae0018dde86cf000c6f24365800641121b1c003212d0d860018f6686bb000c7f5435b80063e721acc00320850d5e0018e5a861f000c6b0430d80063882184c0031f950c1e0018e8085ff000c78f42fb80063fe2179c0031e610bbe0018d9085bf000c84a42bd8006390215dc0031b810a560018e928523000c702427f80060fd2125c003202509260019014847f000c8044233800635ca0f8c0031ce107b6001902e83bb000c6eb418f80063a120c0c003060d05c600190ce82df28bc585412b805a17ac58a4111837200c2062c0031ebd02ce00183070a1e0c22044c49f151101ee001837f1dd101960018f4a80bf000c60d404782561b54a1a404588060f344b0403d8df60854200403780061b0c184402faa1e4e7a00bc003271a41141488fcc8027000c14a4001879e000c7b18001005e05bc119803b005a179c49c4001800600dc009802f02de090c01d802d0002411c001816f056a0acc6f38d3521310006001802f02de071425384f312a602c46f387d10002432c3e5828101ca397c2868016806f000c86b8013005e05bc3ac8589126e00ec01ac02d0bca24e2009c02f002605bc01a80370d02259201ac003208e00bc009816f006a00de4b2803b005a24e42ae86f9269100d60018443005e004c86d816f1a2e090c11f81bb12a600d48658037002f005c86840378006143452b857113fe09948b2852b153100d6001802f02de08fc01d802d1272090c0dd89650026436c68a84ab096243449cd8de710e634d40f685711596426418086e1088a1d0c3cd893c805f000c00990db02de34542219047079e00bc01a8e95027604dc6f38f631cbe00dc69c90d7007a14348658d35048608fc3bc909903b207b49648eed056601142c0833521ba2e2432d80b1013215c44bb830103fe191201ec003006a3a5482381371cbe00dc17a9017018a00bc09d8de70026436c69c90d71ec60f3c0b7856f0a3a0aec8018065032220443f18111041e08fa01bc003208e00d474a81371cbe0c240658fcf0276379c0b793410006411c01a8e95026e397c09d8de71ec600bc1e7816f0a1a432c69a82430ef2011c84c81c51dda0d8c1528257066a0d5c40240358006004c86d831b000600bc0b7801321b64d0c186850d0642400c0639047064614b42b884f3079e110c01a90d707220a746f3818127860cd40df81ff295602c45c44035800600bc0b7801321b64d0c281852d0ae20f3c68a8d170cd613042698f63047e086c10f886b225100be001904721a204fc74a8f63079e05bc11f812f0dfd004e001835900060224009802f20060af486b86ed208d00be00180351bce411c017813b1d2a0bbc01b8009879e002201bc003208e00d46f3827f0da2022401781411cbe0bd419340138026000c8238335005d004e1e78013171100be1e7801302de112c0b782b7000600dc84c82ef079e00d46f3904700260224368802d088a430401782bd20064fb4031880d10220a043e7803d1cbe0bd40048328807b000c0b78cf307423a540e28db2806f000c04486d1006e0b1c0174037802605bc4a94035879e000c04486d100be000c01b8069006a0c343688d27005d00de00180350112411c0b7940b20063e9c37690d6806b000c823801301120bd472f803d2006199c01b82c500f63a544d3813701822034140803480f7000c0b7806905e500f600180890da205bc7d3802e806f000c04482f51cbe411c3688037101a0a0401e8e95026e030401a805f859200ba01ec00301120134368816f00d200bc1648cfa806f000c84c801307462a9c86083171d2900d600180130112) (q (ReplayFast.packedGroup 6 0x10c407f42cf859e0b6a332d56f02dd114e38d871708a61c0a1fac3f500011516188890e89c318cc45887232599116682784b120a910268d187ae87f713840b7426b84d610bc2a2838d8e9e00b452a435d919a101a176c38d081212c422c415582820c3207dc1550df2014c17a830300020fec1b2835d047e199434c919b031e031c9fa82ed01f50fee0aa86f90606000437982790cf6090c1e982d285db13cc176415582aa058400283fb05a11dd63b5840688cb1bcc00043fb85ea0c0c00083fb06ca0d7411f94df031d0fee379827887eb0fec1fa86f307d90c3e1778279096210520a3c2bb08ca0d920a1c30f028e0d640a182bc828f051c0a08356861f0aec0808145061d1b9e1c4922e826b370c72181351d0d194e1178653056d0f6e0b4813d00690f4618b8180835f4d8401a416582ca06ba155c775062606be0d78034852f199414b934c84fb1d243d7425584aa1bd437383f484ab0f6c1ac400585561f140ae867b0f8e09541e8800102c200141a886f50f3100163e382ab0f8a057433d85730ec21d4c13e8ae105ba0014a4f47c78cf61f140ae83d1000205843b1804287b71ba41fc42ab8f8a19ec0ae82aa87a32144155c56d054b1d8c1e882a505760aac1ad42a585620a941ed43d183ba0f4415381ec8f8b19ec17987c510a20f743e384988f8b0bcc00087c505de057c37a80c48f8f0a943e047c585e619ec3e1c2b5056209e43e0c76300c910a60dd84288f771d8c884479985be0a7c6d444658962106200bc01708ca115a24cc3dd055209e21fdc6e90dca0d921f9c3f307f612c41f644299d6e272215bc22f253a060204ec09d02dd064e8f690f8807712640b7403580761eec15b802d127224f40c98799006a10a449b4035806a0ada0c9c97b03251e8691c816e83270adc0c982150f760adc016889f1279064e3d082b7005a24e4ab682b72422064a3ddc7ad0075064e0c983b7005a1f0449e8939005a17a43dd47c1805a1eb449247bba22a485449d471d86360602324c137048a1924400815110461c723a1c98f005a1d0a3dcd21f116d0f3e18d822281cf0f3c07340ed879e03b201ec3cf007901c61e7807082970f3c0a5419f879e067a37fc3cf0dfd06561e781948df70f3c37d47b7879e2c8231cc3cf0c711ed61e790e086eb0f3c1ba4273879e09ca366c3cf0d9909ae1e7826a84cf0f3c133442f879e10ba3d9c3cf19c11ec61e78abc8afb0f3c2be47a3879e2a123d0c3cf12bd1e661e789428f2b0f3c46f4719879e1c623c9c3cf15a9147e1e7851e85bb0f3c16e4791879e29a23c7c3cf22451e361e78b468f170f3c4784787879e242a11ec3cf04790f561e783d48ef70f3c4624779879e2c4a3b2c3cf16211d5e1e78a328e9f0f3c58a474d879e2c623a3c3cf16391d0e1e789be8e770f3c4e24739879e287a39ac3cf13711cce1e789048e4f0f3c51b4721879e28e238dc3cf15dd1c5e1e789b08e1b0f3c4ee4705879e2a02381c3cf14f911061e784408e030f3c57f46f990f60b4433d46db958e19ea151cdd1055e0a8a01dc3cf007600b449246d9833203644bb91568da7110c28885a88d2f172ca63453f8aea00148b24369879e0bcc29f953d15d90d861b083dd06d20f1a349c0310f7e2354a1b4637879e28ec2f58b1e8c3b02b40b7429f853e0ac47f6428b851615de26f816e8abf0f3c512802d15f110f6058816e86ef139c96a816e85b70a4c33d424181e60f3c3d6913282570f3c0958a32820b09b411740f38d2e0414016843f01e617a4514841f077903ce1e7843f087a3acc56a811d01ae1a5c19883770cf6157c1208215069615dc079826505b618722bbc6dd0aee1d643ae88e7070e4f7431b457789ea46fc41588550aee24622afc43f06ee1d241968c5b16de243c123877304ca1cd41e59184887b0f3c3a4855f0d2610f44af4693805a24e40b7855d083e1a4a2afc3cf0e9210f41e7855f02de0dd420f85610d271d2421f86928abf1d24016816f0abe1b4c21f94ed03ce15c420f83b08da70f3c3a4843d887a1404a0c8bde820b041401687ad14c10416082802d0f5a1a5c5154105879e05bc2df802d07ae10fc3a487ad29da2af49a4887510621fbc36c867b083e041456c811d15aa265c29394cb04c223bc1e590a2820b0f3c082802d127615c436946d98db6259c4cb8eb312751b4e19a904a87670ecc87c46cf8796098450483c5073a0b9c47d46a992e21402349d4ed0ae20ec20b7c69302de00b435487ad148d1b262a5956516d643e2363c33505e51ad61e792368d5f0efcaa946938d2605bc01685e914891aa61e7816f005a1aa437d889f02dd1aa6354816f0d2600b4a8289908d5305bc01691d113191a9e48392888d4b098416a4693879e2c2c0168a4284870f3c1214429885200b456493492442158c3f39273126119ee33d802d0d2627dc35291d113051a961e7867b005a1a4c4fb878f113e179410a950513e11a5e3bb860a8d2b0f3c41c4693879e19ec016878f0f5a23fa33dc3cf171105be1e7816e88cb005c1ae82a908c919ce1e78a70847708ec2f491608ccf26f4146466385ca0602321c31504ed18de1678315030118d61308c948c5f0f3c51885eb085d18a60de9172884706e40cb81f8860b0f3c58385570aba0c12197c423065d149e1e786fb0696149a312c8d311da21720a4c8d3078a) (ReplayFast.packedGroup 6 0x104c5cd4241a55a016c07f86e7177a1cbc8a3824d0b1a45a400d84ed05ee09042d885ad0ba217542fc94f907fa15bc0bb8c9118021a4a120c05b0cba4ab439784ed01fe1b9c5de824d0c06163405691690b8a006c12084bb054e221a0cdc893080d010e021800081ff4ab439780ff00b6066c942914683374ab432e940101fe45a4126837b0336101c3018685128d066e8b480ff0cba09340cd40ffa55a45a42e2865d049a03fa12ed0b110d21ba437990b28483171412690f7128e0dec9b9400b8016059e0b3803481ff1cbc3018768815b4ab4056858c8163088c27c8164815b4ab4908805b01024a1405681e1067e197412686030f3902b6956921101020f4c956833f242202048b4801b255252da00dc01b015a4ab48b4921101620202056c04f015a0cfc32c858d22f103ce1719472815b006c02780f32422122c3f680ac81e7006c85580f30d721afc3f691f70b9207941a940f38036013c07980ad815a1622079c0f3051a100c00d90ab24de2ad48fb907b03aa036400788ab00da19ec20592aa81e7006c02784cb05c2123455a861909da11a401e401ba156013c120801b01fe03cc245825d051b0b9413b425d8b1209747bc822e84bb02bc15040f381fe090485580f304ba0a340ae82a18cf60f54a35428d8482006c117425d81e603fc92284550b1903ce00d8241009e162400d90ab009e02bc2bf82f902ba03cc5e140ff8036090402780ff0b11006e12090ab009e1ae435f87ed2a5e15d42e284cb05420b7412e830500360f2c1464305815e19ec182824f0f2a18b42ab8f8c860b025c8d58ff505ba15d446a88c90f0a03540c0425d8fda54bc855825c854354bc25f84cb0fda42ac397825d0b8a46bc20186bf0d720f540578305135e2a6212ec5c50d7e1ae41a94241a156013c32e853f255a45a42e2825d0d720904150818b06a71cbc4b543058ba2174c2ea85f916861bf2153c9af28010a8612682dd04c20a36476883a8483097417b83030d7245a495685c5009e197485580af1e56090413a425da2d2197495690ab0e5e1714203876f0482062c4b542418dce25aa10ec785233d082e02d87bf0391069e26f816f034e082c22c8dc6841712ac2598dc4834f137c0d3816e83fb536422041ab86261be20cac2190329069e82a8dc9095a41420cdc6851199065610d821d113506362d58ca8829709341288036820f1d5c2a5872681e705bc1828553085d007600e802d0bd61d1a00ec107006a00743d880f30f6e1c84213955f1596066c530410781e61edc00e87b102961c840ca929f249655cc8e38997076a0ebc33d86fb0b9e0f22079c72101e6492c0a582a1087e28ac20f839e81e700743d880f3006a1c84212810714c103ce3908a6101e6492c21291bb033503ce0a5872101e6107c1508a2a81e71c84079801d0f6229842a5814b031a293c2b5843f1ed106362f38a60803b007401a87af031a298200eca610e4200743d7824124961b840d38721003a151c0b7401d8ac61c8419a814b003a159479b41a7883a108420d8a2a82971ebc530814b0e4206540d3924b0462497421f803501e61bfc3d8833503fa28ac20f81ab08b6040c2f2910714ba541429341fd887e1aa4a8441aba426113c33d83af12ea1bea0d3ca610e42083c21281b70e821fd40cdc721108e21cc90385e50bce4d2433d8a5d149e066c0b7418da87600720a5c721029628ac20f8997036a0edc530823d048609742e0811d0df606343db87450f2e22dc45d85e70fde465452781cf0bfe03d420b418d8b820edc21f80d70f261ec42a581930bfe0cc443a867b0fde09848c3817f0796314a0a5c997036a1c841db814b249610e417185930a020ce43db83a7106a255a0a5c20f0479049622483e106be0e8a002c2e7000903e671a8dff032238aa03bc17700ee4c643b440778b8e06aa028c5cd02dd00862509322800b0604313820b01f201441cd80050656316c21d802102be05842a0841d024a1d8c3ac81f302960e7403b41258aa21b6c95b83cb2a36049403b40218416001419480f90c3e18ac31382770302241c3509267004205745ce826b06a5008600280f902d6082c13b86a124ce0e6c62d832b0652187c3158627030203ac07889070bf601443d2826b047a04042e7802100620a14314867b198a0a9c62b4021804206e4abe828c800b09dc1cd869f0416060438a80050df20c745b740058736060407c82770e2a1a7c1058b6f063a06043b182cd00090146315862704ee187c44987af04ee01440ba857b0d3e17ec8c54077842a114a028c62b0c4e082c0c0805101f23004194839b03fa10ec46a8ac300f201dc142867b0bf601443a48605034e4e1c1e6818d0eb246121cdc2770c4e18ac30f88930f5d0da61e5839286a73cdc38b8f7281f309dc35d8277030218ac313861f01f21a7c10588170f5e2dbc21f843b0e820d4c3cc87152a8e4e1418e86f9024a1d6438f839b06d11e6613b81810c56189c30f80f90f5e1a7c1058b6f087e1d0401a86a106522ee44c381391e6e3dcc5ce87178dda3dba38ac6bb27051c0e17382768aa30b5433d818d831a267438a85511b551a66337866b0a790b6e1e6910881ff08bc07a815f04ee032c7bc80c504ee08bc06580f51ef203c422182dd05b63cec61786f701fe3dda16dc2dd0de21bd46078f3901ff1d643b187530ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x126419182b11e4a3cec14c8f5488bf126415882f30dea3c8414c8f5086470a3c191885109b1114e158829d0ec6188a191c2f3053a0bbc086818128f20b7402685a90c960ac41478333093213042718d390cd61a741cb83db156e23b40348453099216e4276832308bd13b60bc80310226070a271c2b10666138c27682991e4e1bbc79044eda7e23d5a271c2ef021a0ac40ac83288983130460343239a720c8c1ed42ff958602e2086c10d05de0ac417f829b05e5043608684d98562163a065c0cb170104361588499072e04346038c0f09830a6460b43978ec20a72086c29d051e0134a3c84990ca20b7426084d903ee2adc310866d263e27f40ea810d072d136614e828f231202e2260c29d28f20b7417a804d0ca210841ed86bd09b205cc26044d9853a51e424c804d05ea10841ed86bd09b205e41cbc759072d136614e947905ba1944260c29d051e49520fbc197037207da24cc76305390ace4fe80b885630a745ce82f3054a0a3c158831309b213b427142b185e60a94147816505ea0bbc158806509da1302152c29d051e19c464c82a5053904e609c816a853b0bcc24c805380a60a7415982f709810ace14e80531e7a0c7c18a845e853b0a74179405385e60acc147836f09da149c02692b100a513b61b7853728c1014e159836f051e014c11182e31bdd014e14782b306de0bcc029827b0c2a13b429b85278a4e0ad45af45378c32185433345279e460a6c6cb44ed85e60a3c64c829d85fe0a7413c42b385660bca271c2ef0562019226cc31d08bd0ace03282b304f1130622f848705e6130417782b1056a019402f8cf904f113065ce8279063e1bb41f1445f88be09fc0f34447845e192c55b442d8982006c0b743b78daa14da1d6c0a3012e226a1d4c4e702650e7e11e80c4873703d446840cd819a2e02153c8bd054d0dd61e485b886db06548c1435f88fa4a3217cc9fd0b7202dc246426981ea00d211bc42d03ba0d8c25883fa844b03d425341e783ce1ce42f58374842b0f842dc41d780a213240fa4081837634b42fe92110aea1634397822d044e06648c88081040214d430481250b2e00c4449822503ad079e1b6826906ea08dc0f381e5042a06ec116867b240e211c56584dd03ca06ec17c87ad0b1a34b41af822703321d1499e879b0bbe08042af86d10d6d0db61cf806706e909a61ba839b03ce50e41cf85cf046e0ea41af836d04d10ea61ba87ad09b90db61d683b5075e19ec1b680ab04c206842118c52846f00b411b8374845b02aca8c4227837604741134215883a0dd4033839f0376079c08e81e50459079e01681e6839f00ec29e406789ba019c3d691d106bd02fe472803107c24ae2033c4d9076e06d420f86cb09ba073c10a80670aae02fc1d9817f066219ec13080da80cf107c2e0943901ea0edc0da8273088e0cc43d6838f0e8a220436488b7117620d48ca859b07524d240334447876e1b5c1d9838f01ae09aa0e7c5c1083e13641db81b5038a138c22381cf06621fbc43a90f92692150433d80af09bd138e36584d9005a1bec03e841f076e06d40e284df0a8202fc1d9817f06621b3c33d44df82ce00d408e823c89bb17a400e44db846204840b344d9805a158c19a83b3083e079a26bc24109ab0e9c01d816e89a305bc63584be826700ec29c40b5826602d205bc133016d133e0998f46898704cc26144cb826615ba098c1330261090e099874082db04cc121403582da00d20b4c169006905ae0b58034895b12b401a449d893a00d2051c0a3006902be0578034812f025c01a44c98c3a00d207ac0f5006908c62b3803482b7056c01a416182c200d20a9c153006905660ac803482c7058c01a415f82be00d2050c0a1006904860908034823b047401a4095812a00d208bc1170069046608c80348237046c01a411f823e00d2089c113006903ae075803481e303c401a415d82ba00d2049c093006907961188034813f027c01a4115822a00d20abc15700690436128810c83af07940eb44c78b5a3282151c07d0545074e12881d2808f011431240238046011a1b9c57d06e50d76361835c89471c1c25144c58d86136212dc5e704b5129e3618516816f129c05b44c3894e15c2244c4a70911123e253848e8917129c245416f89c605ba260c4db02dd12fe26e816e897b15940b744bb899205ba259c4cb02dd11f623e816e88ff11fc0b744ad8ad605ba24ec56902dd028e051816e8937130c0b7448d897e05ba22ec4bd02dd116e25d816e815f02bc0b740a9815205ba22cc68902dd1156342816e88a713140b7444f8d1605ba224c4c102dd10ce268816e8843135c0b7441b898e05ba20bc4d502dd104e267816e812f025c0b7409b813605ba053c0a702dd102e2e2816e87c312740b743c9893605ba1d3c5cb02dd0e8e2018632873f1cd4016898887373ccc382438f8ef200b4528437b88661cea1afc38f0e010d4e3bd802d11850c1631f878a85f318c439942e18ee21db2153c24f0a890a86211803084831a440b740ab815600d207fc6c30ee902b600d824d00b6197429f92ad22d202b407f86e7228e1cbc2c68603048253d430482a1033504d609a82a70276050470342a79ac604dc6ba42a185721b9c5de872f0b1a53d42e282a1054e11720cdc8cd03350a8625385b10b5a174c2fc878d090e53e4203856f18fa2d9c43783030266) (q (ReplayFast.packedGroup 6 0xbd48a38600842b008412b86c301fe1bec11484ad0cf60ccc10a867d06be0e9c2ed85d30bb2100c00184f5045e160429280f70cbe3b0c0cd83e70c7108a607f867b0d86095c340822901ea18048a3822e8453008433d86fb066608561b287630a4a0cf429740ff8042100c001802504ae1bec07f835f042a13d41148524842b12b42ed876f05ea09943008047096608160b6815481ff1b0c2ed876f01fe100c0018025040a03d4300822f0c26197434b88d3008e25ac07682c502ca0c6c1fa420580421bec12b820509ea14942c0928d0451081613284030006066c2ed876f04f503a619d83a4804b100c01b8025042a000c2ed876f01d209941028403033609ee261860311a60222074c6c3006e085404180e9004a09eca3b91470d0603d433d868106660d9210ac6c30a6600843ad80370cb608540128263091e081412b86c308061e0c3ac87510eba130c27385190df60bec7cc88e112ee15ec8ff83010066218a17dc02102da0bbe1338064842b171c10a426f82da019210ac6c30e5e46642868222840b1b0c07a8222804b0d7c012402d879211641fd4025874e00dc12b86c3080600b43b8861b004a0ff42ef820501d200c483b83e1013a088c28683fb042a147a016c7ad005909a60b981ac805b09a401b84bd04de4e2417786c30806147c17d8829289600b42869387035224840ba843d098e0fea17dc269006e12f4137938905de1b0c28f83c9044614341fd843d03510bbe3b7876b094509be01b86c30806000c07f85db01061dbc137876f00ae100c13288d30336180c4b583c91d865572134c021097a12b401b86c3080609a400180ff0bb6020c3b7826f04ca011c0b682f3066a1ed2137c6c3006e03a413d94770c2a1b8c1fa4269804212b412b875d0df614bc19a914b0e4d03ce079803684af09a412b86c304dd0b86121816485af1b0c2eb853f0a3109a612b878305ae12b4170826918a215ec9d342d784ae0b5c170c17b274d0b5e12b82d70ee251ca16bd43d04ae1b0c8ff84c301ea09be079822284d317f4121837e84af100c12ac0030c360d3210ac43b0b25084608c87be841b51640f3419f814e067a0ecc5b503b205ba0fec8ed0281077613080050c6a1c9447d88d317f9074e12a8000820b03c408241cba55a122c078822e834704740b440bf91ca441c44d809d017d067e04d8030833b090442e418981ae1eba0c3c671156d061697786e10f5d05fe1e694e90062067404f81f2828b53a401886631a7209bca2d82e51a8a07f4484413f837649b2015c7310006176c8c2876f04de00ac4b540838bba101a010c5f1004100b63c482228043020c0168021033d020e01685eb0e9a04fc3d68082828306f410a413f929a48443d7413b92f6079a010c5eb004104b62b981ed03ba0e2c3b087530536527c17d40db98d21eba010c021010717dc00e404b82da0432024c2e5141100863d6802d00921b344bd81e70c6e008433d804b00fa04b4016817f031216343a6404b805a071404180210cf604344a68731027603b407a86010b02137a010c02d00921b344bd894d0f0e09841e580210e62000c8c24021805a2534130802101b617c43a681a307964a3494286a48043008401680490d9a25ec0f3894d04c2001431b8083023a1e1c0578095014205740b18195141208bc16b82e503a6039c4db88810e9e22d429e91f10be216cc24f83df0e9a012c19c8946804300b402486cd12f6079c4a682610c6e020c0da8881116e1fbc010807d015e170c0e5817f01b5008602486cd005a020c08e8eb70f0e04e40b280f101ea03ac05f88e500620a140108b6c810700b402486cd038a05b4086867b0282253409f826100fa020c1e582410aa105063c38c6901ae1d3c2a780c509961b0c309413f838a05b4086867b005a0124366897b03ce1e1c31b894d036a220445b87ef0b7a1d3439e85c705c2176c09dc5f50c5d04b61dc87b91101040e13580c481bb15840624049805a040c03e85f10e9a0714107823d03660434179867b009202bc2e180dd078e072c3f885f50bee21943b2801d01ea131411886c30a821d3c00086f3096d03760e2820f047a043401682f300920cdc4128acd0cf606140c3871b04ae09841ee4049838a083c11e82f3005a040c2f8874d03660374062812d027e05140348211061a1fdc02493830fe602d4106840b08fa4a2a06ec1c5041e08f4086867b05e600b408185f10e9a04ec18680dd026e1d940f880690282098c13080b50966102c25e858b073204c20a0c10d07ba160423d8414827700b42f8874d005a17d42fb8765003a14349464103838a083c11e81b3005a0bbc179810302aa020c09d85550a9a050410893f50fee1fcc2f8820d0e9a05fc205858a820700b40e2820f047a040c134803482070714107823d036600b41b48541020609a607a826882070594081812104221d3c3fc84950a410da6016813d04d317d43b2413d895a09a2096c02d025a156c3b2412d838a083c11e86110a8204f4024802d025a153c3a7412d8752139c09680b484a7094c12683690805130602a84fa8933195c28580ad2745117e2858d5482ab0bcc0aa82ee88a719ac55b4397815e00d2191c2770a220602158c88d005d0a6633d810d85e61f0c086829d051e0bbc229832304ee088c328829902be349c1cb833300d6303c92a429988be) (ReplayFast.packedGroup 6 0xccc259936500de049c1ac4141896a164425c402f828201ac32e805b04520984126802f07124e24383842303e607e40de81bb12ee090c256919f03b21154483402f828217842ee806b005e09340fb85b7037a06e44bb865d049a07ec10e84bb047107ee3d783cd0f3a115445841f78cba016c114853f03ee00dc1e6845d081107de32e805b04520934015c3cd0055050632e805b04520984126814101ea14341e6842306d625da0a0c06b0cba016c114826105ba14fc1e681f7037a05040fc93890bb609f20fbc2dd049a108c01884eb0bc6033c10082e1095a059a035c65d00b601aa0d7c1950485049e2b1854f071a049c1d4406f8cba016c11481f703f501aea82848e805f01bc126805b199614fc16e833b040e00c4130865d045201ac01782b105d6082c0d781fc8417093402d80310cba08a416e853f041500be33d8333199607ec126805b006214341b581df033e00bc1b4436b8cba016c11482dd0a7e06bc0a083e10ea605ba158c2610cf601bc126805b199614fc16e833b040e00c432e822900d6088c35d850b0562002c476917e85630ccc16e819f05620da62b082118d024152103c20701de0ba48d4822283f7197402d8229049a00c40de81fb033e123c1af91fa83f707d49c881fa841723b44fe4203809619ea0d7c67b0666021415d406f84c201ac19d860b190e19ec19982f280d7082c07a833b04c20b7402d865d0a7e093403584ad09fe01bc24785e304061efc108823d035d0d7e70a9391235d084602d865d045206f48f181a1071207e2035c0f500d6059a105c05b049a082c108833b1996016c07a82dd0a7e46a4111811909f1082e130867b0416056c086420b80d603d41b48203047a00d2037c163053101ae130867b00d6058c086406b84160b7402d865d049a0da43df806b00de0d7a1b4c0f505ba14fc19d91a909a50d7e07a824d258e1aec54c420b81ea0cec16e805b0cba14fc126848f012e082c269434d8ac6153c1c6433b8ee21ddc3d743018e161aaa17dc36b096210aa010c0211945041e01081068477008411d415180420542177c0210709097e010825e84cf008413342d780421a52149c0211a650a260108cf284f7008468740e180420382048c021012109a601088f681bf008406f40e58042039212bc02114b509560108994846b008439342258042297a0d4c02114c5050e010870c827b04a40b886ed07f103fe265800304f901764b0875900b900de3d783a710d500ce0a184cb000600cc3d7879f0636451411140338286132c001827d0806132c2618003074e1ebc5b7955d0ee6116c1e486a6805b0ffc0b3402583a619ac0214003804a1eb4361877f005a00cc2c680030e5a00dc07f875d035203d4057822f01da04f20d4c0210df605b406285630e4e235c4ca83732a9103fe07986c30736184c24740f38ac2011e0b680c4806f00b401980030e5a163401287ad0d86100c1e98f990b9e00dc2eb85d10bba177c27384e909d6147c47682350d86098c01881b901fd00de2c686c3094e144c07b8977091e06e421e92ae8007008437d80250f5a1b0c20180030c36176c04181e70ede0894469803710be011a01bc02102da03142b1856112da1c9c5318599132900ce010802d0df600943618403006e03d401980030bb610dc3b78047035205b406e835e808f0f4c02382650a4900ce01b80f728ea00b401287ad0d861cbc3c1875b0ea21d640d4803304d247fc07985130ba203fe2dc84c7068103ce28382170bc610f42d6816e806f00943618403098a23442538885035226ac02c85d70ba213a404185cf006220a43a8821703720dd2016c0210df600943d686c3080619ec01680f3098a2344253821d247e22144d5914700b2020c28f8031006e1d740bb8293000103ce010802d0df6009436180f30bb610dc9a991470a4a1d8c02140f3804200b407b94750cf61bec3d686c30e5e1e0c3ae8759275211c40198001006e47fc149402d804219ec37d80250d8600b407f88d1094e451c079808281ff008437d867b005a009436180ff046a4ea48a393530bb508d601086fb004a1b0c01b84970eb20d0418a82ce81ff100c3ae8254805b0094361802d01ea0ccc297875d0bb613d48a39352805b009436188d1094e451c13d8082804b00843618257004a03fc37d802d0cf60a249c487670eba1d6411a886285130084144802d0cf61bec07f802504ae1eb419986c30eba1d640008293097a1a041b2429385ae124418a829285af00843d986e507760d8a144c6c301ea08ba13dc75d070d00b601080ff0e5e00b437d82570f061d643ae8387035209ec07a80f7006651d416a91ff098610f213dc6c3045d00b601086fb01fe009412b86c308060bd432d82d704c600b4256827b0e5e123c28c92db0ba213a43ad87590eba20a4169831505120f9c4318173006109ee01680ff26ca02ac0b180b180420bba016c02505ea03fc36180b10a32139c0169365098610f417d402d8d86009417a80b10a3213a407f8403040a09ec028802d105109ee361802505ea02c428c84e7098502c6131802505ea03fc32d86c304f602c42c6848e8163106c259820501624ad412140b1a5a207d40dc80b084f713fc01282f505ae03fc2c382170faa06a4259817302ea1e0c2f185fd04865462114c0510b92123a10ad5810b7103fe01280ff042a))) (q (ReplayFast.packedGroup 6 0x2324241803c81db016406a80e9801a08ba06ac65508bd02ee117827700aa032a058c3150df1025e0b0822f0caa0ada032cd5500aa0ada02dc7bf090100be09e81290dee1bbc1f6400d804a0354006806500b600bc8a382c7001a0c0c021405b805e025c02d87ae80cb081426f405b801a0354012802f00b61d640328267187a0c0c17b8205006a140411e405b80b6197434b802f228e1d2412385fb001a00943b49285048202ec33b80f326e24dcc07a8999237e045a032c02f004a51cc0f3803d04ce03a2006c025005e03b40e0802f004a0034058802f228e009406a800d01da1d64032816d02c2056c16980fb005e025c8a3805b049a0a1401882e522364b1411140fb83fe06fc0be9107087251ca032c26700c903b60068025005e099c01e805b01da08f414184fd23863d02076c00d00b6197434b8025005e025c8a3853f0bfa1ebc12387490ed24a1412084ff1086065a006c05b0cba1a5c012802f228e0ae4163875d0eaa03b401780d5004a451c14780fb040a047401280d5005e451c14780fb040a025c3d7801d00b614fc126818b07ea000411187a70d66441c0d28197095a116c006862f0e86256c1748066832f016c32e91af091d062e17b849918b503b611e827905e61bcc376800109320f8a06ac02f004a451c02d865d049a0b240c580d5275e142c286822304ce03b4032c23d00c903b6137816302b2139418c825c81ab1974017818b004a035413382de81ab00bc01282670cba00bc0c5802504de1974017818b228e0b2404b805b049a02bc6aa848f0f5e15742a4912b0d2e1d243b4838d0a0a1c8c1db849f120d01d62dc85e307e21ea418040378242002a012c02f012e451c02d865d0a7e093407680250a1614340cb8075006e12b4055848f042e088c39192cf255e16c40dc803101aa0ba412386aa80eb065c017914707a601d4884887903e500de8a384ff0a1a142c32e805b0452025c29f82430376068c10b87d508b605d401b41a3848606ec12692cf255e06740ca843d048e1c1c11184c30e521aaa0cec2430bfa06542f14197805e451c1e980ed004a13fc286850b012e14fc1268113017651e4111867703321ebc3c7824701aa178c007811f03ca0b8c104411f8486086c2ac4025804a197402d8229005e451c08f843d048206742d9816e823f00bc8a383d301da068c012865d00b608a404b853f049a123c8fb86d9013210440a081970c4e045c07a811f0225065e32e853f049a23b48bf819683470094076802f0cba016c1148097228e14fc12683030d7614140d1848f23ee0f4c476811328f21e3c3d7800b22fe091c48b85e2834723b40ce40258cba016c114802f012e451c29f824d004a0c0c0d1848f01763e64a2383d3087a05bc383800b0b5a4acc48b81c8834703b401285050d76197402d802f012e451c29f824d0b0e1c8c96783a30f5e1e4412385e3034602ac0d7807483470f4c1e24197801605ae30780f4828317f42e8824301ea145a012c02f01da00948a3805b0cba09341e98141091e085c39192cf022e0e8c07a8977037253ec9578243059217f49288341102a0b620a0c02f228e0f4c076865d00b608a404b853f08fa10f4120944702de1c1c2d6924d256606b40ba8edb19020d04190800a823f1d4c8bf860e822f009428b84e9074503b601791470cba016c6aa843d012e0074114853f049a03b412083d302261c4c19f92af259e06c42d885b7037606e40ec80310f5e090c0b0824701aa088c3588d490f0210744569135042617a43664113a3721eba076c02f228e197402d8d5501bb10f412083d30ebe1e7419f81f2812f000c0564075805e00f432e805b228e11cc03e80ab087a062c6aa80750a82142c04b945110ea20c40a0846505e5025e11a83af00c901d605580dd087900be01792ad2a0a00bc056807504b618ba03ac2610cf6012c130867b00de00bc056865d00b64ab46aa80751a5e1ebc01792ad0e6e197402d8d5508161d24373876880eb007413080750cf60cc435a80970aae0d6204bc2dd049a06a43a4835904d600ec08f917b0c0901e60d1811d01d63adc0b58097006101d62f4842e80df08f4086402f805e01bc0cb823d023a3bfc017819701da1d240178197047a01bc07a834300b614fc017826105ba01d4159865d091e0d7c0cb823d0cf60934472895b0226065403c81d51b71044e02d802f032e08f412688e524da03b203ac24d0a7e016c017806f032e1974130811727220dbc34b80ed0e9201d411e8a8b095a03d416e8167012e07f40fb4075847a1c6410d811300e9045e130806f032e00bc11e80ed0e92045c02d865d0d2e12b407a82dd02ce025c0fb81bf03fb0884484411780b6197434b82dd0a7e093408b8113043e00c4093806a83ef016c29f85b9056612320eac05b0a7e0bc20cbc2610531049e9c4837d24a101be1308299005e05b2035c76908ba16e2017c26105ba016c32e853f049a08a4017806b0966132404d812703be4e440cb81d500de25dc17c84eb0a2e1aec4764127849a016c017806b013610cc26484b30cba08a413082dd0a7e049c1818977068206e417c94b5035e1912093c24d00b600bc035809b099212cc32e822904c20b7429f812703760be4a5a88ed032a1aec274919f0bc5049e017806b086613241218127079a32f411c4127805e01ac26482610cf6) (q (ReplayFast.packedGroup 6 0x9aa013c01100ca00340278059012e47e43ac80ec80230034013805b064e0cb44f2867b011a004402782cb0d7a1d6421884630079016e039802700ca003433d805b016a01d419180f5062e183a03ac05b016a015400692850df1016e03280cd001a001402780750aea01e402d8d550b520604205848d05ca23b44ad40798aea013c2fe8065019a003400283230da6323c17288e5011a0b2c03c931f17e62a62046c065005d01d602785fd00ca0334006800502be4e7c247917904a20b941a0808d0826123404e85050d86239401881ff00e901ce0138065019a0034039815f062e19ec063804f273e123c8bc8341087a02bc2888c8707b5031e006815f062e019437c80b502d646d205ac065001a08bc05a818080e7009c032800d0cf601cc0638323062e05ac01640c7801a01cc03280c7016a074a063c181065201540638b8102a6048408140b585fa0c5c016407380ca03340068073016a006c15b40b5801a01cc0c082e305ca16a41178065019a001401782cb00f202d4a4084410aea17ec45e89fd2352232412340b5859601e40278575235e11042fd88bd13fa00c405a8393019102d60bc931f129101ce03280cd001a001402d83230a22141c1718317068214ec165807300f3160c2c280ec80e711f4369804f0aea110407a85fb117a27f44bb80b503724c7c10a405b809e01940668d55270602bc0658328804f0194066800d000a093c03c809700e60c440af8181064615d46aa840b00b62b0c246867b087a02bc6438b81004e23b40e180d480b70034032809700e601e433d831d00ca003404b8311000a0a1c1428065001a060402d80eb017f090c09c405b819a093c31983231aaa073c0af818104ee00c427880bf1fde16b4079834900b503ce22080f302f61382079c8b1135902fe1919284812f0154027807b83020c4c016407380f203cc1278065019a0034002867b050e0a143198579022e025c05f807305ca0b8c17e803106820b0403d817302ea03ec76d859f0b5e16b40a094a281f745e429688c9007901ce0af83230656031c0398b8102a6048466c826b073d02fe03282c30682144417e93830655025e0068005049e0a1c3198579050a0194117818105ca0b8c189802d057e01eca408c5f012e14b401e409785ba1cfc0e4407b81da252403d8393007901e60798065019a0034002867b050e0a1405f831d062210fc21c827702be060419180551aaa073c03c80eb01f60c74188818100aa03341918d55039e093c14386330af217f404b40fb849e0a1c46686c480f301546aa800d000a093c31985790bfa01945c0803109e201e40ff81e501f6048c46485e3119a08ea091cd55081646ba07dc5870e5603ea05fc065019a0034002824f050e18cc09181250e1202fc02a804f026902fe142824f001a00c409e9251042e02fa092c123050e0194066800d000a093c31981170c160494094804f057e317c0764129801a01940668005049e0a1c3198117024a048c1428129017e04f402a813583020c4c09a8166827b093c4d181950279048e09182e5065504f61278959023a0c4c5c08180817f093c006832308fe0b9418980be8253182c03280cd001a04a416080ed00b2317c6aa82e5064504a63058065019a0034002824f050e18cc2bc85fd068204a41a5801903fe46a46aa4129801a4992092c2850bfa093c06681250e2200f42d185b70b6642941ca8b7100b20afc1a0891302de26646aa4117801a1c3c3838125007a0e5416083bd07d21bb422540f3849e0194066800d000a1074079867b050e0374073889d0c1503ce07982870cf503ce20e824f00ca033400680050c66037433d82850f460b8c13f889d069213040c040dd917a1a6a066c6550c9e0d02064c3870079025e02a8b8101924f0203bc0590342161c01e80770701019603284bb0966003406681ab001a0334173809700ca12ec25980dd05a2045c094865501e504a612882a6822f033403284b30976003406e82d106220b8c04b80f301ce0bf409a40cd812e019425d84b3001a045c09e84cb0bf21b7c06e937f04ee06040af8655025201542ba80cc81bb037433d415f84ee29d40c0413d801a045c04b806508b6060402a813d17024464265413d801a04f2066c8cd019904f69fa8180825319549d141178a16143418540dd801a019425984bb0ad903561bf85b8812f037403284b30976025c00680d50cf63744151881a81bb035433d8097001a0a9206ac0650966003425d80d50eba0b5206ac0650966003425d82d507960194259800d09760b4404b84ad007a02ec1b0803d0906037453940bb8556060204bc00d02c208bc03284ad012e1e243c28655093a060423586b90b52056c25d845b0966106c17187ad12d623b437c8311017619ec1e98287079608f44a3910715d502ee35c88ed12d62aec07380bb047a14240ed40bb831a16e410c85e280cb003405d81170b02058411780d500b2019208bc00d0b02133a076c497073a00f2032c22f0caa01942c68488817702ec0278055001a16040b284cf02422db205dc0ed001a03542c080bb039635542e38659235d03b6076805901aa003408b80eb045d045e06a80f281db016406a80ed001a1332076c05901aa03b4079c00d0b0202ea076c05901aa085c00680ed0a1a30440af848b1aaa110c2a8861906e203cc923829881e7) (ReplayFast.packedGroup 6 0x15e42dc849b048617f40b681bb01ae10fc08f80330ab10126004816d0486019401480d70986014421f81bb0bfa1eb43a483cd0092011408981fb08922dbc8a085b8809300240b6806500521d2412180d70986014421f81bb0e4a16a42988c3b0c660f24914402980321eba005d31f156d00260058049009a00a4004804f0c2d015e05d86f8809f03d43d7828f003a00a4004800b095a1b4413c82f3061a16ec33f86f30002142c187815903e203040a885e907ba08d416284a4809b19ec0148009053900a6014804f001612b402b86810cf6098400187ae80530174027800b095a015c340867b04ca05842d482310012058c0ad806504c6098402d86bb11da0bdc2fd824705da01348a280290f4e1b7419282b9050a0654ac0823d10ba173c4738237088a453411a405d801612b4004816300ca051a02dc465028d015e027800b00ca05840ad8163001212b42a084f3028e0d9c2308295081e12bc25480e5018201843eb87d30fb2454c3e6915f0f7a209c02b822304921ac48c092630215015e3de80610082030417b83f500020c544418457053611bc1d083370212060c2128be4809f002c032815b02c6058400484ad0df202cc18a804d028e15b4230829508a2013c207404d828e1bb41f940298f4e0bec2254009809a03d429885a9001608c4256801d001219ac014822f0166111c32582e5062a1d8c3ac82cd01da028402e4029809a007400486d101ea19f40058231095a150401482230d6217a41c6849524c500a6005804d003a0024256865108a609841638d39046203d429881d10b520194171831906361d643b081650e3e2bcc7e08029069607e43c9823c809b002c024c06501ea006630087310005002607a85310b52002c0328231095a0024944822f0446194417180190bf622f43d5843f06220c5c3b187590ec21c7c024804d007a51e40b2823d00ae0f1446983ab1f321c44ac089cc80af19ec16b812c809b1d8c07a822f0b52002c13081050cf601bc198835102c6024c0a240498bd208d200cc77f0f5d00263bf87af0c9603d429885a9001612b42fd945b0ec61d64004868711a60eac06e88b1237e451421f817b114201241a540098c96061c55b8621001211a48c2803c801319ec17b8895065210fc0048119022a0564037817f067a07ca00bc1eb04790056037823d072e19ea005c00b09e603d403a85310d861b04017801503ce005c00682f7051601343d787a70dc21b7400c840d02e2092c1d883570c760f6406180e504f60f0c3eb86811292454c33d871f089a46cc055952107210066083801906ca112c19884450cf60b141b140198dee106415e823f0186038200bc02f0b521c740c0816702d20b9418c8315002e0b3c33d81eb012a028401891070479005607a82e3030203d403a82f7001a29e45d786c30fca0de2009c051099212fa005c0f50016004c00a84df0142004c07a800b002a137c04a807503021a1c2d486bb05ca192c3618031003205a411e9107087e1eba00cc71d062e03743d7401587a602ac03d82cc802703d4005818105ca16a403a864b0d7623b433d80150032173c00984c901262adc018866f0ce201cc2bd887e8033005433d80f50016060417285a900ea192c26f806f023a239402b801900da038c0184057823a0c6422983ac803319ec037811d00ea1b0c00c40158cf6002c03a80f50c961b0c00a84df00de028c08e8ab708a619c400ccc5d0f5d005604f801380f6004a005c0f50b5201d432586bb11da003417b800b012e016c00a801900ae013413684df0b9e2e9404684530169023626f85cf006a0c9c0468ab7016b12fc04ec7632565023601e82d70cf61884337834f090e076c096405b81ea01d417b800d14f20234005864b00b60e9c2e7845305fe137a046c1152855016e07a85a90c961aec47682f704ea0b74006809700b619ec5d78a790062027404683cd151601ba04ec67b06fa049c53f806e812f175c28a408d81ea09d416e805b0119002e07a85a900ea192c35d88ed0d86098c16482410d0e234c00584db09be15e408c81150b9e00c4ac081b90f1e16e2046c5a904ea00c43038907038e4c7a03cc52b01d901d607a80e90a3501760e8866b156e1d6404a899b15e5016e4fe917f02cd013e0608648804f128408d8538803f10bc1bb838c802301940068011003e009c027809710f5009e032801f068201d402d878f0022007c006801700ca007c1a0807500b6033434b8011051e0034002824f11da009c03c862100ba0c8c362405d851e1a5c02e806d27260034002824f11da0b944e9895b037201ba03cc011051e326403a40278b6a169c33c802680eb007c008800d0ad90176006857b0aea274c0af405b8d86006a013c5b905f212345f98d550242507200fc00d00220194066802700b6007c0098065019a0044013805b003e003400286d311da0c8c1728697051e10cc9cf857500ba18cc03982b313fa04445b440738ec631d202ec621156d007e00680050da623b419182e50d2e0a3c032867106220c4c3198579003e01b4219939f006202e40cc8723235d007e01680f5009602fc4d1801f032a3b7202dc02700ca033434b8011001a001485591790aea016c12788ed0ec60a3c006846680b7009c03280cd1aaa45e42ba90ab0d2e00440068ba123f21d4c3ac805d1ff601ac07681730b3a)))) (q (q (ReplayFast.packedGroup 6 0xcd4363816d00a6000c0f581ec80070cd401185630d8e090c0b6804700a60134012800300ee115422780b5007606ec2fe87590ea601142dc857903360622012c67b037617f40808085004a01cc25f807d03c201b467b875300d501f63b181f880e717f40dd81010cf60214012809d03c240d2012c67b0aee05bc01285a707c24e4c5604053808e0ed433d40478d8e05b42e78046809b1b1c2e7816c808f0134363816d048606ec2fe8335017a0f4c02981f900e6069c363816d048606ec03e803d04c217f405e80230b7e158c19a867d080a1ac4146804680fb1b1c0b68243037617f405e80230b7e0ebc334405380461b1c0b68243037617f405e934910fa1fa44278563066a01f404c81df014a05340a7825306d9013600186c7048605b40dd85fd0179011e1308661016608ba011c335004e156c056867b0046095402383bf016a02fc36680d7045606a2011c04d00a6008c056862d017602d400180770936029c04d80c700621a3c01180bb00ee000c053862d013602b402680b5018619ec36686e107ee06a2063d4e929f605dc294803c818704bc21440bb80a602ea026c16d0486014c056867b004e156c19a83b5009a40d2029c023015a19ec013855b00a605b40f581ef00ee150c0b7857707ca00944d240bf804e156c02380b504aa02b433d833503661abc405820d0351014e0568298804702b433d80270ab60cd405f80c5016a000c2108763004644240dd92a903621b341da880b07ee014c0d440bf8ec602ec056824302da19ec026c0b501ae013419781a88177009c2ad80ad0cf60ed416f40ad804e156c3168335015a0904001804707a640d41d7803d03ba06842f68256815b1b1c013855b0c5a0cd4121816d0bfa06ec1e980bd000640d41d7803d03ba09840ef855080ef000c05d407387a60164012807300ee02b205ec3d30b9e090421e92af017605bc2bb85b30b4e01b403540bb816a019401d8664817300740138335003e1eb401584270766019c44f807b242200f2001c003099d02de0018b6c816b000c26540b380062e02056c003091502a6001842c813f000c2684097800602b200dc0030035025600186528127000c1354071800601c2046c003017902060018f7880f7000ca3f407580061e52039c003250901b6001833e80d3000c362406780061d0a016c0030c5d00ae001838e8053000c1394027800610ba00fc0030ab6158c21740198bbe009a00ac4c90029003e0018abe80130bf400c4003801208d400184dc8013003c004833506b2000c004800f09e6158c2a785610f5e0d34370801e804705b45a5825480330c6c01640038d86003c0218003003219ac39886c30296003c203880f06b9006600786c303a5003e00780290cf5003e039806500d211b4201871f0e4612142e38067003200ac077800907a6066406c800f10ae090c03684c300461eba039c01900ca01a4236857500ce00ac07b800902da519400c837f18a2091c3d74069805600742f4802b00d20072036c24107c20fea033c02b003a0194004806702da4b242f480698bde095a033c00900ce01a403683050cea2cac1a9406d80d2002400c802b0a1e01b426187af00e618d40e687250eb21b5479e40738dc2099c3e08f3c80db019c00480190a1e12f412082f3066a561411a812b0a46050a034c01901ee03bc03481b9037a094c018406987a637aa033c01901ee143c22180db00570064287800304c21c0c0a5802b0c420a1c46e405f87ae019a02ec3d70101016e0a481e680af0f5c1774053a8ae079a027c3d701cd013664481e680970ff40f34049a38a079a019cbdd03cd00ae00182610032143c03286ad021e0d72014c02b005200cc00182dd00120064025850f088603dc1998049010a130c5ab85cf079a1d4c211897712fa06f431493ac809300ac01480330032143c22180030e621154227835c8067000c004804b00ca00cc340805107f616cc39882388067002419983550032012c287844301ee03bc03284f3281e414482d805107f619041f092e500623e84a0384231516090a014c02b00120064025828f0a1e110c07b80ef005200cc2e787af0eba1d442fd855127124ea407e8271054100ce01480090032012c2e783330a1e110c07b850301de019408982bb079a02143d7824707f617ec47085a707c23144018819d02ea07d2014c0090032012c2e783330a1e110c07b82bb010a113c22484550f5e22c447083c1005100ae00c8033003a143c22180f701de0024025804911ca25ec00185cf00550126339810c80670064287844301de00243bf803300321dfc14780f7001202dc0048185098500ce20b849b0096067c2bd81b90f5e00a62fd8bd0803300a400c86c1079e1b04117865107e900a600c86c1045e00cc03280190d8247f4004816d048604fc01440338032099433d865100a500660328019006600240268065005201240278033001205542618420809f14c42d4803300121b840aa810d0cf60b241e8868701b90126019800900920554086867b009e01a41bf805f0f5e015c09886e10c2d015e17280cf1412088c1239144809f00cc004804d83e20bcc09b830c809316a401980090092015c0c484c301b6029c0548202809300cc2d4810d0cf6098c06d4033801205b412181bb0bfa0194014843f01ae130c02880490806091c07f8b6f1876) (q (ReplayFast.packedGroup 6 0x1274946851d04ae005c09080030cf6004c0868e8902c2058c7228dc50082030403f92168007001c02581a907a602ac002803d036e000c00d40058c5a098435280050d1a299c02d40498092012e3d68010809347a41bd404181820a2406f80411b8900865a28020808f064c010404391fa008201fc89f004100ee21380208013023c0044039918e008201bd399001100d611580208063200c0104029a40e0082012c5950041007e94c8008803b1294010401b9a36008200bc475001100561df802080270cc4010400f884a0082005c5570011000e1d780208003008400180250012005c00f80130aa6048400e80150a3a002c029867b0002093402186b90606059c1628031005220a2000c00b002e00041a0822f04ee057405840018012004c00580530cf6154c00b801f03ca006c1e58403024205c41ac86ed00020604078815d001e45c437c831f1be5006e012801d05aa006c0ae80a1251a08bc3c480788017009400480130aa6048400e80350cf6002c026864b0ca21d8c3218ffa806b002400b801f0026154c09080150a3a1d8c3ac8031851e079416f844d0802034c3f08acd04ce0d5413083090c8e096200fc015003300b4366400d804a0074908803d251a1cbc2c6800d070201640078436802f002401c80138242004c0b4803f002d004e0128013024204cc2eb803b003a00642d48167014645ec1d387a10ea602a200cc013024204cc27785d7007603c404084d5074e1d8c3ac875312c2256a009c025002a01c4090803b003a0e7c264801302ce015400f400b8a7614f402385f9009a002c3268082802f005436680f101d63adc31680310032267a005c5b50b42192c0054015804a002401080170cf60cc4003801501e203ac00e820f0bf201bc2e7801f0aa6014c66287630eb21d4c4b090350776043401e815d084645ac0188629053d007e2e785f90076132400980a9013e193c22a85750e5e258c466860311c21d8c0354017802e001c05784d6802f00242a9820f073e0f4c0048553018a00940048007002a03ac1078553073e023463d80f1003a054c00b801f05ea0984006803d05161eb494687591f3214d4018804902ee012c2f68057181a089200fc551059a1d64012801d0106190c29d4017804a00240468c7b003a17e418186bf0d72003c3c48551059a54d4076869903c60eac47688d30bda251c3148091068e11c200ac007041e0054090822f02d2059c11e801703be007c0764015804a005404b801c802b0024003820f006e00e400a8034806f001c107823d006e00ec0094037841e08f4003803700a619ec055828a80a7002401085530662084201bc20f047a001c328803702ae02ac026c699156d00de00380368093098c01881b9255d011e2d38eee808b1324952403f8012155c06240398aa60312019c051087a00aa016c5e7001100ae0b7806507f500a63a58687011100860108008804f02dc0624009805a002405c8029023a009c014802b00ce06ec0f28033083e01d4004801d2422017401e402780f6009a015c02700120074014805f027500a601c802923d200aa01cc0090f5a0072017c1bb03ca0122012c77f0021008e2a9855d004d001e00380030043179c11a4011803a17cc00e80098bd2009a003c00300590006010863d00220aa400380090dda0bf400083eb06ae019421a82450ffe465c0c8831508f100260608150800f00443768009004605640b18e750012008c0ac801100420aa431e82fd052200fc0a88007062a0a5c183402380120194008802105521bb417e8025005e008c01c84b10c1a1ffc8cb831510e23a0a01cc009004a08ca011c2fd00221bb401082a900120194012802f0c7a0c540118d591ade00fc0a88007052d008e31e860d0072201c3e780230116018c700402f8cfa35e474b8e9b1c161df414940258022008415482fd05ee19f40264009804a19f4004802e804b0004023840080431a8c010802500221bb417e82f7000201147f08e331fb20c547c5805300c239f2029c001008a0084023c1570189011601080110dda0bdc0b18f190042058c351802505ee3c4418a802102c6004417e82f7008a3c140308e1a808b0bdc010816302b239b2010c0110dda0bdc010804500ca011c0f4404580221bb417b80010089008600886ed05ee0004010804580123f82010c0110dda0bf417b867d00ca008402283151b5e014c6b68da71aba3674030c041070609a2029c67d1aca014c6ff8e77154a39ea029c91d0f921f2c8cb828104d203e2022c6ed1fba36b473f8e3700820ad448e93b704d1008617b815b0df20c8478c401185ee0d6c17e80110002391c0108d5f02c63872010c01105fa000472380651c8a12c41578d3700c2380c0ad8e1c802319f40108045034e00240084045804218f417b867d00ca0112026c15b0cf60aac16840458ada0aec0a384190efa0542010c63d008a0304010815106aa0a3c34082ad09920f540f640458002063c0ac8358803f1e2404a40018dee011400086a3003e009420c401f80020bf417b86f70dd6150400f80091c963e946e58293000e350a023c67d016100063788000808b007c02386f10dee18ec25580451c920bd47d18541068a19f42398577015e19ec18a80d0808f0bf437b863b09560af4022c01f09ee010423b915501c9009600d865500d1008e68981508007) (ReplayFast.packedGroup 3 0x1a04004801e802f001c0f28023037600040328011000e08b4946867b04ae004c00b8418804700440dd800703ca008c00085e500ca08b4946867b009600e411240238046001c0f28026801b0094011800d004e0044366800100ca179494689e0801b0094366800d10cd00960128019000e13240f281bb05b5009600380190022100c264805103ca06ec02287bb03ae1d741f78227005614d430483c91125006e24e80008007000c002802d071a004400d801f8f5a06a200dc00f006e00943a28847003e00a4249867b048200ca002c02d04a9000e024801100020194025928d000617948f48224800700440008065000e))) (q (ReplayFast.packedGroup 2 0x1e008804b0026001c0058009001e00ec09d92488017000c02580350351001e025804f0012000c00a8013009606a400380310042097c043801a8013000c0058013002a011a000c5410002024a002c1c50007001400180090032001c0174009800e009400681e50376008c00b838d0022001c116867b0026) (q (ReplayFast.packedGroup 1 0xf2000c003000a004401681b50086012c0d480070cf6000439883cb0012281c11e8339239e04ea004c00500221cc431a83cb018a0074032928d0b49) (ReplayFast.packedGroup 0 0x9600b40d48001007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37755 : (runProg 6 (evenMask 217) (s37755,get4 s37755 0) p37755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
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
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h46 h56 h64 h78 h87 h88 h91 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7534 u30 30),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),(R (R Z5094 u22 22) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1546,Z6226,Z1546,Z1546⟩,⟨(R u49 Z2490 49),Z6887,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z158,Z3769,Z7716,Z158⟩,⟨(R u27 Z956 27),Z5258,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1771,Z6378,Z1771,Z1771⟩,⟨(R u56 Z2647 56),(R Z7086 u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4430,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1139,(R Z5738 u112 112),Z1139,Z1139⟩,⟨Z1972,Z6562,Z1972,Z1972⟩,⟨Z2893,Z7287,Z2893,Z2893⟩⟩,⟨⟨Z460,(R Z4904 u78 78),Z460,Z460⟩,⟨Z1344,Z6036,Z1344,Z1344⟩,⟨Z2175,Z6758,Z2175,Z2175⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7399 u88 88),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R Z7633 u88 88),(R u65 Z25 65)⟩,⟨Z756,(R Z5139 u78 78),Z756,Z756⟩,⟨Z1575,(R Z6264 u16 16),Z1575,Z1575⟩,⟨(R u113 Z2512 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z179,Z3845,Z7743,Z179⟩,⟨Z998,(R (R Z5322 u22 22) u112 112),Z998,Z998⟩,⟨(R u107 Z1828 107),Z6426,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2713 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4743,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1193 87),Z5788,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z2018 u37 37) u47 47),Z6608,(R (R Z2018 u37 37) u47 47),(R (R Z2018 u37 37) u47 47)⟩,⟨(R u124 Z2973 124),(R Z7314 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z501,Z4944,Z501,Z501⟩,⟨(R u27 Z1362 27),Z6080,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2228 107),Z6782,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z3241 128),(R Z7429 u88 88),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z7653 u30 30) u88 88),(R u1 Z42 1)⟩,⟨(R Z828 u112 112),(R Z5159 u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R Z1621 u91 91),Z6300,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2528 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4031 u112 112),(R Z7772 u30 30),(R u1 Z195 1)⟩,⟨Z1024,(R Z5403 u112 112),Z1024,Z1024⟩,⟨Z1869,(R Z6464 u88 88),Z1869,Z1869⟩,⟨Z2779,Z7221,Z2779,Z2779⟩⟩,⟨⟨Z365,Z4773,Z365,Z365⟩,⟨Z1279,Z5956,Z1279,Z1279⟩,⟨Z2049,Z6658,Z2049,Z2049⟩,⟨Z2997,(R Z7343 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z556 107),Z5015,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1439 u60 60),Z6126,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2249 43),(R (R Z6820 u30 30) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3324,Z7448,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R Z7683 u88 88),(R u1 Z89 1)⟩,⟨Z920,(R (R Z5185 u78 78) u112 112),Z920,Z920⟩,⟨(R u128 Z1664 128),Z6338,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨Z2575,(R Z7006 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z269,(R Z4166 u78 78),Z7810,Z269⟩,⟨(R Z1067 u22 22),(R Z5487 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1887,Z6510,Z1887,Z1887⟩,⟨(R u87 Z2833 87),Z7251,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z394,(R Z4854 u112 112),Z394,Z394⟩,⟨Z1317,(R Z5994 u30 30),Z1317,Z1317⟩,⟨(R u56 Z2068 56),(R Z6722 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7365 u16 16) u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z603,(R Z5067 u78 78),Z603,Z603⟩,⟨Z1493,Z6178,Z1493,Z1493⟩,⟨(R u109 Z2327 109),(R Z6849 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3385,Z7476,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R (R Z7569 u30 30) u88 88),(R u1 Z9 1)⟩,⟨(R Z665 u78 78),(R (R Z5100 u22 22) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1554,(R Z6240 u16 16),Z1554,Z1554⟩,⟨(R u49 Z2495 49),Z6895,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z162,Z3800,Z7725,Z162⟩,⟨Z972,Z5271,Z972,Z972⟩,⟨Z1778,Z6386,Z1778,Z1778⟩,⟨Z2664,(R Z7111 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z321 u23 23),Z4558,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1143 u88 88),Z5754,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1979,(R Z6574 u30 30),Z1979,Z1979⟩,⟨(R u113 Z2928 113),(R Z7296 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z472,(R Z4910 u78 78),Z472,Z472⟩,⟨Z1348,Z6048,Z1348,Z1348⟩,⟨(R Z2202 u110 110),(R Z6765 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u128 Z3195 128),Z7404,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7639 u88 88),(R u65 Z29 65)⟩,⟨Z773,(R (R Z5143 u78 78) u112 112),Z773,Z773⟩,⟨Z1582,(R Z6272 u16 16),Z1582,Z1582⟩,⟨(R u113 Z2516 113),(R Z6928 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z183,Z3866,Z7752,Z183⟩,⟨Z1002,Z5374,Z1002,Z1002⟩,⟨Z1841,Z6434,Z1841,Z1841⟩,⟨(R u113 Z2720 113),(R Z7181 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4753 u22 22) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5809 u112 112),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2025,Z6616,Z2025,Z2025⟩,⟨Z2979,(R Z7322 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R Z508 u78 78),(R Z4953 u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1385 27),Z6092,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2233 107),Z6787,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3250,Z7434,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R (R Z7657 u30 30) u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5165 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6310,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6978 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4104 u112 112),(R Z7777 u30 30),(R u65 Z225 65)⟩,⟨Z1031,(R Z5432 u22 22),Z1031,Z1031⟩,⟨Z1875,(R Z6474 u88 88),Z1875,Z1875⟩,⟨(R Z2783 u120 120),(R (R Z7229 u30 30) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4779 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1299,(R Z5968 u16 16),Z1299,Z1299⟩,⟨(R u56 Z2055 56),Z6676,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7351 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z5031 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1453,Z6138,Z1453,Z1453⟩,⟨(R u107 Z2272 107),(R Z6824 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3351,(R Z7453 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7691,(R u65 Z115 65)⟩,⟨Z924,Z5198,Z924,Z924⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6350,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2591 49),Z7027,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4182 u78 78),Z7833,(R Z273 u22 22)⟩,⟨Z1076,Z5598,Z1076,Z1076⟩,⟨(R u109 Z1924 109),Z6526,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2844 56),(R Z7257 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z403 u88 88),Z4861,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1327,Z6002,Z1327,Z1327⟩,⟨Z2082,Z6727,Z2082,Z2082⟩,⟨(R u124 Z3102 124),(R Z7371 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z607,(R (R Z5073 u22 22) u78 78),Z607,Z607⟩,⟨Z1497,Z6190,Z1497,Z1497⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z6853 u30 30),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3399,(R Z7502 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7595,(R u1 Z16 1)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z5118 u78 78),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R Z1566 u78 78),(R (R Z6248 u16 16) u88 88),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u49 Z2502 49),Z6906,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z167,Z3817,(R Z7733 u30 30),Z167⟩,⟨Z990,(R Z5280 u112 112),Z990,Z990⟩,⟨Z1782,(R Z6404 u88 88),Z1782,Z1782⟩,⟨(R u124 Z2674 124),(R Z7139 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4676 u112 112),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1185 87),(R Z5763 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1988,(R Z6582 u30 30),Z1988,Z1988⟩,⟨Z2942,(R Z7300 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z483,(R Z4914 u78 78),Z483,Z483⟩,⟨Z1353,Z6058,Z1353,Z1353⟩,⟨(R u43 Z2212 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3209 u110 110),Z7412,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7644 u88 88),(R u65 Z34 65)⟩,⟨Z808,(R Z5149 u78 78),Z808,Z808⟩,⟨(R u27 Z1591 27),(R Z6280 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2520 113),Z6939,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z187,Z3880,Z7759,Z187⟩,⟨Z1006,Z5381,Z1006,Z1006⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨Z2734,Z7191,Z2734,Z2734⟩⟩,⟨⟨Z348,(R Z4759 u78 78),Z348,Z348⟩,⟨(R u56 Z1219 56),(R Z5830 u112 112),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2035,Z6624,Z2035,Z2035⟩,⟨(R u124 Z2985 124),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨(R u27 Z1415 27),(R Z6106 u16 16),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2237 107),Z6795,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7438,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7668 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5171 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6318,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),Z6990,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4130 u22 22) u78 78),(R Z7783 u30 30),(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),(R (R Z5438 u22 22) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R Z6486 u88 88),Z1879,Z1879⟩,⟨Z2787,(R Z7236 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z380,Z4792,Z380,Z380⟩,⟨Z1305,Z5976,Z1305,Z1305⟩,⟨Z2060,Z6690,Z2060,Z2060⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7356 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z5049 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1458 124),Z6152,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),Z6834,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R Z7458 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7697 u30 30),(R u65 Z125 65)⟩,⟨Z928,Z5207,Z928,Z928⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6358,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4214,Z7843,Z285⟩,⟨Z1093,Z5626,Z1093,Z1093⟩,⟨Z1939,Z6538,Z1939,Z1939⟩,⟨(R u56 Z2852 56),Z7267,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,Z6012,Z1336,Z1336⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6736 u88 88),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u109 Z3141 109),(R Z7384 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z611,(R Z5082 u78 78),Z611,Z611⟩,⟨Z1506,Z6202,Z1506,Z1506⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6870,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3436,(R Z7508 u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7606,(R u65 Z21 65)⟩,⟨Z751,(R (R Z5122 u78 78) u112 112),Z751,Z751⟩,⟨(R Z1570 u78 78),(R Z6256 u16 16),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2508 113),Z6915,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z175,Z3829,(R Z7737 u30 30),Z175⟩,⟨Z994,(R Z5305 u112 112),Z994,Z994⟩,⟨(R u107 Z1815 107),(R Z6416 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),Z7160,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4708 u112 112),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1189 87),(R Z5774 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1994 u110 110),(R Z6590 u30 30),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2968 u60 60),(R Z7304 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z489,(R Z4920 u78 78),Z489,Z489⟩,⟨Z1357,(R Z6068 u30 30),Z1357,Z1357⟩,⟨(R u43 Z2224 43),(R Z6775 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7423 u88 88),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R Z7648 u88 88),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),(R Z5155 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1612 87),(R Z6288 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2524 49),Z6944,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3884,Z7764,Z191⟩,⟨Z1017,(R Z5392 u112 112),Z1017,Z1017⟩,⟨Z1863,(R Z6456 u88 88),Z1863,Z1863⟩,⟨Z2769,Z7196,Z2769,Z2769⟩⟩,⟨⟨Z357,(R (R Z4763 u78 78) u112 112),Z357,Z357⟩,⟨Z1254,(R Z5846 u112 112),Z1254,Z1254⟩,⟨Z2044,Z6642,Z2044,Z2044⟩,⟨Z2989,(R (R Z7338 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z542 107),Z5002,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1421 27),Z6114,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2241 107),Z6801,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,Z7442,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R Z7675 u88 88),(R u65 Z70 65)⟩,⟨(R Z905 u22 22),(R Z5177 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1657,Z6330,Z1657,Z1657⟩,⟨(R u113 Z2556 113),(R Z7002 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,(R Z4146 u78 78),(R Z7788 u30 30),Z244⟩,⟨Z1062,(R (R Z5468 u22 22) u112 112),Z1062,Z1062⟩,⟨Z1883,(R Z6500 u30 30),Z1883,Z1883⟩,⟨(R u87 Z2829 87),Z7244,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z386,(R Z4805 u22 22),Z386,Z386⟩,⟨Z1310,(R Z5984 u88 88),Z1310,Z1310⟩,⟨Z2064,Z6713,Z2064,Z2064⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7360 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z596,(R Z5060 u78 78),Z596,Z596⟩,⟨Z1477,Z6160,Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z6842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,Z7468,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7703 u30 30),(R u65 Z130 65)⟩,⟨Z932,(R (R Z5217 u22 22) u112 112),Z932,Z932⟩,⟨Z1755,(R Z6368 u30 30),Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z7071,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4338 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1129,Z5710,Z1129,Z1129⟩,⟨(R u46 Z1957 46),Z6550,(R u46 Z1957 46),(R u46 Z1957 46)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7281,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4884 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1340,Z6022,Z1340,Z1340⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6745,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7389 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z615,(R (R Z5089 u22 22) u78 78),Z615,Z615⟩,⟨Z1515,Z6216,Z1515,Z1515⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6876,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3464,(R Z7522 u30 30),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z7535 u30 30),(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R (R Z5095 u22 22) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1547,(R Z6234 u16 16),Z1547,Z1547⟩,⟨(R u49 Z2491 49),(R Z6889 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z159,Z3773,Z7721,Z159⟩,⟨(R Z959 u23 23),(R Z5263 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,Z6380,Z1772,Z1772⟩,⟨(R Z2652 u60 60),Z7088,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z300,(R Z4450 u112 112),Z300,Z300⟩,⟨Z1140,(R Z5745 u112 112),Z1140,Z1140⟩,⟨Z1973,Z6564,Z1973,Z1973⟩,⟨(R u49 Z2902 49),Z7288,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z463,(R Z4905 u78 78),Z463,Z463⟩,⟨Z1345,(R Z6038 u16 16),Z1345,Z1345⟩,⟨Z2195,Z6760,Z2195,Z2195⟩,⟨(R u128 Z3185 128),Z7400,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R (R Z7634 u30 30) u88 88),(R u65 Z26 65)⟩,⟨Z758,(R Z5140 u78 78),Z758,Z758⟩,⟨Z1576,(R Z6266 u16 16),Z1576,Z1576⟩,⟨(R u113 Z2513 113),(R Z6924 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3847,Z7744,Z180⟩,⟨Z999,(R Z5347 u112 112),Z999,Z999⟩,⟨(R u107 Z1830 107),Z6428,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2714 113),(R Z7177 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4746 u112 112),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1194 87),Z5789,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R (R Z2020 u37 37) u47 47),Z6610,(R (R Z2020 u37 37) u47 47),(R (R Z2020 u37 37) u47 47)⟩,⟨(R u124 Z2975 124),(R Z7315 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z505,Z4946,Z505,Z505⟩,⟨(R u27 Z1365 27),Z6082,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2229 107),Z6783,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3242 128),(R Z7430 u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R (R Z7654 u30 30) u88 88),(R u1 Z43 1)⟩,⟨(R (R Z829 u78 78) u112 112),(R (R Z5160 u78 78) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1625,(R Z6304 u88 88),Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R Z6974 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4050 u78 78),(R Z7773 u30 30),(R u1 Z200 1)⟩,⟨Z1025,Z5407,Z1025,Z1025⟩,⟨Z1870,(R Z6466 u88 88),Z1870,Z1870⟩,⟨Z2780,Z7225,Z2780,Z2780⟩⟩,⟨⟨Z366,Z4774,Z366,Z366⟩,⟨Z1286,Z5960,Z1286,Z1286⟩,⟨Z2051,Z6660,Z2051,Z2051⟩,⟨Z2999,(R (R Z7344 u16 16) u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u91 91),(R Z5016 u112 112),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1450,Z6130,Z1450,Z1450⟩,⟨(R u43 Z2251 43),(R Z6821 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3325,Z7449,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7688 u30 30),(R u1 Z91 1)⟩,⟨Z921,(R (R Z5186 u78 78) u112 112),Z921,Z921⟩,⟨(R u128 Z1667 128),Z6340,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2576 49),Z7018,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4168 u78 78),Z7813,(R Z270 u22 22)⟩,⟨(R u87 Z1070 87),(R (R Z5494 u22 22) u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1888,Z6514,Z1888,Z1888⟩,⟨(R Z2834 u120 120),Z7253,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z397,Z4858,Z397,Z397⟩,⟨Z1321,(R Z5996 u30 30),Z1321,Z1321⟩,⟨(R u56 Z2069 56),Z6723,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7366 u16 16) u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z604,(R (R Z5068 u78 78) u112 112),Z604,Z604⟩,⟨Z1494,Z6182,Z1494,Z1494⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6850 u30 30),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3388,Z7477,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,Z7578,(R u1 Z11 1)⟩,⟨(R u46 Z689 46),(R (R Z5101 u22 22) u78 78),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1556,(R Z6242 u16 16),Z1556,Z1556⟩,⟨(R u49 Z2497 49),Z6898,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z164,Z3810,Z7727,Z164⟩,⟨(R u87 Z981 87),(R Z5272 u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1779,Z6390,Z1779,Z1779⟩,⟨(R u124 Z2668 124),(R Z7112 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4570 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1144 u88 88),(R Z5756 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1981,(R Z6576 u30 30),Z1981,Z1981⟩,⟨(R u113 Z2930 113),(R Z7297 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,(R Z4911 u78 78),Z475,Z475⟩,⟨Z1350,Z6050,Z1350,Z1350⟩,⟨(R Z2203 u110 110),(R (R Z6767 u16 16) u88 88),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u128 Z3197 128),Z7405,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7640 u88 88),(R u65 Z30 65)⟩,⟨Z774,(R Z5146 u78 78),Z774,Z774⟩,⟨(R u27 Z1584 27),(R Z6274 u16 16),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2517 113),Z6932,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z184,Z3868,Z7754,Z184⟩,⟨Z1003,Z5376,Z1003,Z1003⟩,⟨Z1849,Z6436,Z1849,Z1849⟩,⟨(R u113 Z2725 113),(R Z7183 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,(R Z4755 u78 78),Z344,Z344⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5810 u112 112),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2028,Z6618,Z2028,Z2028⟩,⟨Z2982,(R (R Z7323 u16 16) u30 30),Z2982,Z2982⟩⟩,⟨⟨Z509,(R Z4958 u22 22),Z509,Z509⟩,⟨(R u27 Z1386 27),Z6094,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2234 107),Z6788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3263,(R Z7435 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7661 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5166 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6312,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6979 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4122 u78 78),(R Z7778 u30 30),(R u65 Z226 65)⟩,⟨Z1035,(R Z5433 u22 22),Z1035,Z1035⟩,⟨Z1876,(R Z6476 u88 88),Z1876,Z1876⟩,⟨(R Z2784 u120 120),(R Z7233 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4783,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1301 u91 91),Z5970,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u56 Z2057 56),Z6678,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7353 u16 16) u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z5037 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1454 124),Z6140,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6826 u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3352,(R Z7455 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z7692,(R u65 Z116 65)⟩,⟨Z925,Z5200,Z925,Z925⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6352,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),Z7032,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,(R Z4184 u78 78),Z7834,Z276⟩,⟨Z1077,(R Z5603 u112 112),Z1077,Z1077⟩,⟨(R u109 Z1925 109),Z6528,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2846 56),(R Z7259 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4863 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1328 u30 30),Z6006,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2088,(R Z6732 u16 16),Z2088,Z2088⟩,⟨(R u109 Z3134 109),(R Z7378 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z608,(R Z5078 u78 78),Z608,Z608⟩,⟨Z1498,Z6194,Z1498,Z1498⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6857,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3415,(R (R Z7503 u30 30) u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7599 u30 30),(R u1 Z18 1)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5119 u78 78),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1567,(R Z6250 u16 16),Z1567,Z1567⟩,⟨(R u49 Z2505 49),Z6907,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z172,Z3823,(R Z7734 u30 30),Z172⟩,⟨Z991,(R Z5287 u112 112),Z991,Z991⟩,⟨Z1784,Z6406,Z1784,Z1784⟩,⟨(R Z2677 u120 120),(R Z7140 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z328,(R Z4702 u112 112),Z328,Z328⟩,⟨(R u87 Z1186 87),Z5767,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1990 u110 110),(R Z6584 u30 30),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2946,(R Z7301 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z484,(R Z4915 u78 78),Z484,Z484⟩,⟨Z1354,Z6062,Z1354,Z1354⟩,⟨(R u43 Z2213 43),(R Z6771 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3211,Z7413,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R Z7645 u88 88),Z35⟩,⟨Z809,(R Z5150 u78 78),Z809,Z809⟩,⟨(R u87 Z1600 87),(R Z6282 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2521 113),Z6940,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3881,Z7760,Z188⟩,⟨Z1007,Z5382,Z1007,Z1007⟩,⟨Z1856,Z6444,Z1856,Z1856⟩,⟨(R u56 Z2748 56),Z7192,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z353,(R Z4760 u78 78),Z353,Z353⟩,⟨(R u56 Z1220 56),(R Z5831 u112 112),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,⟨(R u124 Z2986 124),(R (R Z7335 u16 16) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4982,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1416 27),(R Z6108 u16 16),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2238 107),Z6796,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R (R Z3314 u112 112) u120 120) 128),Z7439,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7669 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,Z6320,Z1652,Z1652⟩,⟨(R u113 Z2553 113),(R Z6992 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4132 u22 22) u78 78),(R Z7784 u30 30),(R u65 Z233 65)⟩,⟨(R Z1040 u88 88),(R Z5456 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1880,Z6494,Z1880,Z1880⟩,⟨(R u56 Z2795 56),Z7238,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z381,(R Z4794 u112 112),Z381,Z381⟩,⟨(R Z1306 u91 91),Z5978,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u56 Z2061 56),Z6694,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7357 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z592,(R Z5050 u112 112),Z592,Z592⟩,⟨(R u124 Z1459 124),Z6154,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2320 109),Z6835,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,(R Z7459 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7699 u30 30),(R u65 Z126 65)⟩,⟨Z929,(R Z5209 u22 22),Z929,Z929⟩,⟨Z1731,Z6362,Z1731,Z1731⟩,⟨(R u113 Z2613 113),(R Z7062 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z4284,Z286,Z286⟩,⟨Z1126,(R Z5638 u112 112),Z1126,Z1126⟩,⟨Z1943,Z6540,Z1943,Z1943⟩,⟨(R u56 Z2853 56),Z7274,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4871 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,Z6014,Z1337,Z1337⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6739 u30 30),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u109 Z3143 109),(R Z7385 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z612,(R (R Z5083 u78 78) u112 112),Z612,Z612⟩,⟨Z1507,Z6204,Z1507,Z1507⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6871,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3452,Z7512,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,Z7619,(R u65 Z22 65)⟩,⟨Z752,(R Z5125 u78 78),Z752,Z752⟩,⟨(R Z1571 u78 78),(R (R Z6258 u16 16) u30 30),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2509 113),(R Z6917 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z176,Z3830,(R Z7738 u30 30),Z176⟩,⟨Z995,(R Z5306 u112 112),Z995,Z995⟩,⟨(R u107 Z1818 107),Z6418,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),Z7164,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z333,(R Z4733 u78 78),Z333,Z333⟩,⟨(R u87 Z1190 87),Z5778,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1995 u110 110),(R Z6592 u30 30),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2970 u60 60),(R Z7305 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z495,(R Z4932 u112 112),Z495,Z495⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R Z6777 u16 16),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨(R (R Z3236 u47 47) u64 64),(R Z7424 u88 88),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3583,(R Z7649 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z5156 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u87 Z1613 87),Z6294,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2525 49),(R Z6950 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3885,(R Z7769 u30 30),Z192⟩,⟨Z1018,Z5396,Z1018,Z1018⟩,⟨Z1864,(R (R Z6458 u30 30) u88 88),Z1864,Z1864⟩,⟨Z2770,Z7200,Z2770,Z2770⟩⟩,⟨⟨Z359,(R Z4766 u78 78),Z359,Z359⟩,⟨(R u27 Z1255 27),(R Z5855 u112 112),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2046,Z6646,Z2046,Z2046⟩,⟨Z2990,(R (R Z7339 u16 16) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z545 107),Z5006,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1424,Z6116,Z1424,Z1424⟩,⟨(R u43 Z2243 43),Z6804,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3320,(R Z7444 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7678 u88 88),(R u65 Z71 65)⟩,⟨(R Z906 u22 22),(R (R Z5178 u78 78) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u128 Z1658 128),Z6332,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2557 113),(R Z7003 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,(R Z4148 u78 78),(R Z7791 u30 30),Z247⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5473 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1884,Z6502,Z1884,Z1884⟩,⟨Z2830,Z7246,Z2830,Z2830⟩⟩,⟨⟨Z388,Z4827,Z388,Z388⟩,⟨Z1311,Z5986,Z1311,Z1311⟩,⟨(R u56 Z2065 56),(R Z6715 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7362 u16 16) u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z597,(R Z5062 u78 78),Z597,Z597⟩,⟨(R (R Z1488 u30 30) u61 61),(R Z6170 u16 16),(R (R Z1488 u30 30) u61 61),(R (R Z1488 u30 30) u61 61)⟩,⟨(R u109 Z2324 109),Z6843,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3380,Z7469,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7707,Z139⟩,⟨Z933,(R Z5221 u22 22),Z933,Z933⟩,⟨Z1756,Z6370,Z1756,Z1756⟩,⟨Z2626,Z7075,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),(R Z4339 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1130,Z5711,Z1130,Z1130⟩,⟨Z1959,Z6552,Z1959,Z1959⟩,⟨(R (R u56 Z2864 56) u64 64),Z7283,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4889 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z6024,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6753,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7390 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z616,(R (R Z5091 u22 22) u78 78),Z616,Z616⟩,⟨Z1516,Z6218,Z1516,Z1516⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6879,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3465,Z7525,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7552,(R u1 Z5 1)⟩,⟨(R u109 Z663 109),(R (R Z5096 u22 22) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1550,(R Z6236 u16 16),Z1550,Z1550⟩,⟨(R u49 Z2492 49),(R Z6892 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z160,Z3774,Z7723,Z160⟩,⟨(R u87 Z968 87),Z5267,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1774,Z6382,Z1774,Z1774⟩,⟨(R u124 Z2662 124),(R (R Z7109 u30 30) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z305,Z4514,Z305,Z305⟩,⟨Z1141,(R Z5746 u112 112),Z1141,Z1141⟩,⟨Z1975,(R Z6570 u30 30),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7293 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z470,(R (R Z4906 u22 22) u78 78),Z470,Z470⟩,⟨Z1346,(R Z6040 u16 16),Z1346,Z1346⟩,⟨Z2196,Z6762,Z2196,Z2196⟩,⟨(R u128 Z3186 128),Z7401,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R Z7635 u88 88),(R u65 Z27 65)⟩,⟨Z764,(R Z5141 u78 78),Z764,Z764⟩,⟨(R u27 Z1578 27),(R Z6268 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2514 113),(R Z6926 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z181,Z3854,Z7746,Z181⟩,⟨Z1000,Z5363,Z1000,Z1000⟩,⟨Z1833,Z6430,Z1833,Z1833⟩,⟨(R u113 Z2718 113),(R Z7178 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,(R Z4751 u78 78),Z341,Z341⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5791 u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R Z2021 u47 47),Z6612,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u124 Z2976 124),(R Z7316 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4947 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1371 27),Z6084,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2230 107),(R Z6784 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3244 128),(R Z7431 u88 88),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z7655 u30 30) u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,Z6306,Z1630,Z1630⟩,⟨(R u49 Z2530 49),(R Z6975 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4082,(R Z7774 u30 30),(R u1 Z206 1)⟩,⟨Z1029,(R Z5410 u112 112),Z1029,Z1029⟩,⟨Z1873,(R Z6470 u88 88),Z1873,Z1873⟩,⟨(R Z2781 u120 120),(R Z7227 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z369,Z4775,Z369,Z369⟩,⟨Z1287,Z5962,Z1287,Z1287⟩,⟨(R u56 Z2052 56),Z6662,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7347 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z565,Z5020,Z565,Z565⟩,⟨Z1451,(R Z6134 u30 30),Z1451,Z1451⟩,⟨(R u107 Z2270 107),(R Z6822 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,Z7450,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,Z7689,(R u1 Z100 1)⟩,⟨Z922,(R Z5192 u78 78),Z922,Z922⟩,⟨(R u128 Z1670 128),Z6342,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2579 49),Z7024,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4170 u78 78) u112 112),Z7820,(R Z271 u22 22)⟩,⟨(R u87 Z1071 87),(R (R Z5501 u22 22) u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,Z6518,Z1889,Z1889⟩,⟨(R u56 Z2841 56),Z7254,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z400 u88 88),Z4859,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1322,Z5998,Z1322,Z1322⟩,⟨Z2076,Z6724,Z2076,Z2076⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7367 u16 16) u30 30),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z605,(R Z5071 u78 78),Z605,Z605⟩,⟨Z1495,Z6184,Z1495,Z1495⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6851 u30 30),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3392,Z7484,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7586,(R u1 Z12 1)⟩,⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R Z5116 u78 78),(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨Z1558,(R Z6244 u16 16),Z1558,Z1558⟩,⟨(R u49 Z2499 49),(R Z6901 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z165,Z3813,Z7728,Z165⟩,⟨(R Z986 u91 91),Z5276,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1780,Z6394,Z1780,Z1780⟩,⟨(R u124 Z2669 124),Z7126,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z324 u23 23),Z4582,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1145 u88 88),Z5761,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1982,(R Z6578 u30 30),Z1982,Z1982⟩,⟨(R u113 Z2934 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R Z4912 u78 78),Z478,Z478⟩,⟨Z1351,Z6052,Z1351,Z1351⟩,⟨(R Z2204 u110 110),(R Z6768 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u128 Z3199 128),Z7406,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7641 u88 88),(R u65 Z31 65)⟩,⟨Z775,(R Z5147 u78 78),Z775,Z775⟩,⟨(R u27 Z1585 27),(R Z6276 u16 16),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2518 113),Z6935,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3873,Z7755,Z185⟩,⟨Z1004,(R Z5377 u112 112),Z1004,Z1004⟩,⟨Z1850,Z6438,Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R Z7184 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4757 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5818 u112 112),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2032,Z6620,Z2032,Z2032⟩,⟨(R u124 Z2983 124),(R Z7327 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4960 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1413,Z6096,Z1413,Z1413⟩,⟨(R u107 Z2235 107),Z6790,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7436,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R Z7665 u88 88),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5167 u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6314 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),Z6982,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4124 u78 78),(R Z7779 u30 30),(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),(R Z5435 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1877,(R Z6478 u88 88),Z1877,Z1877⟩,⟨Z2785,(R Z7234 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z378 u16 16),(R Z4784 u22 22),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1302 u91 91),Z5972,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2058,Z6682,Z2058,Z2058⟩,⟨(R u107 Z3037 107),(R Z7354 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z5042 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1455 124),Z6148,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2277 107),Z6829,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3353,(R Z7456 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7693,(R u65 Z117 65)⟩,⟨Z926,Z5201,Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7053 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,(R Z4186 u78 78),Z7835,Z277⟩,⟨(R u87 Z1082 87),Z5611,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1930 109),(R Z6534 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2847 56),(R Z7261 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z405 u88 88),Z4866,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1334,Z6008,Z1334,Z1334⟩,⟨(R (R Z2096 u112 112) u120 120),Z6733,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u109 Z3137 109),(R Z7379 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z609,(R Z5080 u78 78),Z609,Z609⟩,⟨Z1499,(R Z6198 u30 30),Z1499,Z1499⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6863,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3417,(R Z7506 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7600 u30 30),(R u65 Z19 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5120 u78 78),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1568 u78 78),(R Z6252 u16 16),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u113 Z2506 113),Z6910,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z173,Z3826,(R Z7735 u30 30),Z173⟩,⟨Z992,(R Z5293 u112 112),Z992,Z992⟩,⟨(R u43 Z1789 43),Z6410,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R Z7141 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z329 87),(R Z4704 u112 112),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R Z5769 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1991 u110 110),(R Z6586 u30 30),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2963,(R Z7302 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z485,(R (R Z4916 u78 78) u112 112),Z485,Z485⟩,⟨Z1355,Z6064,Z1355,Z1355⟩,⟨(R u43 Z2214 43),(R Z6773 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7417,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7646 u88 88),(R u1 Z36 1)⟩,⟨Z811,(R Z5151 u78 78),Z811,Z811⟩,⟨Z1601,(R Z6284 u16 16),Z1601,Z1601⟩,⟨Z2522,Z6941,Z2522,Z2522⟩⟩,⟨⟨Z189,Z3882,Z7761,Z189⟩,⟨Z1008,Z5384,Z1008,Z1008⟩,⟨Z1860,(R Z6450 u88 88),Z1860,Z1860⟩,⟨(R Z2759 u22 22),(R Z7193 u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z354,(R Z4761 u78 78),Z354,Z354⟩,⟨(R u56 Z1221 56),(R Z5838 u112 112),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2041,Z6638,Z2041,Z2041⟩,⟨(R u124 Z2987 124),(R (R Z7336 u16 16) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4985,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1418 27),Z6110,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2239 107),(R Z6797 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,Z7440,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7673 u88 88),(R u65 Z68 65)⟩,⟨Z883,(R (R Z5173 u78 78) u112 112),Z883,Z883⟩,⟨Z1654,Z6322,Z1654,Z1654⟩,⟨(R u113 Z2554 113),Z6997,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4138 u78 78),(R Z7785 u30 30),(R u65 Z237 65)⟩,⟨(R Z1041 u88 88),(R (R Z5459 u22 22) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1881,Z6496,Z1881,Z1881⟩,⟨Z2827,(R Z7239 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z383,Z4798,Z383,Z383⟩,⟨Z1307,Z5980,Z1307,Z1307⟩,⟨Z2062,Z6696,Z2062,Z2062⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7358 u16 16),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z593,(R Z5057 u78 78),Z593,Z593⟩,⟨(R Z1460 u91 91),Z6156,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2321 109),Z6837,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,Z7462,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7701 u30 30),(R u65 Z127 65)⟩,⟨Z930,(R Z5211 u22 22),Z930,Z930⟩,⟨Z1742,Z6364,Z1742,Z1742⟩,⟨(R u113 Z2614 113),(R Z7065 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,(R Z4296 u112 112),Z289,Z289⟩,⟨Z1127,(R Z5645 u112 112),Z1127,Z1127⟩,⟨Z1955,Z6542,Z1955,Z1955⟩,⟨(R u56 Z2856 56),Z7276,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1338,Z6016,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6740,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7386 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z613,(R Z5086 u78 78),Z613,Z613⟩,⟨Z1513,Z6206,Z1513,Z1513⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6872,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3460,Z7517,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7621,(R u65 Z23 65)⟩,⟨Z753,(R Z5126 u78 78),Z753,Z753⟩,⟨Z1572,(R (R Z6260 u16 16) u30 30),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z177,Z3831,(R Z7739 u30 30),Z177⟩,⟨Z996,(R Z5319 u22 22),Z996,Z996⟩,⟨(R u107 Z1819 107),Z6422,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2708 113),(R Z7173 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4736 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1191 87),(R Z5781 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,(R Z6594 u30 30),Z1996,Z1996⟩,⟨Z2971,(R (R Z7308 u16 16) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z499,Z4939,Z499,Z499⟩,⟨Z1359,Z6072,Z1359,Z1359⟩,⟨(R u107 Z2226 107),Z6779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z3238 128),(R (R Z7425 u30 30) u88 88),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R Z7650 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z5157 u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1614,Z6296,Z1614,Z1614⟩,⟨(R u49 Z2526 49),Z6955,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3886,(R Z7770 u30 30),Z193⟩,⟨Z1019,(R Z5398 u112 112),Z1019,Z1019⟩,⟨Z1866,(R (R Z6460 u30 30) u88 88),Z1866,Z1866⟩,⟨Z2777,Z7216,Z2777,Z2777⟩⟩,⟨⟨Z360,(R Z4767 u78 78),Z360,Z360⟩,⟨(R u27 Z1257 27),(R Z5856 u112 112),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2047,Z6648,Z2047,Z2047⟩,⟨Z2991,(R (R Z7340 u16 16) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z547 107),(R Z5007 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1425,Z6118,Z1425,Z1425⟩,⟨(R u43 Z2246 43),Z6812,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3321,Z7445,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R Z7679 u88 88),Z87⟩,⟨Z907,(R Z5181 u78 78),Z907,Z907⟩,⟨(R u128 Z1661 128),Z6334,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2558 113),(R Z7004 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,(R Z4150 u78 78),(R Z7792 u30 30),Z262⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5482 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1885,Z6504,Z1885,Z1885⟩,⟨(R u87 Z2831 87),(R Z7248 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z390,(R Z4833 u112 112),Z390,Z390⟩,⟨Z1315,Z5990,Z1315,Z1315⟩,⟨(R u56 Z2066 56),Z6716,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7363 u16 16) u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z599,(R Z5063 u78 78),Z599,Z599⟩,⟨(R (R (R Z1489 u13 13) u30 30) u61 61),(R Z6172 u16 16),(R (R (R Z1489 u13 13) u30 30) u61 61),(R (R (R Z1489 u13 13) u30 30) u61 61)⟩,⟨(R u109 Z2325 109),Z6846,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,Z7471,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7708,Z141⟩,⟨Z934,Z5237,Z934,Z934⟩,⟨Z1768,Z6372,Z1768,Z1768⟩,⟨Z2628,Z7076,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4350 u22 22) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,(R Z5712 u112 112),Z1131,Z1131⟩,⟨Z1962,Z6554,Z1962,Z1962⟩,⟨(R (R u56 Z2865 56) u64 64),Z7284,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z455,(R Z4896 u112 112),Z455,Z455⟩,⟨Z1342,Z6032,Z1342,Z1342⟩,⟨Z2155,Z6754,Z2155,Z2155⟩,⟨Z3153,(R Z7392 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z617,(R (R Z5092 u22 22) u78 78),Z617,Z617⟩,⟨Z1517,Z6220,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3467,Z7526,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z7568 u88 88),(R u1 Z8 1)⟩,⟨(R u109 Z664 109),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1552,(R Z6238 u16 16),Z1552,Z1552⟩,⟨(R u49 Z2493 49),Z6893,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z161,Z3793,Z7724,Z161⟩,⟨(R u87 Z969 87),Z5269,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1775,Z6384,Z1775,Z1775⟩,⟨(R u124 Z2663 124),(R Z7110 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z309,(R Z4534 u112 112),Z309,Z309⟩,⟨(R Z1142 u88 88),Z5753,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1976,(R Z6572 u30 30),Z1976,Z1976⟩,⟨(R u113 Z2924 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z471,(R Z4908 u78 78),Z471,Z471⟩,⟨Z1347,Z6044,Z1347,Z1347⟩,⟨Z2201,(R Z6764 u16 16),Z2201,Z2201⟩,⟨(R u128 Z3188 128),(R Z7402 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R Z7638 u88 88),(R u65 Z28 65)⟩,⟨Z772,(R Z5142 u78 78),Z772,Z772⟩,⟨(R u27 Z1579 27),(R Z6270 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2515 113),(R Z6927 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3861,Z7750,Z182⟩,⟨Z1001,Z5372,Z1001,Z1001⟩,⟨Z1837,Z6432,Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4752 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5797 u112 112),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2023,Z6614,Z2023,Z2023⟩,⟨Z2978,(R Z7317 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z507 u78 78),Z4951,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1383 27),Z6088,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2232 107),Z6786,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3246 128),(R Z7432 u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R (R Z7656 u30 30) u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6308,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2531 49),(R Z6976 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4102 u112 112),(R Z7776 u30 30),(R u65 Z221 65)⟩,⟨Z1030,(R Z5411 u112 112),Z1030,Z1030⟩,⟨Z1874,(R Z6472 u88 88),Z1874,Z1874⟩,⟨(R Z2782 u120 120),(R Z7228 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z372,Z4776,Z372,Z372⟩,⟨Z1290,Z5964,Z1290,Z1290⟩,⟨Z2054,Z6674,Z2054,Z2054⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7348 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z579,Z5030,Z579,Z579⟩,⟨(R u124 Z1452 124),(R Z6136 u30 30),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6823 u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3337,Z7451,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,Z7690,(R u1 Z104 1)⟩,⟨Z923,Z5197,Z923,Z923⟩,⟨(R Z1672 u88 88),Z6344,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2588 49),Z7025,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4172 u78 78) u112 112),Z7828,(R Z272 u22 22)⟩,⟨(R u87 Z1072 87),(R (R Z5502 u22 22) u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1918 109),Z6522,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2843 56),Z7255,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4860,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1323,Z6000,Z1323,Z1323⟩,⟨Z2079,Z6725,Z2079,Z2079⟩,⟨(R u124 Z3098 124),(R (R Z7368 u16 16) u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z606,(R Z5072 u78 78),Z606,Z606⟩,⟨Z1496,(R Z6186 u88 88),Z1496,Z1496⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6852 u30 30),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3395,Z7486,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7593,(R u1 Z14 1)⟩,⟨Z724,(R Z5117 u78 78),Z724,Z724⟩,⟨Z1563,(R (R Z6246 u16 16) u88 88),Z1563,Z1563⟩,⟨(R u49 Z2500 49),Z6902,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z166,Z3816,Z7730,Z166⟩,⟨Z989,Z5278,Z989,Z989⟩,⟨Z1781,(R Z6402 u88 88),Z1781,Z1781⟩,⟨Z2670,(R Z7128 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R Z325 u23 23),(R Z4674 u112 112),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1147 u88 88),Z5762,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1985,(R Z6580 u30 30),Z1985,Z1985⟩,⟨(R u113 Z2937 113),(R Z7299 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z480,(R Z4913 u78 78),Z480,Z480⟩,⟨Z1352,(R Z6056 u88 88),Z1352,Z1352⟩,⟨Z2205,(R Z6769 u16 16),Z2205,Z2205⟩,⟨Z3202,Z7409,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R (R Z7643 u30 30) u88 88),(R u65 Z32 65)⟩,⟨Z776,(R Z5148 u78 78),Z776,Z776⟩,⟨Z1588,(R Z6278 u16 16),Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z6936,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3875,Z7757,Z186⟩,⟨Z1005,Z5380,Z1005,Z1005⟩,⟨Z1852,Z6440,Z1852,Z1852⟩,⟨Z2731,(R Z7186 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z346 87),(R Z4758 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,(R Z5823 u112 112),Z1218,Z1218⟩,⟨Z2034,Z6622,Z2034,Z2034⟩,⟨(R u124 Z2984 124),(R (R Z7333 u16 16) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4961 u22 22) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1414 27),Z6102,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2236 107),(R Z6794 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7437,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7667 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6316 u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6988,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4128 u78 78),(R Z7782 u30 30),(R u65 Z231 65)⟩,⟨(R Z1037 u88 88),(R Z5437 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1878,(R Z6484 u88 88),Z1878,Z1878⟩,⟨(R Z2786 u120 120),(R Z7235 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4789,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1304 u91 91),Z5974,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u56 Z2059 56),Z6684,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3042 107),(R Z7355 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),Z5046,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1457 124),Z6150,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6833,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3357,(R Z7457 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,Z7695,(R u65 Z118 65)⟩,⟨Z927,(R Z5203 u112 112),Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,(R Z4188 u78 78),Z7837,Z283⟩,⟨(R u87 Z1083 87),(R Z5612 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1931 109),(R Z6536 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2850 56),(R Z7263 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z406,Z4867,Z406,Z406⟩,⟨Z1335,Z6010,Z1335,Z1335⟩,⟨(R (R Z2099 u112 112) u120 120),Z6734,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u109 Z3139 109),(R Z7383 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z610,(R Z5081 u78 78),Z610,Z610⟩,⟨Z1503,(R Z6200 u30 30),Z1503,Z1503⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6869,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3434,(R Z7507 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R Z7601 u30 30),(R u65 Z20 65)⟩,⟨(R (R Z749 u16 16) u47 47),(R Z5121 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1569 u78 78),(R Z6254 u16 16),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2507 113),Z6911,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z174,Z3828,(R Z7736 u30 30),Z174⟩,⟨Z993,(R Z5298 u112 112),Z993,Z993⟩,⟨Z1807,(R Z6414 u30 30),Z1807,Z1807⟩,⟨(R u49 Z2682 49),Z7155,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,(R Z4706 u112 112),Z331,Z331⟩,⟨(R u87 Z1188 87),Z5772,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1993 u110 110),(R Z6588 u30 30),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2965,(R Z7303 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z488,(R Z4919 u78 78),Z488,Z488⟩,⟨Z1356,(R Z6066 u30 30),Z1356,Z1356⟩,⟨(R u43 Z2222 43),(R Z6774 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7421,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R Z7647 u88 88),(R u1 Z37 1)⟩,⟨Z820,(R (R Z5152 u78 78) u112 112),Z820,Z820⟩,⟨(R u87 Z1606 87),(R Z6286 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2523 49),Z6943,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3883,Z7763,Z190⟩,⟨Z1009,Z5391,Z1009,Z1009⟩,⟨Z1862,(R Z6454 u88 88),Z1862,Z1862⟩,⟨Z2768,Z7195,Z2768,Z2768⟩⟩,⟨⟨Z356,(R Z4762 u78 78),Z356,Z356⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5845 u112 112),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2043,Z6640,Z2043,Z2043⟩,⟨(R u124 Z2988 124),(R (R Z7337 u16 16) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4986 u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1419 27),Z6112,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2240 107),Z6800,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,Z7441,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7674 u88 88),(R u65 Z69 65)⟩,⟨(R Z904 u22 22),(R Z5176 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u128 Z1655 128),Z6326,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2555 113),Z6999,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4140 u78 78),(R Z7787 u30 30),(R u65 Z239 65)⟩,⟨Z1042,(R Z5463 u22 22),Z1042,Z1042⟩,⟨Z1882,(R Z6498 u30 30),Z1882,Z1882⟩,⟨(R u87 Z2828 87),Z7242,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z384,(R Z4800 u22 22),Z384,Z384⟩,⟨Z1309,(R Z5982 u88 88),Z1309,Z1309⟩,⟨(R u56 Z2063 56),Z6702,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u124 Z3087 124),(R Z7359 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z594,(R (R Z5058 u22 22) u78 78),Z594,Z594⟩,⟨Z1466,Z6158,Z1466,Z1466⟩,⟨(R u109 Z2322 109),(R Z6839 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,Z7466,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R Z7702 u30 30),(R u65 Z128 65)⟩,⟨Z931,(R Z5214 u22 22),Z931,Z931⟩,⟨Z1754,(R Z6366 u30 30),Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z7068,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,(R Z4337 u22 22),Z292,Z292⟩,⟨Z1128,(R Z5646 u112 112),Z1128,Z1128⟩,⟨Z1956,Z6546,Z1956,Z1956⟩,⟨(R u56 Z2859 56),Z7278,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4878 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1339,Z6018,Z1339,Z1339⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6742,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7388 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z614,(R Z5087 u78 78),Z614,Z614⟩,⟨Z1514,Z6214,Z1514,Z1514⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6874,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3462,Z7520,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7623,(R u65 Z24 65)⟩,⟨Z755,(R Z5138 u78 78),Z755,Z755⟩,⟨(R u27 Z1573 27),(R Z6262 u16 16),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2511 113),(R Z6922 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z3842,Z7742,Z178⟩,⟨Z997,(R Z5321 u22 22),Z997,Z997⟩,⟨(R u107 Z1827 107),Z6424,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2712 113),(R Z7175 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z335,Z4741,Z335,Z335⟩,⟨(R u87 Z1192 87),(R Z5782 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R Z2017 u37 37) u47 47),(R Z6596 u30 30),(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,⟨(R Z2972 u60 60),(R (R Z7311 u16 16) u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z500,Z4942,Z500,Z500⟩,⟨(R u27 Z1361 27),Z6076,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2227 107),(R Z6781 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z3239 128),(R Z7428 u88 88),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R (R Z7652 u30 30) u88 88),(R u1 Z41 1)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z5158 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u87 Z1618 87),Z6298,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2527 49),(R Z6972 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,(R Z3979 u78 78),(R Z7771 u30 30),Z194⟩,⟨Z1023,Z5402,Z1023,Z1023⟩,⟨Z1867,(R Z6462 u88 88),Z1867,Z1867⟩,⟨Z2778,Z7217,Z2778,Z2778⟩⟩,⟨⟨Z363,Z4768,Z363,Z363⟩,⟨(R u27 Z1258 27),(R Z5868 u112 112),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2048,Z6654,Z2048,Z2048⟩,⟨Z2992,(R (R Z7341 u16 16) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z551 107),Z5013,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,(R Z6124 u88 88),Z1430,Z1430⟩,⟨(R u43 Z2247 43),(R Z6819 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3322,Z7447,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7682 u88 88),Z88⟩,⟨(R Z908 u22 22),(R Z5182 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1663,Z6336,Z1663,Z1663⟩,⟨Z2574,(R Z7005 u30 30),Z2574,Z2574⟩⟩,⟨⟨(R Z268 u22 22),(R Z4158 u78 78),Z7805,(R Z268 u22 22)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5483 u22 22) u112 112),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1886,Z6506,Z1886,Z1886⟩,⟨(R u87 Z2832 87),Z7250,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z392,Z4849,Z392,Z392⟩,⟨Z1316,Z5992,Z1316,Z1316⟩,⟨Z2067,(R Z6719 u88 88),Z2067,Z2067⟩,⟨(R u124 Z3093 124),(R (R Z7364 u16 16) u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z602,(R Z5065 u78 78),Z602,Z602⟩,⟨(R (R Z1492 u13 13) u61 61),Z6174,(R (R Z1492 u13 13) u61 61),(R (R Z1492 u13 13) u61 61)⟩,⟨(R u109 Z2326 109),(R Z6848 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3384,Z7474,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z151,Z3765,Z7714,Z151⟩,⟨Z936,(R Z5242 u112 112),Z936,Z936⟩,⟨Z1770,Z6374,Z1770,Z1770⟩,⟨(R u56 Z2640 56),Z7079,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4367 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1138,Z5716,Z1138,Z1138⟩,⟨Z1970,Z6558,Z1970,Z1970⟩,⟨(R (R u56 Z2866 56) u64 64),Z7285,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4897 u112 112),Z459,Z459⟩,⟨Z1343,Z6034,Z1343,Z1343⟩,⟨(R u46 Z2172 46),(R Z6755 u30 30),(R u46 Z2172 46),(R u46 Z2172 46)⟩,⟨Z3158,(R Z7393 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5093 u22 22) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,Z6222,Z1518,Z1518⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6886,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3488,Z7529,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37755 ok37755)
