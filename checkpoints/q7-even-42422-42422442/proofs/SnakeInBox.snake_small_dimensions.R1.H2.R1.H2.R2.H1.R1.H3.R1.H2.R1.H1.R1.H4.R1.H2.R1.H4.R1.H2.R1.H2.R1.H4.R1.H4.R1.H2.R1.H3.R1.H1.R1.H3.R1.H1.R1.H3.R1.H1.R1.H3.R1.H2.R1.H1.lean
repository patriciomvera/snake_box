import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s31809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 1008905279020367900) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298741900) (lf 78074452492296) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980484325) (lf 101167015591986) (lf 16980484325) (lf 16980484325))) (node (node (lf 79790579942186610048679940) (lf 92369915805712) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670225) (lf 102265856147496) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038938879508502) (lf 96766418878476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846332147)) (node (node (lf 10134659219) (lf 138546786795536) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 8265069192104676802624) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 9002839851673342902292) (lf 794719) (lf 794719)) (lf 9445872513900345131228)) (node (node (lf 1279072873654468628) (lf 229400) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377215173) (lf 122607358967856) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 127554355527716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 1135017065582231580) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1153049060304551992) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 10603749406) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 123156577386536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288981) (lf 129751768203276) (lf 6510288981) (lf 6510288981)) (lf 139104664576181)) (node (node (lf 46732801187861) (lf 864783491727163408) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 116561655005256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441441) (lf 1044925284241702948) (lf 141302345441441) (lf 141302345441441)) (lf 9445881521099734106334)) (node (node (lf 999886538786652302) (lf 12080021528) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 1004403883113906214) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 127554489745446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 7600815249972386922526) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573321) (lf 129751499767816) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 17181769832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9463480452) (lf 900825489529700416) (lf 9463480452) (lf 9463480452)) (node (lf 64324987412501) (lf 8265069185507607035956) (lf 64324987412501) (lf 64324987412501)) (node (lf 679963) (lf 129751902421006) (lf 679963) (lf 679963)) (lf 17114783987)) (node (node (lf 2080579607) (lf 1008908577555300368) (lf 2080579607) (lf 2080579607)) (node (lf 8523341883) (lf 138552693194836) (lf 8523341883) (lf 8523341883)) (node (lf 1925351) (lf 15973220462) (lf 1925351) (lf 1925351)) (lf 1157564759124345024)) (node (node (lf 3557105701) (lf 1008916274136809496) (lf 3557105701) (lf 3557105701)) (node (lf 128107132035209) (lf 140752455073840) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 130853293113386) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 16040468651) (lf 116558836432926) (lf 16040468651) (lf 16040468651)) (node (lf 102762974726248130400632852) (lf 10738565132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 1153055660595642472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9346855575561) (lf 16913031292) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 8855392020763685584954) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 6789167512429386874900) (lf 1663131) (lf 1663131)) (lf 16846315707)) (node (node (lf 1269787) (lf 14227767312) (lf 1269787) (lf 1269787)) (node (lf 140750441873568) (lf 140752454746120) (lf 140750441873568) (lf 140750441873568)) (node (lf 7852630117) (lf 96768029491236) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 1384489) (lf 837756396002066460) (lf 1384489) (lf 1384489)) (node (lf 13624713357) (lf 15973638254) (lf 13624713357) (lf 13624713357)) (node (lf 16040943819) (lf 17181311024) (lf 16040943819) (lf 16040943819)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 864793387331960860) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465414) (lf 738678308946083848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574823) (lf 11945885746) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 79791760605869320014209028) (lf 1597456) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7583703057) (lf 8265006128515753967656) (lf 7583703057) (lf 7583703057)) (node (lf 2023641) (lf 9002803818478277361676) (lf 2023641) (lf 2023641)) (lf 9224480056519836713138)) (node (node (lf 12013756563) (lf 98959536390160) (lf 12013756563) (lf 12013756563)) (node (lf 4362543129) (lf 9371873836529263165504) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 127553281785876) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 10603446296) (lf 1302559) (lf 1302559)) (node (lf 15369543813) (lf 116011631378500) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 17181212708) (lf 7449927751) (lf 7449927751)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 13825064988) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 6789194527430081380360) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718443) (lf 2097214) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403029131) (lf 1008898686447255592) (lf 10403029131) (lf 10403029131)) (node (lf 133603213598867) (lf 9298239969427482083368) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288921) (lf 1153029266142167052) (lf 6510288921) (lf 6510288921)) (lf 139104664330421)) (node (node (lf 83418980840614172431630340) (lf 1008898681950502928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 137451504287914) (lf 138551887888456) (lf 137451504287914) (lf 137451504287914)) (node (lf 9445746397716005191840) (lf 11409817642) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1148555360443678942)) (node (node (lf 123158188531870) (lf 900822184887795736) (lf 123158188531870) (lf 123158188531870)) (node (lf 48933166948361) (lf 14966669354) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040680) (lf 96768432144426) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 3288686605) (lf 98966650126366) (lf 3288686605) (lf 3288686605)) (node (lf 132506252353737) (lf 1153052355618258952) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 17181818990) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43432789811215) (lf 13423370312) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 10738630676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523849851)) (node (node (lf 253975) (lf 927847081589604368) (lf 253975) (lf 253975)) (node (lf 35738356228145) (lf 138553498501216) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 17181179966) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 125906229436549) (lf 13825064984) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262138234951729288) (lf 14966784056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110232232) (lf 97868346441776) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506485))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 11476983951) (lf 9371954882630858309662) (lf 11476983951) (lf 11476983951)) (node (lf 8117540287063797563540) (lf 6493992581253686394892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419314385)) (node (node (lf 44531361898505) (lf 17047249022) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098977826827436180) (lf 9371954898024021098554) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321749) (lf 6789194534027151147028) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675347548)) (node (node (lf 3959660571) (lf 1144037459110920208) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 950367282910494732) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 8781442902787499622436) (lf 7852564517) (lf 7852564517)) (lf 3195149)) (node (node (lf 57727112241189) (lf 10603446300) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611409) (lf 2097363) (lf 15906611409) (lf 15906611409)) (node (lf 9224444023324234301610) (lf 8560172052492199690288) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 1144016568389681180) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 1071944681372106760) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 12348538936) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 109960357789828) (lf 548888) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124835161333628944) (lf 7822320299542938452008) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1728663) (lf 9002812825677532119052) (lf 1728663) (lf 1728663)) (lf 64329148440629)) (node (node (lf 29138736029715) (lf 131948911755280) (lf 29138736029715) (lf 29138736029715)) (node (lf 12886417588) (lf 9371900858127027437632) (lf 12886417588) (lf 12886417588)) (node (lf 1843297) (lf 17181081620) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777367054) (lf 900812289282998296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302181895) (lf 1004393987374891044) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 96768163708966) (lf 16577798375) (lf 16577798375)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 14227767324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750363153) (lf 97865662087176) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017742) (lf 17181474884) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11476787339) (lf 12080021539) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 7084387492795500675124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272265) (lf 10738581518) (lf 15101272265) (lf 15101272265)) (lf 1135041812513849524)) (node (node (lf 98966046916740) (lf 1144006672784883728) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126002723126591642) (lf 123159127523406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 12349341752) (lf 876647) (lf 876647)) (lf 141304358904033)) (node (node (lf 303139) (lf 900825483422728216) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 14161412144) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960214593576) (lf 9002812842170206535722) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 7315218445) (lf 102265185058846) (lf 7315218445) (lf 7315218445)) (node (lf 1745107) (lf 7674485122781442850828) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 140753058463806) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961593097067841052678) (lf 15033720928) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056413) (lf 6789140490831622602772) (lf 2056413) (lf 2056413)) (lf 8523833403)) (node (node (lf 86871553228934) (lf 1135012667535654928) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187619047669808) (lf 139654083887216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 6789149506826970382372) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 14227767320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214667) (lf 1826878) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 9002839867066505691184) (lf 7315742763) (lf 7315742763)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 96768433111182) (lf 139648580960286) (lf 96768433111182) (lf 96768433111182)) (node (lf 778329) (lf 6494001588452941152268) (lf 778329) (lf 778329)) (lf 9445818464107210014928)) (node (node (lf 44533509398541) (lf 98959536357392) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228325415) (lf 139650460008506) (lf 4228325415) (lf 4228325415)) (node (lf 6241820701) (lf 8707655917696434176020) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675347548)) (node (node (lf 10671579283) (lf 16912449552) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 116009215361044) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1153019372147982372) (lf 15638241477) (lf 15638241477)) (lf 3293455)) (node (node (lf 31338833174537) (lf 927833887449874460) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832672909) (lf 140753059438696) (lf 14832672909) (lf 14832672909)) (node (lf 8389501029) (lf 8781587024572645507120) (lf 8389501029) (lf 8389501029)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 1144019866924613660) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 8560027915313891016712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 129754720993336) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1138699) (lf 1335324) (lf 1138699) (lf 1138699)) (node (lf 132504104607913) (lf 8265069178910537269288) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 9395748876) (lf 1630359) (lf 1630359)) (lf 13724936101522781798452)) (node (node (lf 29139004497941) (lf 1080950779503951888) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348688) (lf 747687708834709540) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358985975)) (node (node (lf 88521357582479) (lf 900818886352863256) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503843527) (lf 14966620196) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 8560118003799113007142) (lf 16040911047) (lf 16040911047)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034107016) (lf 16107044892) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12396716473473078722576) (lf 9127313416) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946225) (lf 17181573200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155085) (lf 12482723875) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 105565196386356) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007709) (lf 8707655914397899292686) (lf 1007709) (lf 1007709)) (lf 2023543)) (node (node (lf 954862087049461892) (lf 12080021520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 8855446078252865290324) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 13154648132) (lf 1925349) (lf 1925349)) (lf 141304224686273)) (node (node (lf 1351843) (lf 12885426200) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 1004417077924724784) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 107763548586026) (lf 132506789388489) (lf 132506789388489)) (lf 3195179))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 7315169293) (lf 9371810767442782191646) (lf 7315169293) (lf 7315169293)) (node (lf 1744981) (lf 6789068428839538032652) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 8781695128555888640080) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671480967) (lf 1135039058432458864) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573461) (lf 109963645616186) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 1153011674492731412) (lf 1728715) (lf 1728715)) (lf 16980598971)) (node (node (lf 10330573028832560988180) (lf 1080973869248479248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197695649) (lf 1004393985495842824) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315726437) (lf 6494019616045590200356) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 15503532199) (lf 1144046255204073496) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 15570985064) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 127555160834096) (lf 16846266603) (lf 16846266603)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (node (lf 130853696225422) (lf 8264952085320225423400) (lf 130853696225422) (lf 130853696225422)) (node (lf 778263) (lf 6789167508031340363788) (lf 778263) (lf 778263)) (lf 9445818464106941382832)) (node (node (lf 10035389090457605734408) (lf 113254932348944) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11437512784544570687510) (lf 8265042170506912530496) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16980386013) (lf 97866467393556) (lf 16980386013) (lf 16980386013)) (lf 139105067245805)) (node (node (lf 12550627467) (lf 105557411463192) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 140751649538068) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 1153022670682914852) (lf 15906676901) (lf 15906676901)) (lf 3440913)) (node (node (lf 26940786647049) (lf 11274616860) (lf 26940786647049) (lf 26940786647049)) (node (lf 990906280788394124) (lf 76974940848136) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980484331) (lf 9003056039848619868208) (lf 16980484331) (lf 16980484331)) (lf 3424585))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 12080021532) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 81372987424776) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 8707691962986127622194) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79791760605864921497911300) (lf 286736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 9297996775047603634216) (lf 7583703081) (lf 7583703081)) (node (lf 1777875) (lf 7231916387398939181068) (lf 1777875) (lf 1777875)) (lf 16443662515)) (node (node (lf 10403094675) (lf 139646432641040) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 8855365002464456196160) (lf 3825639465) (lf 3825639465)) (node (lf 778319) (lf 1153022669609173012) (lf 778319) (lf 778319)) (lf 1153060609606975724)) (node (node (lf 1279072873654468620) (lf 810734797835190296) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111478853765) (lf 122607895838776) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 1144024264971190300) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 13959299134) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5033287691) (lf 13087522846) (lf 5033287691) (lf 5033287691)) (node (lf 102816485367955) (lf 9298167911833444024360) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385289) (lf 130851279847436) (lf 5973385289) (lf 5973385289)) (lf 134706483601589)) (node (node (lf 46732801122309) (lf 900812289282998288) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816351084699) (lf 9371900862525073948744) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345375905) (lf 828753601639153702) (lf 141302345375905) (lf 141302345375905)) (lf 1153061709118619870)) (node (node (lf 123708011454623) (lf 1135006070465789976) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 14161330214) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 129753513033766) (lf 62129454227529) (lf 62129454227529)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 15771984011) (lf 8264898036627138740254) (lf 15771984011) (lf 15771984011)) (node (lf 15101206729) (lf 17180983304) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695729) (lf 130857722298476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 113261777895476) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007691) (lf 17181032462) (lf 1007691) (lf 1007691)) (lf 17114783975)) (node (node (lf 1677910023) (lf 12482723856) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705567) (lf 139652204838996) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 16375873652) (lf 1990887) (lf 1990887)) (lf 1157564759124213952)) (node (node (lf 88255274414891845003001860) (lf 1080973869248479256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443769540) (lf 14161428530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 134151828045866) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 11879637135) (lf 8855446048566051340318) (lf 11879637135) (lf 11879637135)) (node (lf 134705007206549) (lf 936836692819181580) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347153) (lf 1153055660864077932) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26939175854093) (lf 17046683683) (lf 26939175854093) (lf 26939175854093)) (node (lf 828761849185206420) (lf 116560715481146) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2056347) (lf 93468420816916) (lf 2056347) (lf 2056347)) (lf 16846250171)) (node (node (lf 2080612379) (lf 1080987063388209168) (lf 2080612379) (lf 2080612379)) (node (lf 140750441808032) (lf 950340894631034892) (lf 140750441808032) (lf 140750441808032)) (node (lf 7315693637) (lf 7231916400593078714404) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 26940786663461) (lf 927828389891653660) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906463885) (lf 15973736558) (lf 15906463885) (lf 15906463885)) (node (lf 16040943787) (lf 1044931877553029168) (lf 16040943787) (lf 16040943787)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 954865381221548060) (lf 97318121824421) (lf 97318121824421)) (node (lf 100948774286038799349235726) (lf 792721504474628104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 129754318340146) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 110512261111943) (lf 105564055535640) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416572945) (lf 8855301938875533361192) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777815) (lf 1153018271025725452) (lf 1777815) (lf 1777815)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 109955994845200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 8855392024062220468288) (lf 3825541145) (lf 3825541145)) (node (lf 1827023) (lf 129752305074196) (lf 1827023) (lf 1827023)) (lf 1153060609204256988)) (node (node (lf 10551960965571011592206) (lf 810740295393411096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 127558315409512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1153049058962374692) (lf 7449927719) (lf 7449927719)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 1135020364117164060) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750412305) (lf 96766150443016) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 114362363281476) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 11274616867) (lf 11476770955) (lf 11476770955)) (node (lf 837768498751226002) (lf 9372026945722454507560) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973286937) (lf 1153049057351761932) (lf 5973286937) (lf 5973286937)) (lf 134705544077493)) (node (node (lf 83418980840616371454885892) (lf 1080956277062172688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 137451504287898) (lf 139651399532616) (lf 137451504287898) (lf 137451504287898)) (node (lf 9445746397716005126304) (lf 11812470832) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304359002353)) (node (node (lf 123158188531870) (lf 1080966172666970136) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 140752455024682) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 8707655929791062081578) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 7315267627) (lf 7084387480700872769566) (lf 7315267627) (lf 7315267627)) (node (lf 1080987069898670280) (lf 1153055654153191432) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 17181868148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961376916589078724614) (lf 13826023502) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11363716797751741530148) (lf 9298167918430513791028) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1827037) (lf 1098966279941685268) (lf 1827037) (lf 1827037)) (lf 8389615675)) (node (node (lf 188423) (lf 1008911876090232848) (lf 188423) (lf 188423)) (node (lf 1441187619047669808) (lf 139653010145376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 1071964474192019524) (lf 1925315) (lf 1925315)) (lf 3195139)) (node (node (lf 810740302977712260) (lf 1144027563506122776) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8560262142083443769480) (lf 1044957721445335096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992018976014504) (lf 9002812845468741419056) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 16040419495) (lf 131951999451166) (lf 16040419495) (lf 16040419495)) (node (lf 9003002018649834406036) (lf 90169349013516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303419314353)) (node (node (lf 44533509398543) (lf 1879244816) (lf 44533509398543) (lf 44533509398543)) (node (lf 1098979476296204436) (lf 131953878499386) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8389402717) (lf 96766955749396) (lf 8389402717) (lf 8389402717)) (lf 1711436586065756268)) (node (node (lf 2080595987) (lf 16107044880) (lf 2080595987) (lf 2080595987)) (node (lf 1614019) (lf 1098994316951322636) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 6789203550022498926628) (lf 6778560549) (lf 6778560549)) (lf 3244301)) (node (node (lf 31339370061863) (lf 810740295393411100) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832771213) (lf 2097375) (lf 14832771213) (lf 14832771213)) (node (lf 1941613) (lf 8707746005082144538672) (lf 1941613) (lf 1941613)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 101716705222823) (lf 927847081589604380) (lf 101716705222823) (lf 101716705222823)) (node (lf 131405532717255) (lf 6125057697579801018376) (lf 131405532717255) (lf 131405532717255)) (node (lf 13503521126143666995278) (lf 107764488110136) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 900812293645844612) (lf 1597464) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953460905) (lf 8265042157312772997160) (lf 12953460905) (lf 12953460905)) (node (lf 1827015) (lf 101164465455116) (lf 1827015) (lf 1827015)) (lf 68727329300565)) (node (node (lf 29139004465171) (lf 229392) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416614568) (lf 8855446067257749012544) (lf 12416614568) (lf 12416614568)) (node (lf 12986944728738600517712) (lf 140747420975124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)) (node (node (lf 86441664369572064459407374) (lf 954855485616750616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 1004399484933111844) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 8560081975002093977638) (lf 15638257863) (lf 15638257863)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034123428) (lf 1135023662652096540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843385361) (lf 101164197019656) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 127557308317776) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 12080930868) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 102266661453876) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123159866671304) (lf 96766553096206) (lf 123159866671304) (lf 123159866671304)) (lf 1103514964915290292)) (node (node (lf 116558232961156) (lf 864790088797028368) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592315) (lf 131955220676686) (lf 4362592315) (lf 4362592315)) (node (lf 942183) (lf 101165807681592) (lf 942183) (lf 942183)) (lf 141304358904001)) (node (node (lf 319523) (lf 927847081589604376) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 14966718512) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 101166478721066) (lf 132506789404873) (lf 132506789404873)) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288637453) (lf 9297996769550045495326) (lf 3288637453) (lf 3288637453)) (node (lf 1728707) (lf 6051198665889813790732) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 1071986461069115454) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961593097067773902854) (lf 15033983072) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702591025331) (lf 105565599039546) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810587) (lf 90169885884436) (lf 1810587) (lf 1810587)) (lf 17114833147)) (node (node (lf 31337759285257) (lf 1144019866924613648) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926222979120) (lf 139654889193596) (lf 175926222979120) (lf 175926222979120)) (node (lf 1597603) (lf 91270471270436) (lf 1597603) (lf 1597603)) (lf 3293443)) (node (node (lf 1026919682161262724) (lf 15033171992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695947) (lf 14161576004) (lf 1695947) (lf 1695947)) (node (lf 7449960523) (lf 11811668016) (lf 7449960523) (lf 7449960523)) (lf 3359035))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 13745036271623) (lf 13745036271623)) (node (lf 130853696258214) (lf 9372080983420424912926) (lf 130853696258214) (lf 130853696258214)) (node (lf 729159) (lf 91268860657676) (lf 729159) (lf 729159)) (lf 9445818464107210014896)) (node (node (lf 44533509398537) (lf 102258473893904) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228276263) (lf 9372080998813587701818) (lf 4228276263) (lf 4228276263)) (node (lf 8389369885) (lf 9002803822876323872788) (lf 8389369885) (lf 8389369885)) (lf 1711436585663037532)) (node (node (lf 10671579275) (lf 17046683664) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 950356288330924052) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 101166076067876) (lf 15638241445) (lf 15638241445)) (lf 3326223)) (node (node (lf 57728185999399) (lf 954855485616750620) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906414733) (lf 140753864646772) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314408036) (lf 1153035865627951152) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 954873077803057180) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 1153011673687425032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 130854232637496) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 1597468) (lf 1006739467) (lf 1006739467)) (node (lf 131954281685160) (lf 113260972589096) (lf 131954281685160) (lf 131954281685160)) (node (lf 2023575) (lf 107761535320076) (lf 2023575) (lf 2023575)) (lf 13724904574675183108148)) (node (node (lf 46731190542357) (lf 10603446288) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 139650862661696) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315920) (lf 792723705108496420) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358985967)) (node (node (lf 999887088878043286) (lf 927840484519739416) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13893165191) (lf 1044957720103157796) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1153022670817132582) (lf 16040911015) (lf 16040911015)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 16912449564) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 107761266884616) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 129757942218856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944059559947) (lf 12483584058) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864371) (lf 7600959377255090946100) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 9002803819577788989454) (lf 761883) (lf 761883)) (lf 974963)) (node (node (lf 116560313360516) (lf 1135006070465789968) (lf 116560313360516) (lf 116560313360516)) (node (lf 8523358271) (lf 123159530176596) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 13959954512) (lf 1990885) (lf 1990885)) (lf 141304224555201)) (node (node (lf 1368227) (lf 1144019866924613656) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 1044957720908464176) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 114360618450986) (lf 132506789388457) (lf 132506789388457)) (lf 3391789))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 1351139265060618252) (lf 109961766567966) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 64327135043605) (lf 81373255860236) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 8781713142954398154832) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13892706439) (lf 16912449571) (lf 13892706439) (lf 13892706439)) (node (lf 101716973625493) (lf 9298059835337991585850) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 91269397528596) (lf 2056403) (lf 2056403)) (lf 17114816755)) (node (node (lf 84628054252196339615170568) (lf 13422362640) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 141300197630113) (lf 1004399483054063624) (lf 141300197630113) (lf 141300197630113)) (node (lf 7852597349) (lf 93469494558756) (lf 7852597349) (lf 7852597349)) (lf 3178761)) (node (node (lf 127004935774343) (lf 16912449560) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906513099) (lf 15571083368) (lf 15906513099) (lf 15906513099)) (node (lf 15906726091) (lf 129754184122416) (lf 15906726091) (lf 15906726091)) (lf 3522875))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853293572238) (lf 98967321215016) (lf 130853293572238) (lf 130853293572238)) (node (lf 974919) (lf 93467883945996) (lf 974919) (lf 974919)) (lf 1990771)) (node (node (lf 1204243) (lf 116553869885456) (lf 1204243) (lf 1204243)) (node (lf 11437512781245633052694) (lf 8855337980866691924032) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1810645) (lf 9002812830075578630164) (lf 1810645) (lf 1810645)) (lf 141304224719085)) (node (node (lf 837756402512576650) (lf 109955994845208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14295834821) (lf 122606553661476) (lf 14295834821) (lf 14295834821)) (node (lf 16443547845) (lf 11006361636) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 57727649128485) (lf 1134999473395925020) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062963874826322060) (lf 1152998479547695112) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 139104396091621) (lf 1153049059767681072) (lf 139104396091621) (lf 139104396091621)) (lf 3457353))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 1135006070465789980) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028331806735) (lf 7674512142180183867400) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 9002839868166017318962) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 1335312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362477585) (lf 7379562412976084877352) (lf 4362477585) (lf 4362477585)) (node (lf 1827033) (lf 7674638245168773726220) (lf 1827033) (lf 1827033)) (lf 16577880243)) (node (node (lf 12013707411) (lf 86863432089616) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 113262583201856) (lf 3825639449) (lf 3825639449)) (node (lf 1040479) (lf 9932619796) (lf 1040479) (lf 1040479)) (lf 1153060609606975708)) (node (node (lf 10478164980977407000588) (lf 837756396002066456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369674949) (lf 1728672) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 130852890460196) (lf 7449944167) (lf 7449944167)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 954876376337989660) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434569) (lf 1153012773199069192) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 15838576702) (lf 17114734831) (lf 17114734831))) (node (node (lf 80396297311661228071944203) (lf 837761900606865448) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 133603213615283) (lf 9371954888128416448552) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973385241) (lf 134149814779916) (lf 5973385241) (lf 5973385241)) (lf 139104664461525)) (node (node (lf 83417800140907063963435012) (lf 927833887449874448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260109995) (lf 131954818023496) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005191888) (lf 11141382182) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1153061709118554334)) (node (node (lf 12886220958) (lf 1144013269854748696) (lf 12886220958) (lf 12886220958)) (node (lf 57729796874309) (lf 140752454991910) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 134151559610406) (lf 62129453998121) (lf 62129453998121)) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 8855193846986918133790) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174948553) (lf 1153029265873731592) (lf 16174948553) (lf 16174948553)) (node (lf 62129722499121) (lf 134156257230956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43431850270731) (lf 13087801408) (lf 43431850270731) (lf 43431850270731)) (node (lf 64325255864357) (lf 9298086853637220974644) (lf 64325255864357) (lf 64325255864357)) (node (lf 614427) (lf 8781587005880947834894) (lf 614427) (lf 614427)) (lf 139654554599654)) (node (node (lf 204823) (lf 1144016568389681168) (lf 204823) (lf 204823)) (node (lf 8523341855) (lf 9372081013107238862932) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 2097312) (lf 1892547) (lf 1892547)) (lf 1157564758318907584)) (node (node (lf 99517145063557) (lf 13422362648) (lf 99517145063557) (lf 99517145063557)) (node (lf 7969930299079227113608) (lf 14966734898) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 17181261866) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 16040468647) (lf 123155906297886) (lf 16040468647) (lf 16040468647)) (node (lf 134704470204565) (lf 140748226920460) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 1153055660998295662) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 44531361898509) (lf 17046986878) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098979476296319140) (lf 123157785346106) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956932425629850) (lf 9002776801278559600660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9372081034555501134010)) (node (node (lf 1946378259) (lf 15033171984) (lf 1946378259) (lf 1946378259)) (node (lf 1153027619828400288) (lf 14161117196) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7315693605) (lf 8560081973902582349860) (lf 7315693605) (lf 7315693605)) (lf 3358987)) (node (node (lf 31338833174565) (lf 954849988058529820) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906513093) (lf 16376291444) (lf 15906513093) (lf 15906513093)) (node (lf 16846250155) (lf 1062946276330946608) (lf 16846250155) (lf 16846250155)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 1008908577555300380) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465358) (lf 10738532360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 134152364916786) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 110512261111941) (lf 286744) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695639569) (lf 105564391079976) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728711) (lf 6789203536828359393292) (lf 1728711) (lf 1728711)) (lf 68727329415253)) (node (node (lf 1220629) (lf 113254932381712) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (node (lf 2089183) (lf 130851816718356) (lf 2089183) (lf 2089183)) (lf 2089087)) (node (node (lf 10551960982613777399830) (lf 837761893560287256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 134154579869812) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 93469628776486) (lf 6912794663) (lf 6912794663)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 128105521225897) (lf 1144027563506122780) (lf 128105521225897) (lf 128105521225897)) (node (lf 62127843434513) (lf 8560081958509419560968) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 127556503011396) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 11274838056) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376486105250) (lf 138549740404776) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 15101272277) (lf 6493920524759159963662) (lf 15101272277) (lf 15101272277)) (lf 1135041812513980628)) (node (node (lf 117110136283283) (lf 11274616848) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451504222362) (lf 116562057658446) (lf 137451504222362) (lf 137451504222362)) (node (lf 843877) (lf 1044931881311469616) (lf 843877) (lf 843877)) (lf 141304359002337)) (node (node (lf 123158188531870) (lf 12482723864) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729796874249) (lf 1004403883784994864) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 6789203553321033809962) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 2885984269) (lf 7822257243650597011486) (lf 2885984269) (lf 2885984269)) (node (lf 696403) (lf 6493893502061884063756) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 1062977062656868414) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961593089371192508422) (lf 14228414548) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716797751741530132) (lf 131953475846196) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810643) (lf 140748226986004) (lf 1810643) (lf 1810643)) (lf 8523833459)) (node (node (lf 10671546515) (lf 1080969471201902608) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 9372081019704308629600) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 1071984265401319528) (lf 1925283) (lf 1925283)) (lf 3227907)) (node (node (lf 1026919682362613922) (lf 1008922871206674456) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8560262142083443753096) (lf 140752455139384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 101166881374256) (lf 7449976939) (lf 7449976939)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 16040419471) (lf 9298239963929923944478) (lf 16040419471) (lf 16040419471)) (node (lf 9002984002601856041108) (lf 7231862344203410636812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132506789224625)) (node (node (lf 26939175837705) (lf 86863432056848) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228325427) (lf 9298239979323086733370) (lf 4228325427) (lf 4228325427)) (node (lf 6510321693) (lf 7674638249566820237332) (lf 6510321693) (lf 6510321693)) (lf 1711436586065756252)) (node (node (lf 2080595979) (lf 1135039055815114768) (lf 2080595979) (lf 2080595979)) (node (lf 1630403) (lf 122606285078542) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 97867541135396) (lf 15906709733) (lf 15906709733)) (lf 3162383)) (node (node (lf 26940786663433) (lf 864783491727163420) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513037) (lf 140751649931332) (lf 15906513037) (lf 15906513037)) (node (lf 8389501035) (lf 8560226095687728234544) (lf 8389501035) (lf 8389501035)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 954868679756480540) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813078204559) (lf 6493992579054663139336) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584177088541573198) (lf 114361557975096) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 109962438189190) (lf 116553869975580) (lf 109962438189190) (lf 109962438189190)) (node (lf 16174686377) (lf 8855337967672552390696) (lf 16174686377) (lf 16174686377)) (node (lf 2023647) (lf 828739301411323916) (lf 2023647) (lf 2023647)) (lf 68727329169461)) (node (node (lf 46732801122323) (lf 756691601501437968) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886417576) (lf 123158187999296) (lf 12886417576) (lf 12886417576)) (node (lf 12986944728738600517712) (lf 7674728321559367811092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884494345342271550)) (node (node (lf 88521357615255) (lf 11274616856) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503794375) (lf 1004403882979688484) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 8707655927592038826022) (lf 15638257831) (lf 15638257831)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 1144030862041055260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192721) (lf 8560117987306438590472) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 129756331606096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 13087703092) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 7231916388498450808846) (lf 778333) (lf 778333)) (lf 9298262528114529304756)) (node (node (lf 116560313360530) (lf 1008905279020367888) (lf 116560313360530) (lf 116560313360530)) (node (lf 35738356244511) (lf 138552290541646) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 1044936279357980728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358772929)) (node (node (lf 352291) (lf 954868679756480536) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 950367285326413872) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 9002839863767970807850) (lf 132506789404841) (lf 132506789404841)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 7315267621) (lf 9371783745845017919518) (lf 7315267621) (lf 7315267621)) (node (lf 1990867) (lf 6493920523659648335884) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 1153052359644790852) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671480971) (lf 16107462768) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 9298023806540972556346) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415)) (lf 16980599027)) (node (node (lf 10330428896601853558792) (lf 954873077803057168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288670369) (lf 122606285029384) (lf 106115288670369) (lf 106115288670369)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 10847144904496058220550) (lf 16107044888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1925323) (lf 14966882372) (lf 1925323) (lf 1925323)) (node (lf 7449960491) (lf 107763951239216) (lf 7449960491) (lf 7449960491)) (lf 3391803))) (node (node (node (lf 40134925950983) (lf 3408255) (lf 40134925950983) (lf 40134925950983)) (node (lf 1071953479747289230) (lf 6862999535715749363752) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 974937) (lf 1153012773467504652) (lf 974937) (lf 974937)) (lf 8892402629997261095088)) (node (node (lf 10035389073414974177288) (lf 105557411430416) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437260579666500304918) (lf 7600959383852160712768) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 15101305045) (lf 1153018271562596372) (lf 15101305045) (lf 15101305045)) (lf 141304224768245)) (node (node (lf 12550660251) (lf 92361661317144) (lf 12550660251) (lf 12550660251)) (node (lf 11953940559313576148996) (lf 14161182740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 8560118002699601379364) (lf 16443613413) (lf 16443613413)) (lf 3375377)) (node (node (lf 57727112241161) (lf 1008898681950502940) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 5239505895649074839560) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091627) (lf 8707908134668730171440) (lf 139104396091627) (lf 139104396091627)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1008916274136809500) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 6494001586253917896712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 134152767569976) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2885787659) (lf 10603487262) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9371873823335123632168) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 114358605185036) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13724936101521842143284)) (node (node (lf 46732801155093) (lf 810740295393411088) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 113263120072776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345474209) (lf 828752502127525924) (lf 141302345474209) (lf 141302345474209)) (lf 141304358953199)) (node (node (lf 999887088878043278) (lf 1008905279020367896) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15503777927) (lf 140752454975524) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 11140579366) (lf 16577781927) (lf 16577781927)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 17046683676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101206735) (lf 114358336749576) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913457) (lf 130857453863016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946296333) (lf 12482797626) (lf 1946296333) (lf 1946296333)) (node (lf 29140480991253) (lf 8265042163909842763828) (lf 29140480991253) (lf 29140480991253)) (node (lf 680011) (lf 101164599672846) (lf 680011) (lf 680011)) (lf 1040503)) (node (node (lf 1237015) (lf 1144013269854748688) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 131955623329876) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 15570567272) (lf 1876163) (lf 1876163)) (lf 141303419248833)) (node (node (lf 1400995) (lf 927851479636181016) (lf 1400995) (lf 1400995)) (node (lf 128107668971721) (lf 1098994319367241776) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 127554758180906) (lf 128108474212521) (lf 128108474212521)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 11879669927) (lf 113260301500446) (lf 11879669927) (lf 11879669927)) (node (lf 102762974726248130400632900) (lf 7231790286609372577804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 8781713156148537688168) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892837519) (lf 16912769148) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025317) (lf 113262180548666) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 7674593213570546450452) (lf 1728667) (lf 1728667)) (lf 17114816747)) (node (node (lf 10330573028832560988168) (lf 1080977167783411728) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115221553312) (lf 1004403881100640264) (lf 106115221553312) (lf 106115221553312)) (node (lf 7047258181) (lf 8707628904894762926116) (lf 7047258181) (lf 7047258181)) (lf 3211529)) (node (node (lf 15503515783) (lf 17046683672) (lf 15503515783) (lf 15503515783)) (node (lf 14027415693) (lf 15839420524) (lf 14027415693) (lf 14027415693)) (node (lf 15906726059) (lf 130853695766576) (lf 15906726059) (lf 15906726059)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 9371756729744811786280) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 8707628891700623392780) (lf 581655) (lf 581655)) (lf 7852679219)) (node (node (lf 3422724115) (lf 131948911722512) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544570589206) (lf 109964048269376) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 16980353237) (lf 1153019371074240532) (lf 16980353237) (lf 16980353237)) (lf 141304224719069)) (node (node (lf 1279038238836817932) (lf 113254932381720) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369576645) (lf 122606687879206) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 107763145932836) (lf 16443547813) (lf 16443547813)) (lf 3522833)) (node (node (lf 31338833158153) (lf 837768490630152220) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472298791052) (lf 720654014831771656) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175177957) (lf 8781713125362212110384) (lf 16175177957) (lf 16175177957)) (lf 3359055))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 1144013269854748700) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 1153002877594271752) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574827) (lf 1153022671622438962) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 79791760605869320014209030) (lf 548880) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7583834161) (lf 7822284270745919422504) (lf 7583834161) (lf 7583834161)) (node (lf 1777863) (lf 8707655913298387664908) (lf 1777863) (lf 1777863)) (lf 16846315699)) (node (node (lf 10403111059) (lf 92361661317136) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 9298086860234290741312) (lf 4362543145) (lf 4362543145)) (node (lf 778271) (lf 114359142055956) (lf 778271) (lf 778271)) (lf 1153060609606910172)) (node (node (lf 1279072873654419468) (lf 1080950779503951896) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14295801989) (lf 1826976) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 134151425392676) (lf 7047274535) (lf 7047274535)) (lf 3375385))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 1008919572671741980) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523123217) (lf 93467615510536) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194319) (lf 16375513150) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 900812295390167080) (lf 9597722763) (lf 9597722763)) (node (lf 133602810945683) (lf 131952670539816) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510288969) (lf 17181016076) (lf 6510288969) (lf 6510288969)) (lf 139104664461493)) (node (node (lf 83418980732527781374738436) (lf 954855485616750608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816283967642) (lf 9298239987019668127816) (lf 102816283967642) (lf 102816283967642)) (node (lf 8302034753247350751392) (lf 1044926383753330726) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1153061708850118878)) (node (node (lf 15033704606) (lf 864793387331960856) (lf 15033704606) (lf 15033704606)) (node (lf 44535120437257) (lf 14161362986) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 17181229094) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 3288686629) (lf 92369580261406) (lf 3288686629) (lf 3288686629)) (node (lf 16175079633) (lf 1153049057083326472) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 17181802604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43431850270727) (lf 13423108168) (lf 43431850270727) (lf 43431850270727)) (node (lf 64325255864341) (lf 116560312827956) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007643) (lf 792721505279934484) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 188435) (lf 900825483422728208) (lf 188435) (lf 188435)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 114359947362366) (lf 1892515) (lf 1892515)) (lf 1157563658807279808)) (node (node (lf 125906229469349) (lf 1080977167783411736) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560226109437932765320) (lf 14161477688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 6789203556619568693296) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 16040468623) (lf 9298167906335885885470) (lf 16040468623) (lf 16040468623)) (node (lf 9003002018649834406084) (lf 6272631652368769122316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507057660081)) (node (node (lf 26939175854089) (lf 17046683715) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098979476296319124) (lf 9298167921729048674362) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 6567833605142233874452) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 1946378251) (lf 1135030259721961488) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 14966423564) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8707655926492527198244) (lf 7852564549) (lf 7852564549)) (lf 3178765)) (node (node (lf 22542605918217) (lf 1080950779503951900) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027366541) (lf 16376389748) (lf 14027366541) (lf 14027366541)) (node (lf 15772246187) (lf 1071953475719905328) (lf 15772246187) (lf 15772246187)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 12482723868) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 1044923083607834632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 17181327410) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 92368171745412) (lf 1335320) (lf 92368171745412) (lf 92368171745412)) (node (lf 62126769446929) (lf 7600959370658021179432) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023635) (lf 97865930522636) (lf 2023635) (lf 2023635)) (lf 68727329415221)) (node (node (lf 15944596496403) (lf 123151744991248) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288703145) (lf 9298113881832055013440) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826975) (lf 134150351650836) (lf 1826975) (lf 1826975)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777399822) (lf 864783491727163416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 17181696160) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 6789194543922755797030) (lf 16040927463) (lf 16040927463)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 1080980466318344220) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192777) (lf 1153018270757289992) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 129755526299716) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 13087604776) (lf 10403045515) (lf 10403045515)) (node (lf 1089970077883973778) (lf 139649252048936) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564368585) (lf 792721504877281294) (lf 14564368585) (lf 14564368585)) (lf 1135041812513980596)) (node (node (lf 117110136283269) (lf 1134999473395925008) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126002723126591642) (lf 9371900865823608832078) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 11946688562) (lf 876645) (lf 876645)) (lf 141304359002305)) (node (node (lf 15033958561) (lf 1135009369000722456) (lf 15033958561) (lf 15033958561)) (node (lf 99135164195684672269221896) (lf 11811840048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960348811304) (lf 97867943788586) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 7315218469) (lf 8264979101420431556638) (lf 7315218469) (lf 7315218469)) (node (lf 942163) (lf 78074720927756) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 1071984262045827134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593097067841052682) (lf 14228676692) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 6567779561946705330196) (lf 1810635) (lf 1810635)) (lf 8523833451)) (node (node (lf 10671546503) (lf 12885426192) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 138554572243056) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 6494001601647080685604) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 1026913085091496068) (lf 1080980466318344216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1728574) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 8560118009296671146032) (lf 7315742795) (lf 7315742795)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040386703) (lf 138549069316126) (lf 16040386703) (lf 16040386703)) (node (lf 9003002017000365523092) (lf 8707601870102859120652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303419117745)) (node (node (lf 44531361882121) (lf 92361661284368) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825623079) (lf 138550948364346) (lf 3825623079) (lf 3825623079)) (node (lf 8389369941) (lf 8560081965106489327636) (lf 8389369941) (lf 8389369941)) (lf 1711436586065690716)) (node (node (lf 3959676955) (lf 1144046255204073488) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 14161133582) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9002812838871671652388) (lf 16443580645) (lf 16443580645)) (lf 3211535)) (node (node (lf 57727649128487) (lf 900812289282998300) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611397) (lf 140751650029648) (lf 15906611397) (lf 15906611397)) (node (lf 8389533805) (lf 8707800048277673082928) (lf 8389533805) (lf 8389533805)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 12885426204) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125297862) (lf 90169080578056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584177088541540430) (lf 127555697705016) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 109962438189188) (lf 116553870237724) (lf 109962438189188) (lf 109962438189188)) (node (lf 16174817457) (lf 109962437656616) (lf 16174817457) (lf 16174817457)) (node (lf 2023623) (lf 9002839847275296391180) (lf 2023623) (lf 2023623)) (lf 64328208916533)) (node (node (lf 15944596496389) (lf 864777994168942608) (lf 15944596496389) (lf 15944596496389)) (node (lf 105565532881064) (lf 131954281152576) (lf 105565532881064) (lf 105565532881064)) (node (lf 1585320401457348696) (lf 8560226080294565445652) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 115457101795695841518534718)) (node (node (lf 88521357615247) (lf 864790088797028376) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512007) (lf 14161313828) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 101166210285606) (lf 16577847527) (lf 16577847527)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123400) (lf 15033171996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12396716465226540187664) (lf 1153022668803866632) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856946257) (lf 130855843250256) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7453250302387237781643) (lf 864793393975787578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 8265006135112823734324) (lf 31339638579237) (lf 31339638579237)) (node (lf 761931) (lf 7674638246268285353998) (lf 761931) (lf 761931)) (lf 1135041811574325428)) (node (node (lf 954862087049461892) (lf 1080962874132037648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 139651802185806) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 1310782) (lf 1892581) (lf 1892581)) (lf 141304224686305)) (node (node (lf 417827) (lf 1008911876090232856) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 1004410480854859824) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 11409014826) (lf 128108608430249) (lf 128108608430249)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 7315267597) (lf 105563719991326) (lf 7315267597) (lf 7315267597)) (node (lf 1728659) (lf 6567707499954620760076) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 8707908152260916215888) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13892706443) (lf 16107724912) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573477) (lf 9371810782835944980538) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826971) (lf 9002749779680795328532) (lf 1826971) (lf 1826971)) (lf 16980599019)) (node (node (lf 10330573011789929414664) (lf 1008916274136809488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197695665) (lf 1004392885984198664) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1153012775078117412) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 11342766215) (lf 1135039055815114776) (lf 11342766215) (lf 11342766215)) (node (lf 1663115) (lf 14966980688) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 114361021104176) (lf 16040960235) (lf 16040960235)) (lf 3440955))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (node (lf 130853696258190) (lf 7379508369780556333096) (lf 130853696258190) (lf 130853696258190)) (node (lf 729111) (lf 6494019602851450667020) (lf 729111) (lf 729111)) (lf 9445818464107209818288)) (node (node (lf 10035389090457605750796) (lf 109955994812432) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11437512784544570687526) (lf 7822320312737077985344) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1843421) (lf 6789203541226405904404) (lf 1843421) (lf 1843421)) (lf 141304224768237)) (node (node (lf 12550627475) (lf 98959536390168) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 14966489108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 9002839860469435924516) (lf 15906676933) (lf 15906676933)) (lf 3408145)) (node (node (lf 31339370061861) (lf 1080956277062172700) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472298791108) (lf 6493884492663606050824) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175177963) (lf 8781695110963702595632) (lf 16175177963) (lf 16175177963)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 101716705222821) (lf 13422362652) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092016033906830) (lf 6789149491433807593480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 17181376568) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5033271307) (lf 10940039198) (lf 5033271307) (lf 5033271307)) (node (lf 3959857203) (lf 116559507521576) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 127552744914956) (lf 1777753) (lf 1777753)) (lf 139104664576213)) (node (node (lf 29139004465157) (lf 837761893560287248) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751532957843482) (lf 9371873840927309676616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622460577) (lf 11007164452) (lf 123709622460577) (lf 123709622460577)) (lf 140204578889967)) (node (node (lf 999887088878010510) (lf 1080962874132037656) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8486430125394151096454) (lf 1004399485067329574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 12550758539) (lf 6641584558137745408030) (lf 12550758539) (lf 12550758539)) (node (lf 16174948559) (lf 127552476479496) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 134155988795496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887580933094851559428) (lf 13087752250) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987412517) (lf 109963242962996) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007699) (lf 114358739402766) (lf 1007699) (lf 1007699)) (lf 974951)) (node (node (lf 1677910035) (lf 900822184887795728) (lf 1677910035) (lf 1677910035)) (node (lf 4228341791) (lf 9372026969911710318676) (lf 4228341791) (lf 4228341791)) (node (lf 1876131) (lf 15839002732) (lf 1876131) (lf 1876131)) (lf 1157564759124345056)) (node (node (lf 1466531) (lf 954873077803057176) (lf 1466531) (lf 1466531)) (node (lf 119311039013001) (lf 140751649767472) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 129753781469226) (lf 132506789159081) (lf 132506789159081)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 11879669903) (lf 8855392005370522796062) (lf 11879669903) (lf 11879669903)) (node (lf 102762089264516544363790356) (lf 9002677717688710758412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 1153052362060709992) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394254614662) (lf 16912449603) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702591025301) (lf 9298086856935755857978) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 6567806583544469602324) (lf 2056395) (lf 2056395)) (lf 17114816699)) (node (node (lf 10330573028832560971784) (lf 13825064976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441873584) (lf 14161084424) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258149) (lf 6789194542823244169252) (lf 7047258149) (lf 7047258149)) (lf 3227913)) (node (node (lf 1035920284480454790) (lf 756691601501437980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906463941) (lf 15839518828) (lf 15906463941) (lf 15906463941)) (node (lf 16846282987) (lf 134152230699056) (lf 16846282987) (lf 16846282987)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 1597475) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362477609) (lf 7379535391378320605224) (lf 4362477609) (lf 4362477609)) (node (lf 974871) (lf 6789194529629104635916) (lf 974871) (lf 974871)) (lf 16577896691)) (node (node (lf 82814444134824463330082835) (lf 196624) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 9298059838636526469184) (lf 1515577) (lf 1515577)) (node (lf 2072797) (lf 101165002326036) (lf 2072797) (lf 2072797)) (lf 141304224653533)) (node (node (lf 10478164980977407000588) (lf 116553869918232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495621) (lf 122606956314666) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 114360215797796) (lf 15369543845) (lf 15369543845)) (lf 3358995)) (node (node (lf 57728185999397) (lf 864790088797028380) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970471896088716) (lf 6493893499862860808200) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980517101) (lf 9003074054247129382960) (lf 16980517101) (lf 16980517101)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p31809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5e43987ca9fab18a47e84fd3871e205e439881709013f4636086c30aa93f3e2638f488893142422484b10a491fa63f587e89f9b21e4400c85310013f2e36987229f9301ec0ae4fc78d5213f43824fc5851e0d4a7e1c11b02b13e7e28383451f3d3f06199834c9f7b1cec7de4fbf8e5a3ef627c85288a27129c21785129f7711542724fb98b2a17127dbc07b18793ed636a87049f6713dc22385249f6304640c04faf80f6055a7d6c57303993e7e3648f9f1cd93eae25384310a293a0624a849b1d013da643988711e993d1e2768f468f371f7c3f38873105a1e6c4158f6903193c2e2288f0a9f533d1c0a0882f031a1e963f587a49f4f0be43e7c85d0f9d3e9627684a91e8e05647d1c8271f4321743c54f9f9d1a3d22432c86710ca1bba7cec6d11e853e6e27c8f998db21c127cbc7df0fce21cc416879b1056063425d85169e870cec7a18f4c9e473c8c4384f958fbe0d2a7c9c50f1d013de619d850509da3de27c8c50d0336138c3914f8f8dba1b6c2aa4f8d88aa1b6c3444f8b8ada17127c4c8730f3639d27c3c50d0dbe1ca2235c45109f611aa7c2c45108d53e0e1bd84669f0315b43014f7f88a2119a7bec82d10553dee08282aa9ef312a47ad85169eef05140ac4f7582d206027b9c1811ee33ca43c44f1d82c6050478e818c9d233a440ac4f3d82823cf204bc50d0c4a1c9a04ac0950016025a7b7c4f90e093db63cd88731ed71f7c1a74efb8b1e15b477d4f6988ee145a7b3c6290c561552796c44d1e593d962b786b49ec71b2c376461d853e382230cc6190c3a15527b0c5011ce6208c439879b1cd93d7e18282f89e5f141428b882310e61e6c4388f2e9ebb0a7c4024f31894a11347984f5b869a20ac41687e69eb3208c7abc87310e13d56070817e9ea71b647a8c4ff0bfe1c1a7a7c6c91e9b141435e833b0e213d2e0ba850f1d020cac0a682ae9e93141435e83450e213d1e25485169e8b1c447a1c87110e61f7c1a64f4182de1b2c2838149053e0cfc18e87d510ce1e740c64f358d7a0cec79a4f3f90ce219279ec507066a05bc0c64f3b90d220442304f398dda3cde7538e729023217440845b1889a128423085b11ce53cd628286c91e421c44799c86510ce21d2798c46102b2203e40788670f113cbe0c6847f0e213cb6230881110ba1e540c04f2b8dda145c753cea710c91e8e41687a29e53219c3c94f27867239d41a68f258f363c8e43987de9e431b243764f1f82c639d478ec1811e371e6c43987909da7142476947af89f60dec234459f81061ebc42f875a8b3b167c2ce849c9df306ec2cf8ef88f1b20b43c64f198b2a3bf278bc56f0b853c562ee80ab04893c4e05984e49e2319842b68595042e170a786c1bf1e193c3e2bd86ae9e1b041416c8edc9e1713d4235437986ce0de21f0c3e109c91fd641087f48f4f3ba43d34f0987c60fd42724f07872a0f2a782c1051e07011c0984f01872e009a77fc36708b60dda733c1bf1ccd3bf62b685c29df7193c2e24ef980da077a77bc7bf107b216c41e4ef58bae180a0bbc17902ee009a3b4c8610ed11d263a480089de705dc195474b8e960022778c5790c053bbe31e85a89dcf3b9c1484eed86ce159c22d83789dd712bc235485987de0f7c272478f82ba1d663ac878e8e17137c1fe47038e061344385406980d212723a8c7f31092216234dc7f30ea2216434d4ed783723b5a76ac1b91da93ba642f87ae906f06e4028857f03a11ece2c785c28e9f1d3c3d947558a6a1d5441b45db8bb2176c2724ee78f5e217c3de4ee58d061aba771c1b90d0615f40e9800f055d1ee643087b89dc3199430147c386d601442bf838a880321843e143fb8802133c1fd4edf8ed61fc642d87f09dbb1a0c1584edb837201442bf81ce9db3179c05a82449daf15f434182b1001e074a76ac2ab055a003c29d81d29da713d425685269da306d402c81d49d9f1dd4766c8730f353b2e2c785c09d9315c42e04ec78aee1c02762c6831d870b5c3594e639272258434a89709cc3398c7304ec19272268403d8abe9ccb015c2c381d49cc7398c31a8e649d7f08dc11885730b813af605a84e49d771a0c2b786ac8b97172c52d47fb90a61fea2e5ca470b4a29aa2e4c5cb0a6e172275cc50908a212b424e4eb783de078c60c4eb58a1210f41e984189d47142c7514eb381560302758c5df0c613abe37186e10aa9178674481a1079b05cc01343c7879a121c1e345df8bc2177c27245b1904a16be433880e8a5b16c429685ae9d5b204442e87949d5713b40bf85151d531e4c753c8671049200e1ec841e8eaf1d5c401447988fe11e43884ea58a160e4c1e9843b08313a8e1c9841c9d430e4c284844108313a7e36f87249d3b142422184f70a493a6e36c87089d330f4c1fb4e9784da0cb274acc1d185207cc6164e9382ba3a463cd88730f0d3a3e3888e8d8f4620b443d480582d20c72194c7ef10c22012193c32909c60c9a745c5850baa184a744c14d02e20682743c56f0b813a162fc8e838c02155273ac50702c639d2740c175033539fe1808333053e0be273ec145023a056a73dc29f059939e61b3842f06e939de45a88b30aa939d619c8e6c896b18ec31b8e3a88e3113423884b508c139ce28084a109d2145a737ce6f1ce30c241828ab89cdf26e418089a09cdb05240c64e6b8952144a734c0a9015a1392733c105055d) (ReplayFast.packedGroup 6 0x682848c5750c05423e43d87a30321416e833837b20b542360a081630315422e313841aa11313b428b8163210f208c766818aa10b3c6c0c54f599eb2145a841c5af104a145a42ac45f0b5e209428a4757881219243ab8854a1030534013507f8d921c4283ec4e1083d41ee80686eca0f31aa4237507787a6105a35bc60501860e3c20746b18d6e14ec3585075829a042a839c753103141c62df83c6a0df05147e1506389e63d8a407c80f02ad1e063a48780a0c3178c1224f979f2e05727d8c0510afe074a7cbcfa11f2d3eae36987229f4b16d411a4f97904e146a79cc6d30e413c7679488409d6f13b48354eab87b6139273ec39307853996086846a90e70c2c830486780820114234486180c6127242fc4f50a49217635e870e90b7140c831485389d63ce2425c5011f4921262808f96908b141c78e479b8a021e6a2f0c50f0bc1210e2808eaa8b6313a42d8484189e63ec241ac4a51cf920ce2808faa90631cbc1b1482d8ac60de2410c1ed1d6d1fae0fa8e64831f141c0c7451b8a02146a150c1b7054107560d981d4847b06d411e437586ce0dd21bbc36706ed102e281840a88c31134230445d889a117228cc5010a311c4628287108327141c0c9418b8a0e062a0c8c50703211c4e28287128e1f141438747178a0a1c5a207c503081d10262818408881b140c20641c38362070a3edc7eb0fb5132641684c88e9b20b43a64797905a1e5a004c85b00111d7e42d875e8eff21843bf474b90c21d2a3f7c8610fdd1e0e43087828f5321843d4481f90c2210a3bdc8530ef51d9642e87648f8f21743e347bb90ce1eea07fc87301fd029643980a48fa721cc3e947dd8fba212a40ec7dd1081202e3ee880a8fef1f743fb4809904220223b8c8210ee11d8641087608f0b21243c2453590be14d23a4c85f0e91206e42f88448edb217c3b64535906214d240cc8350a691dfe41985348993207c2644481903a12023b2c81909011d3640d848081ff1dfc07f40a58eca0292004c74d00113fc6368816f1fe1144e2808512a0db05240c6c507031941ae25485158a021452834c01d0561419e25784fb1f051c562828714870313f41c04f7b837e3dea7dfc50d1f7d3ef62848fbc9ddb00ec7764ec58afa3b1276ec1bf1db93b5e16b8ed69dc70b5c7714e9f8a1a3a7a401c50b1005074e0dc81d283a306e40e8438b86d60e2a344c4550d11042e22b810a839b06e40e641cf8372073a0e5c1b90395077e0dd81de8a57142429545298a1214a2293c5090a4d1496284852488df1144237446988a211a2236c45108d910662858418873f0db41cf4245837a091220dc50b0835105e2858416883b142c20e441f8a16107a394c50d0e511c8628687208e4b143439242b1837e0ac2159c1bf05650abe0df82ae855706fc15542ad837e0ab20cfc50f033d066e287819a833b143c0ce47238a1a1c8a393c50d0e4d415625890549f1b1b047c64f15837a3c5276cc1bd1db13a762588e9c9d13143c7445065801a037a0d0c50f0341418e0c584c5081541860a28e6b895214040ae8fa31cd5417e1e983fc8f1f1e3c417505d807e023a82dc6fb07f50e0622886a5070117d62fa8fd0a0b30b1c1648d72a0af01c41b883c4977b116c5de4f3b8d2a3cea82ac50909ee110c29344678a020c2c233505389e63dd2796c6951e593e7e0b18f9e9e7711342798f3aa0a3204c4364fb38a123eca827c1630301413636484f30dd93cae2808f2a9e771bb40908f3aa097143436f87229e8f14047a350498c4a3e1a796c4f31e59145e2808516a08f3dcc0aa504587a613dc21e83f6a087141c0a0818ca08313c408d8f74a07f108c8104fad83723eb2791c10d1f090d2e791834aa07b1b5c36a8554a077134c27187088ff321743fc50399f46055281bc82f1eea1e663f58798a01f13e4807503582c639b2801c6d3200521c6439850510e21c42800c50d200140ce2808f47104621cc438902d8da214141a0902ca06313b4368816906863cbe797902f88ee11d4747502d8d7a1c427ffc6d106823d7222fc44d08bd1e2e7ff878aa05713c4814c11b1e613c962838f24a04f3ca43f050258bae3f42811c4f11ff140861c783b0a03f0ce480b501d83720b9280dc12103014046172901105cd3cb60908f2c8ea700244108752a0331b64801501789da058c7d4c5071f5140560a081589f133e244114e6d8a0e0d1473650138412306a3c9c82510ce1e4c0c15011809a073a7ffc85d1ffd204e41688128efb1fac3be47fd90e61ff20afc03f018105560af847702a9403e39b8448a0071434801500d898e12e40c0500b85f20b040c0500982b2401e7d087e29f0711447c147af88a21eba802c04b0181400e39590018c4a1c92428c85310a1119e0a28fa487030e042334fff8fc60d4a775c45109fa1aa477547cb8f9621cc7ca4fc3894a3f0a74acd9304123a527fec4ff0e0d20ae415882d0fce0d4a145c28b06a53fee27f87089ff3046c0c04ff79e7e1f827fac4f302323ec47f9cf7102b13fc61a18e8f8a0a3a3a7a2c5051e893fbe097812d004d3fb60b48fb09fd713f43844fe98e723f9e14b835e9fcb0f4c2724fe38c4a1d1a7f0c797105a21b27efc4f1023605047984e8f9d1e06327e5c50d0e5e3f2a7eec4d109a60caa792c18d1e4a0d427edcf23069d3f6617c831d0f9b1f343eac8670fa9)) (q (ReplayFast.packedGroup 6 0x28ec51c84a5023a1af434a90c70d9213bc679880d10223d5c434870f0c721ba20adc30f232e027c17f82f51462280c0a2815b0d161a5451d84f91f32459c5078a1f19960a7c51e86bd06820be43e8878d106a01ec489415b922605145188a03023a129422685d3143e01ec0ad87870f121d643fe85af08e2118427384b70a56108421e8a29071e120420586bd019213222e9ca31140604743e344c9947a1e8c4f442f5861e465c04f82f50de22b1a1b9c16302fe1e443ca8ecd1f42062c073815485eb0c3c8cb82f5013d0b3635e82cc85ef1af40a29193030a2944166c29f0f99061608d84a50277058c748409f93a226844c0809f030a04ec34586951f36276a09dc981030a26844e8812109e2223c44982cd09f23ef488b848b093e27747c9846102762622166c9811342274409086be830b26844e881210e76051e35880a393b61a54687409f9342048417f89ad013e1cd439d8fa713ba1a548b6409f935a0a7c0b4812109e21134446889105fe028c34586950d221a5c4ed84f91f7a459c24f89c51996277428286bd1ffe1b441a087db0fae1f64264887d102a1f3c3cb871708be0bdc17c81850b16174c1b981470296027c83940a3935a0a7c09084f1059a1f143e487d310263ffc23089dd093e1e8c7de80a29d273ffc3ea88752059333639a87a299971b4c38247c7a2ce139c79847a38f4614a4244848b1f211e8e26984d121961c8a378c11919991afe3588cca8d77140c7e945cf89ee45aa17ac11b19990b2e27881452051064e1c69056824729244d0917f1d823a4c86e40a3889a45fc448888d135a26244ed829f02de0cfc28384ef0d2a1b2c18e87d70fb21f4c3e387cf0f4613244318e7b05960bd417c81930de2048c08a86bb0d7e028c02c85650b9d465e1878134a32b091413686dd0e51464e1a0834514a146368c69195232636a28cac24704a631ea8c9c24d190146366b0918d1ab5464612382551b7d463e1278ddaa31b0924635518b820205428a6d14d0b82150c3595189809a461e2be81d2a30b11140484e9182823a44821518380f639aa8c0c4b90a2d45fe0a4814513110ece1de83b3093945f62c985910939270625084a5094627028bdc9d109522cea8bcc62d083545362b7914ca2ef392c70782bf1b1145d62bc81d2a2e345cc8b88345131245bc530517396a60d14537415982b23e8c28b5051a0a23c828b8cad1168627748b7c4ef227d3e9e5678fa713b545b673d902d1eae1f128b5c4470a5545a63c68158a2cf12c42944fa796a62bbc8168341028a0a7c35e8fa710ed1f367ff87cd05f141be83789a0a2cb05a42798182a2c710d428c504f89da413a7fac3051fe9458608c884a8beb1c8c39286c10bea18648afc6a70e0545760b48182a273046489c50b1a01e13e422385ff21623d428accf7302ad04ee8ac880c826b04ec0078134a2b7046c42551599d9a40d28abc0dd1d4944fe0a28695227d455617f9153828a212a891c60f1031445e36991171f313d560068090901f05040b184a5023613c44078461101a205476687991eaa062a304d1230f21181e26381650c0e18243874607898e059c38787530c0d454602480c0a29f02c4013514d8ada1c0a8a5c3d32293037420f46078c0e20628a3c5350fd945162ee8ef0a287414c8a0cea91e8d42de85b840ea27f0c14798513d899e149289dcfa102ad44e61828158a26f3f3c4115135887e106a899c36f09c944c61878236a25f1ccc896c6251d3d44ae2748514a2533a3438a512784ca0d7a892c62f0e4d448e76690dca243126c0d0506d867e05bc4118ecd20d9447e0b783430da23cba88ec579223701240e951198116023401345bd8b6e16f42aa51178e0e15d47e590250e4944562ba86b2a22720643fa8374a22316f41be83c2a21f1b7c195510d84820cb2885c0c903154426149835ea1a305bc8685107839e1654882c00b03bd21ce03c8872a2071fdc3d6510182c6063287fc39f093943f60908d109fe305247f850fb8d2a048468750dfa1be062a87cc39b01b63ad2832c00b20c943de2b78e8721eb150c35750f39efa145a878c6810d5d43be05380c087270e4c20b507b9e523cfc83d50ed9efa14622fac5fb0be943ae27083fca107420c23050e9871615dc1fe50e78342439606a80d9004d422e21f83d32115216e1c7885a9d3310fc74c50e381ba068242ec60b10b93aee1718ebb05d543864008828a1bf11f420550dd867e05bc83650db8c16103c206847d098a062a86ccf570ffa1b24305870f08f6103a86bc0610465435624b841e9cfb0dec73e50d38c0a1c3a868c34320851d3628281450d7a1d3443d870ea19f0f4c3138416a19b10247e6870e8fff3e843ff50cb8936066a407c80f08c143263fc83ae8b9f173c83950c789de047434a8460a18b11f40ae50c389be0ffa860c045012142fe05c83fea17b0174048485b8192216a85dc0912173005c09850b790021e8285ad03d09c942ce022803f07f542c626f83fd07ee012c1c550af87ee42b60539004a157011c06050a987aa1552853c4c30e1d42962638710a14708fc1964fcf9d9a3d5c7e78e6c90bf12b442f50a182ea068284fc0410121427600e8130a13700fc1fc508f8a861ab23ffc79f0ffe216a7a4c345211e3d2284cc01501213c8e3458f22a12f0f5c1fc50958b521dfc41d50938916) (ReplayFast.packedGroup 6 0x449e39786d31ff9367618791269b1b36746c651c3861e44228d9c2f3236547063278efca36f06f42f191b70489006600c801b1fa146fe2bc916d039d46f66e98d7b04aa38928ddc043237315e40e74c5d807200f401a8c5c9b3b0c6c6ce51b780423f428dac299013e0d7a8d9c72f1c5146c618d8dc4a35f1df441751ad887a14928d5cca7235309346e251a785e6354a8d2c57d039946866bf8c9d04a6375a6b5c2591ab5056e14e8d6b23420a7c45d88bf09fe056a8d1c0490395409604f831282b73f2c244872f0da61c940ad87071d8e40926b5cfcb0e5e1b4c39283271fba06f42f18d6b02b5468614e872f116a22cc8d08fdd222d4686501872f0da61c94559919f04c224e405e91a118f60c6c64c51a19f96123c24486d30e5e143427f8cf702b5467e1af919d82460c4a8cdca0f017a250a701cab3067e29226b7c11b158d35ae24486d309fa3b1c6b74c8d848e092c1248d6b1c06447464651939cd242aa763c4fd0d4a3b1c7bf4d6fa32600846b7519389fa1b4c7e886a523261c028ccc1f51a9d465e501829f141d460e11081ca8f1b1e3452440a3828a12a40515029803a04e26b7c48922da460c7e8801b205133de7348d130181333e67b91971ade0b1c6675197858a0b0c67d4cf79c0a33dc1648d6aa32712247ea8f7f0aee460e01180251fa145c62bc81cca2df011c09c516d8022004c7e8516b89ea12b42944187817a25020bec17d0976061a8aac175064e097c0ce50298262009c1b5846882470c3c09189a09cd713f42fd86a50e01216e39287270d863e3a425c48b1efd048e0a281232052027c18782ff140624e4276884b10b6043473e8e6aa27f06ec0dc8234a25301342375115809a014423451038a7e00442a881310d5e3e12865d1370a2d42060d981b705f539f63d78ec09cdb13ac28a485b884210d4218842b159a2afc56185bf095e39f23cfc10d0f5d048e04f830f05fe42041ac81a310be10844d08a03149205140b18e9d127229244d08abf1d8212ac0ae81230f0e2acc76687fd1cda216c56890cb1585141e3d088010f3e141c064838f0eca12f420550cb8c5e3a7a841c4c30811420604f84ad09ea14a439e87351f7a0c3c17f89a1159e2b4456681450d7a42042559055157d42063648ed31342415421e8ec11586057430587871eae1c3a7ffc4ad09ea3fcc3418e671ffd41d67cf8982a0df1a0c82bc5750d5d411e25684f51fab3dfc7ea8f84a0530c3c564500b82ea069a7ffc6af0af611a27f9cf851efe04147eac04f02613f4e19f8d369f4f0d1489490349f2307642d04f738f5e112a7a8ce891ea206842f084e1073610627a8c499029e10641ecc3d9004d3cc620e841b1d23126427081a08f5f12bc3d74e838a821702689c047009611a2665c56d04690f363e3819f033a053c1e648699fa21c9a41acf8f10631c8c40acfd50e49204e2189182814b12a428b409f814a0c3c04f89a08fb7137c1fb47cf82ea0caa04fc09f014a0c3c3e78ac88faf05d40ce47d1891612641e447cf814a0c3c0a28ac705fe456c50147cd801e0aba3accd2f19920af468f42f58e723d420acc26d034102960528a310eb2029417a81588f8f05c40a6819a82b3260427484a105fe05623e2c4e9210505660a281588f471af417c478d853e29423acc0a5013e28da378d10306e91a5e0b8907487a3091c6e44147829a3e4a052c0a50d2e0bd40c49197061e0bfc8bf83d11096051a1e8c69705ea45541e880a5031245fc34b84ed05ea0bfc4e884a10de22774149883087a302940c4917f0d2e13b417a830f05fe0d641e889d109421bc44ee84ff02b51bc60b186bd068a40d43ce879f1e5216bc3e7900b08c11a5e17a80a502c6062404f89d3167645fc27884a51ee644e2264c5d71d05029605283d185ea027c17f814507a20d644258145167613c47e1913f09921e245a4868b1e523fb4572860789fe3e621e8d19705ea3322052c0a5131103fe1a089dc814b07841879197013e274c05282f51a2102964e884a10a0213c4226888f1126223444882f505fe0d640a3872f0e7227744ea86bd0a2e208c4128fd70fa63d5c2d78fff08c226b434886971f2605d436c813d029e05340ce832b065a205c061829d047602c417d80270b1a016c01481d50c0e03743d880ff11fe27243a580bd07a202920a3c9d105ea051a374c5ab01061afe3b0883e8ba720947a34481828a4582051c11909da3fcc7f6409fa32e0c3c17f809f06aa0d6405143738db20caa17bc4df0e490b3630587148147068c05189a1158e280c8378a4912720514278811b0f0e1e240b18ecd1e52062c0bf80c901ca038c561843d19d9028e0d182f5014613e40ad82cd147a0dcc4f442cd890205142e986d9059a13c47e187891e523fb417b8af0859b2d0c5308ae3068a0b322e9c1450e0a1a2c2648b4306e62982264c4f11e6112064c489dd06e70d14682415b9f961b4c3608705222a1c1a051c2f50d62056c2408373014627421b9d17f09922d04530896109e6058c675904701da0dca264d17f1f8645bc3c38a6f12e23b340b190dd03162bbc0648e9f0c5e2cd2240c2f5146226048b78a3a85eb0bd4518811d13010bd608c812113a1056e8b88d12813f465c187809f02b60d5c39a873b0e7a0bd42408ac702323322240c11b199111c60a7908085eb1ac45188a03147a))) (q (q (ReplayFast.packedGroup 6 0x2e06111921c96ff3adc7548fec96fb093c12c8db319262d86055824496bb13d42344b5788ca0e2a379c28916a91bae37584b90de52d562f7864a955744dc28c4a598972131c7d44a4585d615d43d5c2e30d061ab226ac4d50026296490b8eb316b1135652c8b59242e02ac91187ab16ae4814900826b03ae3c5426a84d706560a9415185dd037a2e0c5be47ab94b2479c5e88b5706be2d5415a8aab16ba29145c99223242e142c28483ed07e62f5c5db856b007a070c3d587f51cf20dd42128a9896bb29648f38b552446485c5ab835f1556124c242865d0cc62ee45dd83f307862d845db4aaba42e488c5e88aab0cba198c5eb83f317b6124c24283c316c22f52555d223242e29145ae8be323e22f6c3238aaa96c30e9454b4b5da446485c522863f15570fb45eb4a458a1a143c522834515552d665d98b9917512d5e5f591e706b22e1a5aad1e714b22d545c88b5d16b12d565b08a5916fe479c5ab835916a92dee168832a96c329645bf8b6096ab2dec5aa8b8096c32e745b081f917812dfe8f38b7f14b22d765c5835916ba2f025c1ca5909ae135401f91f904ee02ac013824505460caa5bfca59043a2e6a5bec239046216540eb8555004e15bc02382ea96ef07641184b6d8c42186c2aa4ad796ee2f9c22d8bd494b32f44914850d16fa142c5bf8b090a1e296456b895323ca2db25bfcb7d068a143c9148a5696fb2b5c5be825d16fe0d6c5d54945867e25125b6cb6d04be2dfa5becb8f174a0d6c5c182f116f92e965e682f117492e3e1ab8355171d2b5e90584d709aa08ec1968ad6a45b0b54195522b84ba1682914cb87068e4792913c1bf037a0cba3f5c1b30fd54896030808e96ab07e45aa4b8b97162e025ccc2471731488e5ef8bb304aa2e62910c0492371487e10d8674a43b15cc90dc049039d48664158e72a42715cc909521796ce48565cc82531765484e114920f8086073a10ec21d241d48463d58761010147fe117866d05352fc6330829a96b716545ad4bad84e2166c3184b958b36077a5c5c1e116f6078c0fd8b7d241e2e2a5aec1e1173a078c0fd8ba5241e2fc25adc65d1df92d5e5ae8b57172607f45ad4b57840607dc5ab4b5d975a2e540fc8b5c97430f040494a738a1a143c5398af3068a294a539c50d0a1e0d0419f8a7283bb15140ee8026973f16540ef4b6d81922db256bc50d0a1e47fc525ca4b15ae29625c8cb91175a2e4c0f28b9e972348445c881f7174148460f581e31729483e2ca920d80c2077a810c7f92041482e5f5835b170d4826167832a96b32d645cf8b5b03ce2e4a5accb5903c607b45ab4b5996b207e45c84e8b880a3a2a5dccbb90cc62f02902c0b12409481e070805501013fc635e8ff08997132c24282d505ae3e12902c50b0a1e09a45e58230a4071bec3565201846647c413c47a78f4e47ca8ffc33b0a1a143c199833914a947f6274911e94970d141a08a4aa3f7015c8f74ad7867e2b5a8fcc50b0a1e029c5e551f78c7a47d62c285aaa3e701648f751f18b1e142c28685d70c9e18c28f7c58b03a947b605380dea3d701642c381d4a3d3058c276817ea257128489547938f2614628f3cb8723cb142428781aaa3c707542d591e1903a1eda5e5c05d01bd2e6e5cd8bcb175a07ec5ca51df8586361a5cdcb9b177607fc5c94b9b83ee08145cd51dd85ca11941714edf806e0dd476f80be80db01b40338418a3b7020c8ecc7f70ec5475e1c784230815475634182ae8c3f187c1cc8416a16b13fc85a51d3871a181420f51d1877615c4022838aa36f129c21185149cdb129c7365199894e146a870c4290c164664387847508f614548708408a33321e443d88011efa10242398514a24f13b47ad85169f9732046b082591bb50c0e7e58303060a26527e5c9a1061629ea00cc4ff0031306615982e8902b20546ba8d5503e2306240ac81503ca07f46114815986a079c6cc40198da61cbc2869199102a0dbc7e5848f09ca14f400c8725224e46dc1918e0ea24f1b4c3979199102a1c14009853d224e074c0e782dd2211449e8cc88150026008406086d30e5e14348cc881506de3f2c24784e50e0a1a2c01280190d82449c8c682af05663f1c0ba82931126233c44d917f115e0c2c81551cf90a220a28e6c011003e03028ccc1bd0372004400f81bf0032030489348158e5e1b4c8d58814983b15dc2bd8702982730740fd81ef040e304a60ed199040207a460e51cba39637828ccd1991829472e6c48253194d47262be82dd0d6546fe6de8d81048e37628d9cd81193e094c6ec51ab89fe180438351279ada36bc1268c8ea22f46ac6c44d9d9afe093464e4d8d85d6041415948159f961cbc36988149ad736346b58c7b049e31aa6b5c2511ad536366508d83049a36fa264c1a1034d056e2bc8702803300640ad872f0da61c9414e826106be0bfc0de8fc709920cac7ee8175222e1c148bf8893119e226c345902a8993056c39786d30e4a0a7489385d71f9636348df8fc7048a46dc006801d0d4e04cc17440198e5e1b4c3928fcb0d86449c00c829d0d820c9c45d88bf0991363639791c302b5006639786d30e4a449c2eb91b302b63f2c3618319239200648db8d8d1b3a077a8e4c3190e5e1b4c39291270bae46cc0ad8fc7056a0a747e586c30d4e15e417482e5024647140ef8d8d048a471e006801d0265471600580170265) (ReplayFast.packedGroup 6 0xdbc1b583fe996f1b243774c5198a203b465b42f58db20bd298dc2551b11335e496807b152d1a6622b8455055d14d629a86988e2b1c5423d8cd69d1f1e1c7d08ecd104e3a3a97acea504ce4be2976d2f525da2bea97ac42f25e948d61879234a62701e49895319886a21ca821c73320013a3e05284bb208529662548141068a1af48658a5909763a3a98bc6bd1d1d43a625490e8a1db43b443d5315a1220ffa989c30b02b915ee2bd83f6a623165c36245b98b7216cc2aa513388a644ca89ac62322694c3e21a851aa4f349e4411530ba616251c21a8afaa61b39146e1824b1bbd4c2e218842f12994c262ff844507ed4c1e22a86b29d4f0f4c20d47f389d626f475386ee8f0b1e143f9445d89d21172982c45708aa0aca981c6cb260317bc377513587a644d27f2c50b1fc93a661c38468887f142c1e9843f0c3e3a642fe85f71f752f9e0918be69f2f10c403d8f96a1b7032486d52ff86b608e206dc0d701b54bf62d5837525f71fbc41d52f987a610ec1c952f78a16187c7ddc5551d5e3eea86fc0c921bd46de2d983c6a193108c86491b6a5db10bc97652f588522bd2851c1772146009a979c11b08c14bc605c817ca5df095c0c14e6b8236413a011c011004604c230cc6d30e5639ac30c8722a5db108c58152eb849e34a2974cf4525cf473c1a652e5820a013409c4b57809e2d5a971c287069d4b86217851aa5bf13fc96c52dd8fba1eda96dd0f30fcd4b662ff8e9aa5af3a14384419182920ce40c851cf8fc23ca4806464da39e19328fcc6a91e153efe7df848923f14b563458f0aa5a707b48fd52d1837e06f419352cf8d52419a7f5c6a91fd51fee3fd8828a59b019c0ef52cb8aee15d47bf52c9808e04ca963c5770c054b163d782df20cd4b0e0a9904ea5830cfc7d45141a282459295fc5410c054af611f8276a46315343014fa989d63ea2874c4eb2461409e1a7902703053c9687483f89d9f12dc0c148578672052479245358a6a215a18ec29d0639063e767818ea577090419346ab8d560e161c2846ea5731fa41a752b784fe0a14143892aa56b02f40c152b3850e0d4a958c5ef0dd50e0e1c188671a2644540294f6d9eda06328cac4f7087a465483b52af851e032420e52ad887a149a881c02322054aae1c28bb8a193432441352a98aaa17dc953c3d5048217a2952c6b109be134487883850aea0fda4dec4eb0a2d23e611685c891ef23dc2168433137923de47b842511f14a8e4e189c7084e23f2787c4691e1e3e12435c85110d54a8624d8088a53f19447c3529d8cd60f1a94dc6a70d42155294cc74f0ed54a5e398912c9e1712b47854f0186da3c0294ac5770ada0f0a949c7690eb94a463f18350a51f1cc404b4ecf9d9e03da946c5bf0ce94a2e1238d88a5131fac02b859e88031f84263886485431ec420082a0a2d31a9c3508f668f9345a43e452878a7e154435750f58a6e43d2942cd731c020af467f52838a7a153c35752818b3a077a93fc53d0a8a170a644c5450a9e1b14644527d8a7a15142e0527ba2fa17024c9c22124b123ee4c9807d11f549e67ab8714a4ef0f042e45275809a45d26c6cd8d05c949ce29c853b0dc949c608282b0a4df19fc35785370d8949b634286c4a4d717741224ae9867e0d14574523f8e6a48fc2945269820a0b441575267813e4996149835ca4c715e40e852618d021b9292fc5390a921aba4a2c3451289497602e808ea4b714e42a486aca4b315f490d52578282442a242c48509c949562868ed90156139436e8244a4a71a0c91c52518aea15dc2374397872e0f2a927c65104e549362be81d0a33b46747f3524b8da61c1a924c0b104f1036e06d8026a1af435c11c52479d4e3d8a922c6b11a01490e30c8096a1af435c0485241852e0d8a91fc489209548f610a923b80c2024a91cc57d0d5d48de2de82369d7b143436f8ebd06593e0e2578f82a46b071c17552338afa1c22918d0151f46029252ac33b06662952711cd370a46388a900d2011a6148be9028d3ea45334ac905cde10a46375a902ce470a4638d2900ce150a46387a8fcc72d1f5547c67128dbf0636382a8f3c24523cb14e40e94c8986da114c24e4c559912116c62a51df8cb209da8e0cdd51bbe116c6754fe380ba00fc0494089a0963f8c7c34087810e000404451ad85d60b8c34182b29d8f1b4c391883109123b1a8cac4870a4d463e27690caa31302c48ca5139828a44e2858c73721613d260a48f4890a71a5442941dd837607723d9c56f0f65460e020808ea26f0b1c8ef50c7848e463a5abc57b16ad420e2c791c09fdb13dc8d64f8d8086460a73cc4a5218d20b601b882c90ab1284274885496bb12b45ae4ccd8346333272cc2e123110e0625783809caf1b647e34d9d854a3e3266bc60b21061c4a609c6c9067a3cba20ecf6d031d0f6620e841b07360f625f3c29917c71ccc1af46198d861b047c786190e492f6e2118bd7871e10223d5c7ab05d52f5679684c71e752f360ba850f0db213fc2724bc19c3239141628d829777386415d8e44977312b427a8f7e976f13dc2944bab9cae37b431c8e58974b333c68082b719ad2e0e11081ce9043304c5c188211aaa07e46114b9d9b3a36ea5cdc3430e222e6623f818c9727004c01080c097231b6438343d187a235b25c7c6d909c92e2e1b5836f09fe17fc1ff4b83982630b46b281e71b25)) (q (ReplayFast.packedGroup 6 0x3dc3ba877721be3ca476753df869a1f8c9eecfa11eed388e7118e2888fb1f8c3fc8fa108fa3f229edd0e50bc145861869160a27b13b40b48793817a1e4a220c4b1088244f41c952f1821a4bc2894c0512251061619c830903094f6603d842701e93dae19e8b9b1ed54f5e0b78f6ca14f0e3c213840ea14b42948954bdba14e2f6a9eac11b08bd4f4e19e9016a4f349e47a3533182ea1392979c4f125e5401e1a9900702a90bde17b9330870704bc1c15265861e499205dc0bb0e921fb41bc53d189ee10f41fc53cf89e2046c0bf53cd8e7614aa7dec1a31f794f2e27e84e49827058c60953c99fc241329e3c7911e523d5c41287118e2211d428b53c582c60cf40c187911d9a3d5c880847f20fd46be8d78518a5233e84948517d82de3ea2772c57d064e0b5c7724f7b85aa3dea589c55d1625124e0ba86df06590ed62498487093212348be822f076a171272fc1d523c216a272acc491cbe0eac72a53c389f60dec1fb53c181ba1ca426f84e3083e12640d053bf8e5a3b1a9dec69909c940e681c8516a7773b642ee8f1304894ee6354873b10be2ee41f28702a76f08e411b81c503ae428a7adcf5b1e8d4ed62548f47104e3e8489c53b381c2055a9d8d06708954ade95b93b115160a2449053b185020a0c4a6406780ce09ca6f3ca491bcb29bc34a8a609bc7378c6f386351bc94ebe0f487a6a75b1a545564d5984a2356295fc537257d496e92d9090a7572c645868695157146465a78acd0d2a2cf271ece3d096a38cc31a8e349c7b38dc71e86411c85431e9d59191218e36a29d5cd611b06092c6ad53a980f230329d3ce1f1b1207946d353a5801e0aca9d1c1fd03e2354a82cd05919fd387670e82c119fd457e8af82bb058a35b28afcd73057e380282cd0591c3917ee2fd915ea7430c04793501b89e2406a9cfd2fb0b594e760d1819ca55b13dc956530189e64c029cdc3591a554e6679f93028b9f1cf42e753978232450a879c47521e54e563648f42a72703749c8c43d1d4d4e3e186811925d31af419d92e8a71b1b447a1536b89d612a496d936aa14b103441144798fbe11e43cd8f5708ea42927a1c3091e854e2e72393899b124e1e1278dc4a05f40bc5cd88229e733f4479c5121a2421ca2858c49108ae13640d083f707fa012c872457b888e17fc39b84f90e0e1c0c85884df0af54e162549138a70702ac8a8538184ce06829bfc5fd0aa94326253838f2191444e0d7819a92ab0d9c889492787e611ba34ec5670d3923ee47d892700fe01e44aa48fb91f626fa9bec3a706e91d461918f088d3b116c77f87510d391a6e22d869b1dfd4dee31b8405086d3be669b831b1a5101ae77c81df00d612723d3c7a70385383600a800d01250b261648cd31b0e0b046b642c9859233e415f8d0e85930b2415e8e0ca6f30054006808e825300ec094467f8cfe1a141744569807e3aca1dec3bd0b9100e62b482c90072070a9bbc00d039d4dd62af81c2a6e707940e1537189c606829b7c62f26db0374798536b86123f027bbc3091eed3f262558fc89c0f1b2455747858cc21722094c1290f0a0de267eccfd05860af47034cfd9a060adc67e412581fa04929b4cd891a220af4707536798860eac718536585b2399a4acc647075a25629b1c10302f54d860b190870a314d7e77c81df0b2a0f228f4c1631ec142160b1908523d14d7627691e926b73ca44128518a6b32b745618f41166946be8d780f682b305d48258e9f09360562754cea920a54d5e34182aca6ab015401580e101054d4e2ac8587075a19042d553518aba1fac9a7c375269b1fbc3d84fcb88564cd2548cfcb152111f623b847d0761492692482449d2f05d436f8e971f0d2dee9168b7b04650e0e2578382a697179412252d59c1a361c15b8e1c90e31b2419e81631eda0d3c23f8870881b1ff47ab840c99ab13cc7948f3f20a633547b1524d8f22218c829906319ab043496a4c6d8bba17641964c5d85ba4932629cc5d19aa314c01d8c6c99ab00cc01b8cd4a693357c6ba81ef1aa1334666882c11aed3f2e9a48fcb04a632829a4c25904aa3202548cd8315223f2a9a3c6d309f21cb43825345868e39ba17ec6bd05f94d0e08c8844824f1e0409350df8ffa3b3486f5341820604c223dc44506fe0fdc1fc865d007e0f1a206c40f081a11ec853533f9e8e20bc3f488251e52208c3e984ed0da20cdc0b4831f069e09240c14b1387560dd257cd30b15f210cc589533d86763f6c7a7533b867205240b18f6ca67313b428b533782362112817c16f0da240bc28d4473900211cc207533589d61462999c8251e7e45362759302a04b40941884a558672295222ec4a108b91ece32b87b299ef114467b50f7a29a43da609c4eb1825141e21385069feb05147fa4f4ba5a23d2a963d2c707f14cc686a8726a65f19e41f286728e2f11ec38b45e987aa17a2869c2d70d061ad253fc07914fd0e361c6847b21a6107a5cdc16f1eae3b343688b9aa62f052498b532d8c5e3e1a995c30106994ae695c882ea33310c48cc50ff8cd219741fd4395872a0f0a635c15121fd21c643887de909315f435a4479867a1f7c3f388491eae3df48c084789523095c6354927924e01ec5485329809a074a993c1d9046d4c967d18156a6471774301531588ca4c52990ce5924ea1c2298fd31b1bc10e168c3838503a54ac634592b0a63b) (q (ReplayFast.packedGroup 6 0x41ac4118f571a9a23a486c88d71e9e231414b889b11d2234c215889309d641ac411840d0c1e18344138fa10ffa143c2548503028a1af49c2812306ba066464484b3095e23241c791d7097a205a259c89b1126234c21584eb20d6209c7d088250b5e12a443f88cf0966046c9ea92f30742055c349868d00ee25526a6c8891126234c2758f87093621cc45786df02ea222400980211136444c14990430182235c05e8d4b85123202608c60504da226c75b8823081a124c4744b939112004c010889b018202f46274b8b9112224c46988cb085603240a0889b02c6421c75b4b7f8886232228acbcd11c1103e4658b7f0a2a2e2c46b801911d2103c4698429113613b4876440f91962e2c46b8b7f0a2a103c451801911d2182c2a585450c623ef40d184b124fa23241b580130036352c6a683ab01223042207c89b1716235c465840f11a613b4214906d0a31103e18c851516fe2e2c46b88cb248e224c47490d1081e22225c5c51517262e2a686c0c917f91456465889b0a2a235c6868ba511a53436686913d1111343621588888a2b145444d88e1112642fc68688d2a17f05a436584fb217d34361b5927e8a2b226c4658013004a233c28a88d3112604cc08d863316fe232c2a585451a221cd447486310c16343228ac8e109e6233c2508429273214527fcc4ed1ff142fe7a390bf104949fe5ae8bb922570434345912aa48f13e42848ccd281142fe279836b06de3ca479f8183217e1bba83cc4fd06d6004c012907908d14106244928e9cdb12c41b5836d08860f0c1e2927f045e375a5bfc89316fe231473688cf094a410444d4e6d86d639b44698b5d17720434345943511c2226c895c4f320a640de3cc886f1ec539b644984af06d6004c0128e6d021a40dc27e9079a8663dfa81bc4a911c213ac4de9037113539b6257836b08d211b444d84e709fa1a2c7a3924711c12dfe465836b285a50c4736912b09fa235c46988c90852129c44992e1104a3ca444d84ed16fe3dd445a810d20f144aea1694311cda232c1b5836f11a6235c467842909d244ac4128f29113605a40c180b909fe112c1fc4e6da86250b446b88cb11a623244708429266639b29ccd399104950c6a1888c4a86b0dac0098025286950c61b58013004a226c4499431061205147e188cf286b2d745dc94338d5204c2a18c89b1126238418481451f823f0c3f08cd5119d50be1848fc8a85b2e94a1654098da65022799c4f31e6632da5d2c36b00260dbc0108ba4a85b232446588d30846129c44d816909da146c4128f29030602f44444cd19b8a37841258e46999f2d7472c8bb8974b13dc22380c107f1103e06486d1085a103a15fcba5199e0aec15f8cd0a5ab077c138515fa2be4b52a15c1df04f543b6876902c8e2f1a2c7b1440f8f4a21f43d088010c160d0c38b840ea8530cdc9eec6d10c161c4a820d04102364f743ca542786123f0a9f9c2510ddd44ce36c8d76a07f046c7bb4d778a1e05d48994ba5999e2e9415c82bd1aed185e9f98d1e8c2b129c81f45318c2a14c430b542589fa3dfa292c4f70a49508e27c8524a7ef17349fb50d38afa434a62ec22518b931fe21a913c98e331c463f81e518d1056e16e815b039d404680e9010a84313fc7f250a58852182c852541f9f7a122c7c950078232401aa0ec3cb078e0dfc780508b81ba422aa0dc7371f6550660f28dce8a6b4bcc9ea85670a693f6e3688fdaa54305d495091129eb70c247ad4f7986123de27afc145053e3d7a85fc5eb217d3e5619d8fcf06123e5238acf570ffa182c21687149fb73f6c3895417866e0d3a85bc38f0c16032485b910a9f5f12ac7d747ff8192109c1c781410ffe3f229b2d115230d3c6e18482ca831b058c8278f1b0319349e34193649a33349c0ff8d189ee33dc40ab4e7f9fae39fa051c305014542ee02090baa82b05147e1d0411ee23f0a589c0311625504e0a2941186124a469488fc8a81f36640fd8d8ea81b4e8c610540b8666374a989c4a9028a4c4aa04c021004a05ec89954078a86171aa02d171234a1c0a99bc4f1266d1876199861ca80706948b54fd988ea3f62a00cfa31eed4ff62b6864f0c054bae02a83ab01061afc29645a78aba0e9431d837525f6169a299d2eb1a3e4ff42998d29049617ac9f28d391a5634c42bf8edb1706446c0f082230416303469e8d2500ae0f9c69d83ad26a620fc3b082ef1a5e0b5466493ff82a600b404253fd8a6634a412592eb1a3e34e4695821f1db54fee2c393faa7d316142d593e910714fee2d591e11da14fde31b858b080a033430987dd0ee54d460da80a100aa1d224c8c15304122642733c53b1ccd3bfe01f90ee8a6734a412592eb1a3e34ac29982210446082c6068d3d1a4a1a761d5803126a114ce2f592eb1a3e4f9402481cb243a496469e93fb0a66332234dc66f053514ce6a182b527ee00ec2b18eff0d3a1a6c3fa85ef0a6620fc2d353fb8092072c16d82d51a624fec69753f787420eac9fb8c0ca7f70bb469b4eff80763bfa9fcc4fb22514fde70680c0a7eb017c04751e383d2161c02c91e29cbf161c02c8e5e9f73085c7dc53e5a7ca31829f9d2eb1a7d4fc62c38e5e9707010c5c153ef9a52093468f53ed8a921ad29f5c2dd043e45c29f4cee90fd54f9e2c3939ea7cb34fc1288d28a7c734ac63082491a514f8697d852c9d9f03240b180bd050a) (ReplayFast.packedGroup 6 0x3802429c48b09c627840cd81a10dbe0d1c87e83391e4612243638a4d0a422f54506885314152f5624f8bd515c52936393826f1b4d278627186df068e43f419c8f23093e1b1c4f08f3b14993c8e24584ad22262942376c4f30d8e13447948f3f03023c8c3764f9186223e42665c57919953d7e89c84751ebd43f636f86db055a187436f86d315dd43ce3e987dea0ff08046a94b99867a2e6483f4f91853e380254ec6d1066e0d347a290f30fcd290609a90fc905b1154228920283c70bac37d8a44806700cc98a41b7953a0d145204033a69209245d3848d091e078c019882d103100ce0f181b7269209245d3848d091e206476d8b7517c22f642bc938517a600cc31e81cf0b42010c1348b5f16de03b4975482d9f224e120f1c1e31033095c5ee41e384922e9c05c84d9099a4e140f185b50cbe3b6c1fc41e397d209245d39145270a165490981b72692114437d8ba316be2dd45f08be501da00ac96980570f621ed43f787611dda4a8a0dbc1e1036e07b40f1874926c206da0f1c1b703c62e5c0db81ef03d606cc9a480b916ea2f1c5ee8be117b20b3c16e85cd0b164e645e18be517a619f42b0845b06ce20643fa882c8e9346ec5af41b7974606dc3a48595172e07ec5ec4749836e07840ef8061172e07e45af41b783c24df49068b5f273a09245d3937d270a2dd41018207006602e45ee8be5178e2f64167826927322f0c5b78bd3036e03f404d805506ce116c3a487ed10594e7616e8b5f04062f1a9ccc4d908a213343e183b707f94e160de845508a617742bc8554a6fb16549be820717b14df65af853703c2483a9b9c1ef23d54d269a49314a6c3078c5cb52a381064a8c5e95349a6920b3c1248ba704d62f0c5e782f317454d265e38249174e09ac5d182f1179d4c561298b96a613175c2ba86fb0c053bbe2c2855b040a3bba84ac5850ab64252979c2ef17454b8697d85aaa5bb123424183c907ce0f2a951c3a10f854a3e2af81e90b0e16aa941c05501ce020a93fc45108ae0104099527d88a2115c964521196ea054c5af44858906121289bc1e7005e0b0c0a9921126e50ca61ba8329086d201e0748806a0fb039483e51058b1647cc6d4d2dd0c25357602c840523e61ed43b880cc98fb16542b9821118f744140e74c6f98de31f4650824b18f531f66378257049236fa637cddb190209446d44c6798ce094c12b82491ab9319e6338c6f048e31f2633c24b04aa319a20ac50b091a10542725059a0b244dc66982c51a1d491e51d86951461490601580ef010541f602c9240900f41f41d387f1100e4dea920c09b27ed481e0828132a3af3154641518582ea443a07bc28901ed0dde1d5837688f30cf423c50db8dbe20c24acc0f312b143462769360a05f0cd48174f9789563e5a85fc02b240d1f1625087c4a16f13cc65b50a78e724902843c4a527a941f62b1937c9b2715ac6c94fd98346507a7e6c5d727f93e0e25292f298bb010c62e4f4989fa3e0a78ec42d21b50e1627d83849d7b23dc9514e9982f23af274ac4ff2611366625392e09b2700f41bc4d8f8e1e3f348534d55866a4f5a6a8c163256930d602682db0395308e27d8e98976f2edc2254c1f986a307c74a82050406308a60fcc35183e363c1038d98986b35446aa81ed03de30d26aacd51185207d46e74d5183d607cc0f88c2c9a9f353c78e934903d607cc6b24d4f9a9e503c0fb81ff1b25353e6a88d4f040a355278ec1e303d2506275bcc3703ce35e2736c50f09ca12440cd4e558a724fb262fc1bd001a008405883cc98b307340e58539001a091262bcc5918be0aec62b4d4d87fa112c1bf83fe9a1b3e4c24d8f868beb1cac2fa4cc58c5e4f02644c62f01ba0bdc9e087192241305624b907c98231b4c395872497b7128479d4ba5853e0cfc0b78149060a4d0c09d84b91fb12e4e27d9314971f13e40d2852a81ef02f407b4b8b96ba0b7c5dc4b7f9efe0b8423448cb85aa0b5c23748c9a50604c423748af86d6004c0128131250611b23e2c11b0f8921fe27e91329003126c88947a18a120dbc22984f9171d1e2e184878b1eed1c3610281ff18291a4e3648f488a9706bc3eb45458d7a182c5ed45158612456a281c4a92801103e78e8824881b116c685401b8a2a232c20788bf081a140c46288891126004c010801b09ee4154464809100f6151445180df1a1915161b78453179a35dc47086df272a23a228ac8890a062314465840f117e10345d288d7051e10b41b5801306de152c2298545003606945e684f71aee1b7c73688e90c621d04464809124fa182c72a4503881a2e94206801b0042145406f8ccd11d2103c45f81a3283e238436488cb1112140c44d88d7085a436443193008a2b232c20788bf111210342818893113612cc451814102c6062c3d08801174a145447487351d3a3a7c4648605214d1456386889b02c6224c0a08889081a232c2a5854511ae18c4216860b216e2dfc66245038186032445184b382ea4e72206c889113602f420680c3081e22fc5c588a3119622243eb81af1126234c21584b311c213ac43988af0526004c01080c11112004c00d8c81193a0a2407388d7230a2fe2259c40f117e2e2c451836f08a62f32206cb8b1146232c20788bf06de114c5c985151126234c444842b09d641ac417877d113610344578079017a03d2206c8891126234c21584eb1822))))) (q (q (q (ReplayFast.packedGroup 6 0xce41998a50933b0ccc57548c9826a481c172486d860e1f22434c60107fd2116279907a875f12ac3fc8fa1218a0eba41ac83501d603cc5fe4835981603a465747d19da60d6442f47c9932a0c24546478d8e52196c39147178af22e0c1f287168e330ad409c47178f863b6c11183ca8db709345cb46c783ea187235ac4ff07f918760159288888315cc11185c2857f13fc1fc429f803620d4318410b80ae1fac1d6802d0b3d0406276935b02f9009608084e3191200943e48ad51cf6042c9cb88c88217138c0808c89021600943e48e7b13a628345d28a648203042c0128e7b0f922b540808de4833745ec25084a513a5040600d829f03362b5436387c91cf613cc2f586ef10da1e5c7be86d30db6415c0858025057e04043c681690dba1b7c26882ad088218747e5835b06b2457c2bc91452252155413981d924c5187609a90fb22f621044de89cc88831b7c36d82ad0da6415c01282bf09a2174c39385790aee12241648f7f0269066e14f801b0216009415f878d0f922b5473d86db0da61b7c26882ad0336174c39384890c3a3c3c358902508822eea30ec16909e61344086813503021e644378f630d163dfc2bf91768337138c0cd819d0e321b7c36d82ad1cf64624697419b8e321b7c36d82ad053e066c2718101021600943c687c915aa39ec36e86d309be13441ac861d034246248f886b52472431a35ad15f1f6211049d883f6888304d4220461d8916066413b824510223c3c3588bbb088343ec2f789ce83371b7c08084e31cf61b6c156819b09361c9c1ad819d04be34ba0cdc19b03420d6c12f8ea0853f0a7c38d826d1cf61b6c36f82ad1d410a7e2718e890342122c36f86db05620afc00d8f670e36042c01281010f922b5473d816909e61b4c268829f1e1e3f54086868b206d0a7e09a86b1204a0b241af857f0ae609841498f8d0fa205a404a89c111f6062e61c8c27063630c2085c101199a1cd401287c915aa39ec0b484f3053e18bc17b84410186042c08681810f221e547668fa1119205140c5891b1f5e296a14fc1010e6a0afc3e48ad51cf605a4279801b0ba60a7c086813503021e64437871725550a7e0808ccd004a1f2456a8e7b02171b6c36984d10c3a0a7a012c9a115aa1f2473d8101004a35bc08545d38db61b747b388688217268408591431591042e36f8ccd158e29247019336804b04043e48ad5004a042c27986db0da61b7c2688ac9199a1874524810d1c062112085c02502021f2456a8e7b133a33349268ecd20fd00964d084d10da6009415f878d0f922b5473d86c709e63d1c4128f3f0dde17ac0b48f29030602e4829810d0ba6122c36d86df09c60ab408586b51026292235ac51109c6137c2688c891a9a439a15fc6db0dba14fc2a38e770f922b5473d82bf272e223a15fc023057e1b6c36984d10c3a234215fc1b90a7e06fc36d86d30d6a409415f4bbb9776382a796d0910c0615e48af4ef9895a3f52697cef91a5d3a8671491b11c1d1e360808733052e1e34812835e99f706ec0de82728f1b0404399878d012e12242718c8900360a5c3698cfa93832704796478d9cf61f2456a878d02021ccc750844710bd41fe86e89829d4304043e48e7b15aa37944d08a490e6613cc36d86d309a20cfc422810d1e1e122404b4de5919204645d280a314c923267a08988804b0094009836b119133ee26891031d411e3609a829f14922684563833f266d141e283910a853f1b7c36d82ad0da61ac43c6829f02322e9214fc9d1053e048434a8cfa8f1b1ac46f2898902321e3467d4ff5801642e26b8d3330a2527866bc82b91ae11bb64f08c208ba71bb42e94e79824204644da4811801a4272080d07f0f922b5473d8169020226e442087950f3220444378e7920c62c34345906715fa12ac7fa507f82022ae281bd03703013a8639986dd09a2189479d88689cf7040436f8ad30dbe2acc56a87c91cf61b7c26f89ad15ca04646668a5102c6050442087910f2a3b347d0818b0186250c0648faf15ba3a8456c4e7b8dbe4ed44d647c99302280c3e48e7b20fe333451b507f95aa1b7c5078f4113d139ee0808a169c0b047450a47c98f92280a409c16f25811f261828ad50dbe283c70284eb0db61b4c268814520fe1a2c0a284a909d6244c4098a1f095e3c3c08687c91cf541fe489881320ce287a7e5c4e309a2066c3e38f9189163f52702c6db0da61b7c35882ad204a280c8cb9247060a381279dd2cb16fa19ca56ac6d315aa28ea5bec5710ade3dfa56acad516fa3cec36986df02322bbc5d28a6e95ab3cec5be81011f961b4c36f8ad50db60ab41828f909f973cec66686d316fa4ed45a44f3b8da6276a791c00f01253876254830917ab0ccc8934b7d8da62b3a59cc16909d63ca495a41018dbe04041a383111cde2acc1998e1095c306a46a24a4d85723442506ca370232274a080c101068e4d14505c3111c21278683f8da0939f28bc59c8ae1272e273a30ec4ad1e1d040636f86db055a18740804853904a3f2a080c9e110a60c0436f86db055a1b4c1a384db09a214347878a0d1efe0dac88183111faa282c8af81010afe16747c74a0d8da61b6c36f86dd0d5e48e42ba8301068e0c446b98b7d1c31282e70082f31b2d278618086df0db60ab43698347026a0c443588e1d1c01214e18083390dbe1b6c156834709c63c8c42982f3204a) (ReplayFast.packedGroup 6 0x1dd407c5049946205ac0d1850714c112f6255838f0c161af425e450782d621e45a089d102c6141c35ccf9f1685141e0a089610dbe1cd43918e9d09121ae45908fed0956141c596487990f22b8a5a2ce1904aa35ca597cce904ed297e31d8dd890f305ac43c8a5f0b9e2cf2591c0bd18c9297e518816b10f2068c4b08b2314be1cf47d984871d3a111c5974b3f884e38e2597c0bd168a329c87780a70016433c06f4a5f9fe2297a591c16b12c2412443c8b3f088e1cf42928e9d090e2c8c71c8427219e2cba824c87902d62cf439a9041a0823eca5a2ce39198603ac0748de118860a6404a486ba60221ac379487982d628c45a2904910f22582824c16b14622d144b086d102d235147f0873b168121e643c8d44968b05ac0d189610512409c19f8a6090f305a439a873b10f23f845a2502788e638a26c7c60b1b1d3f8627993011fc24ad20b5c16b167540561828cfe949b387c6888a4d058e3b74725416b82d628c228cc0f10a313ea627691629d1f02f41429026953f0094821416b82d627447a388251e5213b44b08a3582d24ad218ec31d05cd21e636886cb16891c561ac8d3688e70d6c6e942cd88561af419d8715059a182c411887908e64c3a50ac28f2572458a44bc289235d22562fb937e8f2710d43c947e587a618bc86a8f868ef71114946416d86b633aa0b5c7e50ef6274454f8ae3095214440b5816d146628544de88231eae3d3c9508a3482db05ac2888f47105e1fa40b68895112e0c2474792a125662cfa747c1752226126c8248b118e862c3e0d78d44912f14449508b10912b3d1c4118f571e9e2c323c0c237241208d20b6c16b0a222c3c09f92a1168905ae0a284a9056a45ec44a8897146628544f289bd06120ce47478823202a05747d48ecd005a05ac0b68191025601543c0517b94c23d1c4118ecd1cea2c3254fca9f15c5450e6539127a6f2057a54fca9f146143f624c90a0953f27442768f47104a3ca479f912712c22a7c87e914316812a7e7a388251e7e3ca44118f5709da1af454f8293013e05d44b092d11682233c364870f0c0a02f47908f7982fa1a2c0868f78a2874ad42639301167944fe95a84c72601449e4e88511153e027c149910b834e0d7254fcf47104e3e8454f931312c143f68978b429ef30b9c17582a3038a439487392bd08e139fe9cd8de08fcb1f9473f8a3082870cec18484a9028539fe73f89d0827f0c2409f4e7f9e8e20bc3f48e7f161a0c249598b3c85431b340f682a123f539fe8018b431ef22c3209fc33b09520d3409f8f428fcb2b8c3bd87e513a228c47a3882f0efa209c7d0896109fe44cc17a9313167a10d436c817506560a94151832d244e2a7c1208293013e02f414480f900e201ec9db85bd16411f961d789d114b229823bdc511033627445188f47104e3e8489c8ac68b470564249447d817a05f21d7c0191685050e1a58351027f12e496d40bb9f8a1f943bd87e31f420a3c03d847d1f92055407c83af0b4604fc0a18117017511de1808333224e3f0423b84751cfe1f7a1a5cf4d06120d2a23ec07b08fa0d4a866c4f9279912f686684bd0e9922a61a193dc914f13dc7f24881837206ec89f83c7104222044538431115143ce5ae83e710bd437628782af05561a643439330a18b06e40de90c69cf306fc0dc82c89c0b07a46cb49799cf238144bc50b9988636241008e40a16f329c723909d84a23712798c6271e61423e1888230a0ff361c6ef8253194939ee73d8d7ea0f714eca034a4d949a383a834d221061e4472374c0570b0e1ba2831cee723d540de24384890b4140a636c832e9fbf1b541594ef79dee0a427e5c2491b793d866f08ba9975237127aec59525993bce67482728c2714bc3094e7b9b76091c6eb4e779a3e389e69482471a5538266e2928b1bc1105e1b6836f082e006a701c227243937966e68c9304ae38626e7c2a31de52ba60558f1514d34d2c3834a4f95d2293c1a08a689b6b16d42aa467f8db20a94350867f0d1136c67ef82ff06bd36b60de8ce89b5700f46acc56b0f4d33f66b98db3048e3732679c4fd0daa1a7c3824ce98c4e006c5b64ce79bbe32941248dc29767373467582b91b912ea61248ca696cf2ecc5d4824916cd339622893ca879b43941e64c6794b229f24e6cc671399338627e846e99bf09246738cf3057633a263bcc7719c236d41608dac98ef31dc67282b91b6131de16382bb19bd31a69b28f7e939b273463482591ab131a6634824f18ed33660848f0893c333f44f08cd89aeb007400780c09adf00348144d658a7214ec6a6d069048934d62be911a9a4708447d64d1d8086072a68cc1230471341613e80f301ce3142657c537211d321e16e91a4987315cc2e1462b8c561b0c7c34c31986234646914c31986234d40f28d20986307a40f98d1c97fb34c460682091a792eee0ba832c83a30134938853b03a12e967088d7b174a0b141618e271e1a34125d2ce111af60adc7044b99856a048c04a4ad58db2428a438c87103fa080c6b248719b9e07e46ba476f89e621c43b793c50f3a3cfc12b90b68edf058c5cc418d831a291a235c3331eba43cc995418d95022a8419f816f029227e40c690dd1ec204343ce8ecd153e3cfc41184eb20c6145c345849f08d5034e069874b0edd283680686ee939f419c3d7868b021a21124e6cc671ace36ac1268c869383)) (q (ReplayFast.packedGroup 6 0x141647f8887110604ec9ca85048f17189c3bc413b827625cc4ee84a502360a143c55051817a25c281fc337067a2942815c16302d22942810c28526793e9e674836f2292006a79cc25918c13cd643a8f4e860f40b479a88750d161f5418e428b860e0a2a043c52d0d7e021a3a9c70f0ea61834891431d82d21b4419b831d1ee93c7e35e8fa681a71314263816702ca4384069431d821a0c7278dc60b1fb51e1e1fd83fd06fa42a23bcc43d20ed14d681087788a0b14142268145094a1af479c8787102e0cec1848fd705fa163478d82f90cfa1e242d78f5709e23c7c29a8f4c9ed30cec1a78e8f0fbe131c7b44fc3851e505a7bbc25f1b89285619b8a149ebf06ec0dc823088c341442304f1f82423c7a79cc4a5207d21e643c93008a6b1b3c29a4f1f86024ba2767cf571e5240347a64de782ea444a6c7c38907ed340e1998a1498233b3c5994bd58e623eca5aac4ff0da646ac38387050bf245a479c46238d4236722fac5f50c463042590c33315c906761998942830b38a41a48e1e827706140ce89a102420d1c188934508b204d409d870116aa276a380c4590dce1a54922419d8276067422c8185026a0d1c188934502361cc4681419d830a4d1422c8135068e0c4408d813b0e0205148158b21033a2d563968d029643046c27884590dce3c7c6f34a638e5a2f52380c18508b204d49a283470622046c09d8a63094a05141658f771f861a2c3c48fa11e521f8c380919b1ebd1c063808b4f1f8a25c2531c11b094a116437386b11a02398c5909190830b0614530813a8f430ccc9714185830a1e844d688ff066605a42788e8e8f4306144ea813b0f4223344c447a193aa1e844ed8175191223fc4e4828f085a363c3bb884f01ee2d54506c0c30c0a3d9a0c2c13b141a298c94b818494c705144e0933714c50616506818514d6046c2528f771f421f8c18492b2941b04ec5308a0d023612940a2830913a23f0c4ce8b211285283609d87a114193f0627b843d20bd2f5674f82671f811e8636f8175244e1e843dd4a0d823612945068b4f164225c2506ca0d023612947bb87891e5205f41848fa10fc6095c1a94a63a84e29420cec18514dd04ee531819d13120ce409d4a63833a046c22c819b28022f522fac6df0be906765318459033613c44e98517105e1fa44128f3f1e5206741a390032542276c4d68f5f0d961bbc1998257069d298e0ce834714c6400c9504a63828a0c245314ff794ca292428b830d1055298e8ad8ff6833b06745ea882f0fd2298c13e835306124cec4c44bd59ce6274c0c28a64827711640cd8bd502360514184813b22b629925eac9d323d22622531c19d068e06a453182871a55298e53189d48a2b1a2c3e2419d868e46ec0d7819d04be09848d7819e833b0d1c8cb8515035e1f1c0ce87130d820acc697419da32e0d1c28a8bd510da46ec0d78e6f22661f1c17f850d04ce06728ddd1970a2a2f5418489d5050e502a5eac459033650545ea89d2a36305d436f8261065946be24d8712a32f0d1c74bc1752226126c74b854aa313046c4d0517b9d120aba23bc477134106760ce84d309ba138c8d693ef23263182899c1b9038a435682087c700360f3228ac9ad0a2a2b92820ccc501ba126c0cf500f999234e422d8d429ecf3d9c7c347138e4e1c4c39450078e4e1c9424d93709fef3f0c5724f5f89e23d7a7e0d04b1ecf126c850433182ea0cc27afc17d22ba046c4d64f2787ba0fac27245a78b0a169a311c62300353806317801b1ecd33d60fe8d6099db38046cb82f31c212d0e6e68dd305e236425a0c18d1545298e0c28a6296430a3c3c54a0d823612942788f770f123ca479f8a0c86430a74128832094c7298c28ac1450a29274618493de919f096c46789d114c31cc482049d19686274463288cf04b62584530900f16420a145634b3b861a401a563c33b282529864e88c65272a2d02339c6750a4619ca467cc65119e274459d813f1685233e467825b200605ac95089d118ca2cec70e8ae2919f31944e88b3b203e2982466ce751d9a1f7c19c92e28f771cb474f91691f351c4e369874684b72cf44e890d518ca3fdc67a830909f21c4c57186d902ea0a1c95989610fc202f479487bb02fa0464563832b065a08ec12d85eb0e0e3a6c39682d316860cec7084713919e233418483331f821c4c3ef87e316863f5c7d086d30e5a3d7c4188ced158d33d66328a61165b0c24793470182ea1b6491384f922661cb486d86010e011c4e19b86d1069a1f7c7ab94290e262cb4302939299db1a9c9a34cc7998e33d42918ceca1ab2cf44e88c6506122cec867cf47105e1fa495950cd811a022c56a4ff798ca2d0459e89d1061225847e287e11b1f3ca479f84f3227d31960b58b0c964710cc05d49e589e64c0c43ccff725651ae626f84e10655141e26784df0e090ebe0d38d4482d7141c1d7887902d613dc35c8fd90db21cec86689e50e0e25841f68b228d73141c0b583af10f2173c82a84f7247e2d0459e8b4314c22c843648f930966122c06186bd0a4e258421e8d8f1659141e0b583af10f213dc28386d90e764334383896107da319405e8a308a0f141c51843af82d6068c530816b10f20ebc223873d0a4a122482582f516821ae45185049812a310a1d7c16b0346298459e8a3102d6412439d8e9d12c2274405e8289075e2c8403d84331f9e) (q (ReplayFast.packedGroup 6 0x11e606a8337050e11e48fc810d26760a845384479850e20c499d8989271e292223ac91b119a25aa19bca6b165a275218ec9c5165a296a186c12f18450be606a89d5135a0a3c19b8fdb0c0a182c9c989c8859b0354256941b061a046423f82f9066e0a3c7e28b3b0fc201ec7948ad91d3a110c166414d81aa12b4a0d8b5113ba053456843079a2643cc6ba813085f32d4419b8aea859b1ebc978905a84ff0354256941b20560d1c0d28ed3255a1084166833505f20c1c13f8972860f3dac14788ff12be3cf474688a885f330444b542cd923629c45358a5d207e0a3c78d427fa55e2cda11dc10d23f106a63058c48829b0c3408c8fc50fc21f8c7948fa102fa055405c807b16563a74221905a82871cdca0140d5859a0d1c11d80d50352050c4e9898913ba13b40b18c1308f20cf488f8f2f11a226b436786cd166204ec46784fd112222343198e570d523a6c328865d069e350c6a08d3d04fe42520a1c14301aa053417c93d3267e294217cc54f028703540a6814305f213b425493d31e8e3fdc2828a49104a0464794903902fa03b448d42f98286053406a8ac908ea29920a1c319056a05340a1814d01aa04ec46782cd14ca050419e91010f4a21f43b78b4909fa140a0a6c0d5047629c480f8b4a81ab08ec06a89d313ba13b40a689ad153a0cdc36882f9060e268415c88050fb21f547be88750e210c1e27689ad066e1b449e382f9021a2a7417f813b119e0c1c27e86a91f0a127c28b88230fa60c72183c4ed135a0cdc36893c7153a0bfc18389da829b035411d89dd1126223c09d88cf068e379c245814f029a0cec28c87571cde282a3abc4fd0f01146611d89dd06760d1c3a181af1a91035611d80d50a32153e11d8d0281ab03542a7813b119e21fc36c817509fa0d1c6f3848b027a053c0a6922722c21d5c3c0c6a915aa04bc7c2454f8276233c27e823b059a2d2c9c78ac90a071aa496c40d58476140c06a85199c3a2bc49c790fc81ab0c6411d8503059a0d1c6f3813d0932458428c875701aa14f629e854f1f4d035611d8503068e379c09e9161029a053c245813b119e03542a54757863208ec0a18ad081ab0c6406a85198286239206ac0d521c24392281cb4b272a2d2218fc30913b508ee441831f04761464281878084770b341a38757066608ec14a831510da06bc6994757863e220c1a385031d2e26b2281cf47061220aa18fc27d1106140c199851904770b3444183330c4a400c3ab831f047609dc06e8f5b11fe272459c88528eaf3d6c4ed431f82d21b2c18f84ed0276233c3ec87d31efa1e5c431851720a63d8c24f87568a07220c28188a70a333d6c4c4851911fd229e44183471d2e229a281c503050a0ce448d450386920d1c0d7827d110604ec46782cd0c4a3a5c67d89ad033a43540a28503025e3e5c3d78ad891a3276c80b8a6e914f3d6c4d6489f9f1e1ca23c0c339131116ee91387810b7636d2441c9d31106274c166834720062d249508ae516420d36365816909e60c241a687df0fc21f4c7948f3f063e4fcc8ae483194e24e84568479b87ca391a2e9c5d3106111de9d0889e859b229c27682cd08ee40ac468898913aa26b419a879b25c5234646888a7859a274c441cb2d14c911de1a384770e8a0b3445388831a8e0b3423b83470e8a229c50a88838276096c72b8e751312277444189da9ceb0ad418c8f4710463b3473a814314e1229e23b88a69a8f2624598d3a1134128567a388231d9a05148b08e75149111de23b84ed059a28544c488ff13aa3e248b14a1588ee23461a382cd03523d1c41787e91a6e0ce418492b314d511de1a382cd03522994315813b04b6234423b93a1159123461a387470672352223bc8d111a61b7c3118e851fd50b3659882cd1a8e28548678476942b13b44ee88ff13aa28544d650cf856a2cc41668d471c3a43f26a3c9d31a072b949c68b4a859b0d1c59881af0632379c3eb813d0186037445382cd22c2340a166c8ff13ba275416689c89a07340c0a18b509a073d1c41787e902860c247e28972914f229c4e94b31868e3a5c5988477068e3a5c59889d315ca11ac5644b31868e3a5c59884ed1a8e23fc4ea8d031359351e1a38b311d2e351c70e8aea9a8f433c598c3470276096c74b81af208223445a3896516624354216812f1ee62c846a344778a0611dc4d645039c3a140c08c8ab2a1fb26b40a18af0a19f0c24867446b823211aa732c37b07f5229e09d825b068e1d145a59395271e2d2472b8ac890cb43e40bb88a6909f0a3ca094475867a4d0c1868119097211d23abc68b1cc9146627681631cea1e7479481831d9a208c28c933a8c9319243ab884f098621926cecd9d201338047c3434b86760d2a79accd51e693ede1cf8eb89eeb10cc7db4ecf887a0f4c06e90fd08310a8619d82a1069d0bf60ba82fc88d70ccc23591cf26553a3e199816909e63a3a17ed22721cd0be619b84ed0da24f1c7ba42a18fbe3b3c3f041439e8e209c7d088231eae3f5c25486bd06760c240a281430a060bf47a6927905f2057408782a09e8b043419d830908ff4b9c23acf45069a11fc23a9008a26701441e3512b8832006a891c7af2256419a889c1bb037a09c2281c5031e8d274619989d0a1f7176c30150e19fde308a282ca49061a262209dc505027613c47b4c2851ed142a687d89da91070cf40b186c9262d) (ReplayFast.packedGroup 6 0x1cf44578ed3084212b427a8d1f18c209649f7922f0bba4b2c30148af827612b439e850906b6148c4ce8a91231a4aac9914303827612b427a873d0a123c2c787925f0d021a0c8488cf7152235ac1ab829304ba0c0c676484f8176051c55c416d851205b466444b3834a33220a3c119028e04d48129014828f04640a38998833b334c685825918b5051e0a38fff027612b44e892ad20aa3b4c4cd88111fea42ac8c5819d1772457c1f283571521051e39e814703463b4c09d899b109e2044855925f048a42446b54147834612b445784f522063ffc09d81750966051c7c99155064e0cac77c814f06ba317c13490f1004e0c4c5be88670469266e2568b5d07ca334c6858c2304b2093c62d8eb319c5266608c80bb062239c467f88112156324c05e894e9307398c49e8461127523c696590fa9153204485548a79c3e35cc1ad82531b9912de25b89d28fc31b640a38f931e96122c34f8fd4896f27743f18983096e1f8439d84f902c63a744788999017a329c183816b0af613c44cf818308661e4471c8ecd0ffa10f478e899a8fc31cec3f0873b09f20c1c65380bd11fd0c1e2568306896f260c4d08163096e229c0b544b7895a22a44ea89e513a2217c7f684b693cb13dc29392ad096f108447f84b71391274625688a9027613dc284835906b6148c4ce8ff322bd267692f92a521221e045484983933a1cec4e88807130527464ce873b0fc212b47de8988933b26744d0816b0d6204d485449cf8d2a276a4cec8ff017a04ec25688a909ea26240d1884f24be424463086171a263aca473c0bb1619239621684b691c7360c15b8e0a91ab04148b748cd9b0a328c1268dc08eef12b427c85091aea1e0437a8ef8896f058c06480f70eea1ddc86f8f29096e4ad238ac33f0e29231e1a293169177018461848a98e7a3eca453c9db0d2a4f2480d48a19636223e7cf8b18910702ec55c487990f2248403f894690f301ec03c8a84908b02ec4a78afd08662112436c0bb15a51c5638a8e2890d30d5c431c3551a89214e0b5813502363442224c73d0891213e0d184f50f8e3be2422c07b108912f621284bc908b21144168523181a42ec66448459a0e42ec61e48318176295a416cd112176310a415c0bb129d104e209849c900f068c6a2480581762c523f1c0bb13711f86520816a8fb3324c6e682531ae51f5602583f68a7b188c31584ff1d0a3a6c8b4853d25351e5e16992bb25351e2612382491a3e4474630478189f633da2e1cb7d0b851c4600687108edf1b24980475783b23bca388c3d71e491b3e2de844322325072366c89507ed153e03d807d1319056e0ad81ca88e711cc69b43d9882e0f6229ec6e3254d146606e8f308a0b13fc434449f868e21b223cc031100d0dde2ae837688ef18ec745447583ea4d4a235c36d0a790cc636f833083a30b540e843538aea20b21a7c65126110d3616b9252866f13c4843431d9ebe4eda17cc4cd21610b3696890a2854307d49f4428b8abe478a13fc4f31aa108ee7578b6d2551067687a926f1f6d05562029104829b05e41eb8fba82870b4c193413b9f62333a05dc0bb0276233a06ace9313b902ee0a180bb02aa0a2c06a84ad28360534147849e829b05540a180bb0516067406a834f0fbe3d5c0a686a923f2419c08682a104762bc20a6c14301760554145827f01aa12b4a0d814d05f240b41668ab284ff05540ce80d5017612b4a0d8143066e45fc815827f051e3db4528428b81aa12b43968fed00363a74a0d8ec71176223c46a88c70666213a0aac15501761b640a180d509ea12b4228850920f20a2c0ba8bcd244e0f5c67b80bd063a47e4186812d063f11c417e431d8176050c1a38e6f0622053419d8c948517035405d84ad283611e40aac0bb028603543968e570db213d425685091fda006c67b8285017a322c53193bf08ee22ca05dc0bb02aa0a2c18f8aef1f3a2d4a145c0d50516277479a89ac851706749ca834d15e1055605d814301aa12b45ea815513b60c7c5778b4f028a0ccc235828f28222b3c594837b171638420aac15513aa2bac4ce834c82ab050c14781551d1e26b20aac14301aa0c240a283530fc21f8c66a8fa11f92273c56c40bb863a050c06a847501762d4c4ed8f4309723da205dc0d5063a11d40a180bb0a0a408484580d5088e050c27a84ad13ba2cdc18485190f5e0dec833810d0d1621143f0878905160554557807120e114664ee8b2b00f6109c61e88670122017402f90a08a0b27549ca8b508177050c06a813b068e18cc1478741267a217c74e88e311ce27742108b2b061202ea23ac17509ea1b7c6bb922708e9140e03d842701f111d60ba84f5095a114428486df08ea139418683d708e2439c096847e863b050c06a8347034a3b4c06a8447066e0a3c06a8347034a415409d831d26762274450898906122c8a0a1c8ff0a0625cc0a180d5271e24e47a291f88a0722244428143277e035224fc9d516a24e34575423b81aa2774595846b09562b4411d89d0833b0ccc19d8af0828703544b888ff272a25cc0a1896b252e250c0ce834c8287050c4b888ff272a25cc18484f31112221406a84f5095a114428489e5128605d436f84e508ea21e495984c70fc20c341eb8f2908e2060417e810d08ff0a8c34b44759ffe443a0a1c0d5068e11d40a1847f123625c47cf897288ff11d406a84ad17a9)))) (q (q (ReplayFast.packedGroup 6 0x38e43468099131e39246f08d8923960fcc718803d0ad6274472081fb074a0dd497d91f693a3087477f8278936347cc94c80be8fbb02643ee868d131f15e402181cf044a387c1078da7103f0bc471447dd8d1a1eb61f691ca8eab3bfc661468d9c8e378404c8185830a1182308c57d19d106162b48cd0824b09546f040999bc2310c4e88125013238e407984ef194e2ea40c28e41040e0eb42f98cc304d218746d345f38056026c9aa9293017d06166218de113a2049404c8e3909de329c0158ba901e617cc6d3805703da0614724864f04da330c04d80bf0ed61d9c3af876d24820334212896a830b07b402b84ef194e03cc31f92d30f6a3ba43b087bd24820a441d38e311db6089c0c245f38bba15e40dc8595042217cc69193771db6105c9358555054a1ae47ee83f889df03cc1f992211c6207841d384ef1c82191c9f08b1289df00c40f08e030422387c6d3805701061d743f783750ace392c1778ee31c1d02662bc81b907ca0fb47188ca7175200c407685dd01323924329826d1986015404d80bf0ed61d9c3f8876d162639042c780cd08060a7a04cc5dd07da329c07683e51c6200c41f487ad1c82197c7c084ef1b4e015c0f692d30f621ed43b48761017e020c0408099074249ac36c87051cb234440a98e1f044e17222f9c64f0b1e175c2bc81b904de084477d8ea5053d13be2ca82111df904966f08e47024a118612b8ca6824b391c4e88c431bc233442778e39024a09ac6d384611c821fac8f0847488c338a42308da6824b310c2778e3901e6191472481251db607842f98e410ab20eb44d88839107e3ba440492d326f6263a2f9c1e101e6380c1088da725a6158e77487bd030a0a42277cc4307ce38c40928e4904d6369c714869d1c82118670183a985e2387a092ce310ac6310c0928e41040e0de69b38b1325f626c2092c5cd0c7200c42b183670ae64874701911b0422387c15a8da703664b4c2c587b10f6e1d5440f87830fde1f742f9837506f21844373868d075211642778e4b08c2434c0a981251c1d27466218a09239637846c481f9005e0fb41f98e391c6203cc2b583a706ea38243fb87632506020c661805713a1266623b899c8f5b18f44cc45a98f5a20742d4493f994e24fc7234a0b994e391c12b8de09413378498d8e46931f263c6d349ef8c8e418a4f2c15519851afe6218e3126ce0efe018855d25061afc8fb4093a7ea024c1df928093a700fc5d049d184d2369a4d8c63523e9267e2bc8b82933b098c661499b874a0dd24ccc20701da09246e2802b075615748fb86e9107e369c3b09355131f09a4661497584ce330a4a9c09d01363ddc661493f84b2362248fc90712ea01ec4f7458d8442088c48f405b8b1a016c0ea49358c4a401a499c93306660cec50842f385e6383a499ca090682286248fd3671c8123d649f807f123d22a647a89b100fa263a3ffc90712ea27c43ff89ee914f28e43058a2890a70934653484584ca369a416c55927e11f865dc83e51da5179629d85490c0512de2f286e482db2e447238ae9270d051e0a3816d096e1f8408688112156329c05e89351d3a3b0441647e19a22046c3f08853126624d405e8ca70f5e254a3f0c0bb156e24cc55a414782da051c25b81191a2204d440890ab194e02f44b28ca717d22fac8b5885f027636248e58259049a391c6e2926b07b61b645e68ce5034a0c8c1aa88a7056e383a0b6c16d028e2b2405d873b1571192674d87092696431a259c5331a7d0c0e35c8ed8833b3a6c384934b1ad505b625b8119028e06741818739096604d44b2816d168d12ce25b8119028e067418184fd096620448558649108a49d48c6926b0fc2069c427cd2b18c2094c68f47e189fa1f841ac8305114e324a422cc6f15224c843bbc6d92695192625b8147033a12cc40890ab02320c0c1ad86488e6f324c6b9824d1b6519264278c60896713f408c8303096633ac3248d0b0df633844938fb118b6094c669464984aa095c1258cd30e6e316a259c11906b633220cec1190e76067409a864909651cde9c18ce28c931cec39b819d026a046405d894f162e211466485231a0e455c2168b04833b046409d8777033a22a432449839a7e3ce468f48a988a213e428486f70df62ee477c879b82062162324c73b02761ddc1888e71058b324c6b982591c31067678586fb0339051e1628649096e051c429879b126a02f4653895311521eba4a9c935157a01ec6218951807e4264060479b90be04ec6c48933102242ac6538259049a1e6c7238dc51772111c4a3c5dd212124ce09d8d8910be2d743cd90f3194d1e6e12c879a8c930b140a384b701762adc05d89330c9202f46888ca702362ad4183c4f7060d0b1625b81470232344416288112156329c427c0bd12c90b16408813522d6217c09d84211b1242ac32491cb194e0d5412c824d2402391c6e282c50cce0f6c2ee8b931c95192609a813b1b12217c21084ad102202ec8558ca7017a09644a989511d3a3ecc7f68e4709e642ec4a3894d12920f949b3860b071e19220a3c4b7028e213c56448af807e435a427c84f096e04640a38965017a22bc40890ab18c20d641828c92915f33241ac9014909f12dc0a38742860702ec4a581af017a33244548c60828f213c39e8147060604d40b586b1094a13c408d8d0f130605b48c84303909e0c0c40890ab0276) (ReplayFast.packedGroup 6 0x267c62183b51c820a7c0fa8844853f000400481370caa02641da8e41133e310c14f8ca712a600ac1328da700ae100c1f28e3901de0eb405f92930105100e0008009026e02644cf8c430caa0ed472082650cf6369a1dac58f08810a7e4cf8c4307e62e049108e311c82082c2c6855d16264f9c6d340998012000409b8d89013207841328da703d2420c72040999b1204dc00480010132310c14f85651b8a214c1328da71b120f8c1338cc3076a39042c38403269a3b421dac5d70caa15b42c7822f17e23f341da8019083218c2177c6f922ed02666c48009000204dc04c8da705de38e42b28dc510a6015c01783f31c6215ac1d383750fee1d8c04180e912e90bbe6c4829f826e0fb46538565235108f676d83fa826f00040048e47026e39040e885f3194d07462ac82611b8a06d42e881151b1201240e881e124b2072c76d8e4b1c620d9c1328da70b0e0a7a0e8c1151b1209846e285d105de310c1328da70b0e088476d8e311326392c1328da704c2371477f8cc301423b443d887b90fde08f477683191d42074468842ef822a36241328da70d1a38e423a82ef1076387c3f7821f16263b6c718468d87ce19ee34e8e3085df015c23a83ad107620fc3f7876116264ffc1778e311a22383c16a8fb0826f391c0048001026e329c00080090be7098484e45658002098400443c187760fea09bce471702362408ac261270d02660048265000100260008e49001202644cf8c43022a390409b8da703ea0a2c653895300561a748fd8e310f620f943b48e3901de02fa145c58518860fb41f98e391c624d9c31d855d25c22c4a09bc1151c8200040048099133e310c10592211db6329c718936712a6157476f80e11339045600080090132267c62185791c922e041118fad194e073c76d8953005601347188d1106ce04546e281b50baa04dc6d3858b00ae0bcc3d891fb03e2387c9f582cf1c96383c2b3828a85e706d41b387b90fde1d2c11e8eed01fa0c647258ed71c1d04de04c8009000215e41119106822b026400480010af2088c0e7800d1702329c330899f1886097c12e914524d6330c6d384ff0db219ec382878527d60e8470f81f10be502660048e49000236241798e410132369c08a8cc304be37141268ca707da0fcc2018e391c621fd431d83a5107e4a3a08acd8905e6390404c8da703d2157c0d880091c92000402c91f30f621da43f78403194e254c01a83c1017e1e9c07282b51c720f9471883671b261d2c22c80fb022a344402081368807157c1f683f31c7238c401e899a813339241798e411b12157c0048001013237141268ca707da0fcc71c8e31007a0e941ba87ed103626621e0ce41188642e407085f3075a4d9c1f28e3885e736240048e49000215946d382f31b8a093465383ed07e638e471883bd036706cc62143bd8ad600f40f38057074e4d3c8f742f3800200246c485651b4e198472485dd04be3e04661805905e6329c4a980350cf602fc3b587670e9e1db48f980cd03c24e9c0f38403080a310c71c83c123fe0ef41aa8bb68cf7198407080e5188638e4117927685e700246d38be917d63c5436c8e291e120c8c17945658ada198472482631f72330c1d0825d1b8a09340508ca707da0fcc71c8e31080a00f42b583750fda1db42b1821d1885158e02a80e9019906ce77f827a801339240008e470b9a00240d98dc5036a09441278ca71b122e044c982211f1a2e0c7208e4b1db614dc2ab85851c620d9c2b1920d053e369a2b1ce471c9239049068da70ac601643aa41b39c8e173423c822124263e345c1825d1db639042ab857d1b4e38c42c2825f1c9606cc1b38cc300b2158c14fc1f31c3e30d4167829f1a21158e31a93f088f3391c6c482590ad2329a1bcc0590aca17348f787b106f238c43ee83e70c6e38e21bcc7ef0b1606c41b3803d1b261dfc3d384590d2219ec15a8f651c9500267248e470b9a00046218479001237140da8251194e01245c08e410ab2161431a85631c624d9c1bc803112aa078410492590396387c72582cf0cfa383a2b1cb811c823b6c1f3820b1c72369c150c3ad054100266218e470b9a000412e8da7001239042ac863503ea0de43ee8ca700561a3466180e1013626c2004c00104ba369c02b81b3170215cc1118fad194e073c76d802b009a38c4688836704be330c070809b017e1dac3a787f1001247cc77680fd03e2392c70782d31c3d11e66218e491c8e17340008d890aca09641278ca71b8a158c6d381e708f2390431a898f86f21f761f3825f13ca38e223cce490b16079c723824f1b8a0964653802f0aca17343468cc30f4e47cc3d884791c620f9c71c863702a911e63f782b51c8e09646538565036217341b384791b261dfc71c84590d2219ec1f58e4b02da3d92346c25f0001158e7238d89049e02646e2437998860de4718429f9c1e0a2e776867d228d026612e80019bc2026434687dd1c72263c14580430af20a7c7208647039e078410782251b4e000471883f3194e2ea4078826d1986158c9b940018b0e191c2ae83a5000127462c380018b5620e441d8ee90fde07540008374853f0a2c90980988517263c3ee8e390d1a37846c4829f1c82191c8e58e0904d609b41f98da7198638c41d2828a853f1a344c785d70ada163c32791cb1c123f3413683f51e2a06f436c829f0e0a3a94743498f8fba)) (q (ReplayFast.packedGroup 6 0x37840f684ef1c924b4c61187b71c72207454e8e4114ca155c2bb936723ed2a7608a856d14cb04541f685c5822a3d848e5914509fe2a72277cda703a217146218de1022a13bc30ec26d1c1229945d444ef822a2db42778e38810704549208083194e00bc9108d888b8b310c6f081ed000202ec08a8cc3184e39042b6861d1c924b4c61187b51c721d8460985c5257e0fb41f48f61153a472a613cde11886039c0f68001017604549b989ef0f6a38e43b083ed1886329c8e593551db64d9a30ed08302290746149861d03c2310c6d38001017637840e88e39184613bc7244c2381e6308a277cde1022a09b470484ef1751304606e81a683a304546f0861d03c2369c621800101760744720823514ca329c0768c111c924b4c31e8ee6982309b47b041d1822a0fb40e891ca96db175c208858f16da18c230ec293000202ec6d381e11986378462180e70c3a38e44f78e411846392408a8ccb1821308e31f8a1098270e841db9283006238c230eccc30c3a045466582791823175c5b6858f0b823a94318461d9b4e378462180e703c20454720823514ca329c30e83e526cd2cee4a98b3a9803122479d4b2d965a2fe21bbc03106ed248605d892097e316641e54b17962e02ec51c4bb7a3b62c4a5d0c25b145d2e4e58a80bb146d2e2e6ba817a96fb36e4671845b1b852db61af862f003600642b685d32106470c09192870047008c73c4b3b9c6630f41d58e2a965b309c1268c169647342422d8e3e951f2c8c5478b2c9673092464e4b31854a0caa1b6c36d06de44aa591cb23189d2cb665980e51bad2c8e64080eb19392c8624c85a0961b00547aa4a9da2e2073c006926b06be0b747cc4a8f81e2038c65f4a8b817a2902542cb971762094c5b245f38be62ec2532d11d22624882520cc5b1936116c652458d8b1a30ac64080ef1bad282662d82b9191d1b6e5d386db16c9263e8e68e849073360464f824d1b79207e6bd8db7049a3262230d3ef18c104960078150822b045409284611c8e09746f082572706329a092cd891c8e0494230825d02291ee61048a408b9b086c1af45598b2a30e2230c11508c24e2c1058cd088c34e2c08a8dc51c8e0944653921b030a14dc0ef4403880637646e6820918550efe1df8d61185608046ec41b3806200ac64d4137826e1ee461541858016005406041159c8e04546f08185036611820e8c22706bd06ce7238de127064c6a0c2ccd1022b04541498184822b391c08a8de108c204545318e47263e045608a8ca7103e391c0c281b3213a3904723863504c239220d9c001017a0a540d94115903e391c0c28115044200fc7599388822b39042ac8da703c2045402490ef1986173441c863503a2392241cc58727f616ac6e2883904c23ba48f98e488b9b310c9b383ad07ce38e208ace411b4e36242e68635022a39222e6c55903c2093c0e88dc51c9217344c7481f9c8e207c6f08461103e2824531d38319a1207e0c28da7045a207c70f4a1589fa2e42508cee725a525361bd8ec890c301246ba813107091ee63dc8dd6905b1db43ad41b3922202ec4a641858366369c4308e41105a37840c28e46905b378462181ef00ae391c321882c90c306cc508405f80be2182508cde11c8e095c12a8ca7243a362233dd07d197919b602b867a836706cc653866d0002277e05e892c8cdb19b46d38a1118860a6c4ef8a151c8207cc520c8631c3d28562b98b8293bf277c14d4a1183e22842336c1b3194e28546d3866d1886484c72081f31423284470f466d800202ec0fa81f11c82387c3368e3901de35141aa894e942b4e9c508cd4506aa06ba4fdd00f02d51c2e268870a93cb1344861497992f2265a1bcc4d321d506ce0d98e4704c239246d380ab1d664544025803f04be27946c48e311886330c34e81e706f239024fbca8b017627da0d9d38b1b4e391c5c08edb1c8238c434e81d10365279638184ff24b205b60b68d8893bf218c9d349b18356185a3fac2610fe926769088bc68feb3a7c3fa499b807e48ea4cccdb31c32093c6b949939b1a0ab24bac975281a365a4bac97503ce4e8c6b94975982e0794619406d87a601b24aac3ad15262a3c215892292a7254c71683ad1875254e1d283a7187d1ffe3ff8e3a915f305c620824f184d211e4238d6d0572334a423c2b7058633e23f8c7f11c6921164228d81182e08246b94845908a07f40ff8c3e908b385c1008c32907f36dc6bd824f1c491fde3af88468ddb1fdc37642599af6389412c8c988fff36041278dbc8fef1fdc0f481f5182d1fde6c08c3f03ce36823fad34b0e491fc66dd824f1afd1f76106835e8f7303a465947638ffe277a2c6c7630b1918460dc86108eff1b9493092730d0e0b9c88d476b92b234ea3b3c47103411d8e07980ed193904de09b8c3d01d630023aac3250d0e0aca3a7c8af04711a4602192248d1b1de42438fec831b06344fd4069809201441ff406581be0194034467b8056020a2f9c03316c917466d28d9f08b6336a2c6cbf901e230f2032c06501bd15965f28bd308b62dd223ac07b1651100e2018c3f0406385a201c207040a30ca049c2551c750186030803f01250efe1df8c17040e36021dfc1fb03f230fa1dacd1f04aa34fa1bac56b007a0dd497d928e853f0eac1df413781e6039c65f40998b1636a48fd4009837a3abc9a540018002002409b86550132) (q (ReplayFast.packedGroup 6 0x1a4605d882c853f081c14f4553842a266a265c20f0d2111ae2a9846a829b132c26a401f803e0532380d31d0f0d114e15a8a4c85f3114c17c46e9856a1c020fac1f50dd122062108880821707d40854c0b83de397a5d6c057226d2dde27992b48a8b25cc5b6854517592db634586a916d915165bb8f47104e3e8441285af0a8a208a5dbd2d10db216f4866831c8a8b0a4c18781750db20cac15282a30dc63d5c3fe84a90a02051435e8bb702d6114427e8f4912b615147f2895e976f2224968811b0746055c4ad80710b7a0c725d6c92d028a3d1c4138fa10952119c185811b02ba05ac9678114938f271c21a80531e8e20bc3be873f23860a2405e88f101f201e45564a81a6262a024e3c9c712e52ea606e801b21c92dde27684a915c6250a4e3c0531e8e209479f876f12e11b8e371910c80a7014c4ea49c391fa10c421589c322ae271a029c9dd11fe3ea4417877d086a30045d48e8900a60a4c8898bad2142053c56ac1750db20cac152832d048208fc149830f23860a2405e80f900e221fc56a8c13038a2dda43fc6d900260dac6bb887f0182320c37e816b240e31525d6c8ff086a13b45db445da31a49ac54840539f5220bc3be8435175220942d78289017a302c07c8bad02ea1b6419582a5065a090411f90a1029e1264248848b00e24b44744850f1126265408a84711846395c0b58c270d163b8c693845d06e2014c1e283dd1799309e2838bcc98470d6c1ac8c230a6e309c7718edb24360b547a491d702d5309e6138eeb05d6078c37e8a9109ca0f841ee83c4984f42ac027935f18e1308e0ef8555253607241c082eb259231c2609c1c5056a155494d9235008242ac68c856d1521302e63f89ac980323fc5fac8f113b52ede87689ac805b0154276817d030600b40694bad8fae2ea606180f696db1f140b544739a6211cc1788d24902f0f4c21d8ea5215e417a1d1c44d02360cdc40b83a302ad2c1e8198aee95c73d648164a9d8176283a1f8c3f107c11fee4d68a5914a1185621186150ff641aa532c8ff211644f421589c894ab3aa44de4a4b941e3e7c52844eb89d628e451a896a916f33c46f5845b1bfd0cc60df81bd066222da519cf37229928ae2758f2a934f06bc1e6497982d23fe2478c4f311e1245e3128cfb0e66189482180970ba61344600490582d61aae27d86aa91e33ea44128f291e7e44fa3fac0ab0fe9231e9998f4685ef18bc06e82f6905b0a1c142891090173ca413f47f790be05aa3eec079123d1efe22c80bb023625e23dec0bb143d1ee651d80bb16311e2e51580bb160d1dce4678a328ebf2954525475d9fda121c3c546098c1209fa327c1630282193a379c309028a0ccc94844bd897a2c1235fd0c12135018e0318eb48cbf2eb413b44b98972231a329c4a50236055a327c4a52046046c7b8414b829641ca30ec91701762412309d0d91099173681689a6868728f4507834313d1171e29c8e828b8b302c69682011a35158e22888f089df09b43eb43cd8f8e0f3223bcf9f14d5100619c81490bde0a1c9718f6d0976100221bcad90f5e2b8a1dbc60b085a1bca1d4c0bb14790bce0a08d54851703ac0788bf4849b03bc62641d196562cdc21389728367109c5144115822a01e403e89c4822b256c03f88fe819b335c4ca40a180022c3a041c0a722a100060008297000207441318c43022a330c14581d1000209746e280830002310c05087b91c81028600081d11e220452041cc4303a200041d48cc3086e39240508e4100aa033471c83ad08ee1fdc04140cd8752000462181d1198610dc72480a11c8204541f68ca700560332050c055022a15b47dc83a104ba371405081b31c721014041882d0ac506ce05083a1022a15b402a83ed076e329c71881b326aa1d742ea824d1b120bcc0e7804d1a2110de000826503a10ea61498000851703a407084ef1c7103366218cc300aa04541f28e3126ce2eda000c1d1188604546f0828b075200040fc82071b12390491085950c9e197c6538e491c7216340668cc304d22ea2066c5790c66015404d8405019a1dcc40584370742171a000c3a9051607440008cc304de3d7433c82690fb913be1f68ca680030ea414586331bc2310c00080bb01ce171472482910f7e1ef43af876d09de390499786be89df015408a865f1c72101404180cd074e026c27745c581ce0154319800101760454329864f1c7239041d680830ec21f0414843a983a20ea40f0828b1bc2074408a8cc30b9a390430e8e490cf20f9435f428b9bc20744621828b1c82081c30985c504de392431e8aa6907b050425490888b8b184c6f08c430516390410381d11986039c2e28e490c7a24aa2e2c26b1c1204542bc92210b89184e0e88613075309a41d446139bc2310c1458e41040e000405d8cc301ce299472485850c7a1afc14887bf0f7a20f440d8a9d1c720eb4202861323ed2a761f2811494cb18740e847dd9bc204541f68ba88c3b09ac1d4c7dd1c110a2e0e881150b9a3c620e8c1d1052e07443198da71886000405d81151bc207b41d48e410c3a39249698ee90f7a0a44076828a8c3b369c62181d11bc20ea472081ed0c66000405d81150ca638e407990630c3a330a1d4c1ed000202ec08a864f0cbe39246118e3885170a2c65341d183a2369c7148d4506aa0ea2277ce3107e6329a0e8c1d11b4e310c00080bb022a) (ReplayFast.packedGroup 6 0x3d1c4128f3f00a624f43b7893681ab00b47a388271f4212a489c805315a200b402984ed09522b8c559402d80a600b4012904313aa00b400c8c00805b277406a810105ea275447f81891f5220944178f290efa2234448802c820327740c189db0d7a1b245ed816b11fe2fd44ea8891111a1b2427680bd2116272421593350202208c412810d023e044c7ab8f291e7e1ebc3878b77196e41344e2860f0c1a13040b385f10d1e129c0a586ba805b10d405e828901ee00b407c40d580a60354012904301aa006447f8bf513a903564d680d50307014c4d0413d80a6220a062cf47104a3ca4051884115d9014e062813d00a6144405d823b06320cc42fa92a0818b08ec09e80c50306014c288843725be1454467444f862a0baa21bcde709164b44235830d134d08ee11d805310d908ee0628f47104a3ca405d805309da28d44a7418380a61444588413d80a614440c18e970279060e029813d0fc608ec58b80bb15a63d1c4148851104a3ca408786d30176143c276851102d225e40c0818304b6043422884fd1fd63e147758ce10bd64eec2448cc50e264bb4302864b07ca09246dd423b80a614443a38b0e827b144402987451a8a014c28881ae821f1a2c35487c504b5031e8d88f86818b1f8c029c437061e014c7f4829917c604f45a9843700a604f4233830f1fd22c1c4b880bd028a1af41878fe911b6237c9688f47105e1df44138fa110463d5c25484ed21162cd4215823b165201ec9ec8faf0d76185486480c5018e043c08b84bf089e15743a94467886e0c3c0298fe908cd08ee0ba829908d616fc222823b00e2023404580f501863a248508767059a122c24c823f0dc24444597423b85320c3c15a8d19046e071c0ec823b1d5e2cc2233c13d13b510de029851108ce1ce47f485fb05fa10dc0008253241e3622233c053027a13b44ed8aad12e221cc210842b0a322cd221bd143000104f60298297086e119c187912f08d604f47a38823104a1ff4794888512e6227c05e8b7702fa1314263810d211622ac3d78b370c0a2cac0e88bd6910b10dc2338053052e44bc187813d1e8e20944118f57095211ac27686c9110a1af4387860511573d1c4128f2909524b440ba80bd1ef228aa44fc16b1113046c23e48858d923cfc7948f57028a1af43878cb70c0a17ac845877b12be256c35d84c125de2eba09ec46b25a205d427688ff13ba1af405e86c92116272421593350202208c412810d1eae3ca479f870f16ee32dc7908605098217ac345877b05d60b9c4e281c50546129c873813d0d75119e21b805302bb44bc14b86eb02ba0bfc1858e07110905760a28f47104e3e84254915b22a605740b5810d08ce4c4c3d78cd6910b1bac7a388251e5212a44428467017a28ac0be868b09f6043417582e71db6232a233c1451e8e209c7d084a9125a0c2c233815d021a1ebc08a48859e8e2094794816b0236119c4ef817c8dd723fc4ca80bd0502320417e8b43030a41745cf8402886f014c15a8297086e1ccc8218be70c4a025c49a86dd0d864b342a2d24904e510de02985450dd612a457889bd1046209441385af1f42051435e894309d622144de88251e52209c28080bd16ee05f4260810d21161d9421b838f15b92216254850102360cdc1d1815706e22b6443fc0710b7e11141e346eb89523d1c4138fa110463d5c8a086eb05fe0bf443f80ed028a057243fc99b12e51bae27686cb1e8e209479f86ef10461f4c2548a55021a4504515868b02d20c841734545935a299402944eb9502250a03cc0bd2281014e2758053003201e45a744eb80f2014c2758175230a0a9496885450c561b8c644801b0aaa275459980bd08560404086811b120913ae37580791e8e209479484eb15d51bae2a280791356270c89e454580f225aa277c1d904d6227a17ec8691cfd01e602982fd09de15147d4882f0efa10d400c86eb11c223748288aef051203dc07c81750dbe4614249814f018601c403d8079054a05648908b29155a0d641ad85e304d648da375c8f105f9151600c8bf489df31fc17ec8ff1e8e209479f8f2900a600642a284ef003225c44448885128617bc17e93008a8b006427785451286124c0a7835b02b115164a1892d0926053c141830b02b20d646e644ef918e25c217ed00d0c5605d48c286eb021a1b8c152868b246a15520a7cd0d09de124a029c0531e8e209c7d088251e5215145b682fd029e12a428784ed0a024c4c553830f052628d4575817510fe1af45a8487f8db20cac15282a30dc605144138fa1104a16bc41188d7176e2c941d18faf167a04346728feb07be33822a2c2fd029e1444029873f23863d1c4138fa126262a9a17ec96b029f151421a80531e8e20bc3be891705fa22ac0a7843510fd22ae2769319155d21fe89e8af085fb151421a80531e8e20bc3be8917115622b40a7c1750db20cb411f832b05464b448e18293017a0a2456a887f0016053c17e48ad831210d47a3882f0efa209479488231eae13b481688bd1172466c14480f701f201ec02a807701a605fc9e7810d086d034e27680d29157151421a80531e8e20bc3be88251e52245c5b68189017a0a2407b80f900f201dc02a84ed0176335c45588ad1e92319406993ce8a8b014c2a28916933740b44a149178a22271a150c63b054108660548b8a80c30864030482d86da3d423c3c297122d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c320863b1bf9016e02d8dee8bf72eac31f86451cb917d631e86471cb517c61418281122117b66f48cef08b637e21dac35907690e8e1d1835906aa30ba2f0c69514050ed61da82fc8b8b2d146e645c395223acc86345899db62dfa2bdc5731d9515867d88c688a3309842304517828e280228ac6fb05c9144e5688a4914b22682156d3571f6a0ab2280c91301a62592275cc1f023d131e48a89071b6223ba262c6a9097d13062bd84ad283512fe7da8d8c8903244c016896488d7409c69b41fd9b3630940fe8d568477281411d8aca88cf334c6be845b1b0d10de3208dd8883f2fcc5f6845b16f10e5e0458396881f0bac08282e48737103c24c839b0bc1103e401841f09c21d9a203c4451cc90ec64a2891a875f079460d43a398520d6c61b43919b1638840fe8c46831b2d0403b818c871b380439443698ff62bc2190c34114f90bee069814685eb00b40a3428d868228f20fdc4a926263e8c4de40d58b8a035460482071a41059e8528a3c82cb312c622845b180d057629d82ae82972a9452189f51f3e2a8a0a4caa1005a27e208fcaa101a627e206ac5c503f607e460740c5885210d448640a586b23492051ca7b159a169455f405381460c3c029815d00ed028e2888053005a023e14b910a80f30a94674405381a601e402992c51731014e288802d034e01e4932805300020d5c37540538a22034c03b802d034e01e417f926509da20f405190e90186043404785c900a61f947b982fd0ed634f2047d2c501a501e603b8511005a069c93280d306c20294038809526f212bc0af873f0c5601e463084fb20ce1ebc18680bd0b860b8404788bb11dd01e606984ed0f3e01e2052c511005a069c03b836124ca4b4406984510e7e1b7c3158dcf014a13ec74c80c50b922ff44ca40c589f612bc1bd83831e02170c1e440a59a6213b405288251e524b0c60640a3895205043c780a480f312a40a09325014901de06a8079004a410c03c80d5004a0314051811f01a613ec57584351f52052441290d11e5203248279359021a18bc03b872881ab052c06280d4829703141b440d595e6028c08f84ed231e2aac78f84a70856181456d92f915bd031603c80c5153e0354051903116a5035603c80d3023e028c89184ed071a41b441940a3805a294403c802d1492028c4c4407980f2035417a8aee81ab052c03cc0d500f20594069802d117e1e1c17d41658a2200b40d390311a8a1ccc0b34079805a047c528802d00f2262206ac28d023e00b42768511034e05944d78a5315da12a47a38141104e42243fc80c301922b7c1e98ea524ca2b6c06a8a8285eb00b4190428d805a14440d3828d135a3d1c4138fa124ca13aa146c511005a069c7e9811f00f20a3208fc11f05ea00b42888733075d0e367a08abe85eb250c062c165018a0bd44ed80a3159d0bd60699123071a13b46b840c5805a40ac4ea80c51599059617a802d02ca0c8619f88d082cb00b481580d322461c54365838d02ca1b2c276838d094e4ce452a8823104a04343e98f291e7e0b9c8b283210ddd0e3659288c713890bd60168a6f14d6231c4c4411f823e25ca0b3c81313b9059634584a71455047e016811f20620bec5774117881e3d1a069c0d3047600b428881a7214d03e628b88231f9e2b8c52840d382ca05ac25084ed0a2e034c17a823b0032059a069c02d14d603e40b2816b09da128428b88250b5e117c417877d1e5208ec00c802d113a29c421a836709da034a07cc16b023600b44c440d3817a0a2408b80f902fe0154069428d805a261463f8986802f005c79140d5886a0a3403e85a501aa474c1d84369805a0bee5258af0847708ec0b58e730942059417a89db02d60594739880b10490bd64138fa1104a3ca44118ecd02c6046c0a0908d27664f3a11dc16b02ca12842768517104a00b44c48f291111060e27f92d682cf432c4ee40d38062034a0b2c16b023e39cc4128f291cd623fa0abc04300820baa0a5c02d14dd04f614191c0823f00b448d4117886a225a089c0bb160904063a380a081ef06fc80e40d58a2610bc2d2864c80b718d46f840538a221cfc000402d80a600b4737805b090202ec01689b880b704f4016c02d276a014c02d80252086014c02d8019159e014c089811e80ef12243608f0e80b700b42548f47104e3e8489c805a80e70d6497f405b80a6016c0398739233901ce08f802d01aa05d402d86d90656014c0c4807302d601dc7a3882f0efa02f456680f70512349c07c8f491d8103de417877d159a0a2473e80f880ef10d45664073828a3d1c417877d104e3e8441285af0952046c19b815706ce2b3456888b100ee01cc21a80bd01ee034c42140f59c122ba48e5405b805a12a47a388271f4244e402d8053159d016e0168f47104e3e84254913902020354029811f15a200b4029814b1e8e208c7ab86c90d7a1c3c4138fa126260514417877d104a3cfc7948fd70952014c2768501017a2ddc7908cb702fa13040b381650d1615842f681170eca016c56180dd071a428474484cf1f21016e2c48369028a10ac203839101ea054c84090730e9619f43d8805b05f5052e7a388271f4220942d78823095214040b5811b066e0dc40a293130d7a0e8c0ab8a7b10fe2afa08fc053127104060168f47104e3e8425491390202014c089c8f1159904060168f47104e3e842549139005a) (ReplayFast.packedGroup 6 0xc861908a7488d704f42358d610a0a02e454885f105fa37340ff81e523662d6c6c845f18172472a282c13d0172472c23580190e76374c45980bd13f111ae05c813d150a46345488019242a094c282873b0dfe1bdc23593bb064613946bd85f1116603c41ed8d7e916724c41a288a3122917c609e8d7b00321cec39c82830502258c4b78345123200b42f84505817204f48e5446b84a602e409e8a910e721bec282815b08d6457a282c13d05ca11ae1ac8d1e82b72b341418a7a827b056c09e857d234a1aa4762921b0a0a1bec4598de5116a11ac12b8e0b05da3892235cde508d60bb46e448b5827a15f490d91a50d523b14647815b027a141437d857d243622cc6f282ed193122ce09e85050df615f490d815b04fa0d6c9f2825d08e501f6479898d00fa26a2282c13d0afa483c000813d0afa483c2828e5902b63b6c14b8e9d188617247208e1f1a224d9c4c848ad97f632a463a869d1955229e907800090a349ac53448299d3a1722282c15b06bd04f60ad88b306be22cc76d85050af2073c0268ce1001a056c4569011244217ac39787390e761bdc0b588b124d60c8c08f813d01a639cc51c8a3d10520a0c42887892842229c062864a827b05ac09e8b46819b045406648b38a0a15e445988ad02b622d436a8116916b14142bc8edb039e0134670816b201e0d6c9078f6f000122ce76d85050af2073c0268ce102d613fc7cc835b201d14160dc87030a0a486c29b85390a7622d41ad88b316c212ca45ac505243614dc29d88b5243614e45b085370092061487792d4916b06e4459c6d90305141681d88ad1db622cc28286d91fd648b4455450591663b6c282804d19c222aa282c8b318de14140e748b38e0640ec4568edb06b622cc02682d5039e0dcc9f285059db63b6428248b399c227ea456d40522e2468c4568c5927ca0d6c63748ad8396003c0e6853b22e240ec157837282b73b6c61a8c8702b645c48d188ac82b730d476d8c8719c2056c0b582cf1fba3e641ac900e82b730d476d8c8719c2056c0068049115a49ac0b588b106aa403a458cce7238229041248ce308b636e2456cce10e060d5c455415b986a3b6c6438ce1039e056c29c857906ae0d642598b611157227c0b548a58db22eea451c929005a241a155c109064646b415541f183e247ea44fd1c11482095c6858e2f08b6391244ece351afe09546eb489b9a7e347c12a8d2a912f25dc4d189a5005a41d218fc5e30aa9004e009831e81b7004c06d439b80260e6a0c1c013030513be00984ee8f0f004c3c343cd80260f3244ac013131d216e009885a8013004c004476780261d9a3cbc0130f2d14f6009853c8d9b004c366401f8026007a367c0130d9d16ee00985ba90cb004c432489380264f6a448c01316a91eee00987ba911b004c44a48898026439a442c0132485174e00985d28c33004c30c431d80260c72441c013253511c6009847090ff004c86d42cd80260b322dcc0130b7110fe009843e90e7004c7dd486d80264bda429c013216905de00981768b7b004c2de4841802640f241ec0131fdd20ce0098fd09027004c7c7480380263aba3fdc0131d0915560098554804f004c01347f992a630f22d2c9c50b4a26523f2c8231eae00823f1c79f146d14fe29f92308fb71f6c0ff8e048fb7354c0f98d7287230e443ed81ff040230da3edd0131af1024e6c080931bb11f4e51c85a5143d1f161a28a48877b385470d8e131ae630cc1de8d968f3f0ad40a3478fa6162be44a542c198ee0b043be4495891e12547844789976a2ef45b9436f86de2b22378c56b007a07fc1d286f126e9153627d905708dd0b0616382c10a991df666f8c56875f082c90d41fd83fa3adc0f883ae8edf214c6c4454d991a371a1e8c489092e0f241f283ca863736546f5869d1be90ade34b8ba8804718dc01188c2837706f40dc918c804722cc1e881bd037e15340dc853f004606ec15b831b1d4235b41278ee123e1008e0de81b9218e0f44459855120ae008a1e8c8b30ede06f40dc81bb239a46320ddc3d1037a06fc19381b903760a4c45281c1234e35ea1e8c1bd037e0c9c0dc8daf1ada0f440e0829311491dbe45981bd037206fc3b782b7063635b412791f11d420d5c37d915e86370adc45981bd037e0c9c0dc831b174a0d5c71442b7916606f40dc81bf1b5e356c15b8db306ae3a821e8c1b9037e0f423b7c1bd0372431c45981bf1d421bec011476b89a21f6a3b2c013037a453a20bd17103960124637436f81a6280a1b6cab906d702ec50141179b1a40449d281ce8043283c8168a3c80370fb423040138026006c469401380260084060836a80370db444d801b11c200b4451805302c622d408b889280370dbc00d88d286df226c1b6802d09da006445188e915563c7c2108605082d0db61b7889a8037006c21e8765082e0db41368267118a004c010873b01823d823b2c0bb11351d4e9c58715a18e0d6c30b436f817623121b5c01b06d60dbc9e8470f85660b9a377c0a72156454417446eb87da1492299c5331a7e34a43c48d2a8d7b0f542ed83f68d7718b43bc468f834e0d82251c4a3028a046c03d915885ef4dbc820852305ed19f6859941c833f06bc0cf431f847e0c7a326c0ab151d17d613e85f50bf518de05d88988c2b2a74569460f885a109c57d460d8146390202dc05b1bda37d431b8df680b7)) (q (ReplayFast.packedGroup 6 0x4840468387088e0c541de80430616324c70a80ef18650ef618a800b1ad629148c1804f12ea1f241de411780220e1c2608191074613dc22382f90242128c08b8263195e00343198eff22a242ac02591b709e619ac330938a89e70dd443c88fb01761744454891f03ce35f2251c4c10746004417c812109ee111c4a28049022d0be62a18537052a1d5a08bccaf0a8614dc17c8315022e0cb426f870b116a0fe40278a4485f30a540e2918c811b0be43ae8191032e003412f826900220e1c26083a309ee1424046837f0f8601140278389152211743d585f707be1e72046c2f90eba06440cb825f070e130427b844707f20fec76c86b90bfa0a94356808d02ae1632046c191032e0e1c17c844707f617f4260875d09ee0fe476c86b9054a1ab41ea84df0946097c13483a3062a49a42dd808d0f4a02ec14284f28f4b31945458a1685f31d740c88197001a097c134826d00220e1c26083a309ee111c2848eff22a242ac02587a505f20fdc3b586730d7a3b6435c8ebb054a16ec18a47a58bfa17dc1f18f15148a1e764398fa506291d760c8800d04be09a41d181210eba3bfc8a8908e8ebb06441d18447062239bc6e68c9301e238522e7c0430b1913ce90591c107b10e1e0c883a309ee111c256885f09e60c34689838710ce445409090ff0d26097c47044f3888e217c22884c1032213dc28490ef09e6173c3498ccf1db6216414a8c6e8d2746343328d6a8b9f114428484e51db20364166832b1b9e3ffa279d0ef088e217c27b84df0e160fe4332837b217a1632251d08b03210e8e0d185ce83a31ef457e419183221d7439e8627034a4652031c3d309ee018a0c8c83714c213040c880bb0746228453084f7088e1cf4224827f1c721e447e781d08747064405d84f7088e295c52e873d08922cfc52d4191874606444f443a389ee111c39e85cf08920a5c42f89e909463f9c17f809f012a1d8c1408df30746109c4a541918946032441b8a6109e606443d2887d1e9e28f2279c4a3019220dc53086931431128e41b8a6109ee111c3ce8a2d017613cc0b18b0908921fdc4e584a3163d1e7641b8a29206a202c3ce483789822cd441b88cf12d925be11f802692db13043dc4963944202ec57f48cf89ee13042248b28906f130453784c1088e276c0648427074201ec61e8b0d179632fa1ecca25084e286a037c06f004d0c5e16a9274838339a48a841218242280c0908837088e0f643fb8e6f062e35cc0e089f88fef1cf43fb43d9906e130422c81350d62409482c4121906e13dc22384c107b21cf4224885f026a1ac4467895f0242334c68781c12759257e04a91891d82300a1ecc837098214441ec84ad17aa051a4add05922be04d4082904687b31ac409a80bb119e4eac1ec494b8fba25ea41bc447106e468c8b883fa928b0c541858cfc91531a74591487990f222a23fcc325096d0dd661d8c3f18421fe41ba8c1691fb2e5c5ee82551761093e5d38bdd049e2e5a24fc3c70786417424b805e86171f2424f830a87b30c5c7378d0120b21efc4ff40179d46005c1ec48a19142295a185c30b13710a2e4158912849b093461e88fd05162ffa470c31104710936470824c8fb71f6c40a4943988230ac12a8c16927b0f4c2fe886c926f051c4f548bf8af222fa49ac1d322ea22fa498c02d13d9167e02b859f25a524662da93268d7f285c0168b1485173414145431f8b1e0c7a048c0bb13f1018e03186bf0121018e02e8062922f075c013488590664a7c44249118d0e1b92194c3a5006e157419448fd81d603945fb48e181d22382126cc5101e60932438c87111fa08046af490587d23aaa47ec20710e123ce4198f868c27184c580842d1295184e21a842912910ede2168613076d11f6756847c91df00b450148e993fa02ec55848e19a0a31440708c8491bf38946db824b1ba5237612281750ecd236e71288d985e2368a46bc2db0271234e2bc8ef491a305d48ea90288bf705d41b945f587f60fe42bc83d50c05016e02d85f50c8617ea463c54107aa214a462c4ff1db6073c3b59232917f15cc33a48bd8b42155245dcfb107ed22e66e98c99049236da45ac4df09a2012402883f890a315741d2858525f9203e2ae83ab03e9201e51c8b17079a201c5a88a5913a9201e58b83cd005a29aa3b7d3bb04f51a9660e86a5177111de51780bb16150f3651c8b470f3e11dc40383cd12d62b345a793b91fb23e6c467868b13aa203c53543cd959a0f344b6873b09f24ee447e88cf023634448e390ab10a21dbc6e243cd959a02f457583cd100e329c6ba8e9d12a2310c45a93b9119e4b242788d11146a046c3c88b9b13b1201e39d8b4e879b02f4403873b14da275c0d18c6111b20f34932803f27522aa2403c0bd194e3a744a88c43100e22d64eb807b164d201e05e8ca71aea4ee446792c91a22046c403898688ef2d1c4b58b5108ee27540d180bd18c241544a88c0d00f62c92459c2d705aa22c23b7cf610ede22ae149813c8f973e64169835e8f471f2c19d87a288db11b445547eb830a03040bb80ab0659192612d8a308be32e9c5d88247172d141632480ab218d103627c870881b747045be824b081a38ba052cb7f0ac101b61138225041a0c3c04f8fb100da0d6469e8359181a0d6422c8d3906ee1fb477487eb014901b609d800080cf01b431880670cbd01b603680db04e1) (ReplayFast.packedGroup 6 0x6342f8918d16b2134c271919307e6186c0d385328c3715d42fb81b30f5e1a8c171888d173222022fec357231a1c540c686fb07e642442ec83f5069e17c45ac919324b62d74234873f09121ca22e8c63b1bb9173e1ab835c831b0d5c0c6835d0ac2069a2c4c3f521f61bdc78445618e2a0d5c8c683f507e62ee46ba92c908cd145e28b92c920ba0bac1e380a2831b1c541ab918d07ea17c45ac8d75031a1bdc8c989270b9906361ab918d0ac20614187905d0e2a0fb46ba91cd0b120fd42f892bf03be3bf441085cd0fa2249c41e873f1d3206322e6d18d048f4b24123456186ae15822c4c3570b120d64299858906b21c541ab918d07ea061432e87390e661cf4187905d01aa27e40c6814b064e034c16889268b130d5c39e910a8b070bac82c808e88cf46344938247a31a05ac1f991c116fa091c233456186b214ca28bc2b522be3c1482c44c18db21faa24fc95701a6242a242ce1904a2324a20bc1090565031620b80c5085a289a23fc4570f3511ee7c98c5f08e111ce5c48b7108b62e32224ca9325ea2a62223c433085a2c7220dc41b084a10bc560441b957a10a455d4417818a243a1ebc13d22890d6e288873507990d5e1ad835707ae09f42394407a6961392037c491091a115c03743d787ae09741ad84b287af0f5c12e8293052e0d6c20392bf027a1182203c35b07ae097414984610af231ea1ebc293244209941ad83571a62350468f83ed07e634ec69c83d71e2234f21ebc03d03fe0df21e0c0c107ea02a473486f721f50ef62bc804d039d0e8e39387250912134429443839b1a00921b6c4ad09ea04ec18782c8862713e4242942285330dac4ff41cb902a29ea047c011011d05760e581cd001e0572140c3831c1107ee7339328811f0db4140812303f6023a140c93906da07ec1d1829905020a5c0d38d2a853329e451f8c67131507ee1b681fb0532048c5f188ef0a2d07ee1b6893906261ccc39c8517005a225c4f581fb14090c4e1b6829706260d7a1d4c41723190dce36c93bd06e50e8e1b682970e66467a1c3c36b028e27fa1c1ccd1223a3d821a8c33b06a21f7c3f38f571efa46047a64381886a2422199c3331c450dfe1bd90671d2a0e0434f83d50aa90df631d885086eb14e44634013837a004a18fc1ef13dd0be62a382f8863b00c440742c98b121582029c6e700a5094e34387f8845306f418f40f781ee008a0d9c1bf0d0615520c8cdcf0639048625886ce822b115c66c40118322048400884f7088e253c489873d08921fdc1d1885f1236193c08a91b51259048609089b9032302ec00889128243004453084c10746240c47589011f3e23b2008c1910746048400889b883333d5c2e640118242004482a844703220e8c0e8905500f634ec606842700c62c12090c01120aa111c0c883a3017634ec84581b303a1023680283f6803f2bd403d89b28023007c223808d024200440c883a3052a025425181991879048622383d31d6a106c243865b1f65007e008808d088e2a3c4a88136802302340c884f7088e12c474e825300220dfc23d8e91078500460088e9d011a111c00f86510242193413b412181822a3a00fc01104a602340c884c114c2111c33985c30c42186c0dc801f11ba13ca00fc4f70a120f5c0b983fd07ee4f0c055837d1db6471c154801f07c21dfc11281368023094c74e84b1011a064426083a309ee111c28482950cca0484114801105920f5c8e383f706fa3b6c18a87aa85930a5406083fd03160f546b581bd11b90046006801085532e9c5d8824b17b9094e74e808d032213041d184f7088e16fc09085bf0cba19ac129921d0b86011c1c183151d75094e1e0824c84531144203837b093d0046008800f0cf906660c884c107460664213878b160a298405d83a9272a25f20ccc1910746074208bd0b324b902360c883a309ee111c04690ef022e4974090818b033212c474e86930162094c114824484a706f42a085490bba1c02114d0ef0d2602c40de825f1752170c6e785fd0cba3c1c0044199a1de128c5fc8b2d182e097c1298c2a83173b6c8dc83fa822f0a540f08191011a43bc0cc8197070e0e8c27b84470c6614240dd81170b8646342fe85f704d202c4136926b01b2224c0c5865d046a08cc8d990bd07420aa435c869710e60fe4086813505be160c1b882b520fe156c2d5883b0f5208a41428d61190200d49ba42a985460c420c5c1bb09ee111c74e86791e4a16d435c82a91119045e04690ef088e163485e84cb1d3a045c0c883a3011a43bc223858d044a132c02e818b032e0e1c27b826d0eca24d423f8dcf021a137c1fc837104520a145a1422998ca26e450b80bd02fa3ab419b418b811a43bc223858d217a132c1148e9d031602c4136926b0ce5062e8778117a49e31ba046c44706ea0a542dd8191032e023408b8011001a0dd414a84f3111a11542fb85fd098229841d184f70a12463477f90ab07c63c2443989110d020b2437788e111d216fc760818a86eb06440cb808d022e004400684c114c2111c284812106ea0ef427985f7111a11542dd845d1e12244434086ee8b7701242e744f398de454486343bd80220c9c19682a5116a22348634375811a003413183bd1dfe454402585bb088e18cc27988af0cc20dd22ddc447253a3a72279c1910746128e43c80bb0fba26021dec191032e099c13184c10746))) (q (q (ReplayFast.packedGroup 6 0x22c3e184d9099a01fc33383f900fe1984247848d09b2199c32a857908a2022c3e181b908aa13341d785a10d9901fe03784510c9101be093806f016e027476b807e813b0274037911d024e01d405b845508ae1c3a037c45101161f0c26c84cd07f204a45c280b7013a267c2bc845101161f0c0dc845508ae199c0d2829b041603f42b286b3038a2ea40374129970a133405b809d08a2022c3e184d907f204a40d1843d027215944cf85790372115422881b504161acc0e280fd00dd06d62bc845508a204f435641398af20a4c83281ce82532e14266845101161f0c26c809d09ba0fe43338491034e438c2254127825209840934129813a022c246848f024e4e1491582230f09049e05b809d0af2114404587c309ba136c22a832f1d86159205bd27d013a0ef4105804d133e06e407e806f04ce123c04e83bd0372013405b84db0e522f3c14984dd08ae1244444875e80df137426c806e81fb082c111848d091e4e1413085a0816f49d426e84db245902762288457013a03f4093406f816e01ba093c09d08a2022c3e1812705ae1592093c45708aa0abc04e40fd809a0b5409c409d89b21334228808b0f860ffc5c0807508a2022c3e1807f178e2f4c5ec809d24fe2d7c1d5869d152e082c5d1409d841207cc5af8553174501fe03a845101161f0c5e38565178615f41d792f280eb01d402490ef00ea087c02481cf0a72468c167807f16c22e9c61a92591702114404587c30aca2f0c5ba8bd916de03f45e9809d012a2d7a04ec36700760ddc9a887ec80ff137426d832a80eb087c03a9171020101d610f845101161f0c15a82db059e0b74080809d174e01d405d8be517a615945e18b750e92159c0b58a8701fa2bdc03f8128813b15e40e7800d09ba136c195926a80eb15e40e7802908a2022c3e181b517a615945b28bc316ea1d241b38a1b13e6027407e807500fe049a080c4cd08a2022c3e184d907fd022e0458249043e0402124c3c3011609241708edb044a089c96e85f285c33ec41e1424987860144045845108ae235a045c3c301163b6a080cedb0785022e17086e7091a120c1cb808b044608841e584450201022e26483c300a206e426c8457099a16dc12485bf046e0ee404583fd0156009a2dfc3c3049216dc228857f08aa47442df82290e1a1df22dbc4c907860b84373848d091e09242db91450e2e4e121cbc4c905c21b9c1e1857f03721154246848f0eba09241cb85b7228a22346d685a0872f0f0c7d8870d0eba0924028857f0372115422b84830be60f9c0558027072e022c2df879c8ebb0f0c2bf8b8306ae3a7405047178b4219445f4470d87863ec45e384c905aa1dfa264c3c3091a120c1058211041e4b741e583e50eb90b8638b82e1078611448e887890afe115472c87a485c31c5c1708773091a120c1e58789078601442bf84d908ae133476d8b83011609243b2938307fa1bec29284c885c31c5c22883c30afe115435683c307ca136c7fe879b05c20f0c1f384430be60d5c386479b88a20f0c2bf93068f13114422a91c88e2f0f0c3c48717044e3b6a38bc3c300a215fc3c4864f091a120c76d822507962e1422181ae8b6f1234228848307861c5c76d82490b6e4e123c4c7890d320b541e184510f36474422a857f0f4b3b6c2df85b7044609249c2879d84521df2124cba705520fcc124479b8f121dcc0dc83c308a2014476d845708aa0acc26d848d099a120c384871707e60f94124839712de2e9a3b9c3c308a20dc451d877313b61ee419b80d3101a2d2474e90550e6a068c5a98fcf14dd040622181008f130f0c7d882e700a21e1e228845702651dfe9798bc28ebb2d9440c8bb080671e243ae803316d51d763c4803316c6116c5b447578ebe2f3a1e1c3c30886111426c8457091a1334241875707fe15e43ae83c90086267c9078249011608945d3876509931c3426e849109920d723aec75d04460a6c1eb86ce8ebb15e41248ba7270a45142db813d039e4adc006926b0c561d145df475787860fb43ab921d04461d723becbdd176226745f0863913a91d5e1e183ed088a123424183c90eae1d769c182a88eaf088414d835717d11c565d3824996ca09245d8470d835e2e121e1c48d09060f1490983c28e0305ac4da80bb12fd1a4e2289306896f0dac4cb437d88a24eec3c384b6806f00dc331865d0ca21a4c32d8dbd06fa3702349c0370492196c6ee837d1bb10ea615a83a9013e324c160c2c718b50ae61608c770efa1a4c1248dcb05723742349c2c10d26325a367c3570002267c88b46a39baa09246dc469f91664632349c2c118ae0ae4648468185da323a33eca3d005a2d2a2e8c5d10c8e18f471b45d18ba2375a33cd379000119ce1ab884e8cb736ec59c8dd68c9f074c18781ce8c9b46348948051009a186e458816a80db01b409e4533a2ea22ea0c6c9f91542291c0298aac8297186c29985fd0e2a198c1ab918d031a1bec1f1861f07e643d432e8e7b0e661cf42f88b59034e052a2cec2090e19052e1ab81851aea0544211905d01aa052a211c30f04661d3c257859c829747b40a5905d078e20d449284231245188610c8f088c371c540c685750df60d5c2f8918d16b21ab434086831e120c9c10c453386ae1c545ac918d0be2063437d85fd0a66186c35191cd1119186e2ba90f11e1114ce1ab87150bfa198c73d865d0e7a) (ReplayFast.packedGroup 6 0x4f3a18dc289050e253a185cdcd0576372211ac3e11e121602044c20f2419017e8258f870c4a18ac31492d100be36740d990090c46179404482350dbe148c195832727060de211ad04b25a2017c80486230112148c7c3862b0c5236740d9832704c218947ee86b90bca049e54887d50b85017e7c3862520964b4436f850d035e1eec29083c3046a0c2c4698fcd069e15dc02f87eb008e113a02fd2b7231a2a14135812700be460c227430b9f0e189411a83c3209606bc29185210a3a4b4499686df0c560c2c0e4857f0fd60fea185d2b70b860ebc44e8a911a26012c023826b007e250c18583c910420c6c4fb43c99e2e470218dc0930c820c6a185cba112c2096c2168a24846b0f0c82581af0a46148428e92d10f7614ec7c386290c4a4cb436f8dcf038e0f242e183af113a2a440068d130096011c135803f024208d42b78b1706160f744b0825b07b10f762f788b7088e1a444a743c9838e0f0c82581af0a46148428e92d10f763e1c31286df1f9a0d3c2bb92cb079246348d983f904d613845bd8649162e0f2c6eb86910512253a1e5c64723810f2696886df0fd600fc11a81a504d6124a1e1c0c703490ebe19684e125a235ac6c787ea86171e2c2128962852f02ec42b89e3085a279a14ac94f160a10b458b424990ae187211ec60f160610cc57a41ad8e5a492a0cfc043226501c603881ad0af2067a0d6c011065e097c1308297052a067c11e8539035a401c1d78f670cde0c2c5b08248835b06b418a830b1a610cbe2598297002206ba04bc0b705c6023a038c071052e0044570807100220a5c11e9001012e138c400407180220cbc14b82950cde199433583c300e206bc30b825d1d66012c1e38879094602ec3768906878700441978297052a06140d7905d18190cbe14b83c30cca004419743c3927e199c3308297052a445c12f825d1c82329c6c48e391986369c07281e906db24844834249849209741b643af852a0a5c18a423d802208f21d1cb61271508f614a8297047a1d0c18a830b1c3d0db670a8c931c36386433d8d96847b0a5c14a831504790d8619c833b14e102460488a8c85c306f412088f2858b329c88b8d8904be097401a855f19864ebc6d3419f852e0a541858315047a0db41d78295074609740cf82c51db6483c6cb8e1718661a74709419f852a0e8c12f8261075e0a5c1b083a3015619c400882e10e86067c7b3849b26961e321d7c66b1c3d0e8e4cc921b04910e5e90d920f17f10e0e2ee911686ef097c6b5436d8cca387a1b0c66f1c3d0cbe0d7898285bb094c3a8423d85ba02ec1978295047a0db44fc42e1835a34c211ec23d0bfe13fc7a982e10e0508f62ff84ff047a19bc1b042e1a4b22ba44cc42dd852a0cbc008829705ba3d4c1b682e11a610b768018011052e0b740d5875f1a650b7614a8011052e0b7470f836d8bfe0a54337866b047a0db44cc825d0156057c3ed436d8092231211ec23d05890d8e172808e86c3199c12482c50e0e1c0c2be81cf0db200349a5432f852a0a5c18542e183560b764988a8884a310ac4f842499c3209241288db28493121463c41298252270419f8a56827338ec34e8e2e8253270456940f784c235aa03ec12901ee04e403e824905c20b2c16e42e181ee04e403e824902520d543fa861685bb03dc09c807d049204a42e142cb9d3a00fc023894321e6027c06642498092193a09cce9d09ee04a407b8139152231bc1b687c3013e0ffc18182cf02b904e627b812901ee0d541d1916b0a52098404f84891ad61c8c76d89e480fb13dc09480f702720d543fa923f0c2e3a748b5809f012a468c62182cf1a5e01f209cc12914c604e429c8e9d025203dc28690c716c20d8c36f851f0f02254404f81b5819a250a09cc4f7025203dc292852b090612241aa904b0e46138c3b5870b0afe4954863412981ee004427b81b5268e179409c8355025215dc2bc92ab204a1eb4292848920961c8c26f83f91aea0acc96482e8827300440da934709ee14a4295848907da04e42bc87270a320d8a0dac0110aea04a600c853f1dea216a07bc12901ee004474e84890dd61b0400c835f0a7e0a4c2e980950aea15e40668b2d04c23a7c1c1872481ef03dc1af82cb049203dc16581b5127d0b2e0dc857d0ba506d61af829302521224361848f199a14343fa8185043213dc2928fed03be0f748f684e50e3e09ea07bc0f702521b041af82cb1b1a00940da872485970d7c07b82499d3e06d6130938a81ef03dc0948489092e3a742e9835f0afe15cc14980950369082673484f2836b0f241244129836a04a41048723004a4e2c2bf81c71d3a27944a88249819a310a104c209025304a41af4209836a15d49558e9d002215b42bc8577041246348df81851aea0fb43a78516841306d42bc856d0aea4aac74e84f7002218048258ccd041220e41499125012a172c4228aa713f224b44728a9a841314346ba83e317d2086496484e5148a00920dac5d3002206d400c853e836b06e40de91cd1ad504e63018ef50dba1c82094c2610e4d02de423928480fb02dc03e41279baa30ac6ec869d1b21040614c84b706d60b2c55a40fd8bc6175c86340b791ea153c53f409d8b9e0d8203fc05d004d01d61a0894080df022c03f806f044238348a8406f80fe2e0493e806f00ea114404587c317a62d7c4ce8bd9075626fa03fc10108a2)) (q (ReplayFast.packedGroup 6 0x5d4032807d034d01961ab871516ce0d740df873f0d8a2194290806504ed053601d803706ae045476d83e507de1ccc32e873d0ca217dc0ab81dd12224c140a68b6710b202be0578276829b4c142fb924901624eec107814d036907761ab803b006e0454399865d0e7a19440ab81bf054a223476d823f05f1076e2c6848082af17dc167835d1db601440df8157054a0a8c4468027073a076c2d08237093601740c5d0a1034d055e488926b260a2d9c42c810904a205ea08ac03b006e08a416a82cf012615e40df835702d622c426485dd05ba451408a85550e661cf4331865104a608c40c582a3087e0f840ab418b806e00ec1ab82d5012608a40b588b1022a08c415181bf0af217742aa91450cc6133c30f873304a6194439e82dd09920b3c119815783ba09a40c5844f02ae071460f85bb1145062e5e580df0322002c0c541dd84f207740ab81b484670d5c0b5823f116108c6159801d24d508a627d88ca822b00ec01b82a524d6179433183e109f600348dc80b10ca21cf42a483570a8a083c0da40378076024c1ab8fb124ea45c48ba81e100864fe404f81150a921794269873d0cc6023c11b8037040709a40dac24d0a0100de1ab8ce7075200dc351411580761f348ba40939cb21a0c16b86fb10923ec42a6403b86ae045401d918d1522177416e86fb069e15d40da909103661f6432e873d0cc632bc87a91b306fa13ec16c8c5308d2121c244848b0b4209a40ec81a1031a08140ff8dd71ac6169c6b4403b822a0d5c01d809306ba06d637d82d320dd045e32086471bb5024e1ab889b00770d6408a8683037e0d5c12390c7244623f405582ab064a0c8c1f88f27113a0d4c08b803b0ade08a417081b3100e164c2ca907704f23bfc0c290ab128608c406f85c903461ebc06280d30406228c2168a9880770d5c44e90c701560d6404990ab02be250c03983c7075a11c44ac8a951baa157401d411786ae091c8638115244623f4155832506463c9c1f883590e7a045c1358627046a195c1198093113a431c055815f12860f1c4aa411786ae091c86381bf022a1a0c91188fd05560c9419183531e4e19d42b785b9036616d42ca8279022e06d21a9c3d506a50aae1ab8247218e02ac47e922306b2045434181bf1db22d84786934b05560d4e29c84e506ea13ec3564247822a0d5c37d857507ea0fcc1f682471e2a2d642f883531e1243ec35e873324c10d4e78a814b06ae0d3c128c19704ed091e12382dd02ea052a123c3ed07e60fd408a85750df60d640df835718da42440d9865d0e7a24f465790f506a6135416c811f0f5e11a40a58cfd1cf646fc2458951084616744518aa1005a094211ac1e10f66353a08fcf15064a3c2208ac3b506ae045422884fb048e143c08f918d07e6249c02391931efe43bc2719092823f047c1238359076a045483384fb046a06fc1ab82dd06fa11bc7bf810509160684058826901b2427c41e8231055e41ec410814886fb0b742ee84fb08a20d5c1f983df07ca485c27286f7064a1a1c1be92c6848f08d40d3811f876a04541ab8247023e0d72123c3f3109d047e27d846f020a0b44781884e822b0ed412383f307c60fd408f816b081e052c78a832505ba2e1c08a84e5259211ca207c3b5048e0f8c1fa811f06ae1f1c2e682dd1e2a0c9473642478ce6047e11a83b5037e0d5c1ac82470bba135c28b82eb238e23249358157009e0c94152840f21fe3e043978183100e1654118846b023e0a0c6384517826a41641b744d789ae069a20dc41b03a9135e16e8f15064a02ac1f183f50a1e139408a90ab08aa135a123c3b506ae46346ba824689af0bac15744d3a1fe3e02207c7d9047246cc2ce811e85bb138c26b84dd09a60c8c9dd4235876a0b7411a83590fc2409211ac5cf05ba1cec1da873d257e13dc1ad807d0a120d5c29185610bba094c3018f811aca0c8c34c8fe5046a3ac42e891b287c302ac84b42dd8e760ed439e92bf0bca13dc03e850906ae0f84175840f05ba068c29185210ac217743018f81259615dc46491c52592055c54283f9078e0f4c3628c6a87c30d6416ec673076a1cec39e85e509ee01f428483ed1aea149c159848305ba15821dac3b506ae2a441f084ff0a090f861ab90c70a2e0c8c1928a91015642ac1f042038b8a080c67a43e186ae0d7447e92231522416417581d50a4a133c1f0846f02d614a4288807d0a46227482285350bde051c2f08e448a6b075449d842d158914a60b5905905d6075411d85ef1c8a2b2406985e08a4b0bac82c835711fa488c272835706ba14745648a030a3300b40d3451786ae431c5488b610a92264a25ccde30972190c31c8e4e897312e4726450b808645d226dc48d08aa22f2266c4a9130112ee11583d8897318f472944af888a0dfa03ec73500f90e5655584bb09710dfe257837f06f616cc1ca44c98cba451214dc66b045a0a6a25bc5410a863532209c6310a16104c27243018602285a255c2110ab1128e3958b15142e295c8188b1a890b239c51843a58cd623e20eac08f1599004e0ba8dcf00260cb202dc0c50176184a01dc3a500b61904136826b19e232e46b38d95007607a402c8587269e0752238c59d10e1115e17180b71599113e2388888888f122405244258162029c4e643dd8aea1bec2e943d980e20a6a1e4c5d90dc90f0e255807b0a6a140a1d7cf831d5a) (q (ReplayFast.packedGroup 6 0x1cc39d942303463a7403e8fed084214444fc81b70f3e24744c5823114ee028c1e1416d8046022c00880730322150439d8195027612b427a807d02da2e446b58355048a097425b8259052620449bc8975016e0c82039c08b027613d40398127032a08d4045807309ea04ec093893f032b0c1c045416d8b86344c548412783460d5c291812682cb022c09d81a300e6411c6ba801102ca17f41ab873b26462a420b2c08b208e35d47858811177204ec27a885f02ca0f940ce4165811600448238d751e16040c25684f5027614242b1893e8117022c0b28073039a027c884416580fa01cc09a808b032a0d540b6858312b614440e582371d3a25440b2829304ba07f449b416580e605ac09a808b032a0d540b6858312b6072c11b8e9d12a24e2c1f98ec102c908de49f82358706180a0e5c08b02da1c0c74e819506aa04d42c1895b05261e14306416d832a0d540458135034601cc11a80111d3a2544358816d0df20fb41f183130d6643dc10c8683064e02dc149825d0146072a0b6c2350d62022c27b816c846b022c74e819506aa022c09a807300221acc87b8683016e0a4c04a80a3107209740e54231923a02f44f541958116472c03e851100220f340458e9d032a1a2c09a816b034601cc4a886b321ee1a0c1af809f04620efc263423185124da40518dfa832b022c0ca8a910b860b2c1af4195811601cc3d680111d3a13dc70485dd0c063e6478a871124d5022e09a816b034601cc1ab85230e761cf428e86b10116049e0a5803b06064c8c093408b83a6446c04591450c9901ce039813b0af215f40ca83570126148c28e816b026a022a0cac073027604d40ca41d785f6280a0cac07d0a2200441e680730afa15e438185731f6204ec29c853702d6075c8228e9d0c6225440ca41d780e604ec0b5807d0a2200441e6857d0af21c0c2b98fb10a7214dc44f8f8d208a3a7431881959cc2398c0b28ec1139e1a5423a4073846215d495580230a6e14ec446856d0aee180403981d706be0a4c0ca41d7846215d4955902480e713dc03e8511079a008c1ab80930a42148c01d83590346457c0a5816b026a0f8418183f91aea057c039941d03ad08c611883570126148c01d851d218e08ce1818126846308cc00884f7046201f449f8e9d030a14dc1198571208a0e7c9c58d750ade2ee40b5916f083e13dc29d850903460abc0a8830307ee147c362849c846714e411a893f1aea3c0c27b90f3046508d62c0893f00963acc9c542338d622e441d14231812645ac8b392670b91075e051895f0bda0a2448441958d62256c09a816b1d3a257c501419189ea1cec67986a510821fec383406b88a214245dc840d10b23dbc2918bb91e16013c20681a5095a13d42288509268205d40cb81730322150c2a88549105a20f4318876f03ae0c54035868523b906460d2819502e605d45dc8f6f0a4610342bb8b17095a14243c0926b173a064440f85d720b624cc98880bb1d72253c2cc8433118215520c8cd6b10be1bec5dc86f7173a3b4c27a84ad259646340c884510a12233431d8839053608cc2e088590a8608c2119c85f0df60dec5dc42319e162ee402781a52682004c6c641918cce199442f40d1846e076411c81c710060642034c3d500d1033e76c8406800b033c00280d084071cf41ad41b59bbe095c652418d831a191421b418d9c66190c6eb41679bb638ec31e8e4282b71cf439d860282af327c7e58dd8829b0ba40114115809241a406091c705cd035602485790781024e1ab8d2b01260534055835702ae06d401383f307ea3c542ee811506ba080c0b387590246056c17486fb069e424439e865d01aa06343e787d71f263a0400482691641056e047815a8407024c0a681dd815642aa0dac093029a02ac1ab91511135059e2ba925113f5055e0a685690125053604983570966389c68f8115a0d20d72049c35727c60d5c0498027109e15e41818115029a45143318fdd07f20d74028864e829b15e41ab86ff027a1bec933835d2252193a08ac3570126213c2bc926b001a45d493281ce812734fc695825718c1022e7d8889f00924544056853280670b5497240278116042401d8033009206fc0548185004d022e019803b01260c5c1fa892707e615e40b58565022a1624399873d01150456284850d011700ec019804921de00ec019938301161ce401d8033009241a42bc81bf06ae0d7426081a7260a143c2c4408b8e7e19440324067997632d422d8cac80cb0d5c13b403380760c5c0498357006e1cec37f872f0e7204f403282dd100e04540198fb122ea3384007816b15ae019c15f84d907a60abc2a18eb10116067c1088279018605ac0a680d302ce28a20a6c7e31591022e09e809f0086080c75f406787b60dca019c115006e1bfc01d831700ca0b7437b813d0e76024c0df8357059e0714151835d00ce022c114816b029a00cc482414d87c2113c0d3408b87be0f9442c8ce501163c9208ac0370dfe00ec03286f70e760d5c036835d260a4eec033c50f034d01961ab803b012600dc08a871516ce17e437b87390e5e1bfc39d864d22ea01941f28859029a04240df82b30a86069c0b98067004d05361ab80370076045439d88a5034d0456036835c80cb08a434f816a806f00ec01b82cf06ae0d7408a8051029a3bc446985e5257e45142ec8b670e2a216408482b302f2) (ReplayFast.packedGroup 6 0xbc4712410f9c760c741f38e2e8113081c0fc8e3b243a360a029c6691c8d0016040875b0ec21db440d87c1000a14c4148833d1c4900c61a3810f1c8e0d5c0ca8ddb1c3238940188e4300a632846378a9101120bb41788e0b1b463b8c13484ab1c8a330471d80e3040a3bdc77740899c4a059c25588d880a7391c1ab8031022e391c712819502823862018ce471c4a065470c88d91c8e0d5c02980890062391c38d83571bb6043c5ee8bdf04d6431c2558e3b0c8e38d41f581c08113166c72383571bb6043c135826f218e33040448c4101ce25aa034c0771471014e1358c6e806300c4723835718de38940ca8e1900a609ac46c40539c8e0d5c5488ca100d2376c087880705060a240b392131882056c1088d2308d6241c49488a3122a014c497415b821e201c72383571bb6390c31f8e35051201a40498283032a38646d1827903e21ed43b0866d0742304422540319c8e0d5c71281951c3200c408b8141a706050208bd0c701fb020c13b40319c8e0d5c6ed810f100e0a0c07e8e3b0c8e38d41f583e7030a38bc08b84111982056c9c18271172a083c6208b13075600c40e5415b9c8e38940ca81411c31045e7238357021e38940ca8e1917ba2f7c08b814180760bb47054117a70601248a890ef0152177c32f40fd9c8e0d5c087858f022e18c407e85e30092487410890ef04e1045e2c78069021e391c1ab811707d610ec39f8e870af6141208bc58f00d2391c087811709fe1cfa08bc3d302b60fda034c10f100e391c1ab8ddb01262f745ef851d0346148c902863f022e390c71d858f028201a4822815b902e3b22034c185218a3ac4318821902ee01a407e41419f820de4758410f9c8e0d5c0ca8ddb1c3238940a08c41021e056c54892131c760814496820f11b1056e6ed8eff02be00fc05585c3242638ec1388205041e24b2087c1411882043c1ab8ddb017a328477f815f198202ac07591df1c69050608783571bb6050405e80f301ce328471a8cc10cd20f9c0538139026a13ca0a0c6330406259408780930c66080c28c413584d2368a087c10f147a18cc1018739147628dc08cc6c9099a1fca087c7331c8d040636f84f90e5a3dbc0d6857510fd03260da8e4480bf00448a2401f821e017c0c481a51f7e043c27b805f021e02ec36f850d003e120c2568c650f72062441580bd034a09fc6308799232639a4060886f00223324025811b201e4ac44ea401f8176253c02f810f0dbe4b4405e8189034a02ec956905518c206143f591ed007e32c460680c9003d017e08c8141021e02ec18c81a5129e168c19885210a3a056c02f80bb18ca1ee49d58e6f0f7e409408081350dd1017e8c282a50b461cc4290852301760c64198849302ea1b7c28682f70c56017c00986e30aaa126c247849703920e24850825f02fe3c2401f889d078a08f20bfc3fb23424a5411e415ba30a05d436f84511ffe3a646e7830d089d050605d814f14ad046608780bb0e5a168c52b410f835e053c418828b017a056c05d810f136e05fc9ae828b02b6043c08c870102821efa0bfc435200627520a0c0bb021e222c29e815a823302ec4db84ed1116058c30c879313a9043e402814102c60a2c05e84ed0952043c0bf908510861e54074913a821f02ec08c8ab9051602f40ad86df023604340d780bb2006319408784fd1fd63bac23789270f1e0f94631415b817606bc0a78a57017626e414581af0f72058c05d8b771a8a1e4479487471d9a209484692571e8e030c89a8b0081a3034419385dd25a215e48a2888500221d0c02683271d66056c06891cb00220134570832725a206bc23d415b864e45148e581dd064d0346068835f05b6471c85591ca81a30c9c0dd819505ca451432886630bba15e40ad83bd0992013435c92d1021a05ac099819b02060344436820f04f23bfc15183710a0208e451b8a290856215211cc4f108fa117a0ddc5751cb208e40dd918d242e1774128909104b20aac15782d30d620b7c1af8caf0546200c027847f02650b4e72c823904a2096415791cb006f00dc7ee42af8556396411c91c708b90aae72c8239231a1774128909104b2119423191cb0547198c01b830307f1096672c8239231a17741289091239619443318575150a485c0dd825908ba0a8c15584d1002206ec3a188330e510aae2ee85752776028c65788128547119423183e084b3396411c918d0bba094484891cb0ca215d400882e10e85094e4b085b10871094672c82390df6472a11cc2390df2396412390aa849b2d642f89192848f02ac0548b590be23c2211cc2391cb207748488b590be20fd42ec91928473077472c8e09046f19440ee90ab014e09da11acb9717a62dbc5f08dab174505260388aa10292291c4fc8aa7125a10d44788aad00320e5455741cd9d3a03320e5d1d9250506de0d5889a833b457c1b1419586b2024a0c8c2b30a9209120b6c50d1db2105c2724165980a345468b869d19b905462cb926c80ff00fc053807e8277375c52f8ddc814709149308ed91e25022e5e681a480e701cc049916b204a0272039c08b02760044039873b032a472c1aa801100e61cec74e807d0a220f34149882902a2384472880a3060a16920a8c01102da022c039873b052620a413e84ad2846114428481650df2241427a83e508d2040c74e90bb1fea04ec0d1815125021bb404584ad0022))))) (q (q (q (ReplayFast.packedGroup 6 0x38bc0038e350006376c31f80170c0a24ac33a88bf2426073c6208029074e167a001c15b006a00ac62080071c6a005c00282231c7612d41d68039198205546ae852f000607d201cc0071c6a00ac6208005044638ec1d6803500721b1c6504039800a00d40158c41000e38d411184b51c760c74717805121dd00d60158c41000e38d400280ef01d232840418cc0805700e40024007808a310401a8ddb000e03b465080e71982020c00240078062253c01a8ddb000e38641a48e24800f011462080351bb6005c002860500aa089c1068e3b02ce368c18e92d3142238bc3d887b501761da43c18761021e3ec465082b505b600ac33680bf1a160e8400387c308b204aa02ac01700620db2022c005008a0894107805391b63862022c0350c0a001490981671c76010c6ed81cf0aae497466080451816368a022c4cb000900e6110815a806b00140ad820b1b46087c017c1171c31005e00b81e11bb600bc01a8089188100d6002802f1bb607842658da303de00d2017cddb007231040178e19040a07ac71d821d1b4500be0028039188200bc6608ddb1942038c62e81e1241e30d476d8d1d113e1aac4b040399bb60784002820703da38ec6d18573220d00be0178c4103c200e40ad8dda8073078410381ed1c763d746d1402f805e001201ad21d1c7500be0f0804324b9005e0f0815a800b360c0028017005e00d4620805d00720ddc548403983c22f745ef89d31c7607a40ff80591b4500d60fc81e7008900be01a90c7152200bc2b48c40805f014c6d18d3f000a00d42128a91218e376c00b8d8317ba2f7c01792d30f620f9c85587a91c5e342c01c856b1c8a070c15a82bd1c16061402a81971aea3c9c1928edc80ab2a448f68031087a06da029c005006a09a4863403d884248ba01acd83006a31040178017000a098c12f8da31ad647ec05387b10f520f9c717856b038600f46c18035188200141318da323f6005c12f8d6b07ce1edc40e858b1c8e38bc1ab829b1c76157c1d585ac806b014c70c8111002e391c34d821511b5005e00b8c41006a014c00b8c4100c22a42029c111097500d60028d831c3200d40fb81e5008b376c1318da2806b00d471d80171882001470c804504d2236a022d0c7022208bc1ec4035800a005c6208e19008a38d46c1855f0b0a18ec2d48d83038600d477f8ca0808b01746c182b511c60b0c0118d0b008204143b2807f1ad5005e00b8ddb1c6a0014022825f1b0600141318da303ce00bc6df8d6b014e014c0658e19045a056a029d1fb0f6a1d842ea8057010a020421384330131011600b8ddb1b0600bc71a80050c0a38ec71e855f0b0a08041d685ab10761ea49ba811107b2097c6b582a1014e368c109803d8136386200bc00504fa431c09a800504fa2a446c181f91c6a03cc017859f074e42b471740059b06005c01e8ddb218e0114620802f03f2014c6ed8cc10156181400280cb1c3209e46ed8e350c7e330420280e70c0a3a9c4ae921f1249001671a863f080a039c02a800481370b0c04d4053998200f46ed80451882039c6c181f9005e015400b90c7015623fc1f38e2f0ad6032c70c80531b4647bc3d387b10fde42ac7178d0b023a364a065c153013742ac6854053807a376c66080451882005c1f38e2f053e38ec0738d8303f2086c04d80531255026e31992b7032a391a030c03f0b8501660308e18808b005c01f85c3007b18140228c410222005c01f8cc107b200f40f08215045e38d471e8da302aa17547598dbe807b011462080171982360c01883e707b212ec71781e1042a386401e856b1b4647cc3d387b1056a0b0c47187ef1a16235422c8d92808b005c6608d83005e04441ec8d7503c2016402283e71c7638bc2af858507564e7c589404583c2085c6d191f30f621ea43f783e7008a38bc685856b1b26011c0e184590e31016666086051c6a3a9c0748405129202ec486404583c208b410b83e71c32368c71782c31ab1005e6608d8319422a446b58017008a3104088805501c2026c12e8da303ce47cc3da8771019606240d28d3e808b2a44022811123fd01166b58a911b0638ec02281e9028101160228e2f1c7632846b58a9100b231041d593550eb63ba48f9814080b335ac548825d008a38bc1b38d831c76157c650803501362a440d88da300b247cc3d387b1056a1d2c07d8111097638645e091d511c5011671d8a91008a039462083b904560252072cd8315220804072875b1dd247cc6d1821302b70f64088c3571c8d039665080e1110e360c10080550abe2a4485f80e51a1634fc1aa81111b4604c610983d8822300d404d81b123e61e9c3d881110e9503966c182011942038402a8035110e157c04d81b1009e03946d191f30f4e1ec415a81310e9503966b5825d152101166c18e3b0abe328401a8d6b152238640ff8045188205040708d831c3207fc2af8035175a1e9c3638d0b17820e845ab40459c32360c02283b9247a368c3d382c317822d5c6854017837a3304650809b0c0a38d4072840502b631040bb8e3b1c7a0ca4717804502fe38640ff8d5d1b46085400b892482ff0114115801700e225720bbc15b188233046508e3501ca026c12e8da31aba079470c83fb07760e94723415b998238d465080e5013638d40ad81e70281056e6608d5d028309746d14087875a021c29683091ded04c607d8130822f) (ReplayFast.packedGroup 6 0x14e01a8045231a2e7439680290dee00f458b86fb0bf200bc175829b097620e431d88cd0102207c5dd89330176011e029894e808b1cb401a84ff00521bdc01e8b1706361bec30085f90bd600bc26a83e307e6016402282eb008e3c247348bcd02be015473d8c2b1cee065c03380bb04b601844a740679266374a02ac3d90536084c02a936d162e0c6c13d819700960f1c03f8d3a80ab0f1c58b831b0c0a012c4a78c6500a6285c0b2864b023621340cc89ba80a710cc0e8404b878e014a023c491091e13742f8938100a9011693e9192807b012c01486f70df618042fc8035005e135415a803d07e601142c4849508aa17c41ec81e100aa011c877889503b208d202ac3d905d6015414d821309b50116014803d0096011437b86fb005e135427f84dd23260bac0c291ed04ee04c413d403d8e5a00f403384e10db6022c230406780521bdc396808280971cb401486f70096019c2708083865a00f2033c04b008a00d4396918d103e0f6436d80290bf218c42a385430dee00bc26a84ff09ca019c1f28b9d007a373c0bc812106c201fa033c04b057e148c230404b8e5a011401486f7009613741968756809700bc26a802907c61bdc1f983ed0e5a00d42fc86310b1e1bec27f84e51cd2464c0b082eb05fe2c5c0af831b078e069469d807f052e0922022c04500521bdc37d86010bf200d401784ff0c5a012c6ba80671d6a099c06b85f1049a508402a85550cfe05ea033c4d50dee35d439686fb0bf213fc2438499092e12342098e6923260ba40bd82a51129012e21e83d30e5a463436d82670832121c956808b0079011621e872d00521bdc3008035005e135427f939125f246543bc8521093212341cc841524f6035c0228b9d119a20e431d8806808b13546ba919302f619fc44a4029805e35ac0148045000a411487c804b00ce20fc3af86d91b9e0b32033c43d01ba47344164045806a4e2c01487450c5e26c46628497229500a69c58035005e13fc01487450da61c2435386a109aa093c6b58e69008a1d1201cce01007101168e680c11c020e342f4916c80534e2c12790c71ad600d401784d509fe00140148083100e185c29183d9129e47346ba87f1047a10b40338a1313661c24833825b02361b5c36a92c90b7a0112014c0290107069430b4029800a00d4403938b005e185c29187f101063fac35490670db200a475e40839ad635d486383d9239a4e2c127802f09aa13fc964808300ce1c2474d8fdf05d1019e27f86a10dea39a403383d50241020e00290c704fa014a01ac5ff006901761e99178807b1d7c40f402f811200f404384ff0e0a3ff4041802f00ba445c0468d7511a22b82046d11717d602845f484bb23263c244f0810908a5022601e8087235613fc3828ffd005e01742848693222e0fb41f191930a5635d49b4808b1db9021e01e802f0db21b549c591170df245dc6ba82b0810b0fb488b40839c1200f602e83110079020697a84b117e218c202ccbb90e8900f601e86fb005e41648af81051e061cdc02c803d0bfe00bc02e8080807b431c02e803d0ffe0a6c4cc866b005e0164040c7450a221e7c180403da18e0cbc01e40678a1e39a4046403d80ce1fc402c803d100d01fe11e894e80cf01fc03385230c2e01fc033801b8a46006a03fc5ff0cde431a033c05d00fd00be02e8067011e00bc03fc0590e8900be02e802f00cf017402c8511070d00be0178ae080bb1d4c04086f900ce017402c85ff00e613fc88b83ed1c722fac03f84511cd2057c050408180ce445c033850700ba1d4c02c83ed1c720fcc1f685ff00e613fc03f892720ce5094023841b090e43bc20c407f900e01cc17d83811401019e3a984ff0df60d5c37b918d048e42ac233406181d2019a02ec75300ba1bec0ca802722bd017602c87530bfe201c30080730046445c1f683e31c7201740008beb17d2057c77f80c501523a9c20c859910a5017688b805d0ea6016427f82f517d62fa415682ef0c4101763a985ff00e613fc36c88a50bfa445c5f5800117d239a40af4059803201641888e6f1a6101660d7802300af00141ee934680ab06fc0a640538176244c51e8a1f158e2602022cd09007b1904001403990661c4a01ac071218d00be14c836b005a2ada015c637118500a605d8a3d0c2a1b441a5828f1225005e16e811e800f369c075831e800b13e40d6400380620a2c0188003035e34fa001c03d0006376c71a80f1194203ac66080f3188243146ba807e8007044400280031c860f640038c41044203da003c0051942000c72180e104ce3302002c007000a014a003c007045a0f62003c007188200146d180031c86099c660813901d20f9c71a4007800a368c25d802e800b000c1328e42800700140018007002e00aa003c003000a001c00bc20b02b5001e00380171bb5001e0018007000a181433a86770422487476d90fe802f001c71a863f0006005c002892b041e08341088c411c32021c71d4003800e38d400b80050c0a368c0018ddb0c7e00a4015803518824b4c50887b50f6e202440e8e25069238641138e3b0cea0eb44ac810b23ee0f1c1bd855b04a500d66d18029000a0894017402b9bb6001c71a800501e203ac2dd8ca121de3302014c0031bb6001c71a863f002e001476d8e2f005203c407580f31942330462083971fc648742ab83a113a238ea014c0051db6)) (q (ReplayFast.packedGroup 6 0x3c003803b237a015417180430032013c50780618682281a027c2f50f8a2b42021c007005e0154018803b032a003c0218077009d01561ab8053a18e0774548404f812e0b8c22b85ef1595010e0038031005e0d5c8638a91015600ec0ca800f2156025c17184570bde2812017c02f000e010c98f80308087001c017803f99a24e0c505402f800e00bc85b8293224e0002017c02f000e09849c1807105263b6c01880011c92484c72089e50c6a1c94403402f800e4e2c49f80ab002b057c000400f800e0ad4018800f000200547c68479271500561408de1141609545b0803f23ca3622007c357032a003c8638a910076077405b400f832a0d5c01882b51f62003c0e991870a7600549388d65261a009606d838502d5005615a800f03a614e48c3801516c24c34185824b1b660aec6d740159bca032418582bb04ae323a007c2b5001a003c024804d18de3794122854905622ecc12b8a08800f17ac00382b5002a0d5c0ca8027004a01540328fb1223a45d403687330cc61974021819f1676288c51081191439009605b81bb22bd005600382b50002009478a926b002a003400e9175239609f414982fd2306114a012c00717d22fac00082b505021b3c0af899f07ea00bc0548e690bb60094930891122ed001e0278061000e014c0008beb17d21b3c0af899f07e60fb41fa80a91b1238c471c85db10d2387c3788e410cc23e02029c00700c2013c2ee8f1504c201c47788f811c820b14724400780c2001c78a926b239600342bc91752386073a003c05300c23d84704922100920fb487780011bc2330c7208e39041e001a029c061009e3f340338f611c124884024821100a5019e0308f152396484c0004007868e001a030c04f06ae065403080650bee1944331865d00ce01b42a2806b041e1634489406d80ca198c39983570bd601dc036926b01622a3c4b3894112d23ccc816406d80ee019432e86630ca217dc399819506ae151445c806b149e083c0ed406b8af246e49078edb033e16ec2018b3b1245019e78a80fc80cb019403383f307ea1cfc77885d911a61ca4223925a80cf01940348ef10bb215e499192bf11a60d5c39f872924b6122427d80a507ca253432d813b0c8e055a032c027032a0d5c033806b00ca01a60348b4680d715e499185e505ce3ec42a6861a80cb15e499180671de2176446981b9009a01b403f806b012601dc1ab857926460ef4086871516ce3bc44698ae502d201940cb85db09ce06043cc886f04e64c0c107858d12cd01ae469857926463bc42ec8067077a06e4026806d00fe01dc1ab88b90e2a2d9c03585db10b213ec52783570cb61ca4244849704e6083c63e858d078a254c24f407f86ae22e432d807f010241dc0624081892e1ca41a1407fa6da0312036c3570e2a2d9c0498905020601ac0cb813307364ec2035c357015e4d8a033c5792646234c013911b0dde0192030c027032a0d5c0278061231a0fd46ba80670bca01ac1728f0308cd01ae2ba81bb05c61aba033c237012d0186013819506ae013c2ee8f1524d6018427d83e907de468426991b300ce06ec04b909080cf05ac17281d51ade0f2a030d26b01660d5c78a9217150a3b642ee8027032a139403089470bca0b9401283c880c3065439980a30339013e27f804f06ae1bdc02a80291e2a49ac76c8a85242e3c4a02ac6fb0bfe1cbc1ab860100aa016403380611171019e28780272236045422880d480c30184016828d141d0186572805b868219f202cc1a7012501560ca86fb0dee009c27f926b1db2003400e80b322ea0b9c02a813319ca2f241768bc480ab2f3c5e893ba80a743bc13a404f89fe013c07a806d06bd013e027812300da00a433c926a809f22ac27f80290526097478a926b00a6013c4fc937903f9013e02793a7194e02f44944053a74e08c4653404f898a034a025c4ff0e12060c0138688807313fc42080390d421c1201cc8410ff63ff2014c01b005200d60498d448053006c014918d06ae445a014c01b005e13fc0148039006a3e640a1801b09fe00bc0148039006a0c9c3e580290c0217e400d84ff005e00e401a8f99064e06cc0df868b1cae05ac36c83ed0bfe02e419687eb02c200fc0008e9d0dd6121c35d8e391d7a0ebc149804590520e444fc403d900e140421a8433085a11240fe8b9f072100e60ca80270a2900d6017801b0052135427f8d751c120d548d684bf0df22fa48c940298ea6006e00d8029035e1182014c01b006a00f43a280290dee1bec30085f9005e135427f83ed07e6011401c81ab239a2e1429e862080731d149b7827d09aa473401c8455232639a449381e302be0bfc14d81af078e34ec3c7805b08ee48645a34045835e39da01ec03d00362b8201ec029222e0fb400d8035005e00f471c804b0daa0112025c4ff0e0a1a84022c3ed112a201c02d80dd00b900f688b802f239a224200dc01b222e00f400d802907da2e3a01ec01b1d3a00a401a802f007a217ca11848309123eac58b831b222e382471c83e3239a35d496483d9179a46b4116804b12a20112025c6d50df23062022d42307e6121c27f8e9d0bf21c1444186bb009601fa01ec01b010a00a200dc0290036014c01a804500521bdc01e872d0df601542708171057e013c099806b0fc1015639680350052011436d86f709fe3f9401e8bbb173a207c49980bb0529) (q (ReplayFast.packedGroup 6 0x1748b988de804b00940e3800f00920d5c0dc90ef27061fac40181d904e10096007804906ae3ec488e8d352706454498688110049003e049800f0e5e01f40178007004f46140d3400f812600dc39d85230a3a012c0078ed900be0ff2007c04b001e06541ab8c6f1172009c02786811925013e1a180bd0761012e1ab804b18de009c193404b806e024c28e85210a461cec1ab805f00960ff403981b909be179c18180b51b9e0a9416b846d1f0a04843e1404b812600dc291873b00be01cc28e82d50d720ff201bc059001f024c0ca83570372068c003801d0062003c01b81c7038a0c9c7ee8803009609b405882b701b220f4068873f123216d433a84452179012e04981a3000e00c4193801d038a402c0dc823f0ecd00de003801d061e00c401b809c80871b6401b400f803a04f400380310db20c3c455800f006f1f3c0d34031803a001c16b8031006e0d5c30340378db20b5c7fd8027059e0d7a018c031003a0b3c017835f006e08840004037803a0b3c017835f04ba00049098e1f1c82369c0f9814880630074167802f06be1b3c85b402f86ae0074003802718de0c940178059006207140094031803a3b6c114402f805e0d5c013801d05aa010c76d857f00a20e2c003877b037201e2017c73f005e1c741ab8027003a0b5c16a81b9000e36742bf8229008500be39f800706ae009c6378325003a0b5c16a81b90e52122412088f30afe11b200ec01906ae3e340004019806200740b58019000e013c017804b141500be0278fb124ea45c4017809f0d620ae41af80370545013e7d890d302ba07ec458809f113e45140138fe6806300740b58019011e075411d85ef006200be7d89275228a3bc472a88b0803b00bc505802f0062013c0ca8de51dc607ec02a808f01920b1c00e825719d50156003802f18de013c192809300323ec4771846d0912122c39f872904da062a027c02f009706546f2804f012500be00c8fb1000e142c93a854d09f611bc2f2834d00020a8c19340199f6200bc28592750032338437d8000803304f404f835f027a00bc93a85ff004e027c00c880700b60dba017c13d000e31bc025802f0646015202dcbb30512140202ac055001d012e0ca8a15013d010e0b58ec5113d00be00386d91f620cac7718e9b09fa05ac972889e803b0b04064400f81260d92003c00f008600bc1ab8007003a31bc46f804921de012c399805b00ee09c413b84cb0cb204dc03a896880b700bc025873306ae001c00e88df141e016c1a1404b805e010c1ab8007003a31bc02490ef11be0aa4007806100ee00c45a3805d14e62b9c025833f04e209dc53384ab0e36063427981731e4d0186003800f00c2017451d4061801e01a200ec043270600740178093032a0d5c00380559bca013e018805505da323c12b8dc8803b3b640078043005e024c1ab80071dae4c147bd801d03221d5405980b10156018403b8055009e1ccc527850f00ca13ec272406582d6227c3e18445151e2592030c02f009e1ccc507801d032202ac146802f0126001c02a404f805e003c39f802f032a001c1ab801d032202ac159853b008600340e78685218a024c277804e80bb17bc018404f9bca00c40278054803b010c9c1801d00ba283c0178195000e0d5c6f280930062015419f804f04d23a241a1873313cd01760178195000e0d5c6f2800f012601dc0188055168e1ccc5278e8904d2013e1788b4304ae31ca025cb4d06822b9a00ec02f003a010c76a934b054e4c1400786330e7e05b427d800f000e05ac02580310bde2d22025c077141e28cc51d400f8086001c0078ed700963fec3aa801d0eed012e0178043027a003c76a81c506ae001c63790ef038e3b5c39790c504e209dc0ec81511082012a007c02f0e5e013c007806115c9003e017800f06ae001c0328c6f01720174027810d0e5e05f4794882500ce3d1c07f4065809e00bc049851900ca0174017872f00cf016c5274065809e00bc3978739100e010c032938306ae061c6a5894080cb013c017872f00c300b41b4405d805e0d5c00388df0086003c72c90c500ba09149a585410a92060a02ec02f06ae001c46f809301560156018902704ae3262027c00f146e010c026802f06ae001c02788df00aa20448f34055805e0d5c003804f11be283c0218e59009a1cbc39c8807027a024c86281c7147a13343c3902d15c621ec2738f7d0e12015428d88410162108402e80c4809f283c017872f0519003e017872f032a003c027806500d6283c030806702d61f94739406b805a034c033851280cb013c01780430126003c003851900c9019e35482e680cb1cbc51e835711be04f40ca806500d64e0c033406b838a280a032c6fd00c9019e1ab8bd111be3b643978739100e024c0ca8065230e1bd42f984e501660152032c2e7140501565e888df20c24d2c06791e700aa3fac0cb816b09d2128407c404f946e00bc397819506ae001c0a382e70dfa1bd40278c6f0be63b640328245016613942878a4f17a101960178357000e0654397814705ce010c09e81c5009e31bc76c85f30dea1bf43508739100e43142a085e300ca02c436282b7149e12e45e885c709ca05ec08383b30d69019663785e3218a015452786970486245c13c4055897212ac13c404f80864e0c01786f50dfa1cbc1ab80070552237c527850f0411010e017819506ae) (ReplayFast.packedGroup 6 0x9c52b81751d9e253c37189b90c62163c2cd800b0f721b24435400b82ea1b6400985fb1776096c130811b198e0b440198b7b1a9e002a013c001000602ec0038026802f0004003802f0022000c05d8b1b052a000430280bb1d9e005a018c00101763a74023402f8002000c05d80070d7e295c013c6051e3e2c6a00bcf1f14ad001e000801f0007000450b800313d2001c51e8f951301001e0008a1713d2001c0158101252e28ec2008b168007000400180bb002e28f4240854b01860374514802714761d0c1db8de100e22c5a013c001000602ec00b8a3d0a961b645dd825f0676374a007c0bb001e28da00bc0011d2e000e00083190176226448989810612005c51e80270036040494b814f0b4628a451d8b170a4617bc2168e151bae000c14d80c709760f4200bc0bb13024cf400b8a3b053a17ea004c0bb050a244a003c00103120ce40d58d36800b00040048a17000200140048b190002001c58b8001004e00244a780298d9605a47f04025887a018c61e40078022000400486be800b000400286e7004a1afa002c72d268e00142ba80070ba5008e39586d31f8e008c30c4027800218540048001003e285a00dc0dd0035002600c8027017628dc2409199104e3e840048980804f02ec01382f71451009e0008019004e185405d8011162e244c14786f31301009e0008027252e2c5a013c001017626042498913084e0a3c0ac814f0a4648a47ba83d9061208ac9004025800202ec012802b1476015c51b4025800202ec00c80250c2a28ec0ba8c89000214448018b171b32208c3fe842f02ea1b7c2868a29071e13fc01384e5079e1024506840a804f0004248848f03421adc3894025817628ec000801920062c5c6cc801d905e1fa43d0401b998a32243178c14802747e436c812f0025006600081d0802f0cec18481450f4500560088740801f02ec266898106120d42006c60b10ba21d443b85af1f42051422684a5066e194c0c9874c801700040484009828a50ba003c001037206f400d40018002002c049803b00121cec021800680130004005819500760d5c0048093001a01cc28e8523024e068c17285750466052a006c0010016065401d83570012024c00380270e7d002e005803506aa00048e5800d01560054005803506aa00340de82ff00021444284807300fa068c1878011079a003c05c80ab039a42ac060815f09ee3a7487982cb0b9205ac78a86eb07da0f8c2418487187a005c174868b128e15d43cb80250d76058447b83af0ec60a0c3e98c2c801f00d4005835500390036000800b10c63822005c00100164e2c0078e9d06be0a4c0e6904880170004006800b002200641af807d0a220f34149911700223a7495f8f8b012a098412e868d0fb62abc06681a9153500661af800b000200a43008073037a00e40068e9d00220a4c130825d012a172481b8391008a508c1f289df1159002e04e800d0002006400e802f0016177412f8fe7128e3e041758293000e4b440008149047e0e4402088dd034d00be0068001222e3f9c0068019003a097c01785e522f6069a017c019000e0c9c2ee8fe71e5a07545018ac9159e23c449c401d8002472a00cc0010052003e1af829304ba00049d381488017002c006c00f000e00341938d450032003c1f183f51aea43740d340199a8a003c003800d0002135401483f500320bac522857508a2402c7f390fa8033003c00683f307ea42ac0538007034e471c19390a11a4e212a007c001001a00a41f6807310be29146ba92c8801b000405590ab001a142403986eb05c6120c00b400d815642ac1af87f51fce17741f983f500020034848905908de0bac0eb400d81560fb41af87f51e2a0f8c0af8185001a2f34347400d86be0a4c7f3800108a200f45f7400b8002445a004c097033a06ec0294001806a003c76d8001001248848a89127015a13dc1fb8523039a310a004c001001e3b6c667816b001204f400c800d06ae002a006cedb18de0ef492d88b08017006401a8001001e068c004813d216e15e446992bf0d1a073c005800d01be50aa00cc0350002068c0078edb199e1424004813d00be006400e806f005e15cc22085c90b22164c0e784b1093a002c092402f801e3b6c0008ccf027a017c00c801d0012098403e8511079a00bc001401d82d60d7c76d8c35190e227a00cc00f1db600240008035027a148c28e85f48003002400080310032003c1eb8031000e3b6c7ee804a80330c9c0034001801e486c9c18019003a449c024835700010066003800f00323b6c1148326803b003c0038019059e4e0c193401980e6468c00e40098022001c0078edb027a00dc00c857d069a3b9490d81cf1fba003401f81750f9e00243708611195e0b2424581a104d243fc81b403f8022069c01a4019801e004401b83570032065400381b9007e01342688fdd0fd600c2026c011006e06540078357003200fc00380351db606e4026846f1efe04b480581a70916222200cd1a30031013601b819506ae0044007803f039e15e40038edb009200c4025c6b907fd01262b98537001e061489381df09d500fe024804d00620b9a01bc011001e00dc2bc88a6806f01c401f402f9c8218d4724402589ca1be487d400f801e470c149807300320d7c430809e801f0d5c049800f00920094003873d0e760d6c0d190ef2706001c03e827711a6)))) (q (q (ReplayFast.packedGroup 4 0x285c801800f801e28f2009c0010016260450b8007050e2c5c801813f14790026000800b1302285c001861503120bcc570828700122c5a005c0010006001c30a80bb09da00b452b911f1636004c739800b090a008c58b4013800202ec0018615000e00b48368a568017000405d8fa9129d0026000872b000e000c30a802b001602ec0048a3d13d2121481784af003210c4489400b8002128a004c0bb147a47f44f4400780022e4a001c001000600244a780010006001c1448b16800f00040018009142e004435f8a57000e44b458d888f0002001c89680030012004435f8a5700162c52003c0010006002400886bf14ae2c5400390190017000458d8a1700560e548c784210942129c242837f0031001e00080030012285c008801f0e85000e00b80110002005c00180bb129e001c58b801300162c6c05e802f160a182c013844300320e3c4dc85030eea1ff47ab840909862172017c00101762c6c767939114ae030c0b18345031d009e00080030176001c58b801300162c6c3058e36802f000400180bb0d7e295c58a8013000e0e5458d40138002002c00180bb0842005c58a894f085610c40098b04802f002c00180bb0022000458b8421129e0a54219801387a60e4c00c400b800200bc2888605000602ec0038b1b00222c5c3cf8ab9002e) (ReplayFast.packedGroup 3 0x3ebc00c84b10886455c007800d259e1212009c001021a046c8fc84848023244c00080030c2a28f4368800b162e285c147834b1301003e0008113145100260008007002a000400186150012285c58d87b90d96001c0088e9d162e00644dc894f006201ec01284bc801700440034009800202ec0038003004200240088b168013000443e87e90176000c30a89131f8628f2003c001000e00243dc80030c2a002c35f8a57137204a48be400b800200243dc80070006185405d936b130100260008007000618540058a17099a00244f48017162e003c00d8a290852007428d400f8002004c005800f142d005e00080130016)) (q (ReplayFast.packedGroup 2 0x1c01580568017000405d80030c2a001c0058b1712260034007842d0665003600080030c2a02ec004801b13d20cd40b7862f000e244c147841d01864e42004c0010006185400880bb163600247f88a56801300040018615000e14440058b170022051c05d8b1b0da2253c004902d10ee3e844dc81450026) (q (ReplayFast.packedGroup 1 0x1cc458b800d0f72002c50b894f000600a430a40058002002c0048007001e295c74e8004801f000400687b90016253c50b80030c121852006c0010012) (ReplayFast.packedGroup 0 0x40048007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31809 : (runProg 6 (evenMask 217) (s31809,get4 s31809 0) p31809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h72 h76 h78 h87 h91 h94 h95 h102 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R Z5122 u78 78),Z1005,Z1005⟩,⟨(R u102 Z1995 102),(R (R Z6739 u30 30) u94 94),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2777 102),(R (R Z7688 u30 30) u94 94),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z162,(R Z3986 u72 72),Z162,Z162⟩,⟨(R u22 Z1213 22),(R (R Z5370 u60 60) u124 124),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u43 Z2225 43),(R (R Z6973 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4749 u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1414 27),Z5769,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7255,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3205⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R (R Z4918 u60 60) u76 76) u78 78) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1771,(R Z6248 u16 16),Z1771,Z1771⟩,⟨Z2574,(R (R Z7456 u30 30) u94 94),Z2574,Z2574⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z5163 u78 78),Z1027,Z1027⟩,⟨Z2049,(R (R Z6797 u30 30) u94 94),Z2049,Z2049⟩,⟨(R u87 Z2820 87),(R Z7762 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4243 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1279,(R (R Z5409 u60 60) u124 124),Z1279,Z1279⟩,⟨(R u43 Z2243 43),(R (R Z7005 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2979⟩,⟨⟨Z478,(R Z4789 u72 72),Z478,Z478⟩,⟨(R Z1491 u30 30),(R (R Z5804 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2480,(R Z7302 u16 16),Z2480,Z2480⟩,Z3258⟩,⟨⟨(R Z776 u95 95),(R (R (R Z4988 u60 60) u76 76) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1837,Z6364,Z1837,Z1837⟩,⟨Z2626,(R (R Z7534 u30 30) u94 94),Z2626,Z2626⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1083 87),Z5201,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2080,(R (R Z6852 u30 30) u94 94),Z2080,Z2080⟩,⟨Z2852,(R (R (R Z7790 u30 30) u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4554,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1317,Z5633,Z1317,Z1317⟩,⟨(R u45 Z2308 45),(R (R Z7141 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z519 43),(R Z4854 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1585 27),(R (R Z5860 u60 60) u124 124),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2511 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u22 Z894 22),(R Z5024 u76 76),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1882,(R Z6492 u64 64),Z1882,Z1882⟩,⟨(R Z2675 u124 124),(R (R Z7602 u30 30) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1178 87),(R (R Z5300 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2178,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2178,Z2178⟩,⟨Z2879,(R Z7848 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z354,(R (R Z4724 u60 60) u124 124),Z354,Z354⟩,⟨Z1353,Z5739,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z7217,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z618,(R (R (R Z4891 u60 60) u72 72) u124 124),Z618,Z618⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z6028 u64 64),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u49 Z2527 49),(R (R Z7425 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3357⟩,⟨⟨Z989,(R Z5062 u78 78),Z989,Z989⟩,⟨(R u102 Z1976 102),(R (R Z6590 u30 30) u94 94),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R Z5138 u78 78),Z1009,Z1009⟩,⟨Z2017,(R Z6764 u16 16),Z2017,Z2017⟩,⟨Z2792,(R (R (R Z7697 u30 30) u94 94) u95 95),Z2792,Z2792⟩⟩,⟨⟨Z167,(R (R (R Z4040 u60 60) u72 72) u124 124),Z167,Z167⟩,⟨(R u22 Z1217 22),Z5377,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2229 107),Z6980,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2942⟩,⟨⟨(R u65 Z449 65),(R (R Z4755 u72 72) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1419 27),Z5773,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7260 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z724,(R (R (R Z4934 u60 60) u76 76) u124 124),Z724,Z724⟩,⟨(R u102 Z1776 102),(R Z6266 u16 16),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2587 49),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1031,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1031,Z1031⟩,⟨Z2057,Z6819,Z2057,Z2057⟩,⟨(R u87 Z2828 87),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z225 65),Z4294,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1299,Z5413,Z1299,Z1299⟩,⟨(R u43 Z2249 43),(R Z7021 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2991⟩,⟨⟨Z483,(R Z4794 u72 72),Z483,Z483⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5814 u60 60) u124 124),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2484,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2484,Z2484⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5003 u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1852,(R (R Z6416 u30 30) u94 94),Z1852,Z1852⟩,⟨(R Z2650 u60 60),(R (R Z7569 u30 30) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1098 22),(R (R Z5244 u60 60) u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2092,(R Z6882 u64 64),Z2092,Z2092⟩,⟨(R Z2861 u64 64),(R (R (R Z7795 u30 30) u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z309,(R (R Z4612 u60 60) u124 124),Z309,Z309⟩,⟨Z1327,(R (R Z5644 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4861 u72 72),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1630,(R (R Z5866 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2515 113),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩,⟨⟨Z929,(R (R (R Z5039 u60 60) u76 76) u124 124),Z929,Z929⟩,⟨Z1887,(R (R Z6536 u30 30) u94 94),Z1887,Z1887⟩,⟨(R Z2679 u124 124),(R (R Z7634 u30 30) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),Z5306,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2203,Z6934,Z2203,Z2203⟩,Z2883⟩,⟨⟨Z360,(R (R Z4728 u60 60) u124 124),Z360,Z360⟩,⟨(R Z1358 u94 94),Z5746,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2330 45),Z7228,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u45 Z628 45),(R Z4897 u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6074,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),Z7431,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3373⟩,⟨⟨Z993,(R (R (R Z5070 u60 60) u78 78) u124 124),Z993,Z993⟩,⟨(R u102 Z1983 102),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2731,Z7668,Z2731,Z2731⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R Z5147 u78 78),Z1019,Z1019⟩,⟨Z2032,(R Z6776 u16 16),Z2032,Z2032⟩,⟨(R Z2809 u23 23),(R (R (R Z7733 u30 30) u94 94) u95 95),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4111 u60 60) u76 76) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1226 u23 23),Z5384,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2234 107),Z6990,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2956⟩,⟨⟨Z462,(R (R Z4764 u72 72) u78 78),Z462,Z462⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5778,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨Z2435,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2435,Z2435⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z749 u16 16),(R Z4943 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1802 43),Z6296,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),(R (R Z7503 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1036,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1036,Z1036⟩,⟨Z2067,(R (R Z6830 u30 30) u94 94),Z2067,Z2067⟩,⟨Z2834,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4457 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1305,Z5598,Z1305,Z1305⟩,⟨(R u107 Z2273 107),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4798 u72 72),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1518 u95 95),(R (R Z5844 u60 60) u124 124),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2495 49),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3298⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5012 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R (R Z6458 u30 30) u94 94),Z1862,Z1862⟩,⟨(R Z2654 u60 60),Z7586,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1105 22),(R (R Z5265 u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6895,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R (R Z7811 u64 64) u95 95),Z2868,Z2868⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4698 u60 60) u124 124),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1336,(R (R Z5651 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u109 Z2316 109),Z7192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4866 u72 72),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5870 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7401,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3324⟩,⟨⟨Z933,(R (R (R Z5044 u60 60) u76 76) u124 124),Z933,Z933⟩,⟨(R u45 Z1905 45),(R (R (R Z6572 u30 30) u94 94) u95 95),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2688 49),Z7650,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z5311 u60 60) u124 124),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u43 Z2211 43),Z6947,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2887⟩,⟨⟨Z369,(R (R Z4738 u72 72) u76 76),Z369,Z369⟩,⟨(R u27 Z1365 27),(R (R Z5751 u60 60) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2336 45),Z7234,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1731,(R Z6170 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7443 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3388⟩,⟨⟨Z997,(R Z5081 u78 78),Z997,Z997⟩,⟨(R u102 Z1987 102),(R Z6688 u64 64),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u22 Z2752 22),Z7675,(R u22 Z2752 22),(R u22 Z2752 22)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5156 u78 78),Z1023,Z1023⟩,⟨Z2044,Z6788,Z2044,Z2044⟩,⟨Z2815,(R (R Z7737 u30 30) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z194,(R (R (R Z4178 u60 60) u78 78) u124 124),Z194,Z194⟩,⟨Z1245,Z5398,Z1245,Z1245⟩,⟨(R u107 Z2239 107),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2968 u60 60)⟩,⟨⟨Z471,(R Z4780 u72 72),Z471,Z471⟩,⟨Z1466,(R (R Z5786 u60 60) u124 124),Z1466,Z1466⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7293 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3238⟩,⟨⟨Z755,(R Z4982 u76 76),Z755,Z755⟩,⟨(R u107 Z1827 107),(R (R Z6316 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z7526,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1041,Z1041⟩,⟨(R Z2075 u38 38),(R (R (R Z6848 u30 30) u94 94) u95 95),(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨Z2844,(R (R (R Z7786 u30 30) u64 64) u94 94),Z2844,Z2844⟩⟩,⟨⟨Z247,(R (R Z4541 u60 60) u124 124),Z247,Z247⟩,⟨Z1310,(R (R Z5614 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u45 Z2300 45),Z7114,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2999⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1578 27),Z5853,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2507 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3305⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5018 u60 60) u76 76) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,Z6472,Z1876,Z1876⟩,⟨Z2666,(R (R Z7598 u30 30) u94 94),Z2666,Z2666⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1114 22),Z5276,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2155,Z6907,Z2155,Z2155⟩,⟨Z2874,Z7834,Z2874,Z2874⟩⟩,⟨⟨(R u87 Z343 87),Z4714,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1343,(R (R Z5722 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u109 Z2322 109),(R Z7201 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z588 u16 16),(R Z4872 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1670,Z5976,Z1670,Z1670⟩,⟨(R u49 Z2523 49),Z7411,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3339⟩,⟨⟨(R u87 Z969 87),(R Z5053 u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1931 109),(R (R Z6582 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R Z7655 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,⟨(R (R u87 Z1199 87) u95 95),Z5347,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u43 Z2221 43),Z6961,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2891⟩,⟨⟨(R Z379 u16 16),(R (R Z4744 u72 72) u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1383 27),Z5756,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2358 109),(R (R Z7239 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3189⟩,⟨⟨(R u109 Z664 109),(R (R Z4911 u76 76) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1756 u38 38),(R Z6230 u64 64),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2555 113),(R Z7452 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3394⟩,⟨⟨Z1001,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1001,Z1001⟩,⟨(R u102 Z1991 102),(R (R Z6722 u30 30) u94 94),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2768 102),Z7680,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1006,Z1006⟩,⟨Z1996,(R (R Z6755 u30 30) u94 94),Z1996,Z1996⟩,⟨(R Z2782 u86 86),Z7693,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z164,(R (R (R Z4037 u60 60) u72 72) u124 124),Z164,Z164⟩,⟨(R u22 Z1214 22),Z5371,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2226 107),Z6975,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z437 65),(R (R Z4750 u72 72) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1415 27),Z5770,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7256 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4924 u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1772,(R Z6256 u16 16),Z1772,Z1772⟩,⟨Z2575,(R (R Z7457 u30 30) u94 94),Z2575,Z2575⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z5164 u78 78),Z1028,Z1028⟩,⟨Z2054,Z6801,Z2054,Z2054⟩,⟨Z2821,(R (R (R Z7770 u30 30) u94 94) u95 95),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4244 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1286,Z5410,Z1286,Z1286⟩,⟨(R u43 Z2244 43),(R (R Z7006 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2982⟩,⟨⟨Z479,(R Z4790 u72 72),Z479,Z479⟩,⟨Z1509,Z5806,Z1509,Z1509⟩,⟨Z2481,(R Z7310 u16 16),Z2481,Z2481⟩,(R Z3260 u95 95)⟩,⟨⟨Z813,(R Z4989 u76 76),Z813,Z813⟩,⟨Z1841,(R (R Z6366 u30 30) u94 94),Z1841,Z1841⟩,⟨Z2640,(R (R Z7535 u30 30) u94 94),Z2640,Z2640⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1084 87),Z5203,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u102 Z2086 102),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2853,(R (R Z7791 u30 30) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z300,(R (R Z4578 u60 60) u124 124),Z300,Z300⟩,⟨Z1321,(R (R Z5635 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u45 Z2309 45),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1588,(R (R Z5861 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u113 Z2512 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3313 u124 124)⟩,⟨⟨Z907,(R Z5025 u76 76),Z907,Z907⟩,⟨Z1884,(R (R Z6498 u30 30) u94 94),Z1884,Z1884⟩,⟨(R Z2676 u124 124),(R (R Z7603 u30 30) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1180 87),Z5303,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2200,(R Z6926 u16 16),Z2200,Z2200⟩,⟨Z2880,(R Z7851 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z356,(R (R Z4725 u60 60) u124 124),Z356,Z356⟩,⟨(R Z1354 u94 94),(R (R Z5740 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z7218 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z622 45),(R Z4894 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1675 u94 94) u95 95),Z6034,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u49 Z2528 49),Z7427,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3359⟩,⟨⟨Z990,(R Z5066 u78 78),Z990,Z990⟩,⟨(R u102 Z1979 102),(R (R Z6592 u30 30) u94 94),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2720 113),(R Z7662 u95 95),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R Z5142 u78 78),Z1016,Z1016⟩,⟨Z2018,(R Z6767 u16 16),Z2018,Z2018⟩,⟨Z2795,(R (R Z7701 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z177,(R Z4082 u76 76),Z177,Z177⟩,⟨Z1218,Z5378,Z1218,Z1218⟩,⟨(R u107 Z2230 107),(R Z6981 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2946⟩,⟨⟨Z455,(R (R Z4759 u72 72) u78 78),Z455,Z455⟩,⟨(R u27 Z1421 27),Z5775,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7261 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z746 u16 16),(R Z4939 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R Z6276 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R Z7482 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z5176 u78 78),Z1032,Z1032⟩,⟨Z2058,(R (R Z6820 u30 30) u94 94),Z2058,Z2058⟩,⟨(R u87 Z2831 87),(R (R Z7776 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4301 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1301 u91 91),Z5414,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2251 43),(R Z7030 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2992⟩,⟨⟨Z484,(R Z4795 u72 72),Z484,Z484⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5815 u60 60) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨Z2485,(R (R (R Z7334 u16 16) u30 30) u94 94),Z2485,Z2485⟩,Z3292⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5008 u76 76),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1853,(R Z6448 u64 64),Z1853,Z1853⟩,⟨Z2651,Z7574,Z2651,Z2651⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1099 22),Z5258,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z2100 u72 72),(R Z6883 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2864 u64 64),(R (R (R Z7796 u30 30) u64 64) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4664 u60 60) u124 124),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1329 u30 30),Z5645,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2313 109),(R Z7186 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4863 u72 72),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5867 u60 60) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7380 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3319⟩,⟨⟨(R Z930 u86 86),(R Z5041 u76 76),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1888,Z6552,Z1888,Z1888⟩,⟨(R Z2680 u124 124),Z7641,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1187 87),(R (R Z5307 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2204,(R (R Z6937 u30 30) u94 94),Z2204,Z2204⟩,Z2884⟩,⟨⟨Z363,(R (R (R Z4733 u72 72) u76 76) u78 78),Z363,Z363⟩,⟨(R Z1359 u94 94),(R (R Z5747 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z7229 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6094,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z7434,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3375⟩,⟨⟨Z994,(R Z5075 u78 78),Z994,Z994⟩,⟨(R u102 Z1984 102),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2734,Z7669,Z2734,Z2734⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1020,(R Z5150 u78 78),Z1020,Z1020⟩,⟨Z2034,Z6779,Z2034,Z2034⟩,⟨(R Z2810 u23 23),(R (R Z7734 u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z190 u72 72),(R (R (R Z4112 u60 60) u76 76) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1232 87),Z5385,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2235 107),(R (R Z6992 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2963⟩,⟨⟨Z465,(R (R (R (R Z4765 u60 60) u72 72) u78 78) u124 124),Z465,Z465⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),Z5779,(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R Z2456 u64 64),(R (R Z7271 u64 64) u95 95),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨Z750,(R Z4946 u76 76),Z750,Z750⟩,⟨(R u107 Z1815 107),Z6304,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z7507,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1037,(R Z5181 u78 78),Z1037,Z1037⟩,⟨Z2068,(R (R Z6839 u30 30) u94 94),Z2068,Z2068⟩,⟨Z2840,(R (R Z7782 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4458 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u91 91),(R (R Z5605 u60 60) u124 124),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7109 u30 30) u94 94),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4828 u72 72),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 Z1573 27),(R (R Z5847 u60 60) u124 124),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2496 49),(R (R Z7354 u16 16) u95 95),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3299⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5014 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,(R (R Z6460 u30 30) u94 94),Z1869,Z1869⟩,⟨Z2660,(R (R Z7588 u30 30) u94 94),Z2660,Z2660⟩,Z3501⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u22 Z1107 22),Z5266,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6902,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z7812 u95 95),Z2869,Z2869⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z4700 u60 60) u124 124),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1337,(R (R Z5714 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u109 Z2317 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z579,(R Z4867 u72 72),Z579,Z579⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5872 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3325⟩,⟨⟨(R Z934 u86 86),(R (R (R Z5048 u60 60) u76 76) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z6574 u30 30) u94 94),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u49 Z2693 49),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3589⟩⟩,⟨⟨⟨Z146,Z3881,Z146,Z146⟩,⟨(R (R u87 Z1196 87) u95 95),Z5312,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u43 Z2212 43),(R (R Z6950 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2888⟩,⟨⟨Z372,(R (R Z4740 u72 72) u76 76),Z372,Z372⟩,⟨(R u27 Z1371 27),Z5752,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2339 45),Z7236,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,Z6186,Z1746,Z1746⟩,⟨(R u113 Z2552 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3390⟩,⟨⟨Z998,(R Z5082 u78 78),Z998,Z998⟩,⟨(R u102 Z1988 102),(R Z6710 u64 64),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R Z2755 u38 38),(R Z7677 u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,(R Z5159 u78 78),Z1024,Z1024⟩,⟨Z2046,(R Z6792 u64 64),Z2046,Z2046⟩,⟨(R u87 Z2817 87),(R (R Z7738 u30 30) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5400 u60 60) u124 124),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2240 107),(R (R Z7002 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z472,(R (R (R Z4781 u60 60) u72 72) u124 124),Z472,Z472⟩,⟨Z1477,(R (R Z5787 u60 60) u124 124),Z1477,Z1477⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7295 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3239⟩,⟨⟨(R Z773 u95 95),(R Z4984 u76 76),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u107 Z1828 107),Z6332,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7530 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1042,Z1042⟩,⟨(R u102 Z2076 102),(R (R Z6849 u30 30) u94 94),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2846,(R (R Z7787 u30 30) u94 94),Z2846,Z2846⟩⟩,⟨⟨Z249,(R (R Z4542 u60 60) u124 124),Z249,Z249⟩,⟨Z1311,Z5618,Z1311,Z1311⟩,⟨(R u45 Z2301 45),Z7116,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4836 u72 72),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u27 Z1579 27),(R (R Z5854 u60 60) u124 124),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2508 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3306⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5020 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,Z6476,Z1879,Z1879⟩,⟨Z2667,(R (R Z7599 u30 30) u94 94),Z2667,Z2667⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z5282 u60 60) u124 124),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2175,(R (R Z6908 u30 30) u94 94),Z2175,Z2175⟩,⟨Z2875,Z7837,Z2875,Z2875⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4721 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1347,Z5723,Z1347,Z1347⟩,⟨(R u109 Z2323 109),(R (R Z7206 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z589,(R (R (R Z4873 u60 60) u72 72) u124 124),Z589,Z589⟩,⟨Z1671,Z5984,Z1671,Z1671⟩,⟨(R u49 Z2524 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩,⟨⟨Z972,(R (R (R Z5054 u60 60) u76 76) u124 124),Z972,Z972⟩,⟨(R u102 Z1972 102),(R (R Z6584 u30 30) u94 94),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2713 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3596⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5349 u60 60) u124 124),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u43 Z2222 43),(R (R Z6962 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2893⟩,⟨⟨Z406,(R (R Z4745 u72 72) u76 76),Z406,Z406⟩,⟨(R u27 Z1384 27),Z5757,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7246,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3195⟩,⟨⟨(R Z665 u78 78),(R (R Z4912 u76 76) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u102 Z1768 102),(R Z6236 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2556 113),(R (R (R Z7453 u30 30) u94 94) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩,⟨⟨Z1002,(R Z5086 u78 78),Z1002,Z1002⟩,⟨(R u102 Z1992 102),(R Z6730 u64 64),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2771,(R Z7681 u64 64),Z2771,Z2771⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1007,(R Z5125 u78 78),Z1007,Z1007⟩,⟨Z2006,Z6758,Z2006,Z2006⟩,⟨Z2787,Z7695,Z2787,Z2787⟩⟩,⟨⟨Z165,(R (R (R Z4038 u60 60) u72 72) u124 124),Z165,Z165⟩,⟨(R u22 Z1215 22),Z5373,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2227 107),Z6976,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4751 u72 72) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1416 27),(R (R Z5771 u60 60) u124 124),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7257 u30 30) u94 94) u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z696 u30 30),(R Z4926 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u102 Z1774 102),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2576 49),(R (R Z7458 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R Z5172 u78 78),Z1029,Z1029⟩,⟨Z2055,(R Z6805 u64 64),Z2055,Z2055⟩,⟨(R u87 Z2822 87),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z218,Z4270,Z218,Z218⟩,⟨Z1287,Z5411,Z1287,Z1287⟩,⟨(R u43 Z2246 43),(R (R Z7007 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2989⟩,⟨⟨Z480,(R Z4792 u72 72),Z480,Z480⟩,⟨Z1510,(R (R Z5811 u60 60) u124 124),Z1510,Z1510⟩,⟨Z2482,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2482,Z2482⟩,(R Z3261 u95 95)⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R Z4990 u76 76),(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨Z1849,(R Z6400 u64 64),Z1849,Z1849⟩,⟨Z2647,(R (R Z7537 u30 30) u94 94),Z2647,Z2647⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1093 u86 86),Z5204,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u102 Z2087 102),(R Z6868 u64 64),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2856,(R (R Z7792 u30 30) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z304,(R (R Z4580 u60 60) u124 124),Z304,Z304⟩,⟨Z1322,Z5636,Z1322,Z1322⟩,⟨(R u45 Z2310 45),Z7160,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4858 u72 72),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1591 27),Z5862,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3315 u124 124)⟩,⟨⟨Z923,(R (R (R Z5026 u60 60) u76 76) u124 124),Z923,Z923⟩,⟨Z1885,(R (R Z6500 u30 30) u94 94),Z1885,Z1885⟩,⟨Z2677,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2677,Z2677⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1181 87),(R (R Z5304 u60 60) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2201,(R (R Z6931 u16 16) u64 64),Z2201,Z2201⟩,⟨Z2881,(R Z7852 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z357,(R (R Z4726 u60 60) u124 124),Z357,Z357⟩,⟨(R Z1355 u94 94),(R (R Z5744 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2328 109),Z7225,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3153⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1677 u94 94),(R (R Z6066 u30 30) u94 94),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2529 49),Z7429,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3361⟩,⟨⟨Z991,(R Z5067 u78 78),Z991,Z991⟩,⟨(R u102 Z1981 102),(R (R Z6594 u30 30) u94 94),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2725 113),(R Z7663 u95 95),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R Z5143 u78 78),Z1017,Z1017⟩,⟨Z2020,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2020,Z2020⟩,⟨Z2801,(R (R Z7703 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z183,(R (R (R Z4109 u60 60) u76 76) u124 124),Z183,Z183⟩,⟨Z1220,(R (R Z5379 u60 60) u124 124),Z1220,Z1220⟩,⟨(R u107 Z2232 107),Z6982,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2952⟩,⟨⟨Z459,(R (R Z4761 u72 72) u78 78),Z459,Z459⟩,⟨Z1425,(R (R Z5776 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7262 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3211⟩,⟨⟨(R Z747 u16 16),(R Z4941 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R Z6286 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2591 49),(R (R Z7492 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1033,(R Z5177 u78 78),Z1033,Z1033⟩,⟨Z2059,Z6824,Z2059,Z2059⟩,⟨(R u87 Z2832 87),(R (R Z7777 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4303 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1302 u91 91),(R (R Z5415 u60 60) u124 124),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2269 107),Z7041,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z2993 u124 124)⟩,⟨⟨Z495,(R (R (R Z4796 u60 60) u72 72) u124 124),Z495,Z495⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5840 u60 60) u124 124),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u49 Z2490 49),(R Z7338 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3293⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (R Z5009 u60 60) u76 76) u124 124),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1856,Z6456,Z1856,Z1856⟩,⟨(R Z2652 u60 60),Z7578,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1101 22),Z5262,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6889,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7808 u95 95),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4682 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1330 u30 30),(R (R Z5647 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z551 107),(R Z4864 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5868,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7389 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3321⟩,⟨⟨(R Z931 u86 86),(R Z5042 u76 76),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1889,(R Z6568 u64 64),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R (R Z7643 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1190 87),Z5308,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2205,Z6939,Z2205,Z2205⟩,Z2885⟩,⟨⟨Z365,(R (R Z4734 u72 72) u76 76),Z365,Z365⟩,⟨(R u27 Z1361 27),Z5748,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2333 45),Z7232,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z633 45),(R Z4899 u72 72),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6108 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3382⟩,⟨⟨Z995,(R Z5078 u78 78),Z995,Z995⟩,⟨(R u102 Z1985 102),(R Z6650 u64 64),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u22 Z2743 22),Z7673,(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,(R Z5151 u78 78),Z1021,Z1021⟩,⟨Z2035,Z6781,Z2035,Z2035⟩,⟨(R Z2811 u23 23),(R (R Z7735 u30 30) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4165 u78 78),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u87 Z1234 87),Z5386,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2236 107),(R Z6993 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2965⟩,⟨⟨Z469,(R Z4768 u72 72),Z469,Z469⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R Z5780 u60 60) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R Z2457 u16 16),Z7272,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3236 u64 64)⟩,⟨⟨Z751,(R (R (R Z4949 u60 60) u76 76) u124 124),Z751,Z751⟩,⟨(R u107 Z1818 107),Z6312,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z7508,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R Z5182 u78 78),Z1038,Z1038⟩,⟨Z2069,Z6843,Z2069,Z2069⟩,⟨Z2841,(R (R Z7783 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4460 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z5611,Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z7111,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2997⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4833 u72 72),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1575,(R (R Z5850 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(R Z7357 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3300⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,Z6466,Z1873,Z1873⟩,⟨Z2661,Z7595,Z2661,Z2661⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1108 22),Z5267,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6905,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R Z7831 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4710 u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1341,Z5715,Z1341,Z1341⟩,⟨(R u109 Z2320 109),Z7195,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z586 u16 16),(R Z4870 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1668,(R Z5968 u16 16),Z1668,Z1668⟩,⟨(R u113 Z2521 113),Z7406,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3328⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5051 u60 60) u76 76) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z6576 u30 30) u94 94),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u49 Z2694 49),(R (R Z7653 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3591⟩⟩,⟨⟨⟨Z151,Z3882,Z151,Z151⟩,⟨(R u87 Z1197 87),Z5341,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2213 43),(R Z6958 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2889⟩,⟨⟨(R Z375 u16 16),(R (R Z4741 u72 72) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1381 27),Z5754,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2356 109),(R Z7237 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3185⟩,⟨⟨(R u109 Z660 109),(R (R Z4905 u76 76) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1754 u38 38),(R (R Z6198 u30 30) u94 94),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2553 113),Z7448,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3392⟩,⟨⟨Z999,(R Z5083 u78 78),Z999,Z999⟩,⟨(R u102 Z1989 102),Z6713,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2762,Z7678,Z2762,Z2762⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z5160 u78 78),Z1025,Z1025⟩,⟨Z2047,Z6794,Z2047,Z2047⟩,⟨Z2818,(R (R Z7739 u30 30) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4241 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z5402,Z1254,Z1254⟩,⟨(R u107 Z2241 107),(R (R Z7003 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2972 u60 60)⟩,⟨⟨Z475,(R Z4786 u72 72),Z475,Z475⟩,⟨(R Z1489 u30 30),(R (R Z5799 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2477,(R Z7297 u16 16),Z2477,Z2477⟩,Z3242⟩,⟨⟨(R Z774 u95 95),(R Z4986 u76 76),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u107 Z1830 107),(R Z6348 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z7531 u30 30) u94 94) u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1068 u23 23),(R (R (R Z5191 u60 60) u78 78) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u102 Z2077 102),(R (R Z6850 u30 30) u94 94),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2847,(R (R Z7788 u30 30) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4543 u60 60) u124 124),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1315,Z5620,Z1315,Z1315⟩,⟨(R u45 Z2306 45),(R (R Z7128 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z512,(R Z4837 u72 72),Z512,Z512⟩,⟨Z1582,(R (R Z5857 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u113 Z2509 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3310⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5022 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1880,Z6486,Z1880,Z1880⟩,⟨Z2670,(R (R Z7600 u30 30) u94 94),Z2670,Z2670⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1175 87),(R (R Z5295 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2176,Z6910,Z2176,Z2176⟩,⟨Z2877,Z7843,Z2877,Z2877⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4722 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1348,(R (R Z5735 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2324 109),Z7209,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z590 u16 16),(R Z4885 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1672 u94 94) u95 95),Z5992,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u49 Z2525 49),Z7419,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3352⟩,⟨⟨(R u87 Z981 87),(R (R (R Z5055 u60 60) u76 76) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u102 Z1973 102),(R (R Z6586 u30 30) u94 94),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2714 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,⟨Z1201,Z5351,Z1201,Z1201⟩,⟨(R u43 Z2223 43),Z6967,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z414 1),(R (R Z4747 u72 72) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1385 27),(R (R Z5758 u60 60) u124 124),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2361 109),(R Z7247 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3196⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4914 u76 76) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u102 Z1769 102),(R Z6240 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2557 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3399⟩,⟨⟨Z1003,(R Z5116 u78 78),Z1003,Z1003⟩,⟨(R u102 Z1993 102),(R Z6732 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2772 102),Z7682,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1008,(R Z5126 u78 78),Z1008,Z1008⟩,⟨Z2015,(R Z6763 u64 64),Z2015,Z2015⟩,⟨Z2789,(R Z7696 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z166,(R (R (R Z4039 u60 60) u72 72) u124 124),Z166,Z166⟩,⟨(R u22 Z1216 22),Z5376,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2228 107),Z6978,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z443 65),(R (R Z4752 u72 72) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1418 27),Z5772,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7259 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4933 u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u102 Z1775 102),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2579 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R Z5173 u78 78),Z1030,Z1030⟩,⟨Z2056,(R (R Z6809 u30 30) u94 94),Z2056,Z2056⟩,⟨(R u87 Z2823 87),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z221 65),Z4278,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R (R Z5412 u60 60) u124 124),Z1290,Z1290⟩,⟨(R u43 Z2247 43),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2990⟩,⟨⟨Z481,(R Z4793 u72 72),Z481,Z481⟩,⟨(R (R Z1513 u94 94) u95 95),Z5812,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨Z2483,(R Z7315 u16 16),Z2483,Z2483⟩,(R Z3262 u95 95)⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R Z5002 u76 76),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1850,(R (R Z6414 u30 30) u94 94),Z1850,Z1850⟩,⟨(R Z2649 u60 60),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1096 22),(R (R Z5205 u60 60) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u102 Z2089 102),(R Z6877 u64 64),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2859,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z307,(R (R Z4610 u60 60) u124 124),Z307,Z307⟩,⟨Z1323,(R (R Z5640 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u45 Z2311 45),(R Z7176 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4859 u72 72),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1625,(R (R Z5863 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u113 Z2514 113),(R (R Z7371 u16 16) u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3316 u124 124)⟩,⟨⟨Z924,(R Z5038 u76 76),Z924,Z924⟩,⟨Z1886,(R (R Z6534 u30 30) u94 94),Z1886,Z1886⟩,⟨(R Z2678 u124 124),Z7633,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1184 87),Z5305,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2202,Z6933,Z2202,Z2202⟩,Z2882⟩,⟨⟨Z359,(R (R Z4727 u60 60) u124 124),Z359,Z359⟩,⟨(R Z1356 u94 94),Z5745,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2329,Z7227,Z2329,Z2329⟩,Z3158⟩,⟨⟨(R u45 Z627 45),(R Z4896 u72 72),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6068 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z7430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3372⟩,⟨⟨Z992,(R Z5069 u78 78),Z992,Z992⟩,⟨(R u102 Z1982 102),(R (R Z6596 u30 30) u94 94),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2726 113),(R Z7664 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1018,Z1018⟩,⟨Z2021,(R Z6774 u16 16),Z2021,Z2021⟩,⟨Z2804,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R Z4110 u60 60) u76 76) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1221,Z5383,Z1221,Z1221⟩,⟨(R u107 Z2233 107),(R (R Z6983 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2953⟩,⟨⟨Z460,(R (R Z4763 u72 72) u78 78),Z460,Z460⟩,⟨Z1450,Z5777,Z1450,Z1450⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7263 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z748 u16 16),(R Z4942 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6292 u16 16) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),Z7502,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,(R Z5179 u78 78),Z1034,Z1034⟩,⟨Z2066,(R Z6828 u64 64),Z2066,Z2066⟩,⟨(R u87 Z2833 87),(R (R Z7778 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4304 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1304 u91 91),(R (R Z5416 u60 60) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2270 107),(R Z7056 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z2994 u124 124)⟩,⟨⟨Z505,(R Z4797 u72 72),Z505,Z505⟩,⟨(R Z1517 u94 94),Z5842,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2491 49),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3294⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R Z5010 u76 76),(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨Z1859,(R (R Z6457 u30 30) u94 94),Z1859,Z1859⟩,⟨(R Z2653 u60 60),(R (R Z7579 u30 30) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1102 22),Z5263,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6892 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R Z7809 u95 95),Z2867,Z2867⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4684 u60 60) u124 124),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1335,(R (R Z5650 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2315 109),Z7191,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5869 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z7399,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩,⟨⟨(R Z932 u86 86),(R Z5043 u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1890,(R (R (R Z6570 u30 30) u94 94) u95 95),Z1890,Z1890⟩,⟨(R u49 Z2687 49),Z7647,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R u87 Z1193 87),(R (R Z5310 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2206,Z6942,Z2206,Z2206⟩,Z2886⟩,⟨⟨Z366,(R (R Z4735 u72 72) u76 76),Z366,Z366⟩,⟨(R u27 Z1362 27),(R (R Z5750 u60 60) u124 124),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2335 45),Z7233,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z634 45),(R Z4900 u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6134 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7442,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3384⟩,⟨⟨Z996,(R Z5079 u78 78),Z996,Z996⟩,⟨(R u102 Z1986 102),(R Z6670 u64 64),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u22 Z2749 22),Z7674,(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1022,Z1022⟩,⟨Z2043,(R (R Z6784 u30 30) u94 94),Z2043,Z2043⟩,⟨(R Z2812 u23 23),(R (R Z7736 u30 30) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4167 u78 78),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1236 87),(R (R Z5387 u60 60) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2238 107),Z6999,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2966⟩,⟨⟨Z470,(R Z4774 u72 72),Z470,Z470⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5783 u60 60) u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7278,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3237⟩,⟨⟨Z752,(R Z4981 u76 76),Z752,Z752⟩,⟨(R u107 Z1819 107),(R (R Z6314 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R Z7522 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1040,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1040,Z1040⟩,⟨(R Z2072 u38 38),(R Z6847 u64 64),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2843,(R (R Z7784 u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z244,Z4514,Z244,Z244⟩,⟨Z1309,Z5612,Z1309,Z1309⟩,⟨(R u45 Z2299 45),Z7112,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z509 u76 76),(R Z4834 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1576,(R (R Z5851 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3304⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5016 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,Z6468,Z1875,Z1875⟩,⟨Z2664,(R (R (R Z7597 u30 30) u94 94) u95 95),Z2664,Z2664⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1111 22),(R (R Z5274 u60 60) u124 124),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6906,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,Z7833,Z2871,Z2871⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4712 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1342,Z5716,Z1342,Z1342⟩,⟨(R u109 Z2321 109),Z7200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z587 u16 16),(R Z4871 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1669,Z5972,Z1669,Z1669⟩,⟨Z2522,(R Z7410 u64 64),Z2522,Z2522⟩,Z3337⟩,⟨⟨(R u87 Z968 87),(R Z5052 u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6580 u30 30) u94 94),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2708 113),(R (R Z7654 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3593⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,⟨(R (R u87 Z1198 87) u95 95),Z5343,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u43 Z2214 43),Z6959,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2890⟩,⟨⟨(R Z377 u16 16),(R (R Z4742 u72 72) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1382 27),Z5755,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7238,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3186⟩,⟨⟨(R u109 Z663 109),(R (R Z4908 u76 76) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1755,(R (R Z6200 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z7451,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3393⟩,⟨⟨Z1000,(R Z5084 u78 78),Z1000,Z1000⟩,⟨(R u102 Z1990 102),Z6719,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2763 102),Z7679,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1026,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1026,Z1026⟩,⟨Z2048,Z6796,Z2048,Z2048⟩,⟨Z2819,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4242 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u27 Z1255 27),(R (R Z5405 u60 60) u124 124),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2242,(R (R Z7004 u30 30) u94 94),Z2242,Z2242⟩,Z2978⟩,⟨⟨Z476,(R Z4788 u72 72),Z476,Z476⟩,⟨(R Z1490 u30 30),Z5801,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2479,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2479,Z2479⟩,Z3248⟩,⟨⟨(R Z775 u95 95),(R Z4987 u76 76),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1833,Z6356,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1082 87),Z5195,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z2078 102),(R (R Z6851 u30 30) u94 94),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2850,(R (R Z7789 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4544 u60 60) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1316,(R (R Z5622 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u45 Z2307 45),(R (R Z7139 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R u43 Z516 43),(R Z4850 u72 72),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1584 27),Z5859,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2510 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5023 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1881,(R Z6490 u64 64),Z1881,Z1881⟩,⟨Z2673,(R (R Z7601 u30 30) u94 94),Z2673,Z2673⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1177 87),Z5299,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2177,Z6915,Z2177,Z2177⟩,⟨Z2878,(R Z7847 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4723 u60 60) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1349,Z5736,Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z7216,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4886 u60 60) u72 72) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z5994 u30 30) u94 94),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u49 Z2526 49),Z7424,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3353⟩,⟨⟨(R Z986 u91 91),(R Z5057 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1975 102),(R (R Z6588 u30 30) u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2718 113),(R (R Z7658 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3614⟩⟩,⟨⟨⟨Z161,(R (R Z3962 u60 60) u124 124),Z161,Z161⟩,⟨(R u22 Z1212 22),Z5364,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2224 43),Z6972,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2921 113)⟩,⟨⟨Z429,(R (R (R (R Z4748 u60 60) u72 72) u76 76) u124 124),Z429,Z429⟩,⟨Z1413,Z5759,Z1413,Z1413⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7248 u30 30) u94 94),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3198⟩,⟨⟨(R Z693 u16 16),(R (R Z4915 u76 76) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u102 Z1770 102),(R Z6244 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2558 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3401⟩,⟨⟨Z1004,(R Z5117 u78 78),Z1004,Z1004⟩,⟨(R u102 Z1994 102),Z6736,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2774 102),Z7683,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31809 ok31809)
