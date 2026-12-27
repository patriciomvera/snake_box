import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s23908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 864783491727163420) (lf 97318121808009) (lf 97318121808009)) (node (lf 119311039013001) (lf 1540256) (lf 119311039013001) (lf 119311039013001)) (lf 139104396091627)) (node (node (lf 110511187370117) (lf 1144003925751349272) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040386703) (lf 7084360464600666636328) (lf 16040386703) (lf 16040386703)) (node (lf 1990867) (lf 7674728333653995716650) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 954862087250813060) (lf 12080021532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228325415) (lf 122606285078542) (lf 4228325415) (lf 4228325415)) (lf 1827037) (lf 1711436586065756252)) (node (node (lf 123708011454623) (lf 131955623329876) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356228145) (lf 10738565132) (lf 35738356228145) (lf 35738356228145)) (lf 7047258181) (lf 3162411))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 1417387) (lf 1144019866924613660) (lf 1417387) (lf 1417387)) (node (lf 7315529797) (lf 6789149506826970382372) (lf 7315529797) (lf 7315529797)) (lf 13503521126143666995278)) (node (node (lf 13624254603) (lf 878300894658461736) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 900818893063913524) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 12617924658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549861)) (node (node (lf 10330428896601853558792) (lf 123155906297886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703145) (lf 14966734898) (lf 106115288703145) (lf 106115288703145)) (lf 6510321693) (lf 115457101795695841518534718)) (node (node (lf 10773348921001831055364) (lf 6641539518842936737816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 869298094524989600) (lf 828750302298963988) (lf 869298094524989600) (lf 869298094524989600)) (lf 15369543845) (lf 3375425))) (node (node (node (lf 13221568645) (lf 10940039198) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 9371702681051725103134) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532717199) (lf 7674674287159932289060) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946281)) (node (node (lf 1216014781350232070) (lf 1135006070465789987) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 2023647) (lf 134152767569976) (lf 2023647) (lf 2023647)) (lf 17114783987)) (node (node (lf 6789122479188201341064) (lf 14228488276) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845873331) (lf 792721504474628104) (lf 16845873331) (lf 16845873331)) (lf 1827023) (lf 3326217)) (node (node (lf 1035920284480454790) (lf 864785696656195608) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026937276495052932) (lf 846777894947979284) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1908841) (lf 3391821))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 11879669927) (lf 7822320294045380313118) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192777) (lf 8560081975002093977638) (lf 62128917192777) (lf 62128917192777)) (lf 132507057856721)) (node (node (lf 15944596496403) (lf 1144052856904466556) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573477) (lf 9298167925027583557696) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 130857453863016) (lf 15101272265) (lf 15101272265)) (lf 8523849851)) (node (node (lf 10478164980977407000588) (lf 123158187999296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1135012671898681516) (lf 8560090965708674318344) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 843843) (lf 3490077)) (node (node (lf 57728185999397) (lf 9298023787849274884120) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1044925284241702948) (lf 57729259970569) (lf 57729259970569)) (lf 1925227) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 1144006672784883740) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 1071964474192019524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057823917)) (node (node (lf 900803497552822404) (lf 94568940027934) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071953479747289230) (lf 8265006128515753967656) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762974726248130400632900) (lf 134151828045866) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329415221)) (node (node (lf 188435) (lf 14227767324) (lf 188435) (lf 188435)) (node (lf 11437512784544570589206) (lf 127558315409512) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 2056415) (lf 139104664395965)) (node (node (lf 1008911880453079192) (lf 138553498501216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926223028272) (lf 96766418878476) (lf 175926223028272) (lf 175926223028272)) (lf 7852564549) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 1008919572671741980) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802479684) (lf 8781397866791225835556) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16175194347)) (node (node (lf 7453250302387237781643) (lf 116559776604244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 1144013272942362676) (lf 16174817457) (lf 16174817457)) (node (lf 778263) (lf 129754318340146) (lf 778263) (lf 778263)) (lf 16443547829)) (node (node (lf 10330573028832560971784) (lf 11544100904) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416622745) (lf 1728700) (lf 12416622745) (lf 12416622745)) (lf 1024093) (lf 1148553160883421374)) (node (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 6789140490831622602772) (lf 1630403) (lf 1630403)) (lf 7449927719) (lf 3522881))) (node (node (node (lf 11074183301) (lf 1409187) (lf 11074183301) (lf 11074183301)) (node (lf 130304812916909) (lf 1080958479173025822) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 9002839860469435924516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856913457)) (node (node (lf 13892706439) (lf 1080969474624847936) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 9371810779537410097204) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 15570796648) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577798329)) (node (node (lf 7969822190145161576584) (lf 17047060606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065121946) (lf 6493992579054663139336) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 12986944728738600517712) (lf 3293453)) (node (node (lf 22542605918217) (lf 1008900884732313624) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528711) (lf 855787293226024980) (lf 4899528711) (lf 4899528711)) (lf 16175145191) (lf 3457359))) (node (node (node (lf 13355835527) (lf 17046986878) (lf 13355835527) (lf 13355835527)) (node (lf 16040468647) (lf 8265069173412979130398) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353737) (lf 8560118003799113007142) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587504)) (node (node (lf 46732801187861) (lf 11543969816) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 8855392028460266979400) (lf 101716973625493) (lf 101716973625493)) (lf 14564270233) (lf 16980599027)) (node (node (lf 1302559) (lf 113263120072776) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 104462731952136) (lf 69823350956063) (lf 69823350956063)) (lf 1990885) (lf 3490079)) (node (node (lf 57727649128457) (lf 8855392002071987912728) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 11409817642) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7181262891) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 131952938975260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 1098992669026058320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080994218402152620)) (node (node (lf 900812294652502148) (lf 864780749256523806) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446953) (lf 8265042157312772997160) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206597) (lf 8560118009296671146032) (lf 134705007206597) (lf 134705007206597)) (lf 68727329169461)) (node (node (lf 10671562903) (lf 17046683676) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 950357388916310052) (lf 3825639465) (lf 3825639465)) (lf 2056395) (lf 1139548160517701820)) (node (node (lf 319523) (lf 139654889193596) (lf 319523) (lf 319523)) (node (lf 106115691389089) (lf 7674728317161321299980) (lf 106115691389089) (lf 106115691389089)) (lf 16443580645) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1080987063388209180) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 6789194542823244169252) (lf 1695823) (lf 1695823)) (lf 17114734831)) (node (node (lf 94567463469188) (lf 131954482970736) (lf 94567463469188) (lf 94567463469188)) (node (lf 132504104607913) (lf 1080973873275338824) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777875) (lf 1062952878501363768) (lf 1777875) (lf 1777875)) (lf 139104664330421)) (node (node (lf 101715094462601) (lf 123156577386536) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 15571083368) (lf 12416524441) (lf 12416524441)) (lf 16980386013) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 6641584554839210524696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 8560036929110215540756) (lf 55531042054213) (lf 55531042054213)) (lf 16577798375) (lf 3260741))) (node (node (node (lf 1006706695) (lf 12885426211) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 7822230222052832739358) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 114360215797796) (lf 5436465225) (lf 5436465225)) (lf 62129722499121)) (node (node (lf 3422724115) (lf 1144021520621748288) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 9371954894725486215220) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385241) (lf 130854635290686) (lf 5973385241) (lf 5973385241)) (lf 15638143161)) (node (node (lf 1946378259) (lf 116560312827956) (lf 1946378259) (lf 1946378259)) (node (lf 12953559213) (lf 90169080578056) (lf 12953559213) (lf 12953559213)) (lf 1585320401457315920) (lf 3375385)) (node (node (lf 57727649128487) (lf 7822230218754297856024) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 114359142055956) (lf 15503794375) (lf 15503794375)) (lf 16175145189) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 107213927677976) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819194023) (lf 9298113863140357341214) (lf 12819194023) (lf 12819194023)) (node (lf 131956429430990) (lf 12617826342) (lf 131956429430990) (lf 131956429430990)) (lf 1085497268139327664)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 9371954912317672259668) (lf 134702322458773) (lf 134702322458773)) (lf 1007709) (lf 17114816747)) (node (node (lf 88521357582479) (lf 138551887888456) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 8781695088973470040072) (lf 17114341567) (lf 17114341567)) (lf 1892547) (lf 3227941)) (node (node (lf 92919941079177) (lf 9371954879332323426328) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 11812470832) (lf 114912455614601) (lf 114912455614601)) (lf 15906726059) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 163830118498314) (lf 1080962874132037660) (lf 163830118498314) (lf 163830118498314)) (node (lf 5302214667) (lf 15839002732) (lf 5302214667) (lf 5302214667)) (lf 1957999)) (node (node (lf 2885804043) (lf 1080950779503992862) (lf 2885804043) (lf 2885804043)) (node (lf 167133284139057) (lf 8265096200508301541416) (lf 167133284139057) (lf 167133284139057)) (node (lf 9003002018649834406084) (lf 127555160834096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549875)) (node (node (lf 711652314142883974) (lf 105563719991326) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825541145) (lf 14966620196) (lf 3825541145) (lf 3825541145)) (lf 1810525) (lf 14093884496544902529118)) (node (node (lf 1368227) (lf 864774695634042904) (lf 1368227) (lf 1368227)) (node (lf 869299194305118384) (lf 10738581518) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676933) (lf 3359031))) (node (node (node (lf 4630814725) (lf 1335324) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 7084306415907579953182) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 6789203550022498926628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718439)) (node (node (lf 94567463469188) (lf 954870335466537012) (lf 94567463469188) (lf 94567463469188)) (node (lf 12148170899) (lf 1144030865128407124) (lf 12148170899) (lf 12148170899)) (node (lf 1777815) (lf 107764488110136) (lf 1777815) (lf 1777815)) (lf 1040503)) (node (node (lf 101715094446217) (lf 12081004596) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819341467) (lf 8781280757807751200776) (lf 12819341467) (lf 12819341467)) (lf 778319) (lf 3178761)) (node (node (lf 10847144904496058220550) (lf 8855193843688383250456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026937276696404162) (lf 6789203541226405904404) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040911015) (lf 3408201))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (node (lf 8707655931444491223180) (lf 9371756724247253647390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 130852890460196) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107217)) (node (node (lf 12013707411) (lf 1080980471888609364) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 8265096213702441074752) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272277) (lf 129756331606096) (lf 15101272277) (lf 15101272277)) (lf 1108019664322756792)) (node (node (lf 1302683) (lf 139650057355316) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 8781397851398063046664) (lf 16980091053) (lf 16980091053)) (lf 1013431976714698912) (lf 3522841)) (node (node (lf 31339370061861) (lf 9371756720948718764056) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 792723705108496420) (lf 1646665) (lf 1646665)) (lf 16175145129) (lf 3424599))) (node (node (node (lf 9740205152083657170950) (lf 954870333587488792) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040583339) (lf 9371954882630858309662) (lf 16040583339) (lf 16040583339)) (node (lf 942163) (lf 96768432144426) (lf 942163) (lf 942163)) (lf 16577896691)) (node (node (lf 810731505810817156) (lf 139648178307096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 1004399483054063624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1007691) (lf 2072701)) (node (node (lf 8191210140627843072142) (lf 131955220676686) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2089151) (lf 134149546344456) (lf 2089151) (lf 2089151)) (lf 1597603) (lf 3211559)) (node (node (lf 101716168335497) (lf 810734797835190300) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 103366442352696) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 128104984289445) (lf 954855485616750620) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 936853186835775550) (lf 128107132035209) (lf 128107132035209)) (lf 132507057873069)) (node (node (lf 110512261111941) (lf 1144021517937393688) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040583311) (lf 8264952085320225423400) (lf 16040583311) (lf 16040583311)) (node (lf 1728659) (lf 8560172049193664806954) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 12885426204) (lf 1237015) (lf 1237015)) (node (lf 7986421799) (lf 122606553661476) (lf 7986421799) (lf 7986421799)) (lf 1810635) (lf 1711436586065690716)) (node (node (lf 123708011454617) (lf 138552693194836) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187619047669808) (lf 7231862344203410636812) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047258149) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 927851479636181020) (lf 11611234443) (lf 11611234443)) (node (lf 5436383245) (lf 7674593222366639472676) (lf 5436383245) (lf 5436383245)) (lf 13503584176538450182222)) (node (node (lf 10403045515) (lf 1144021519011135528) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 954862088592457780) (lf 16174686381) (lf 16174686381)) (node (lf 729159) (lf 104465550524466) (lf 729159) (lf 729159)) (lf 16980549845)) (node (node (lf 10330573011789929414664) (lf 131951999451166) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526453) (lf 1098994319904112696) (lf 12953526453) (lf 12953526453)) (lf 761941) (lf 1148555360443678942)) (node (node (lf 10773348927598900822020) (lf 7084261376612771282968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 936836693356052500) (lf 565315) (lf 565315)) (lf 7449944167) (lf 3408193))) (node (node (node (lf 10000375941) (lf 10603749406) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 810742501530304542) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 8560118002699601379364) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946257)) (node (node (lf 10671480971) (lf 1135006070465912884) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 8265006135112823734324) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 12752224318) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 7969714099905612644488) (lf 15033794656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855787295240175770) (lf 1044923083607834632) (lf 855787295240175770) (lf 855787295240175770)) (lf 2089183) (lf 3178765)) (node (node (lf 1384489) (lf 900814493675225112) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7674674278363839266836) (lf 1630279) (lf 1630279)) (lf 13282160193960349040712) (lf 3457357))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 11879669903) (lf 9298059819944828796958) (lf 11879669903) (lf 11879669903)) (node (lf 123709085573321) (lf 96768163708966) (lf 123709085573321) (lf 123709085573321)) (lf 132507057856689)) (node (node (lf 29139004497941) (lf 10200776728) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 9371954901322555981888) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843417) (lf 130857722298476) (lf 1843417) (lf 1843417)) (lf 8523833459)) (node (node (lf 1279072873654468628) (lf 131954281152576) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1564735) (lf 97865662087176) (lf 1564735) (lf 1564735)) (lf 106994141370981130044981282) (lf 3359007)) (node (node (lf 57727112224777) (lf 9371810764144247308312) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 11007164452) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 128104984289417) (lf 109962706092060) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 13154648132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091565)) (node (node (lf 900812293645844612) (lf 107213927727134) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176731369614) (lf 8855301938875533361192) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 102762089264516544363790356) (lf 7674647272159237783600) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 64329148440629)) (node (node (lf 253975) (lf 15033171996) (lf 253975) (lf 253975)) (node (lf 11437512784544167936022) (lf 1728672) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1826971) (lf 1139548161054703836)) (node (node (lf 123158188531870) (lf 139653010145376) (lf 123158188531870) (lf 123158188531870)) (node (lf 1441187619047669808) (lf 97865930522636) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852564517) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 1400971) (lf 1008922871206674460) (lf 1400971) (lf 1400971)) (node (lf 12249124497688330010636) (lf 91270471270436) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 140203907735783)) (node (node (lf 1155085) (lf 116561320181844) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 954868685662224448) (lf 106114751766697) (lf 106114751766697)) (node (lf 974919) (lf 130853829984306) (lf 974919) (lf 974919)) (lf 16443416757)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288604825) (lf 1540191) (lf 106115288604825) (lf 106115288604825)) (lf 761885) (lf 3162371)) (node (node (lf 125906229502117) (lf 8855148807692109463576) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 7674584206371291693076) (lf 1663171) (lf 1663171)) (lf 7986798631) (lf 3547567))) (node (node (node (lf 13221666949) (lf 1597612) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1144008873956327454) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 101166076067876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856716849)) (node (node (lf 13892837519) (lf 1080969471201927232) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412517) (lf 8265096207105371308084) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 15839232108) (lf 1777753) (lf 1777753)) (lf 16443580633)) (node (node (lf 7969822190145161560200) (lf 105565196386356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126003272882405530) (lf 7231862342004387381256) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 57727112241189) (lf 1080958478770372632) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181895) (lf 1098981673104474132) (lf 5302181895) (lf 5302181895)) (lf 132506789404873) (lf 3375445))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (node (lf 12819243151) (lf 9298086841542593069086) (lf 12819243151) (lf 12819243151)) (node (lf 1080987069898670280) (lf 8707691956389057855526) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 8265096221399022469198) (lf 134702591025317) (lf 134702591025317)) (lf 1777817) (lf 16980599019)) (node (node (lf 10551960965571011592206) (lf 116561655005256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 8560172030501967134728) (lf 8523341855) (lf 8523341855)) (lf 1876163) (lf 3522847)) (node (node (lf 57728185999369) (lf 9298113859841822457880) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 103365905481776) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 8560081976655523119240) (lf 139649520484380) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 13959954512) (lf 1663051) (lf 1663051)) (lf 1135039063399415980)) (node (node (lf 1138699) (lf 878307491057238046) (lf 1138699) (lf 1138699)) (node (lf 167130062790696) (lf 8855337967672552390696) (lf 167130062790696) (lf 167130062790696)) (node (lf 121510330671253) (lf 101166881374256) (lf 121510330671253) (lf 121510330671253)) (lf 13724936101522781798452)) (node (node (lf 10268893319) (lf 92369580261406) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 950360687451242532) (lf 3825639449) (lf 3825639449)) (lf 1663131) (lf 9335178535360133824700)) (node (node (lf 352291) (lf 711652306021744664) (lf 352291) (lf 352291)) (node (lf 106115557171361) (lf 114358605185036) (lf 106115557171361) (lf 106115557171361)) (lf 15638241477) (lf 3195187))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 1135030259721961500) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028331806735) (lf 7674638258362913259556) (lf 61028331806735) (lf 61028331806735)) (lf 16175194319)) (node (node (lf 9463480452) (lf 138551552737404) (lf 9463480452) (lf 9463480452)) (node (lf 1080969475564863656) (lf 1080977171810222158) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1827033) (lf 1098981675520393272) (lf 1827033) (lf 1827033)) (lf 9298262528114529304756)) (node (node (lf 88520954912905) (lf 131952670539816) (lf 88520954912905) (lf 88520954912905)) (node (lf 864792845361676440) (lf 6493884492663606050824) (lf 864792845361676440) (lf 864792845361676440)) (lf 16980353237) (lf 3293443)) (node (node (lf 8412526037914533249156) (lf 7084306412609045069848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 93468420816916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257863) (lf 3342661))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 8264952079822667284510) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223439) (lf 8781695104366632828964) (lf 6510223439) (lf 6510223439)) (lf 62129454063665)) (node (node (lf 82814444134824463330082835) (lf 1144024269602144328) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 9372080995515052818484) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 114362363281476) (lf 6510288969) (lf 6510288969)) (lf 135256306680024)) (node (node (lf 1946378251) (lf 123157382692916) (lf 1946378251) (lf 1946378251)) (node (lf 16980123837) (lf 6494001586253917896712) (lf 16980123837) (lf 16980123837)) (lf 123709890896033) (lf 3408153)) (node (node (lf 31338833174537) (lf 8264952076524132401176) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 127553281785876) (lf 13490512007) (lf 13490512007)) (lf 132506789388489) (lf 3490133))) (node (node (node (lf 9740061028098481635332) (lf 810737553325326360) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11476983951) (lf 9371900839435329765406) (lf 11476983951) (lf 11476983951)) (node (lf 1080987069898670280) (lf 8781587019075087368230) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1990771)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 9298239993616737894484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 761883) (lf 2089211)) (node (node (lf 105014166282383) (lf 139651399532616) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 9003056017858387312648) (lf 12953575583) (lf 12953575583)) (lf 1990891) (lf 3309861)) (node (node (lf 128104447402149) (lf 9372080980121890029592) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 828760198708920370) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 163834346430498) (lf 954868679756480540) (lf 163834346430498) (lf 163834346430498)) (node (lf 15772278987) (lf 15973220462) (lf 15772278987) (lf 15772278987)) (lf 69826572574799)) (node (node (lf 9597722763) (lf 1080953531370700830) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154984) (lf 8855446054063609479208) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8117540287063797563540) (lf 7674674294856513683506) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662549)) (node (node (lf 1253401) (lf 109961766567966) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 1044957720908464176) (lf 35737953542185) (lf 35737953542185)) (lf 6510321749) (lf 14093884496544902398014)) (node (node (lf 1400995) (lf 1080947480969052184) (lf 1400995) (lf 1400995)) (node (lf 869299194305118368) (lf 12617629710) (lf 869299194305118368) (lf 869299194305118368)) (lf 15906676901) (lf 3424567))) (node (node (node (lf 9463472261) (lf 548892) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 7822176178857304195102) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929432590) (lf 7674647265562168016932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114718415)) (node (node (lf 11543879812) (lf 1008905283517022260) (lf 11543879812) (lf 11543879812)) (node (lf 16308936883) (lf 1080987067414872160) (lf 16308936883) (lf 16308936883)) (node (lf 1728711) (lf 8781587028970692018232) (lf 1728711) (lf 1728711)) (lf 2023667)) (node (node (lf 101715631349897) (lf 12886310976) (lf 101715631349897) (lf 101715631349897)) (node (lf 16845889725) (lf 76974940848136) (lf 16845889725) (lf 16845889725)) (lf 1040479) (lf 3211529)) (node (node (lf 11342766215) (lf 9297915701458217795608) (lf 11342766215) (lf 11342766215)) (node (lf 954873085387358340) (lf 7674647256766074994708) (lf 954873085387358340) (lf 954873085387358340)) (lf 16577781927) (lf 3424585))) (node (node (node (lf 4765048839) (lf 13826023502) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486540) (lf 7822284265248361283614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 134151425392676) (lf 6510223433) (lf 6510223433)) (lf 132507192107185)) (node (node (lf 12013723795) (lf 1144030866671910996) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8855392024062220468288) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368585) (lf 130855843250256) (lf 14564368585) (lf 14564368585)) (lf 135255501242552)) (node (node (lf 1269907) (lf 109964048269376) (lf 1269907) (lf 1269907)) (node (lf 139101174472885) (lf 91268592222216) (lf 139101174472885) (lf 139101174472885)) (lf 1013431976446263456) (lf 3375389)) (node (node (lf 26940786647049) (lf 7822284261949826400280) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 801730904363253796) (lf 40136939708425) (lf 40136939708425)) (lf 132506789159081) (lf 3391835))) (node (node (node (lf 9740205152083657170948) (lf 1008913529116033048) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040419471) (lf 9372026940224896368670) (lf 16040419471) (lf 16040419471)) (node (lf 679955) (lf 97867943788586) (lf 679955) (lf 679955)) (lf 16846332147)) (node (node (lf 954846693886673028) (lf 10603446300) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424645268) (lf 1044957718224109576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 614427) (lf 68727732084845)) (node (node (lf 8191210140077751713934) (lf 138552290541646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 81373255860236) (lf 17114325151) (lf 17114325151)) (lf 8929278100447367282850) (lf 3227943)) (node (node (lf 128105521160359) (lf 1008893184392282140) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 936849888300892216) (lf 119310502109321) (lf 119310502109321)) (lf 1941613) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3342703) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 1008898681950502940) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 12751994942) (lf 128107668906121) (lf 128107668906121)) (lf 139104127639725)) (node (node (lf 110512261243017) (lf 107214463729692) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697633505422) (lf 9297969753449839362088) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1744981) (lf 9003056036550084984874) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 2080579607) (lf 13422362652) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544570687510) (lf 122606687879206) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 2056413) (lf 1711436585663037532)) (node (node (lf 105563922088088) (lf 139652204838996) (lf 105563922088088) (lf 105563922088088)) (node (lf 1441187619047669808) (lf 7674584201973245181964) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693637) (lf 3244331))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 1008916274136809500) (lf 15772000427) (lf 15772000427)) (node (lf 7315529741) (lf 8560036937906308562980) (lf 7315529741) (lf 7315529741)) (lf 140203907735787)) (node (node (lf 13624270987) (lf 98967590559796) (lf 13624270987) (lf 13624270987)) (node (lf 12953460905) (lf 1008905284121002036) (lf 12953460905) (lf 12953460905)) (node (lf 974937) (lf 107764085456946) (lf 974937) (lf 974937)) (lf 16980549813)) (node (node (lf 10330573028832560988180) (lf 138549069316126) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101716973658265) (lf 14966784056) (lf 101716973658265) (lf 101716973658265)) (lf 8389369941) (lf 1148555360443547838)) (node (node (lf 99517413531813) (lf 7600770210677578252312) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 10738630676) (lf 581699) (lf 581699)) (lf 7047274535) (lf 3440961))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 954857689606422558) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 8707691955289546227748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946225)) (node (node (lf 13892706443) (lf 1144021519816441908) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 8855301945472603127860) (lf 31339638579221) (lf 31339638579221)) (node (lf 1630359) (lf 13154877508) (lf 1630359) (lf 1630359)) (lf 16577896681)) (node (node (lf 7969822190145161576596) (lf 16107536496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004373065187498) (lf 10738532360) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1826975) (lf 3195149)) (node (node (lf 26940786663461) (lf 927836091439497240) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 9002839851673342902292) (lf 5302198343) (lf 5302198343)) (lf 13282160193960349040680) (lf 3359055))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (node (lf 12819243175) (lf 9371846796239801221150) (lf 12819243175) (lf 12819243175)) (node (lf 132505178595529) (lf 8560090982201348735014) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 46731190542357) (lf 86871619387416) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 9298239982621621616704) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272217) (lf 134156257230956) (lf 15101272217) (lf 15101272217)) (lf 8523833451)) (node (node (lf 1279072873654468620) (lf 138551351017536) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4362592287) (lf 101164197019656) (lf 4362592287) (lf 4362592287)) (lf 1892581) (lf 3408159)) (node (node (lf 31339370061833) (lf 8855337958876459368472) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 11141382182) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 116559775957020) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 1044949473497514064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590573)) (node (node (lf 7379454317793297612932) (lf 810737553727979550) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731336846) (lf 9298023796645367906344) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726248130400632852) (lf 97868346441776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329300565)) (node (node (lf 188423) (lf 16107044892) (lf 188423) (lf 188423)) (node (lf 1515577) (lf 1826976) (lf 1515577) (lf 1515577)) (lf 2056403) (lf 1139548161054703804)) (node (node (lf 123158188531864) (lf 138554572243056) (lf 123158188531864) (lf 123158188531864)) (node (lf 175926222979120) (lf 101164465455116) (lf 175926222979120) (lf 175926222979120)) (lf 6778560549) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 1925291) (lf 1080980466318344220) (lf 1925291) (lf 1925291)) (node (lf 12249124504285802479628) (lf 7674611236765148987428) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 16175194343)) (node (node (lf 1946263557) (lf 123156846370912) (lf 1946263557) (lf 1946263557)) (node (lf 132503030833321) (lf 1008911881190768704) (lf 132503030833321) (lf 132503030833321)) (node (lf 974871) (lf 134152364916786) (lf 974871) (lf 974871)) (lf 139104664461525)) (node (node (lf 101715094462613) (lf 105564391079976) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526441) (lf 1827004) (lf 12953526441) (lf 12953526441)) (lf 8389369885) (lf 3227907)) (node (node (lf 6641602578041397330052) (lf 9297870665461944008728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 9002749779680795328532) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 3195205))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 7084360459103108497438) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 12617809956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695761)) (node (node (lf 927828394254614662) (lf 1080971125838446656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 8855392017465150701620) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 15973449838) (lf 6510288981) (lf 6510288981)) (lf 16443580601)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (node (lf 1126004372394033306) (lf 8560027915313891016712) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1585320401457348696) (lf 3293455)) (node (node (lf 31339370061863) (lf 1135001674298916888) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217785703672605851654) (lf 12617678868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638257865) (lf 3391829))) (node (node (node (lf 13356032135) (lf 734173610880778264) (lf 13356032135) (lf 13356032135)) (node (lf 16040583345) (lf 8265096195010743402526) (lf 16040583345) (lf 16040583345)) (node (lf 123159329751240) (lf 8781478932684030279718) (lf 123159329751240) (lf 123159329751240)) (lf 1085498367919390896)) (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 8855446078252865290324) (lf 134702591025301) (lf 134702591025301)) (lf 761939) (lf 2072827)) (node (node (lf 10551960982613777399830) (lf 123158724870216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581247) (lf 8781587002582412951560) (lf 1581247) (lf 1581247)) (lf 1925351) (lf 3178789)) (node (node (lf 97318121824421) (lf 8855446045267516456984) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 936845490254381104) (lf 110514274869385) (lf 110514274869385)) (lf 16846266603) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123400) (lf 864790088797028380) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 647243) (lf 15570567272) (lf 647243) (lf 647243)) (lf 1135037413930598572)) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667154984) (lf 8265069178910537269288) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 134705007206549) (lf 12617908272) (lf 134705007206549) (lf 134705007206549)) (lf 13724904574675183108148)) (node (node (lf 10671546515) (lf 11544018974) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 1044957720103157796) (lf 4362543145) (lf 4362543145)) (lf 2056347) (lf 1139544861982818492)) (node (node (lf 417827) (lf 94568200765464) (lf 417827) (lf 417827)) (node (lf 106115557105825) (lf 127552744914956) (lf 106115557105825) (lf 106115557105825)) (lf 15638241445) (lf 3227955))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 1144037459110920220) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 8560081973902582349860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718443)) (node (node (lf 94567463469188) (lf 139649520787582) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 1008922876307046484) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 12617973816) (lf 1777863) (lf 1777863)) (lf 2023543)) (node (node (lf 101715631349909) (lf 138549740404776) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819341491) (lf 7231754255613330292744) (lf 12819341491) (lf 12819341491)) (lf 138553499295956) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 7822176175558769311768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 7674638249566820237332) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3162439))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (node (lf 6936768500368374268044) (lf 8855247890182446678046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965263) (lf 127554355527716) (lf 7583965263) (lf 7583965263)) (lf 13577312605488242360368)) (node (node (lf 10134659219) (lf 1008922875703066708) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 9371846814931498893376) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 134153572876356) (lf 6510288921) (lf 6510288921)) (lf 135256306679992)) (node (node (lf 10671579283) (lf 131953475846196) (lf 10671579283) (lf 10671579283)) (node (lf 12685058221) (lf 6567788562548890320904) (lf 12685058221) (lf 12685058221)) (lf 1013431976714764496) (lf 3424537)) (node (node (lf 57728185999399) (lf 8855247886883911794712) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 129752305074196) (lf 15503843527) (lf 15503843527)) (lf 15638241449) (lf 3359063))) (node (node (node (lf 9740205143286557491204) (lf 878300893584719896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040419495) (lf 8855446048566051340318) (lf 16040419495) (lf 16040419495)) (node (lf 131956429430984) (lf 8781695105466144456742) (lf 131956429430984) (lf 131956429430984)) (lf 7852679219)) (node (node (lf 117110136316053) (lf 131951596797976) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 9372081019704308629600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1007699) (lf 2056435)) (node (node (lf 8191210140627843104918) (lf 116562057658446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 127552476479496) (lf 140200686117023) (lf 140200686117023)) (lf 1925315) (lf 3326245)) (node (node (lf 97318121824393) (lf 756691601501437980) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 936846589766008882) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 1342130965958639626) (lf 1008911876090232860) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893197963) (lf 16375873652) (lf 13893197963) (lf 13893197963)) (lf 69826438324303)) (node (node (lf 10403029131) (lf 1134996726899245086) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667154984) (lf 9371954888128416448552) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9003002018649834406036) (lf 9002839868166017318962) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662517)) (node (node (lf 31337759285257) (lf 113260301500446) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 950360688390766642) (lf 35737953542169) (lf 35737953542169)) (lf 794717) (lf 14093884496544365527102)) (node (node (lf 1466531) (lf 6198817661073102192664) (lf 1466531) (lf 1466531)) (node (lf 869299194305052832) (lf 738678309751390228) (lf 869299194305052832) (lf 869299194305052832)) (lf 16443547845) (lf 3506487))) (node (node (node (lf 10000343173) (lf 1597468) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884139) (lf 8264898036627138740254) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858267791) (lf 9002812838871671652388) (lf 114912858267791) (lf 114912858267791)) (lf 9372026984762366017742)) (node (node (lf 1171471) (lf 1008913530995081268) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 1144037462198173792) (lf 16308920467) (lf 16308920467)) (node (lf 2023635) (lf 114361557975096) (lf 2023635) (lf 2023635)) (lf 2089207)) (node (node (lf 119309428072601) (lf 13423181896) (lf 119309428072601) (lf 119309428072601)) (node (lf 12685041835) (lf 6124985639985762959368) (lf 12685041835) (lf 12685041835)) (lf 778271) (lf 3227913)) (node (node (lf 15503532199) (lf 9371702677753190219800) (lf 15503532199) (lf 15503532199)) (node (lf 1026930679425286276) (lf 9002812830075578630164) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15503777959) (lf 3457353))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 8265006123018195828766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965257) (lf 6789194543922755797030) (lf 7583965257) (lf 7583965257)) (lf 132507192074449)) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 9371900858127027437632) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777877) (lf 134154378182736) (lf 1777877) (lf 1777877)) (lf 134155989614776)) (node (node (lf 1269899) (lf 113262583201856) (lf 1269899) (lf 1269899)) (node (lf 139101174472877) (lf 8560081958509419560968) (lf 139101174472877) (lf 139101174472877)) (lf 876645) (lf 3391773)) (node (node (lf 57727649128485) (lf 8265006119719660945432) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 828752502127525924) (lf 57729796874309) (lf 57729796874309)) (lf 15638012073) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 1080971123154092056) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819161231) (lf 9372080983420424912926) (lf 12819161231) (lf 12819161231)) (node (lf 1745107) (lf 101166478721066) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 11274616860) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228325427) (lf 14966390792) (lf 4228325427) (lf 4228325427)) (lf 1007643) (lf 14020088513050675347548)) (node (node (lf 106113677910169) (lf 139651802185806) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 936836692819181580) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3309863)) (node (node (lf 128104447402121) (lf 1134993975837704220) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 12349341752) (lf 128106595131529) (lf 128106595131529)) (lf 8389501035) (lf 3342697))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 1134999473395925020) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 936856485370658884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091621)) (node (node (lf 756688309476966532) (lf 756694358199435294) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176731369638) (lf 9371756729744811786280) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 64327135043605) (lf 127554758180906) (lf 64327135043605) (lf 64327135043605)) (lf 68727329415253)) (node (node (lf 204823) (lf 13825064988) (lf 204823) (lf 204823)) (node (lf 11437512781245633052694) (lf 122607358967856) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 1810587) (lf 139104664527037)) (node (node (lf 123156108132504) (lf 131956428636256) (lf 123156108132504) (lf 123156108132504)) (node (lf 175926223028280) (lf 90169349013516) (lf 175926223028280) (lf 175926223028280)) (lf 7315693605) (lf 3309867))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 1080973869248479260) (lf 11611234443) (lf 11611234443)) (node (lf 7315431437) (lf 8707610890496253411364) (lf 7315431437) (lf 7315431437)) (lf 132507192090831)) (node (node (lf 13624500363) (lf 107214464712756) (lf 13624500363) (lf 13624500363)) (node (lf 16174686377) (lf 1080962878159061044) (lf 16174686377) (lf 16174686377)) (node (lf 729111) (lf 114361155321906) (lf 729111) (lf 729111)) (lf 16443547861)) (node (node (lf 10330573028832560988168) (lf 139648580960286) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416622761) (lf 1540179) (lf 12416622761) (lf 12416622761)) (lf 6241820701) (lf 1148555359906676926)) (node (node (lf 95119098552453) (lf 7822131139562495524888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 6567779561946705330196) (lf 1614019) (lf 1614019)) (lf 7449927751) (lf 3506497))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1008900885134966814) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 8781478931584518651940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856913489)) (node (node (lf 10671480967) (lf 1080969471201902627) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 9298023803242437673012) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023575) (lf 13960183888) (lf 2023575) (lf 2023575)) (lf 16577896633)) (node (node (lf 7969822186296669536392) (lf 16912842876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004373065187482) (lf 6125057697579801018376) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1843297) (lf 3244301)) (node (node (lf 31338833174565) (lf 954857689203769368) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912811079) (lf 101165002326036) (lf 6912811079) (lf 6912811079)) (lf 108807456308923179341512744) (lf 3408207))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (node (lf 11879637135) (lf 7822347315643144585246) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353743) (lf 7674674288259443916838) (lf 132506252353743) (lf 132506252353743)) (lf 132506789224625)) (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 9372081002112122585152) (lf 134702859493557) (lf 134702859493557)) (lf 1777865) (lf 17114833147)) (node (node (lf 1279072873654419468) (lf 139650862661696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8523358271) (lf 12617580552) (lf 8523358271) (lf 8523358271)) (lf 1925349) (lf 3440927)) (node (node (lf 57728186064937) (lf 8265096191712208519192) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 936842191719497770) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449960491) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 123156845821980) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 1062963872007028816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135039063399416036)) (node (node (lf 900812294652502150) (lf 878300893987373086) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1450033) (lf 9371810772940340330536) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 7674674293757002055728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727329300533)) (node (node (lf 10268893331) (lf 16912449564) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 1004399484933111844) (lf 4362543157) (lf 4362543157)) (lf 1728667) (lf 1139548161054572732)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (node (lf 106115691421857) (lf 12617613324) (lf 106115691421857) (lf 106115691421857)) (lf 15906709733) (lf 3244337))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1135023662652096540) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285802430476) (lf 93469494558756) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 140203907735759)) (node (node (lf 1206980094170578948) (lf 123158389948512) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132504104607917) (lf 1144019870012129344) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038938879508502) (lf 882808893406216248) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664461493)) (node (node (lf 101715631349911) (lf 116559507521576) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526425) (lf 14966980688) (lf 12953526425) (lf 12953526425)) (lf 15101305045) (lf 3252619)) (node (node (lf 8412526040113757855906) (lf 9371657641756916432920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5704851525) (lf 90169885884436) (lf 5704851525) (lf 5704851525)) (lf 16040927463) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 7379508364282998194206) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 104464611000356) (lf 1712209) (lf 1712209)) (lf 62129722695729)) (node (node (lf 1204243) (lf 1144019869408149568) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 9298167918430513791028) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 16376103028) (lf 5973385289) (lf 5973385289)) (lf 16443449529)) (node (node (lf 2080612379) (lf 113261777895476) (lf 2080612379) (lf 2080612379)) (node (lf 12953559221) (lf 8781388844198808289288) (lf 12953559221) (lf 12953559221)) (lf 1585320401457348688) (lf 3391763)) (node (node (lf 26940786663433) (lf 1144008873553674264) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 107762072190996) (lf 13893181639) (lf 13893181639)) (lf 15638257833) (lf 3424597))) (node (node (node (lf 1122313) (lf 94568939978776) (lf 1122313) (lf 1122313)) (node (lf 16040468623) (lf 8855392005370522796062) (lf 16040468623) (lf 16040468623)) (node (lf 131955422773448) (lf 101166210285606) (lf 131955422773448) (lf 131955422773448)) (lf 1085498367650955440)) (node (node (lf 117110136283283) (lf 113259898847256) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 9298167936022699835476) (lf 103915996881045) (lf 103915996881045)) (lf 761931) (lf 17114816755)) (node (node (lf 88521357615247) (lf 131954818023496) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 114358336749576) (lf 12953575583) (lf 12953575583)) (lf 1990887) (lf 3195173)) (node (node (lf 101716168335525) (lf 9298167903037351002136) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 1044931881311469616) (lf 128107132035271) (lf 128107132035271)) (lf 15906726091) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034107016) (lf 1008905279020367900) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 614411) (lf 1071986464424575084) (lf 614411) (lf 614411)) (lf 1135039063399366828)) (node (node (lf 2885787659) (lf 1008913529518686238) (lf 2885787659) (lf 2885787659)) (node (lf 167133284016168) (lf 8855364989270316662824) (lf 167133284016168) (lf 167133284016168)) (node (lf 134704470204565) (lf 114361021104176) (lf 134704470204565) (lf 134704470204565)) (lf 13724936101521842143284)) (node (node (lf 10671546503) (lf 98966650126366) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 1098994318561935396) (lf 4362543129) (lf 4362543129)) (lf 9224371956932425629850) (lf 2089087)) (node (node (lf 1351843) (lf 810731499300290584) (lf 1351843) (lf 1351843)) (node (lf 106115288670369) (lf 134149814779916) (lf 106115288670369) (lf 106115288670369)) (lf 16443613413) (lf 3424565))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 6641584558137745408030) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 96768029491236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943823)) (node (node (lf 11543879818) (lf 900827139937992756) (lf 11543879818) (lf 11543879818)) (node (lf 11289920812058490978322) (lf 1080980470345105492) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023641) (lf 104465953177656) (lf 2023641) (lf 2023641)) (lf 8523800691)) (node (node (lf 119307817394325) (lf 139649252048936) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819341483) (lf 8559919828922833928200) (lf 12819341483) (lf 12819341483)) (lf 794719) (lf 3547567)) (node (node (lf 1368103) (lf 8264898033328603856920) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 96766955749396) (lf 117111478853765) (lf 117111478853765)) (lf 16040911047) (lf 3375433))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 9297969747952281223198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 129753378816036) (lf 53331750412361) (lf 53331750412361)) (lf 132507192107241)) (node (node (lf 10403094675) (lf 1008922877850550356) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 8265069192104676802624) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973286937) (lf 127557308317776) (lf 5973286937) (lf 5973286937)) (lf 135256306548920)) (node (node (lf 10671579275) (lf 138550545711156) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 8560036922513145774088) (lf 16980091061) (lf 16980091061)) (lf 1013431976714764448) (lf 3473689)) (node (node (lf 57727112241161) (lf 9297969744653746339864) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 134150351650836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175145161) (lf 3408215))) (node (node (node (lf 9740205152082650513412) (lf 900827138058944536) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819193999) (lf 9298167906335885885470) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 127554489745446) (lf 696403) (lf 696403)) (lf 111830139851395719213236274)) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 1004392885984198664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 679963) (lf 2056427)) (node (node (lf 8191210140627843104910) (lf 123159127523406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564831) (lf 129751499767816) (lf 1564831) (lf 1564831)) (lf 1990851) (lf 3162407)) (node (node (lf 128104984289447) (lf 94568603435036) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 11946688562) (lf 114912455598217) (lf 114912455598217)) (lf 16040943787) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1342130965958639626) (lf 1135012667535654940) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1053955576127045770) (lf 6494001601647080685604) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 69826438291535)) (node (node (lf 11476770955) (lf 1144003926154002462) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 864790096044884020) (lf 11879686313) (lf 11879686313)) (node (lf 9002984002601856041108) (lf 101167015591986) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664576213)) (node (node (lf 48932092846089) (lf 116558836432926) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 1098994319501459506) (lf 35737953443865) (lf 35737953443865)) (lf 8389402717) (lf 14093884494345342271550)) (node (node (lf 1351717) (lf 774706007527112728) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 801728704534691860) (lf 869299194036617376) (lf 869299194036617376)) (lf 16443547813) (lf 3350935))) (node (node (node (lf 11074084997) (lf 10603487262) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 9297915704756752678942) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 97867541135396) (lf 131405666967695) (lf 131405666967695)) (lf 1974385)) (node (node (lf 1215988393071165446) (lf 1080971125033140276) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1089970077883973778) (lf 7600923348458071916596) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728663) (lf 127555697705016) (lf 1728663) (lf 1728663)) (lf 2023655)) (node (node (lf 119309428007049) (lf 13825835086) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685041819) (lf 738678308946083848) (lf 12685041819) (lf 12685041819)) (lf 1843423) (lf 3293449)) (node (node (lf 15503515783) (lf 810742501127651352) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 97866467393556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870068535266164902) (lf 3375437))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 9371810767442782191646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7584096337) (lf 7674638259462424887334) (lf 7584096337) (lf 7584096337)) (lf 132507191877809)) (node (node (lf 1220629) (lf 1135039060579942512) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 8855446067257749012544) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 129757942218856) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 1279038238836817932) (lf 116561118134336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139100905971885) (lf 96766150443016) (lf 139100905971885) (lf 139100905971885)) (lf 876647) (lf 3440925)) (node (node (lf 31338833158153) (lf 8855301930079440338968) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 936838893184614436) (lf 44535120437257) (lf 44535120437257)) (lf 8855486620552901755048) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 1135014318682636312) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583335) (lf 810742502201393192) (lf 16040583335) (lf 16040583335)) (node (lf 1728707) (lf 12617859114) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 954862087049461892) (lf 1409052) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825623079) (lf 122606285062156) (lf 3825623079) (lf 3825623079)) (lf 104576584825608356753915930) (lf 1711436586065756268)) (node (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 1071944681640542220) (lf 1581121) (lf 1581121)) (lf 7315726437) (lf 3326247)) (node (node (lf 101716705222821) (lf 1144001175226662940) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107668971721) (lf 104466222415934) (lf 128107668971721) (lf 128107668971721)) (lf 8389533805) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p23908 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c2bd4db789fa36da3d5c53f08d213842aa47a98f561ea271cc82f0f9320243e44e378d6214cc3874e3581ca0492705c53d06d6382a6e1c71b1b861532719c0f50939152626984610a9138c624085169c5f16d42ef4e2d8dc236da715c5d11c4e15ea702c3531c0938a607181629c4f1804375870a835f16540d74e238a8a388a705c6e11c1633a2712c4c1098e388e1b78cee9c4314cc24e4e1f8a4236ca70ec7a10f4e20a43f487630fce37740b64d5788fa355a70dcdb3020a1fac0b6876b8f561daa70cc3571801385e28a870e9c2b0c143cdc8150f35384e29084d51b660494708c7e31c1f20543aa4e0d8d7e1aec2bd4e0b868a36da704c81f103a1c0a703c6e11b593816376870e9c071e843d388290fd21d8c3f3816d09e615326bfcd7f02d936b61b38dad1b7535ee6bd88269c0315141bb8cee9bdb14ec2908dec9bff15146fec3771ad537ee2a1837502ea14543924dd19ba21d8a378c6f10dde15ea6fcc4810dde1a0a692c47d1a4937de414876319e537862a18de09beb11f424e4df38a3e14dc3d087df10360e242a786510e0537c623e84989bdf1fa43f34d5f8bd6195c6af4ded89aa372c2a64deb820e04926f4c1631bcf361c3a94d6f829e04146b7816c99f333e4092437d8a860df431887288123045c1e984c8811f023c00480909bcb1bcc2a1837d0e49378e298870e9bc30df43944d8b8ba2362a6efc76310521e841c44d438b5e163c6a14ddd894e15326edc69b0d4e376631a86390af51a7634e86a90af5375e31887228c571af42a186990d421b9c3154d9188ee3642315c7230c4b1894315857a9bab14dc67587df10521d8c6744dd389d605126cbc53b1b2d374641487de9b2f15343ef88290ec6209c6cb4d9d8a7636726e7c52d1b5136c629f8db09b37134423b8d9a9b9b33ac6e5c3871b931f9c3f487a69b73146c6dc4dc789ce175c36d4dc586da0e6a6e1c7df1b8320a44134dbf8dc233ac3ef8829104e36da6dec6e11b7714ec35c83670e3536e60738d129b6f14ec35c836b0e3536d6116857a9b6713542a64db189ba14bc2ab4daf8e3636b641388290f420e1a6d5c3690a7a367628f8d731b3a2074252881f0fc215326d4c6b906ce36726d3c53f1b2536961e7840e9b47207c40e47cf90421f3c24647cd8fa61fa4411870087d30fa43dcc7cd103e1ee26d0c7011a1633aa3e7c8150f9d367e2938d1388ee13342468d1319d5367629d86e11ae61c6c40e881f1055366e24681251b331f3440f87529b2f05b4256871a9b2b1d8c41487df0a990dc637986bd0a860dc43924d9389c636126c8c48d0f9e20543af81629b1f16bc3914d8d8e021534685cd0b1039362e35e85430b9215ec37886250e45362634c86a10af51da63f487689b0f207c3ae4d858a62155a6c1c4c70dad36061b28cf31aff0e1c6bec7631af720a43d04d798de635de1bc8d758a861af43924d738dc21c026b8c14f19e635be0b18d6d8ec620a43ad4d6b822233ba6b4c6bd1acf1aac6b2c4dd0dad068601c81a08eef01dc3bb88170e71358e2de85bb09911b760cc85bd0db9358604f80b09abf163c3084d5d85262a7e69d876e8177165c38740b7816e002c05d4a7f953e0c5453f4d5b8cfe13226acc5e7043b026410e4d578a5e12726aac4e70bba1b626a9c7810ed90b760ce82dd0cfa0afa6a8c0d91a9f010c07c4d4d8746121c1d94b83833a2e0a6a5c095015d35260c782189a8f136c2644d458096125c07f4d438cae177a36ec06d038117d602585f48dab1b5425b86dc8ff3204c3fc4d4182ba056c0114d3f86da0d0a3a2c8190e8934f63c2872f1a411cae395800690231ddc40b88038f160a4a3acc5a30c92171239bc19700920bbc0da47158e6e1d62386c70d0a0a1c52034c06909910f061d383c08f6316bc2ef47318f62200c40846958f621cc44088694835b065c022824d035934ee40c878c8fe7205c3bb477b832e01342d081b28e5f1cbc3bd47358ac61cd43f94d398bca086a69bc60f1a6b17b42f785169a670a54698c777102e1e2a697c097043134b63bc8d2b90321e0a694c7810e85349e1d3804d0b420ef2692c4dd093d1e0640b87809a4717c4308479390321e4a3a4c7dd0e911ebe40987ae8fdf065c02685a103611dc64098770806b161c01a81a28c2f1cbc3f785628c27184c2b386169a43064c02b81b892d320a43b144b3896611742288978896725bc22a89688963014c2d281b8814712cc25880a3014a145a3dec8090f792d360e881c51699347e29f84e30aad34762a08d009a37027c11880b09a330fe41f584c8896b17cc31e44118dee1bd42bd415782ae008a205c411096a102a2fac3a7092e16741e045f38bea17cc28b4d1789d2051a68ac4e90291344e3f08d11903e1f32687c157015134363ae8d0b903e1f82684c41d089912a625684a90e35341e110829f05153416376822106b20d22681c53f08c634061e7844a99ff0f3c29f8463088d33f6379872699f709ec1a44cf98ec620a43a845f98e360d163b487e91061052e2fc85168283052c25c814086870d1428a834299ef168c2f3862099eb04540aa817a99e714f40a78cec99e31814306857a99df05640ba4ced86ca33a2675c537099a146c2a64ce9821605b2673c09d0142145a5c1c0d9057d2d2e0c781a0966b2d2c018802b16692d2e5c180271695) (q (ReplayFast.packedGroup 6 0xf3640b83cc8e57205c39547b5902e1ffa3a5c8170e9519de40686768ac71fb42b1474f8fe2158a27fc7db09fd12be3ec84ae8e5b1f5c25743cd8f6a0f32069c74f01a5001e39680068a9314dc2a4416d8a7a05b2733c4d50a9714dc2a5471f8a761c7a6c7c5431b1d2ade2328ab69ab3064c6ac4cfd8a8633f2684c5411a1106d60cb81b48367065c0d943b9874e0ee21dfc3a7077d1a0e240868281bb120c06e41b1832e06c20e0c1990381156629f85588aaf14fc2ab45558a7e1552250c47d0941126e23e849a893f11f424f441f8756107a1ddc3a707750ef61d383bc888f1504223455b8a7e156a1ebc3a907ad11262a08448888b1504222444b8a82112a226c54108991c8e2a187228e4f150c39342bf833a0afa0bcc54502f105d62a2817482ef15140bb47258a861c92394c5430e5137e63738d748d831b046fc4cf58a8a33d2715c6d70daa397c35d8e2a82f715140bd4e6587a21322731c6130bfe306272cc4e71caf175c3694e538076021a6c7c6c31b1d39262a083cf099138d61f984c88f9f1a443e74e338a7e139c234855a9c4314dc18c8e569b0b1a446c24e1f829e382a3e7c4770a5a1f3a3e9c7d31045375e0a781629b6716542ef4d978dc214b43804d8d8a6e36323e7c70101d21f3a6c9c7b907c9364629b8e1e9b0b14b46c8454d8a6e153240ec81f103a1c026bec53d020a05b26bdc18917e106be0cb81ae9a771a9436b43859af60e12680c6eb0dd215ea3ddc8150f752d665ac86d49577181c55d4ced8a621eaa55dc6010af52ae60a78826956f18cc3b14aaf8a7e3612556c5431bad1e564098794955717ac3084aa78dba1322551cd97094e12942fc4aa18d4a0ca436a48a789be3962445c0ab08591ede3e287b68ec715140658d00891711dc245475d8a8a14c4272817f0aad12763ae8169093a14fc4538762893312641da86108eab222c3aa4a7f8a7e06142ab49c181ca366a453c93b093a1d7427285311ad624e42958d7101be03a47108940914b14f47244763830a364a24ec75d029e24a44e088a5114e272418f810519e61d8c41487510eb629fc26584d1156a11f4351852b093929fe71a8125156a037c457c4dd1c41229e452875d138224a455688a7099a13544e389bf115b14cc6b548a986ca3982452c75d1382053c29e892909d6229445688af155a2a941ab86a50652394c55d831519da0d941488d7c914b229c26689290eba27042698aad15561484275814f1152229453f83291c66365455c4a7f8a7a0d9470e8a7e914b2aac275863f114a2a8471986bd157122a645384cd12521d744e084a7094a134c5568aab0a4213ac0a7853d06d2387469d88290eb622a453f8e33156e22ae18a88aa94ff24a453f8aa711570a441c548a9955613ac55084bd093a2a8c45588a906ae0ca47294aa189d61b5c36983290bae2a82555c6a50d462a8a453c75d114e270245ac6db0b661322453c521029e2aba452c6ed114a229c5538aa90a861af46ba8723116a2aac3694d958d7a1b5a557c53d1b2a33b2556c31b1b012aae32b83350e1927063ae814f0a7a1bb45568521155627046d98aaf0fbd2aae3ae8aad029e1bb42758aab155f20a43b18aae99d303a40b14aab8a421d6c3ef8ceb155611f4351849c955f14f44138ce9155e0d8c6ba4d9181d23642399c0070fba1cca730c521029e386e29e8e1a9cb31ac47194dfd820a04926fbc369070d37766fb87de96b3195c386449d8a661272413c53d06d633a224ec16301be12723dec47701be12323aec75d104e24523abc7bd0ead222e40a888a8fa71fa43e948278a6214fc494893b1b2605fc6b58827063e0c6c4df4b4f96e22d3c0e58b588f8b20a43e248278a6235ac29f8d9302fe24ec376833306ee35d441389489ad71bb41ab86a50e1d04a61488944824304a4253812096d314fc0bf8dfc8ebb1d7448a48b58d7a18ac444c6d31bf2362a3aec8890eba0d5c49c475d8eba250a3f3c4fd09e2058a3aec93b12520c6c1ab86ed0eba0ccc1bb8d750fce209e1b38cb68fcf14dc72c89ce8f33049470787a48ebb1484494831b02b21514376811109d60ddc6ba817b0186031c3cc838d0f421e8c3d38829103e1fa4413875d0fce33ac4a0847d0d4614cc24c8e21074e012c06f80ed02c6008c27e8dbb11691e662a28d6b0dda35d429b894906ce1ae41c38cb70f421e9c09d88290fd22da43cc87e7039e3772710c47d1c41360e25c8d829cbf1afc2e486d29cbb132436985d707ad39660718e57820e384a444c8891aef1bb46bb4a498dda0dec6ba488b8f4a0e32444c9491276395c4948a470a760c541b388891bda267a444c52111122924148838b0f4e1fa43f3845f0a9d2226275888b1112300472c8a431cb70ca43528e538e1a394c36b4e5989d632d45948135179a03a45228e218d46388272bc3771cad33be2a2818d19dd395e1b38cc29cab134471a4e3388fa14cc7194ddd9bba0c22729c6070c0238326bfc53d1afd394623e8e329c9f14b40718e291bce04922fcc53b0bf136be29d8dae87e30fc42644e4d8d3e15ea6e1c5370a3e1b846e14d3b8ec6209c0b684fd0e3517e62fc816c8f071e0c69d82929c97141428383469c9305b46becd7d0715391e6bd83889c8b037c0b14e4388ee0ebc2444e4190521e6271fc6351c7538f61e287d590521f542574e3b8d82) (ReplayFast.packedGroup 6 0x32c0bb4d9b81ce366a793c41f0a2d1f363e6848c9e4b337465382cb18a135f63b8874699f3041467c8d7c9e47012c1e04f2189e215321ffc3ff07de13222d9c5b30b621322789cf13088d3c7e28d848c9e270a0c2224f0f8f8210b270ac5911e1d375e0c981a09b430ebc2454d9b8a4a366a4e6c0990431272e27984f10bf127161b689c384420d22438c221069521be27085569093385441647ff9a561e323b4c5211bad1c861b2810b0ffa0e1a080c10112811abe1898e4e8a7b038c3ff44f98d5e1c321bec6bd06f904960718124820313e447f893b1b42060442489cb133e1c844e68101139e33b44e184cf0a6214f423b810b15721ae43b384af078a27142338e788e43042c0a7853d0a4e11dc1b889cf0dc20dac55c86b90eca1d9c3b484ff1062104c20a8721138a1864233844507860f3c25784cf1385212649d8da1030223fc4248f1312750e3e2e486d4820321c4437838e81fb040400680fc9e3b03943ff4f1b92d22ae278cc7e508753c5e27385d7080d366e08386911b353c2608387fe9dd7149c7848cea89f3250449d8da111fe060478b8849133e3bac4e78ab90ed220c41b586b9029e042c29885f90e3e13e436f861b06a6271438885fb0a62149c73c8d6b089e118c4df89c301d21f0e26787c29dd73c5c424887110de3baa424c18110923c6407285310a4e041c6b58e0514861a146cd4f1981ca149c1b587f09dd714c477548498a62212442589491dd7138c7754f1783023c4e78989151e2b053c70589469e270dc44a440b1808a02c2788c6a50da93c3e2c7870c9e1b032c2264da1928236844744f0b887e11ca770c6e10f9d368677088ff128624ec1b880e50a4e36443f08d110916123434287e31c1e1f7c29b8477020e38843ff812312520c346d08949127a1ae41ed87d49e131f846c38dd69e0f119c782c6330cdd366e1898d9a9e070c8c1a78ef09dfb140c2aa462b86b61a941cc8efd0e190e3e373862b0d7a37e43918391071e2d62092c31302493c066758eff9b6e1f7a729c0611ca53bf633186d49df70db41a34ef980820f0277bc3ab0a2d3bd63188cfc9de737bc6754ef185520db41cc4eef8a36152a776cdd119d50d161a2871e9dd71b9c35e8df90e460e441c78d950db61c4435086990b5e3a82774c5d50da91e763ce879b0ed2209e41688269d4317ac2bd4da180de04747508da09dcf0a941cc4ee5836216d400481c09dc7076c6494ee19dc2271c26a8ab49dc3134426689c88f671ecc3ba4edf87ae132276ec0e917992f2e34880e9179538b60858e2d0d7212bc4164edb8a6235aa76cc59d07713b5e686854c9dab103424b86d89da737bc2a64ed18c0e0ef2715c5330d4638aa767c4c3081d3b361e784449d971f84380cd871b461c02764cdef0a9d3b1e02383ba9d8b13ac1988ec1028b131c0a24e2b89d60cc47154ec3878a380a760c4eb0bb20cc436d4ebf8bb20cc436a47d18fa2123275ec5d90da93aee0bd8eb98186031c0114eb78dda0d5c3894eb58dce3ace35e87229d63032c0bd4eaf8d7239c2406c61b10193ab62ea857a9d5713ac19881469d5316841e04ea78222062a3f2c7c90fc93a9608881489d470f3c2384ea1875a122a74fc6390c6a36221f4c3af0a460fa42454e9d808e0ef2412c68117051c5638a88249d37131c0ba4e998bb20c9c36a47bb8f760f9a74bc6a31be13a5626d86a7076a37c2749c5dd0baa0ef2748c05d01113a3e35583270dad3a3637987248f7b1a143de4e8b8dc21c62744c4f90e313a1e27e871a845708ac1a44db792d23704413cdb7104d3a162bd841b8836189c2224e8382b205ea740c01b01f11ee63dc8488888317cc220841e9cff397c680870e9cfb0f1421b40b9813602e273dc5311cf3138c2aa416b820a053c0b54e778c66112273ac5210a9a053c3ef896902d51f4668887e10a991f0e1d7848b08521f0c3e84d938a460ebc6c9848a9ce704540114e718dc21c6a380c7e70e01368627385dd1b421032737c59d077939b6271855a953f2d2c54f829c9cd7105421b4d2f822a03723a7c52b01ca39541d78d2e8e671ccc3a74e698b260ef2714c7910525387602685a10369384e37387229c07105421a4da189861b626b7c42909f21c0a69cc04b077934be6cc848a9a27164c1dc4b4d879e101a409c4dd102520a6020881f8b320ef240cc03d0082126a031c0630991205e06f849e902b165c2cc86d30986101a409c52f0aa9203635c871890131a142fd86fc893311f424c48058a3e36823ffc5371c251ff629b8e028fe314f46b747ed8a6e38723f4c51b1a251f762968e28834316340d040918a8a024210ec19104391f6e0e78b4c8963075c25847d9832634ba2a8c1931a7100d60c78034856f14dc2a84195832a0ada0dcc191037108660c982188437064c10d421f8326087a1d9c3a30765068e0c781a2886f14e421b448d88ee1232244c4770911123e23b848e8a9f14dc2a7471b8a761c6a0b5c53d02d51c7629d871c8e3314ec38c47218a761c8221dc539087510d629c8434887314e421c47618fd21d82003c813000d1cf6409873c8f5b20643d6476f90321dba3e1c8090f8512be40a84ae8f2f20543cb44ff903e13fa069c81f01a51f0640f87c08cef20a433b479f8f3e20123ebc79f0ff91ece3cf87b28e9b1f743a6473f8fba1cfa2b1c8170ac5))) (q (ReplayFast.packedGroup 6 0xfd473450218b3217bc307501f8b3606ca80ec5f10c1d15b62b6860ea0370914309501998362fc43248c148ad315a42b9860ea02f114c15b50158b3606d20bbc22102ed404e2cf81b2904f1d9c41342f7860a1a1415a82f6a02315041e78bc4a01f0884143500d855e0e62805c6030af5402622989749d471034751840aa00f112422683cf08e940161508398a007065c179496f88b625ba24cc4db0931400627084631b4904a609489289fff0a444944ff786d235fc27e8dae9fe317fc37f4f7f875211fc2644a239efe114c51145498a3a15227bfc45108b628a225bc2b901bb043c06e4145896e05124bbc40f0812164c1e047b980ba00ec04544ff88be11544bb43e588ee148c27f407b8f720f9203cc079000201ea684c0c51a113d561bb8f549b43148c6d04f7383a23dfa747c5211ec10496083812487d3133c1f44d93899e364a40ac58f1029201634888048cef17c47fb462b807a3dca23dc3230c5511e626e8e8e81a711ec06943cd88f219da1d2c3a507992dc62a18b709edb0d6c4594e5383ea394a0bac11102e92d4e04f8b529dd7138c6ca41a1831e06820bec11102f9388e26c8ff09bf713947b64d47830237ea360c2bb0d8131d60748eea95471b841b48aa298a7060c6d8417d82fa388a5e2c47d1a8d110628b80a508812eb66c284fd0f9d2dc623f83a909d61af426448b38d4a1c32458c8b111651f3634887cc916317fc4584b4f89b214bc6f84b47968e2d3c0eb81e318512d765d38bc505862eb25abc2010361145628a8710968f2dc463a81c918a51f6e5a38b5d0fb630940ed8b569ffb3d4c68a471b8e3612b40b64b5d968e2d7461a81c918c13c5e1d383a91e2d3fee1018fde9ff3137424d4ff7846618427fac0e90a4e35c27f9c6a509d60ca46ca48d391a60ebc46d4b4d88ca2d327f8c52f09353ab61aa822103560952382c5cf1d591bfe37f84f10e093fbe04285dd042d3fb677f854e9c3713c427e8e1a9fd7165c17d4fe9808e3f9e2cc83c09fcb18b4314857a842b09fc10a4fe3833a066c1a5430b8d720c2a698c0571a6112c60c884b095f301840434af795ee2be27f0cf570b893dbe2c68f6e9ee301147b84fdf8b2a3f7602281b09fb719d40ca4fd59faa2c327ecc73d0f093f5e2ca8209007e06c27e5c1fd1f953f561bf8f9c962b1cfc3b94afb8ada1842284c50b0a12270a57bcaf715f6076c58a4af783ba2bda7e9c5b9038120be20a86e1105d2c6e201808a961f04d40c44af9961e2be40f18b1a9fa316d40e04fcf80c201741444fcd8ee200d27e5c5b51f9301840e04fc78bca087a57bc1e915ed3f162198cf69f871ffc14c4fc180a201ca6becd7d015d3efe3a480ae9f7b014c7d54fbb8f1a0a5a7dcc099043d3ede2f3821e9f6b19247d9c5a30b8d3c8e24b8f229f63015c7d54faf80ae06e27d6c5af0a82150c2f586570c793eae2d481b89f530d541a44fa78bce3e4a7d2c0570b4a06e27d1c14f0a4205827d0c54f056e13bc25184369f3f1b6c36b85c90d393bbe2668eee9f3b14fc2a2818a9f371ae42668dc29f3301dc7cbc73d0f1d3e563eb877e9f2702647c0cf8105253e466a9821e8f3b13942ab430b82160dac3ce830a9f1f13ac36d4f8d86e605d40434f8b80562d2a7acc5a31eb13e2604b8f829eb3160c7ac8f8780622d2a7c2c3f71a4d3e0e2f382971f031ffc10f4f7f80ae1694698c2971a6206e27bec097043d326e1e28457086d2f0e33e82be97772eec5e18c410592326a61dc03b1ecd2eee7be8bbb059e30ea7bec2c3058a2eaa7bdc5eb0c1d3de65d28be3059e2ff27bbcbd118a20b3c65e4e9789ba14cc74b4f7589a6115c2a5482f88b2186c3e4c7c90e321294255854b0fca10d23e4c82f10621f246f784350946152a773c5d50db1319636c8147177b01042c983fd07792d862f8859b047218425a9c23701612d262cc859d0e192d1e5a481dd03a207a45a34b499692078c0e58b5296932ef45a44b5596c2078c0e58b5496c331940e48b6086430c847734f738266021a7b8c59b03613dbe3b881a282eb05f40ba4f6d83062aba64ec7531b0e057a61ec2cb17ad30e61618be2977b075c60f4bb9803603fa5d3cbb9177a30f41698ba6977b0b441678bbc977332745dc82d51871059e02180fe82bf057c27981669ed714cc30386ad0e153da60238f67813602ca7b2c671087e19a27b1c049009a126a7b0ceff0a993c3e78787e09ebb37c47ae8df49ebf37d46f880d91ebb012c07c4e3f8a0a141c1a4434586d60d1455c444b88961124262817b8a2605ea412c5ef083d1c9e26d840e82f3010c023849a82ef0d24412834282af05540bc8177022e055a392c6f10e4a38fc3934f5b88e2304a7acc5c71eaf1f5c3ba4eed8216053c1b58eed02d93d560ac81769ea712e4262840c9ea30e446004f4f8d72370a0aac155022a05d27a6c6910fd11f4628d87d09a5f05546974f4b822a388a7a4c22104b53d1e2e380771e8b1cfc3fd4f43820e14f27a0c43f08e13cfe01d80b29e7b114c79dc41508713ce60748ba49e6f08841a14f358dda0d1a799c61b0e3d3a6e34082be9ce7045c7394cf981ca13440a78cf89bf73a6c2ab84b7097237ea74dc5070a0a0dd474d83750e493cc629d853912f93cbe0718ba49c7b14e471e4f2d81ca2e924e0c527020e27024e2c35113893cae305870c9e53) (q (ReplayFast.packedGroup 6 0xc9c0d287050421442688789831af22614884891f1c3e2422887c531221e442448f8d811211443e1878d6b12a1443637090faa2170ddc6824fa984423ea2884cd8b130a44244c186e121f62da447851099b1626142988d6b0eba254448488f1220f0c7407191058d720d9c8374d8b8d7a3792377cd8b0dde3aca881c28f0bba021410b81a512813a7e1b8895f061e242435e8d811bca247a18dc31b208d384e35e8e9f1c2544061988d54a1ff0ca46e950fd88721f7a6f9cdf31d5d3a1e6d1907889531e8425487ed1b82129474345b18e1e1b5436b85b11a0143ee18b8dac8e231bb41ac8710a1f31354092480f861e203a22bc4d3078a115a217c52f103210ba87bc6a921eb163c36a4beb97fe2fac5fc4fb9852a1e3c3978fb09a7b34f410e46978b121a5a6a6c5e51f711cc6272855a8d2f121c6a687310d2d1a5624386951a9943ce25c806aa1e3025c7e3406b8dba070403584c8a1df0db470450ed8026002c04550eb8026002c0434b15805a2c5403b50e981821d343c3477f8efe1e24873c1b9000a087a3f8c3690fe137ae18b8dea9e530dcc7944f1f81be3c7a872c1830f39438e87182cf0592327a871cbc705862efa631c1c903b6318a86ecba505922fda751d0dd1d4611d2870cb6707c2331286fc3d108190b8e1718b82a1bb139c2718474a1b7053c6ea4b15962a068286ccd870fc2153a787c529082a114c2ff8f0f0a9d435e01f81b38b2a06ca86ac48308fa03fa7b5cf6b1932191c64b4f6b8c96192466b4e4d8a663dac726870aa04f0bc481350d380a243460138076a19f15fc2d283e30c9a171a866c13b010d33ee0ac86f319f63782728c4df1ca1414e26d9052a197060c08044398f8a370421c50c98a4a42d2843c6bf0d7615ec6c49086a18f17c42f68348a18b13ac36b4ff99ff21aca175c2eb2025310e0ee8f86986330c462181d118412ea65d482cd18910c2635c830891670a8c405cfe50cd1201e07187f089df0d7c4594435900e202c3e28def0a9e0adc27784a30869400629986e70e152f5e5eb8cc1059e316a744c47d09021aca21dc5dd010a400221cc43b087212ac74450c3801a002415f856f0381405611c9014a1830cbc7c750bf8a661a8c7024e4786ce391c6de50bd86ca042c0a78ddea177133c3e750b986c6375285bc5210a9942d607287f0a167147c2a7481589ce205278fc4cd1e3d122626684889b43133c6d04e5d9cbe3972551c51f15451abe08386ae9c5b14ec716474f89a21d3a858c5cd0da542be17090ad8cfa1aca685c51f1a1542ae1549082a117042c845507f8a9e33ac83f50a98d7a429e31d909ea14b0c3c1c349cb856e153c25384a51395428e1878ff6a14313dc3ea4721861e1c8284fc3790e5120766bf838709fa20743d14f218bb21b6a6f9cdc11be51ff62cf86b289530da43d087a70ffa37046f78f210951427618686d8a1371b841878daca03f096c80f8254a1330db466150978fbe153a84acdd10a9d424e2cb86b2a1231b8438146938906120415f45638ac61a4a847c6bd1b2a423636985d90665386e26a83170e4117e626a810506d61ae47b08e1b09e617e2845c6b90bf141f6827907ca113418c2e785d508220d241a3822d05761c12843c5d10da9421626a904ea1070c8c1cc5081810a420268bc3251a2d42062748f53028d41fe22c89749def11fc77b507d99d6260a816d02d0fbd41ee4ad846112c541e628f8d72a00706748014fa384f61ca2685cd0b0e05122628d84889a2f021468b43d587aa16fa691c36d1a4538c62bd84111c613b5e2ed87ee8f77037c76b445788ae1eec7ba4ed78a423b5c7d1507780961022115cd410456008a83ac0e5091941ce007801f01f1408e1af9022a0e312bc3f144a19bea128426d8d26a0df36bc835d06b070d41b63cf877e9da73b4c3d344b7968a2f8c0e48be481d703ac25b4e459c8a37d2835c7a31b0e1f9a834cddd19d5419e3588d56a0cb073c7de4beb87022faa32ac2910ca9418e0ce819b06850f9e1e2845107cd33f61bc8cfca0c30a2c033c0670381417e2cc85971be141760d2822106aa095a3e6c5250f9912de0ad84b6914b14141a6480f821622922b1c563101d416e2818cfea0b30de4821c3552085415e2c181a2a0ab0d546004f3786f238261aa8f368dfb05e405944298852382437e5053876e20640bc8f63009d377e6ef816c9d87114476150518e5e3eaa3ddc7bb0fc5413e28f854ca09b1e7c3ba4d6f8a5235ba825c6330cd141261108258a08f0a441c650458bfe28c2821c2211c7d41060d2825e87a7044c1e9503f846e358281ec599077140ee0d280ab04a9364e1e28d92a073138423185549117095c12a85fb111540de03790369deb0de477a4d5789b2355a81bc4e1079e118c2044d238dda0d246828d22a06b13640bc842e8e8b1d1439d45fd8bfa1cca819c29f12751c8e31287229c130eb43428b4e8f9b039c3e64793821635fa3bbc4b100a61dda3bcc3871afe1e8c27e8e08832b1de43c98194a06318242cf8258a05f358c0e0456d8aca15b2232c465019940b66e0871e9d53013475443bb87760ee469380410b26085a815cb49077140a61749027809206ca812c0df2047069417d4e6f8a8218f2217c4d91aae39bc71143bd87ee20641de43d387a62f12215c42b09de10ba810d0210b32145c37b860e9cd3) (ReplayFast.packedGroup 6 0x369c0c0893b127a33b473d84630a62251449f8a4912921ae41b3861b0e3e20cc3d49074927b369c0c0893b02fe14c449e8995093a25044e3911f061a0c9c4df80e9149244144e7511f938e265449d8d6b137e03f418780e9178d24f649e89418dda447a49ec8ff127a250283aca491ad6252449c8367214924f60838da7030224ec18b874f12792f264a39075228637ec5e45143928e245447f893b0a6225446b58938a28314c48a04e139c2636528a0c4e314fd41d66d389469923071c6484563a0ea122c2c48562a27f04147fb4d0d9a1a057a89ec0f5093d44ee6ee854e9e43138c79051398d56355a6e3cdc7127944de0658f549d3f4244731ce9f1035371e4378dc70a62251c31f85311cc5371e719894499c7186c2ff8ce298cf319c36a459d89c61eac23485d71b8e14bc36a84c30b393be60cc819704211676203840f0b3a3be2742c4c30d763a1203dc4cf075e11441e2807aa26b1b5407b8e689adb0c5c4e04c679026355c5a7804b1cd105b60a787691ada05b262fc40308e9052e0a5834c8c533b042ec82a7210e18043148668873f0db41cf42e38cfa0b8a2e4c6bf0b921b6a611cc23191e319c0e28c409847317c61981cd1845317e0e381d918bd379e6f38e549eff006401081191efd31a626e86da98bb31a40ee8c5c8ddf1af43778f8e9cff3a5c3518533169239fa1f4c07101ca0fa285ac527216944ce0c28db08c4b1a6c3124e119c2237aa898c5eb0cb618427cac5931d39394e0308e53027f04fc8174d218b4a171c7ca8d20a25f064c04c80510e5544b63da8620a257017c0988086a2531b242644dd18b4a015c6e84e2f83ee38ba7edc0d11fb540462d28dd096af00fc5ab4efd8d760afa2b9c5730d652d3639c87f3096107fe0ff86d48f4b0e1c3d28e0f1bd514f618e853c8837175c1e78b4d2022106c1da8e0c9d9b13842318efd1d991ece2c683b30f660682893c18d03160444741512586ca0c5c67c51239ce61322890c4eb224143f687e8eeea2430cc40a448898d7a2222245c0e50915447e29988af0d463a5c385804b103d44761b48e60a05b40b46c84e8d8d7a3a3288dc593093d44660ac8516a22f1b4c36b8705066541d62939074a22b03dc8295113802602ca0b0c52701ca05822adc4e30302156a888c6bd1aa92abe0c08aae9547053c5514d1589ca14c42aa86a31d2e22bc0798d151cd21b52885c4eb0652051a884c6b52189440e08883771d05439e03f8146a1831aac728508982b62f0a813c5930da5402635986d29d9f043c6e9440f89ce103a758c59f204e0d0c71f82e10cfa1dec7fc4e878b3e409a72dc1590de60dec1a44ded8b52179c873421d8fe61e04690855f043937460dc8f950b892cd60168b349b97182c3884dc58b1e183a68acdb1026a355a674c69317061a0428b4cb7810a34525e4c3530dda0dfc08085330d461c3a5e0cdcb1b21293e6c887e3130b383c092409d813a02ca4c1c19d03360d324c0ca4f075e29424bfc11300c525ae1b4814f0dc236bc2568d7e89db041c09280e30ea21d4c3ea8d8709ee13b40b143bf89ba0efa4afccb5189a071c63841af840606ba27cc60709f125461878d80925f149c674491f82fe1cc2484c5211ae123c60fd8fd090bf04f409784c890bb161c7c344ab8f8a370470184ab0e310c861a7836d0641155e42e88f106b625fc26a872912be0dc44c2855712a20c8c42f86d50d0a1a944c1904f1d0e1f8242fc85d11e20d6c4bf872912be155c4a88323069e0dc44c2885f0bf2247c1b78159211224bc18c8cb490bb1ca44af855712a20d3c1ad897f06e2261442f885d02fa247c4848521029e2ae4705896913061f7c6e891111301155e394895f0aae23c40be891f12120d6c4bf8521065e13ac1b8898506d63a3c6db84d30fbe25ac2a7844f178224bc04285dd1d9e43025e0c72912be0c441b68cb68b631acc36c45578626041c1ad897f0a7a24221adc72912be16c44c1835312120d6c4a88557030623c407180fd0302247c1b8898506d60c4c5e48391178116c6394895f0b62155e27185570a0a141c4a08729138a257a1adc72912be0d3c1918dc510ba217c394895f06b6260c2d8c371130a24240c08e1f123d0d6e27183230a620d6c7b686a521ee16c2403c52d100d37462758e5a92eb0214755472992ea26043949109121237444bf8ded0a9e15346c884d311e225ac2eb8aa112a20c3c6c0891f156e40226f6c729220626143ef8db7123e0564885894092eb440c4c283670d7237b447891130fbe37046db871f123e186c088815906ee3ac44ba5113a21237444bf911188be153a6f6d109220626141b3890912fe0c5c6f651038e5244244bf8df906c6362c48f911111e23984484507f82b2442a277c60b09dd3746884897f0a422422394c9830e522614884897f0a3e374447884d50a9a41f63ef8e9f9b8236f26cbc6851b2d37464c18729130a1b84884897f0d7236f484d8dad06ce370c4198951061a0c5426987a9125e25ac88183888e5344244bf872911e2135483e87df0fc625a47078941221225fc47884d506f21bcc4848dd1024a25426e8c22106aa0d246798159123d1ca677a898113061ca448f837902223a0c0ac86f30d7a3a7c6f0895104f60d241aa89408e530de4884897f0a3e1af439489090c7633cc6e8907ea2233fcc74f8950a21f)))) (q (q (ReplayFast.packedGroup 6 0x1a1438f8dcf11fd2dc647f8b7112520c545bb8d811bfe24525bbc17f11fe360448a4b7191fe0cc45b48eeb0e3e24540a78b6d9c16252259ac3771d752ae607e8edc944705cc0c54979864e3b9a470c1d11f49237e1aa893a91bb0a743c787f90b89236e2af821e91b31e543e848c58eda1e0410c48bf807e081486648b98e7e38a245bc207036522c60208fe69143160c0e585a50b8d221632e8f408903163c33085de88ff16bc240847f0b1e3a8243fc05100ed21d602190d48e0f1c1c43a48798b523ec4836862090ef1df43a680c090eb165c7444867899e390a432c5e71f7a34b410f42b79a160ada42dc3b91db2409a42cc65f1e8112a61b484a88d2f00dc34b4847898e43ca41bc37b19f520be0138fc08043133401047b38a5a424201cc0390f65122e268848a885f136421747d1859a3f6a3e7c06f16691f0e01f8ef28f07090c7fd475584a23dc2394c0111cb91c9e2a38a228d2b148c3e145898a5e40d2177c2ef009203e22bac6bf0b6a3e3a0b6c8af01be042c0b640b9807602e22b9ccdf18ae078c5bb4571808e3fa4393881e8acf179c3c1821a8ab3161c5a54553876e14d229cc2c9059a316a246c5890d2910262468409186207340ea8c34891b123462e81d903c23182246cc21183e079c6124409838a072c64843e996ca072462543e58ace15ca1cfcc3d175d0e5622989788727161c7c5439185922fca1adc29f20b90c862138cc485e313343e741b58a423b2a07dc5310ab2447c27281848113186c1a2407b9be20bc424d402181ca1f4200ec5331ded004603d88450e52004400e8d7911a100761b8886b00233d2442d85750ae2006438b835b0a0a141c29883e5091a102400e81830aa60e4407d863d036a008419081c10eaa004400c808916da32ec63981d3108d00862bb8021057e3bea0dac56b0aea183c1a888b119b103ee1ad83e5003a0e442048f49030614bc2a9885b091a14c47788011004203ec2ba85770ad60d441a783950c2a06d435982bf0ce22d7475e85c110ea221445b88b907d222821c8c57700420c8c1c88393057e392a00ecf4906b6007400c807b019a10241f285070a0a15c4736846f0a720db41cf82a9065a07041464539802215c42b580190cba197c1b6839f138a2dc4197832d036a070404487db108d10267a4835b0a6215ac2ba88dd0c1e1c5c2b8863d07ca216c008801d0166102429c87558c36219229cc3a7182e30242138b7e8813138c1d38011075200640c185530811123627183a700220ea400c844f1cda060c2468409880e20bc204448d88a221621adc35b07cb1ca442b435b9e9243946fe835b107a3d2442d90e5106e03942688527029e14e420a87551a220f9424686e10d0a381443347558eca2ae2394cd791e9201ec42d883d19e61dac41987291b7a21aa394c7290eaa238446d85311ad63fd4462475599e61dac4198365074e1ae43aa8e970a6235ac79988d91fea22fa3aacf3311bd1ca61bf914310ce14662988dca88f7149478b407b88f6218c03d851902fe1d546fe8729106e20f44328317020e23743a788588eab01ec42d85750ae218fc6c5863d10d6186c1b3837719a1156e18b87551bd5146603d8da710ce37fc41b8d8b221a21aa03dc85b0aea15c42b58f4909c601ec42b8d47155e18f4307886b10ce338c432407b90ae20f40c08d1f0a32156c2278db109c62abc46e885b0aee15ac0be836f1c4a0aa45b886b30da617046c9887710fe21e443a869100f5364e6c980e301ca22e26c9c8591b26155a7a4c47b10c510e621c90969aef134c76187c5202d1f2628e84150f91303e1b6832d07312e9e1ac8f4896e30d3c841484fa24e3d52417c5dd010d11ee42d851d08a620bc4328b71174e05640be836f106e399c3ef87e31b82383c23d88672156213c87c883c88f715dc01086ed06a611ec15f8346974f216c229851d212a20bc4328b71108a0dc48ab886a96e3216c42b8b71108a2e9c433883d154645625d3c453074e3a5c2ab8eef0fbe25a4679883c96e3216c1be886b10ae114c28e854f0fbe37046de886720fe212a417c85b08a6151c2ba856b0c7e11c45d388670c1e17fc417886b06e2303c0c58b71031920be28e882e974f216c22985471aee2e9c43551599af221aa8abcab9107942ae1b8886b0dc20dbc1a7880d215621921cfc2a9073d45561a790aaa2a70c5c78e4e1189aa38425d4c533074e0044010849b175237c28a8c3a7002200847118b4f17531ac407c4ba790b615d42b8863f0c3618f42388cda96bb2d745d382c705962ea280bc7df202d2fce1678bf2a29f0f14716417586e605d278bc6911b5123762348f1691b70e9c46d8e9711c1235e1d388dd1d2e235a8a6c31f208d37f61d380110042388c5a786ab01f137a60a78de91bf93bde3768ef68f9b13443e6514b81ca37aa5b8c11116e1452606f852b1ae144f61b38f4e98931aac6244ef78a8a056477b4c4989be44f25aecba716ba0b141648c48a1af082486b514781ca2f326c2c4cf1b0914562838514a28b14cc6f8500b8c12402a88fc5310aa943f63cf87889d9736440718ecaa15f167c857507584ee0e62779c20505d5188e2f386228f6f02ac12d4437878a0ebc20a83e70f6e10da73fcdef2165301660283a71d2d301626e8e7e9793116430d90fc938f3bcc418493d86ee301238fc9471792) (q (ReplayFast.packedGroup 6 0x20cc6d187a90f6622ac2fd88e906b6239a2adcd790ab534b61aa835b218e40922adc8f901ca13446cd8d2d0ab625642fd829112920d6c49b4129825235e485a898d1af204a485a8f3322b9270e0ac837713853cce4c484cd19d63a3c1b386b90fbe24946e08f3312f645960659102a2bb35e40948991216b42d48ae8f9b22c711ec4a9515da2ba3e6c8b0ce1f12414576275915ca2bf098c63f515d8dc23e6c431c11101d6218c4308dad22063ae418a8325126142d685a898b22b73d344ac50b5a16a37fc8acc98b19d61f7c4b4915799e6249a85ad0b521c70d544a450b586fe062c19484eb196a0444075886910d60c5449b83251d72440a094cd79025242d44c890d986ce449c0a791251baa27ba85ac1291e7241768868e1f20ba438a79cd0b5124d24f61bf818d127904a61bf818d18023ce41aa90d9064e04a41598bf0a1b30dfc0c69157127b0d9c49e4f39890a03f479c90d8a2af0dfc0c68c0117fa0c5c18789d922ab0d544e74a3f862a28fa8a5c3151b59295e52b914381d2446289ec4d12295449e1b387a513591d3e08383170e9d1b9688689a08ac71b942b15119861e4412887c6b920dd43ee67587df0fc243de6e08d8721e71f9c6dd50e7829e439c1b48dd51c162b3a873cfe515a142d60a78fe506ca42d44f850e3935226bc89e89aca1b30dfc855810321ab43344ec89d713a63e6e1b38f9aa19b0c5c3d28f1d06ce2b42862c355128d1e9607284d10f491bee37089f11a5a1bec6b650ab86ee33ba795c3591e5539ae1e284510f8a39aa79bc3151b01377e1aa86f304420de41a4814d19e6377c3b2828f1b0e1bcc1bc863906aa3cdc110906305760d240a6816501563ab412a8dd9034a4186830900ea12f330c1c08cb4864b03c419250958b32102a844ccf106b536666cc848aa10f00ec87680b28a2b14547f1448f950a24a2244c5270912123c0748a52a10704ec60041b384ae06cc12d4edf802a043c76f506d890a03f41bf818920da2684074830f174141b607283171741417626684d11351411e7fa89569bb318ec0088dd8a083248c7fa8954a06b33cc8528916a04f24847fa895295070c541878a82a04b1c1414f910f0db206f434e501d852224c26efc3650216377a7a6c0e91e993f6e8928fdaa02f0c5c5fe5007862a411a7fdc355208134b607284d10a4e37ac3a98d871b4634b2220c53508813fa663a89d49fcf25444e94fe586ca37527edca751f83041c8a947a5862e1e9238ac7150e053ea63798a53148e0de47d44fa58f8217fc7f884871add3e3e37c85190e3d3dc61bd884e9e9306144374cff862e36020bdc0cb02f633fa79dc4551e752ba622f845b15d13d1e08981488ba718242e986709e3700248894f1786463db484190f70ced3a868038470860f0ad475083069e231b5435d86b28a27144428989c49df716bc36d4ef7862a36ba67dc08519f53bce5398a51213629c2764cec90f4d2b364a88acc9de3062c6004eeb8c32403a73fce7f10453b9e26384b9064e176436c4ee3819611362268edd898a3a0a769c36f22a93b2e065828a870b0d9c18b84d507090e2e18b838a832b1b8c0e781951f790e2e1b384d5070e3b2c87d437586ea3a321c2c38507163b2e2788ed29d4f08841b68e3f06861bb438790891a093a860db8284870b36ec18b83849d37097c12a905f203901ee693807a8853186c37085290bfe105425587bf103610a269fc19b033a34fa64fc545057e1a4c3409118836701140d949db8ffe27324c2c9db130a2662542cb67189a078c6644a819b121c324d9c30f062626ca4d8ca85150e26c48868a8098b7316c64f8c3f05a232b272ccfd30509330660e82d51749316e62d8c4b05963302303c6071d2e38340258e59103d3a2660c8b81084e302a2b8c57108153a0602985a51e8d39766998fa49caf1bb41a54e438b6a019a714cde7050d2d965b28c4b186e07945a84b659c522d940ec8b5e9c53077c7714e2587520eac22280109c0b383472c4cf986463c424dbca99147a281467c89b68a47148c433469f8a661ba434f870e9bcf18cc0088fe482c3053c0828de702c10e3e352838e9b9f003c00f80fe9b9713ac2e48d89210e43120abceb902ad10ae22e83af0855307e07e8f2c975f438c60f8bae97af1da478d875a9773002c5dc4b11858e2c425e3c133007a03e2405cbd710160b441698bae90172f1c16a8c4a8d871a6435085d9101518e631c86c3213d364e1a18e9b0691351e22f89329a772f7c5fd82c317e934e6376835704551a0e15d86829a5b1f9c3814cfb866233ec7554d0b828e33ee753814099c70d7c8124c5b85860b1c62d4325864a439a2f9c4e70d7a395a25ec4bd0be63832380c52d0e01337e5a78d391aad33662338e6c99a313ac1948d3a85c30b848094cbb8b06078c5a54c9180a6072403b4afb8aca2bea639c1d70eed318604b81c910c9317634c86828eef009c3bb43bf8b2634641df84c898af13742644c3d8b2a080c2ef472580221c9431e47378b36093c39b4c359a9a1ffe3ff82969863148486c815e984b30ec5b34c2189b23d7260fcc4b058a30fa4edc0e901c6276a50dc00b1d01164626e85910d4e1b4a4c2c0e7143516462c985911be11d7e268892f130a1d7a60bc00d011530261878cb497e71a9c6ab4b7f850231c25bbc04903652dc66bc894916e2) (ReplayFast.packedGroup 6 0x368c0b280ab07723b9c34286ff217a17ec1478ffb14c90ee60c590fe868b1afc35d900a864b0c9409481031af20ee42038345094e0dfc8a084ef06fe45040c48e18894f0c341bf91410dbe26a2203c407135e0dfc7fa84a713b1101e892837f22823f0453c43b9864a040c6bc837f068a23e41dc840709c629fc2828507061a25ac1b4810b1fea1ae467989d70ece1e6c182871f056a0d5443844078206101a1dcc30d1c0e26b21a2c325020604a46bc87b306890e3e8868a76868b1344072830d0a4e37a479c83450fe21a141dc43258252040c6bc837f064a0e3c8a081891c32121407e837f031241b479684ef9dda3fd44e9438f89de449444088831fea2764352838f06ae263455d870c89df1cd42a384ef20d90d166b689ae864b35e40948103064a0d143c991251c3e1efe79b89ba8f27449c703910d0ac70c544ce43458ac61cd40a78365068a1e4a39aca790b3a1fc2192c3251af2040c2b18547080d158e2a38f38864b35e40948103064a04a475e86851ada1efa203cd7920ba4362192c40714f20d9419244078b3a101c47c432594f22bd486489f0820704a4081856306490eae6f383ab1e1a00422b1c56306620dfc83f849c8dbf0d9c6e6456382b21bb41bf837720fe45944c180110c521272192c10316d235e419285630dbe3e6c8a189568dbf458c4c445639316456c4c84325820604a46bc856322ca004419484eb064a1cd436f8ceb0fbe37046de89468e6b440c063837701d604442a283551c120a8c11089c320c60aec2868eb9205e03c40d4855b1fd638a236fc94709d61b844314563a2ca149c4c584cd01d6440c4c8840f8022413c3f08da312920ddc1aa82a31386418c36f8eb90e0617ec2ad432581d60ca40ac811109d6176419282a71df22cd2081c12902063e3c20744f98dc242ea207c40f0252040c2718d7909f21cd43df88f706fe0ccc37085630d0a1a4436b89b10d6a0d9c77b47bf91ee158c3428ebd061a381a39ac73511ee1b843d2d14b11cd1d3e370914a8e6b3a6434288f70ac7149c6d444f9881e35e447c440f8e6a04a40818d7907721ecc203c74f12e50ee607284e30a4e167423485d7061a1b4c261840f080e01bc1d68d990241040e09481031af2158c3d287bf19d61f7c6e087e11b0e0ee487d80e920fe26fa1dcc1590dda1214352835709f23f8c3868601199e43cc2438cc5074e38141dc47bfa0fe27223d2c1031af204a43d985628e6b1a146b6456391f213bc1bf8d6d0d0a42ac25c84c7211a360a277c37f094f13bc3528e9909390eee30e861f0e69040e0818d790776450c25388c31182158c4eb44a78776450c1b386b9221a43544e984a71b850eee1dd89f315ea2b4c37dc31d1e850eee1dd8f4d21aa041c4ec43bb95a227c437d87cc820735e4094837706fe42ac0ac810306fe063482a83ba82070dfc0c681030d720d9c3d282a3044238241aa82b506922fac36f830d109236ea3d2c5270f66251c70387a5062a176447347a5898e12e46d48e070d0a42721ddc10307763b9c3428d6d139d156e11083550352095a1ddc345157a3c744e74345862e0c544de422d8d720d12094c129045a0eec2ad875d1db64102116c3bb025235e411687a5131e450c4aa47a5931e1efc2938987099a3d84491422d877635e44c7822d090a03f41bf87a503123cb44f68fe913551e961bf90ab0206450c86689d4845b0eec6bc8129131e08b47ed836713da436c4d5422d86fe42ac0ac83770972131c1b387a513da21f46e6822d062a26e2532ca4b20d22af23f8c9af0e9e29921ddc1291af2156c3f88edb0eba2f248a185310df2121448b86b91b020d1418a90bd061a186c495828f129e1c7c81c83590776253469cc3af19892f264ac8ff5124d1fc66bc81290ab61fc45e4902722b233ac3ef87eb06ce25a43d4903499c7450c5294bc99af204a42ad87f10a4e0dfc1ab83290d4a062c5fc91591792133467587df0fc237046c38e8f062a36ec48987e719c624525e4c921217a35c480e80df2046250a4c6c6ed0d760aec62e40898d7202223f8d07f220602f406587bf0fe2450c4a447f192a625645e4894e8f7f440c0658011018e1bb41bb8159130604441ab832901d61a9469c80f105f600fc885455b825235e41bf855b1b4e06142ad86838df241fc38f455b8ab61a0c3df88f31dda23923dfc52701ca1fc41c589208d0741fc474838b128508b6376898306ae1a94341832706921b6411687048ab73ce41bf907f21562af44e7810322a510ae18a910e82533ccc4c68f330ab604a46bc842a8f7b416c81c442b8856411c5b48924885726445b4842b124910ee3de82f288570da435c8db7068a1e843df861b115625ec4a3893508760d5411081a506b60a7c4b882550bf602ac2154f339af204a42ad8f33131e2da470f89229e67156c0948f330a4e40945b48e1f08f6245a812cb691c8e0a448128e1f122540965b8835b0bf63a7a799c55b025235e479989591fea2da44934f338a4e2da44939157029e42f43b2828f0522361c49b894902ca08841aa903a8ac714ec23b810709a21ae489e87510faa0d9c18b8e41061216b46b683050cea1d4c6888dc10a4e450c2b18dba8ab7156c6bc8f33132134b670482bb064e34b2799c8f70f670d9c3d2455b9af2156c4c7910d11e9156e2ad910d08f60d9c6de88eb1056))) (q (ReplayFast.packedGroup 6 0x5ec56642db85ae067c2968a6f14a23bcc22f86bd213e153c30c863b0fc21f8c3f58a671b46383c3d48d771fe243e418d8a610d0a269c8808a3a85af29b44a88aca833f29c45778af30a4205ee22f913a80f7269c4f389e913d6117c6ee90b2803b0074341807a81df22bc3ae91511db641cc253407b820600745b4855700f603bc0bd88f7220e255a0bdc8f70d5614546ab40ef80f6155c077910d213623aa077cdfd09c61aac6ab80f701de1b840ac910d0f4a20d44748377166a131c69640a786ee032c76e844680f72da42ab8d8b11f201ec4ac89910a5e029c73c87ab08ce25cc4be8f3109ae0f14071852f1bd613b43a986b50e0216443428cde814f362c03d89910a5e0564271854509de362c4c788f912b20c744a485ff01c621a4110809109ae25cc05386851fe21c0441188210f461d843cb838d02be0b5c14780ab033e0962053c52f1d2a0ddc6fe847d02b2362c27185451aae30847af80d5069a05ec1db86f7082238342d983d11ac616fa048c0e30a5a1abc6f584fd0e2901ee3558d5701ee2d3c6c588f90a5e138c0488e790f563a64734808f00f624dc36a82e51509024618b899108fa05642a2898f204217fc4a4837706aa382416d8cb0803b040c053809102221bb42ab801d115e03b40798488832b0d9c0ca838881230dfc2ab801d115e3a5c04890731436012c20d40a7881e040c2ab86010d4218a48b2869906ce14844bd80a712ad18a61b386b90a421d3c6d4909b1b861a14269837f22ca440c0088629125621344a685cd19f518a68b28011022203d462480eb1ca218a488546a1927a103a300c5570c021a6435046df9a4e0962350c9892136254a34cc1110d5603d462480eb1ca2442c1d386298a0a0104244c15906ee1222300c989221a23ca2fec6ab01ea3124194910b177a1b52295c4dd0d5603d4624832918c911ee5de86d8881f040c2ab847b081d12264c18eba88f722bc23d80ed02223a5c457804b003a29240ac8869166911ee74b88af0096024400e837f20e6286c20dce732155103e081855708f617f4207852b06fa0dfc4a49103017a0df4088841b0fbe1f14435886909ba11f42a2837722ca1734151897d08a610542448e7d0c3225cc8078cfb1ac6019a20dc86b10d213742a6854f09a6113c2298973083625f2207c52b06fe06341be899111f20c5c08384d50a7a2f0420789588bfb0df44c545cd81da03cc75c440f86c63d540658155081d11ee081855709ba362c4c5852b132211ec4c7448988a6122479e43b7897a12d42db84c8870b0edc24f430988b23c642a741958f4243dc3d140e19b221f8c70787df1b82390426a86b906ce0c5c0838385064a0c246dd902d060a049c0708194829b141c0a68e448a2b037c256c367062e12b2048c01d012112b68358daf070e12b42528798814f029c85244ef88fa417c69b44a7915e1a8c299847d0a8a056437689410e1e1c2c1ac8d350c0e1262048c6ed02b20d5c7f18090814f114c76440918a8a14cc0ac847d0dda145c4578e9700961a8c26e8357131a3adc077881f1a6a417c706857b0122173401186d9014e0b6c72b44898fca153a06ec0ed01b902b605685fc88f7117c23d854e890f131c6c181fb0da511ee3f08d870f82368c7f88685087717fc21d8702856f117c2ff82b7087735bc3f383ad102d0c7e6c887eb0f5224a48a6831f15663c246bb80df156210de1da849e880f1bac45786a309ba11f47ae907301aa340470685b30da50ee60cc819b05090c967088d9080db1324036820e85ef133c228843685eb037c6b8412988760bd2081c1290206101c17b832507723fd47c783b919e61dac4198dbd12ad0ee67c7891708f62492192c4071af204a4081832505ee0ee483483b91fea121c1dc8369029e33cc3b289691b0e1e84293837f02c6059406f80ab09122a0c1c18aa5051e182c5d3448983163b12243c3b91fea439a1dcc4870772295c2449026893b070c1bf84a689131bb40e1848506fe33ac3f08d11093a182c1ac8f2b0a2a1a1435086991b3e1224074888f1302175c45944a79e561272243c3b914ae121c8a18a36890f12141bf83311d823af4342818b028a037c6e78d9f112e18a21dccf9b19c50bde1928407020604a41dc84ef065216742438e1f094e0da429386b919e6042c6b887650ece037c38f8d110f360d544b88935062a0bdc43344ef890e24942538e07062a244a253c32909dd0ee6203812902060c941dc84871c3e3bb44c443b986ce121c194837f077229dc6758dcd0fc228fc68884a687730ca429383b9099a36746e1868522110ee6243837f06ce29dc7578da91c0e0c544158e470d0a28f46c38da3051e3b9c1dc909101be17ec0af80ab1ff6291a203cd790252040c19284071792121e37686a50652334455083571ad617445ac870d0a0e18043308fe31c4a3832203c40706522f22203cbc9124e101c27784eb0b9216740a78527090a33cc6b8876501be361c0b280ab16e20d5411082a32006095412d8ead1d52180c2438315114638347cf448781be400c2428caf090e234c34e8cb289df13ac7908ebd0d521aec2ec85c9054e3be47838de7002219a434e860316e1101e493814f080e3f9457a44a79d823af426386851e3e0ee2203c927080e129c2668ddd209d129e79b8a9c880f053c293837f19e635c43b280df1b0e) (q (ReplayFast.packedGroup 6 0x14bc860809080f7038400b801d06fe44ca00bc01d002e01ec07081450a4205ec45780df0d4605044538ebf023205341878103220a227a081ce970d460e9c26e8e5f0a66389c08188ae829b046445780df14b228dc1b3842a828b05148a488ae828b05043518ebf093a28f20a0ce97074e13743518e5f0a66389c45788ad20e6040e30386ed1c990386081855680f7007400b810300f603840a08145029905ee17a88ae829b22bc06f817b029a446452a414d915e037c88c888d06ce1ae43768e9700960e9c351853309ba06548378291061a28dc52183591d261c4c36c905f029905ee08c89268283046445780df028204642d98365115e037c0a78d7109e2422a0a0ca53223229e208cce97074e22bc351853309ba11f42a186bd1bf23ad437390011b2a1644369870f0bd6363c19a8c5d0af641cc198812d1a32350a070c07b01c20b5c290817b14e60d9c08c40e180f637e41b180e1023214840bd41198a4229bc528845f1d924292070c07b1bf20d8c07084eb0df2235c5658aed14da23540a7880f05222a641988e1281c30b6c16b407b80f603842ab8141028a22bc06f88a70232067c35c84a720dd067e45388af01be0d9c08c414d8c0a38320a0c141028b22bc06f8908828322bc06f83271d2e03dc45384dd175214cc352832510da263475b8e930db21afc678899e82330c944d740e18d7a1b9c07088af1ace0b9471b40e186fe3fcc0c48df906c601ec29080e10232053c2908e610fda27a445589b4823329bc51d89a708be22ac6e48e6681c33fcc29086a5064e44446ca8ae90996152c3ef896919e6405c4d3407b80f6038408c88af01be229c0a084ad11e5050667f89f08233229c45780df14f212b44d440e180f61be446b8aed14da23541b28af11b6e08b43d086190c3626344558aeb15322ad484486bf037a173c1ea407b8dce01ec4578e3705ca35a203dcff315da29b44f38cf3062e25a43d0837f1fe606246fc836307060a444db8ab5064e0d7c5fc4017803a005c03d811901c23bd44a889591546255a08cc0e1086a3bd48b085b281c33bd4048407b8206007400b807b01c20464290837f19e6254479b8d7112d2255449580df0fbe33ec2a4894c8233007400b80e10876005c00e810300f6067c20d80e19af2024649389252136245a03dc07b0aae038418d8521029e0dfc2078e8d01220d8c73087ed214a21ca048c4dd0a861af467e908f1efe0242070c55700f6038477a851481c313741bf838f112a225c35e8cfd211e02462b1862480f7067c03d809106ca254473088ea81230c6c03dc07b11ca1bec48b407b94ea02441c74017803a0dfc0c5810300f6050400b80e102322a8c88e88f682331c5c1db40e1802e1c5c1c784ed221a239200bc0e10aae0514290801719fe23e200bc6ab09ba11f47ea86bd1efe158c72f8447002e007c08c87290c5e3acc28282f51be905164c586ab09ba3f5435e8f7f0ac6397c430844681c30dfc0c580e1124e1aac26e847d1faa1af42f98f7f0ac611e472f808f00d6128c22340e19af229ca03dc01d06fe062c081807b02820dfc0c580e1063e431460040e18e2e03841c7407b803a0dfc0c5810300f605062ab832909d61aac07a8c490282051423d407b803a040c0a6807b056e0c7c18e88a913e50c767ea831d09f90c7e03d82b706fe062c1e8807b076a0ade4c4852d1faa0e3418f83b680f733fc03d414d803a040c2ab814d077e0adc53e43bf856e0efa2d9c95115a1158e26e86a70ba21b4a29ec22120c1103e207831a8a2b1454276909b0dc914564d786fb14b10e2619486ab071113f645487be89db0e2c4d644a7862e158a1dbc3b7029e360418b8e0b13e1128e0cb84b7110d111e3788aac887710d44a88e1f15a1106e20d843592a22b3a20dc9510a5a1af484f863b002218d426e88bb1bb642f46c08d71051e0c3454180df154a1b64880849f04423e546e286de881f106c207911d020a14f4569441b9546386c4a889d8871f26a41c78a78881f25444eb431b99fe3f9a048ca77112a1af4048869b0d4e0c6a048ca53135214b435e84dd0bfe0244251909f0c3218ec53484551c061f1c6c387c11b4610ea1e8caa31802386c8aa40e185820efc4d680e114f90efe1bf818918020d544cf83bf221a29ea1dfcd910fd61ea48a683bf064e405a1dfd10d14810ed63558e1b076a33cc6c08969061a0c543ef89b9216e444426989e4876b14847ea831f863a42f46ef8ffe863b0c9c1df42b78d7a1aac26e909f0c3218ec15b89ad14d622746c88325063a1f7c06f87c5093e3b0c1da8a62856f1af484f863b0c32137435583d1061a0c9c15b89ab11363c2418e80df1bea416418f42b78a420adc4d2899d08b23b2480343d18d7a427c31d861909ba3f5435586d90b820efc1e889ab11360c9418e80df22350f4615b89a5133a116421a8654856f137426a8d910fc2361c3e08da3056d0efe26e86bd0d561b6484f863b0c6a18e47bf86c108fa25e4888870507a2005c007801f1be204641eb83be87a3141c282837913060c721dbccff13dd0e3667f89ec8713360c2fe431d8d820c6e6ec909e829b00744d4837f031229dc2968a750d5613741c7831714f20c6c1938a3d200e1e8c6c3814d05823ea218dcbf906aa291a16dc2db1c3625444e842db94a21bec4d3419f85ae067c29682db02f7) (ReplayFast.packedGroup 6 0x349c662443b97360874638443589622d9a215cccd18e2178c43c405b8b5a016c0dc4347884a108c1a3440f839a079463884079f922d9a1eac987203a25821e8c45d12090f2666481dd18990ed60e881c5039e33241da8c4c877f09a4638422d9d5233140198427045a332a1dec85b19890c1e309830719950d76259846f198d0d1e665903d19890c2e2949090860f28442ff871e856f4114519422d96c2166c63f8f7b012e33340578d291f6d06de138827918e233342d481cd0c8a34c20bac64f0afe40420b5c4550955054624a8d348257073c61541059c3e2b1a056c0ad025604144a48175029e2a94705871e820b02b40a8834702a204ac0828ad102d610ac569416b82d60d441e8416b82360d4437c82a1102614bc271836d04420e640db8343065a037c7af8a871d622fcc71186cd077a2a12082c151015a04ac08d822d08762bd4056812b02a2053c3ee875b12d205ac05e8e41100e0d8c08282a106261abc1a884a504420c1c1a1422d829e08b43af8556845b038c29784d902360d4418983c906c606de1a88221056d0546056812b02a2005c70f835d01be038c0728ac7115e2b020bac0e306b90546095811b015a005c5718ac901c605d4573853102a105d618981050236053c0b48017077e393c56e84d70a5e3d2456a412b82ea04ac0db8aa5157a02b470f835d128e03a485f85568447088c72c828a836f05d409580ad13160d44150836d04420d0c15a822d036e0c2a1e4ccb51ea2330a0bac12b015a005c0ba8ac315b203a41e4417582ea22bc06f801707932b8c1aec14f030636dc3ad87e682eb005c5708e1f15c504ae05681750df21c7c0958dfb06ba103c475418386d6422a095c6f90e3e04ac00b81831296053c6db8d150eb624bc2ab41839b4e05a40c2412b802e278c272801711a2233c56485310a7e369c68a812b15b905d6056818302ea3c541a3c36b06a242620c1c0ad02ea060c4ec83d51551060e056817511f2314c2ab8183029e0f544a38d851b8d05d600b817502a7387c4b241158c363cea056c115015a054c21a834714a62a941ae8545117a046c1e885331d2e1a8c5a484070e1d0d1e08a80ad02a610d41a383c9148d0d1e08a80ad02a6038c08d86ed06a60dbc0ac834707562f3434f8b82886b1be438f842b86ba42fc1e8c11b02bd0f261ae811b081d054e0568115002e24ec0a98ac3149a005c08d80ef01fa2b0407283591799054e00b893b015a0454215801702a624ea1e3c92d00e2256a0a9c53101c6046c0a8c6ed06b21c3c5e686a301f902b608a8151015a254c08a8151015a262408a80e302a202b408d8153148e29e437087cd0aae13741a8836d044238fc15bc3431ebe0b8c5e641539286038c1b7815902a505de1cb8c0082a70d440bb8bcc815b054c056891682bf155c07e9146815b054c4928153124e1b843e685570a5e057c49180ad123640e4214891c815b210c41f80ac82bf1b843e68557108620fc29787ab015a246a0a9c11b030236c460f855682a3045421a83d0815b135c07186e10a5a1abc09282b702a2054c3a983c9078e361c6d1870102be1c0c344868f01590ade29d81070d720ada21ac0171232005c4a58017086a25940ba86e10f9a155a21ac435002e259221ac1750dc214b42978017088e11ec24386b90bfe10a4381895d1036118c6e084350e31121e00b848712b510a622a8428890f135c370852d024a17fc38a447b802e258a223c53b002e39e43d5846712b6041c35c895d09ae0f1415bc125056e1aba21ac6190ec50efe2688bac82eb005c4b34115822a05d42238435077e11e61ae8ea6888f005c4ee89d3139210ee1ae840e886b04540ba8017127610ae83f8a5c883712e45e18f5e82eb1be400b853f0e3e14c42718da702ea37ec3ae8a4d1126224468a8a5b025703a437683590e221c3c5948bcd0c1a181409a812b1c1a22d46c4417589c605d41ae8aaf1342103e85f83aa82b7056c16e4175802e41fc4d14115802e045449d817513920efe0be8a4682eb04544a3801712760efc62990e50306141c6e381751486292c27c8a44877f005c49d89cf133e26fc0c08db11b8e13e42ab4115877e0f44490822106da0d441a186931c7e142469f8513054205640be89c3193e33a443d89ef13a61bdc37a8115081e155c5e590af0d66165c12b440f89ba3d7c3538e311c1a358c26485b7201d0f4600b8960836f06dc77543bf877e0f441eac2a106da0d440c1839c87a32da400b8918877f08841db851306da0d4471f834311ca06047a58c9e876f005c47643b5a1ae2d9a1d5cab90aad0ea6562869115b50e3e08a8cee841f32341648c368173056459a40b18172026c058820e81f7119c07d438da01618241c1c1bd1c51020e0418f5286bf114c3e443258b52188201bc03709190c7e25c8486863b191c7e2431b897e211a17ac1d7219d02461d4809085cf00ac65d42e58a4e122a16fc58318850b6e0238e688457418c11542d78d7e3a1215bd0a10ea1067e6b18e28832b0a8c807417b85be12820bcc355138505161728144829b0a8c824414585ce355a0a0c1791ec60962070c7e1216502462b58577075501ee1b386e11be5007635e85630d361af43798722802f005c070801d00f602440a08d150a5e43044a88956828333cc3b588330a5e43046de89511af22562048cd791a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x155627c8b8e8aa3166c1228b568a930b7c0ee87730eea1d243eb8d4b0a5b3ed45cd8ccd0a4f19647a045198a32072c0c945198bce3e440d0421d90b209a45cd8c71039608743b681a08a2b07a43fc873d1f6a01dc43f8ccd00a614265bf8b9a89fb2e3c64a8033189a076c0d08b150ee600147df44f98846331a276c27b19990ffe21780070a8e0ffc66482e70eda1dcc3c087491a962e6c42c8263199a3edc63f43ff885e2ca459680af0e8e1dc47c581c30392077c6388cb50b6a0c6c36483fe89cb099c5cd44e1812a238402b887687df31340d082df07dd12ce7db8ccc84172e3c0038547041611d466344ad884e332a255c03f00ba3d94104808a894f16bc1048db2894707a47c48c7f004e0f842c08fb51d021fec638873f21a612761398b9a890f117c4b744818c7e001c2a38425198e199c32f8ccd090210c423644818bc633242d18b67084e33146938c4d150a0e4c896876c885f025c04a842e8893151c23a840b884a331a1f7c1c519920f467e58c70879310841e0cbbd198908b66638ccb0ce21084116438d8b323a721aec3e307be3324116cf951989082e2128423199620a466240098c1e371484a4007921623fc0048007192a08b431f820b0f5611a42978cc70ba60d745c78c3b0076121c5cd87bd078231fc4838cc5139a10cc2108781199a332c3c5865704a20f2414b435d84da1202105c22d0c7e00240038c9504162e3c61d803b210e2e6c05981c3044e276c63f420b8012001c1f7820a845b00240038c95121a0e341e8822118fe08b45c78c3b04a22e6c62689cd0f0a1dc41ae83f7080633142058cc8845b0884004890d071a0f442708007015609541f78813223e08b21e8c90d000e0f44663822118fe0fbc5c78c3b0076421c1288b9b103e070c62689cd198a354c0d043ef844202ac1f7825500663e14662440b83ba0682004c8ff16ce102c5c78009089214643d585050a0e243c77a89c51222240c370848f9b5a0c342ce4487844e08fc0598ccb008e1232224cb6708162e3c00483d9000e3254486822118fe0e341288c4d03b600ac2248b9b1ed233140d08b150eda00143c08d48889321fc7ec89cc871b332c2ff890f0a621c421aec4e1198e155422a85031c7e241c1e78f128013001c64a835d0c7e00245cd822118fe27343c0878b052e076c0e781e503d231346388cb51992011488988f080130d740038c950892119c008809b016600240078045019a313411089c306ee076c12b86f5071a23f21aec35d086224141108c7f090e2e6c04d8f690166331402183af0b12155a243c051139a0264874444990263b1c6628905075e155a205cb67004e0fbe110834798fe025c10c8d29015d0c1e0558ccb068e097a003c007060e283c05b8b8f07de102c3d584690a5e331c2248481999622c4237c4231989112605b826d171d10be8af8b9a88170fbc1838a0f000e0a9c04782a916e224ea1f7c307016e2e3c507800707de33b43d584690a0e331c2128ccb0cb6198c6668ecd0816241c2cc84330c2a2e6c13590c687df0c1c05b8b8f141e001c1f78ccb0cca082a1f7c307016e2e3c0038425198e199c1538427198a1fbc24743078546001a136c425084e331c1fb8cc4800f001c48541a39736064e1338c7082f72e3c067c3f50641001e00383070df21c7a003c17b0466092c1228c7f171e31340c98097006209b45b383ef0a0a141c298852f1c7e0d2c2b488b104ca09ac6628c7117360e8c2c6821900ae1e140038771019e068c16082be87df09b45b383ef09c205ec1258b8f048a3134018823318fe025c14f886f0aaa0a841fb84030432331466487850b1a1dc47c381a303c20b0465a813b066509b60bd8245189a092c5c7823318fe10bc71f826d04ca11ba217c3ef09c205ec1258b8f048a3134018823318fe025c2aa82190f0a1e1c3b8874905ce352c6648b9b07ea099c6628c71039206821f7c17b04962e3c1228c4d006208cc63f8097053e10bc1f7844911f911be6668c6118e111265b38c4d150a07242c78e2f18e110be1ae8245189a08cc63f85030a6238fc2b6826518e209b41358ccd08922e6c2f385a9090234f40e58cc887df023c3ce813b026632d45e6842f059e40f410c8cc51ede1e120bdc29f1996088463f846f090e2d9c0bd8243189a0fbc71f826d04ca15446668c710f0a014c0e4905087df0a7c110846f090e2d9c0bd8243189a138463f8ccb16522cb42aa85510f0a1dc41c98a850392077c1f78c71196a16d418d912882f731fc6658b8f04ba025c0138fc70f0e1d242138d4b198a2e6c754877b0a5e22b413583431d6205ea243cc7f1996127461d824300762e6c62680b3013243ac7e387850ee200d443787311c7e0fdc2018265198a33242438c70806b04ec0998cb5179a0b3c01a449d99962e3c12e8427198a3aa47c2881288df088463f8ccb053e2ca4596849d171e090c8438c4d16ce00ac15085510f0a1dc42ac846f150a07240ef84e518e232d42da84a18d9201aa24ecccb015609741a3cd270641082e4098347198d08066658c7f0bca070c105820103ea332412e8c711876169469e8b9a891b1084662448b8fe61e044e6821904362e6c002855f0bce06e45bf8ccc890f072c0d0446f811e2d9c2378c4d0b0e0e4c01581df034632d4160833288df090c6938321171d118e04d8b9a888f) (q (ReplayFast.packedGroup 6 0x368c664890f07c235ba002cc4d192a2d9c0238007013e0f640c98cc708a6117c483890d079e00142b84193989a32542a383f9019f332429682e6813f2d9c0238007013e331c1ae8904813f2d9c2a383f9082e3322023cccb008e2e3c2058047171e332c067809f189a3e14190409f800e027c0678047171e332c13685470802332423a863f0cbe33340c981c303c2101404741938b4615fc7f0885c81a3109c66283f51a4d033e0d18047171e2d9c013809f199608041ec80cf173620ec2138cc507ea33242bb81c303d61fbc3bd8cb5045e0ba416c8d4b18fe2f34650874301a244ba067cb67013e033c664823103ae064a118c20107b2332c0678cc90afe027c003854710b233341f587f50f6a168c32085e3046211c421886208463027c11882a7125108c6151809e8403027c0238b8f1996001c2a3848108e9033e04f8047171e332c0038667019e11220d1c047171e027c66580070346120422441a3808e2e3c665855f0641028632e84a6813f011c5c78ccb0816027c5b38047171e23fc12f8f85095a331204fc047171e332c64a8027084a23fc6638427060e096c66283d907ea3324327857f03d23a044868c7104ea19a2023c0471996001c2a380b70462090c63f8c4d012630ec01d82010166027c47e80a11992072c1df83f281430f24663409f8b22118a049c0b7048631341188c7f0a8e2d9c0d18cc706360e4c3b6878105ea02dc1218c4d07261db43c087f3046231fc42c8ccd1bda064a023c047187600ec64a8ccb000e151c05b80b3013e028412b84ab064a331c328890d08a639dc4834047992a332c5b3804716a6011463f80070a8e02cc049809b173601446a687870f021d343c580c1017e10c42298169198e11c431f829906fe3bc2023cb671996325462681db07261dd43eb87730e7e00ac0038547016e095c04f80b3008e33142108cc7085a33342e18cc90c9e4384450887f0a11174e1408b9a8b871974442847517360f6443f442d96ce076c1c9876f0f1a191414b43f38b06331c5cd8ccd0c8e10cc2f38cf710021fe41f981c303c243ac202d08319690fce2d188790b8e31c41ec81f521d900062c185a511421fd43fb87f30ede06e40008b4a80073edc0018b4a87a308fc63f803b16522cb45de8cc507a2333432b848707e6101421681c303b232d436485c2885b2ef4662845f08590f46325842d038a0f422e1d12b099110b66eb876f1f7502d66268c95007617ec0558547089e16dc66481dd0b86358405a8c7f012617046668659155611d43098b4907b210b22e1c5470b6e33240ee844f0bf602ac11f8c7f0b82333432c8f4108ea2e6c1ec83f7013210b66628dd700721db428d8eef0f021f8410f87c10bd210b22e0c5b71992160c0ee85c107b20fdc7da8cc50fee1dbc6eb45c18b6e332432481dd08da20a42188cc519ee41346eb45b78cc2317a2c9cb67198a43842c945b38cb22aaa2c9c02d0b0221fc7a28fb4800b0f640ed802b0c7e195c2ed8ccd125208fc63f8f83052e00147cc452d8b06076c01587730eea1cfc3eb887f0a59105e626858316ce32540ed84750cb233341c68cc521c23ed43fb876f03410fe66268c9505b633142c685470cc211d41ec844f03b600ac2fd80ab1f1600e43b687730a363bbc3f987810e7e1f8443f87c1173610b42938417199a3edc83283f918fd16460e1803b16522cb42008cc903c2072c65a8c712256394a231c03b1a3631fc2c385e50802332423183d907ee331410e81a1199a1dd43eb83ea88c71004664803b1a3631fc23a865f199a168c23187b901162e6c0308d3d18e1118e01d8d1b18fe07d41568c71016a34f423144018cce317a192c1c300762ca4596903f18fe0c9466481d103ce31c465a80612256022c200902e864b179420185ad08ea11b43dc80610c7e19742188b9b18e233346a690fd064912ae6658c950a8e10ac6638651007640fc63f85e509560f642c98cc90ce215fc2c88d4703e231c22c9ccc70792332a255c5470856331c11684868857325401d8ccb1f0a33142c2903f18fe10ac1ec84030b2633245cd864f1a9a34843c2878118e21fe43c5806118023ed414a88bf199a09fc84b442b999611d4236843109562e6c825863f041216b432e8061085516b601d8b1a8b27332c664857f192a193c022809b016a08dc63f85e50b2231c41408ccd0cd23ed42d184710fea10c489645918b4a171c3eb877e87f309cc638431b989a2d9c5948b2d03862a140e481df0cce31c465a847108ea16d4368831b079e44a21f5c6411f650bd66a68b9a834731345b38b2d089e108466280470346070c54281c903be3e541fc83eb18e232d44bb85b506361b245e241a38b0e2d9c01583930ee61dd439f87d70346164c66483e30c9a0bd42e38c710b4616220d1cb671d3a0f6403b805100a6068a2c4c2691999158e01385628aef009c6a5874510fd15ae5b3859907b22e3c2178c4d004e02bc3a387430ee21cf43c082e7199215ac5cd8267192231c22b5c6630cee31fc6268b8f21a635640e483bf1999157e5b3802707b231342af8c9503b60e4c3b985638e921cfc057800500ed157e6268b67004e0f640038547084a331c1fa8cc9150a0b9c3b987491a962e6c42c8ccd0c823d622accc7f012e15645cd8527199a19242d18fb70f0a1fe42e145598066352c3a187811399) (ReplayFast.packedGroup 6 0x80201bc1c5039e07341da8c4d16ce32d416085950f8640a416c8ccf179a328433a805f07b20ff401b8cc480bb3254665863f00ba332433886690b4a15fc0e88dd10b8a2e6c3fa87f30f0210d41ae827b085631fc8788b8e80bb32546658005002e175c02f806316ce017432e8cc7045a10945c740638bae017c31f8201199a1974663829d0f1e1dc41c98421088e313202fcb2d165207140e781cd076a31345b38cb5065200fc36886c9011a017c031435d992a074400280171252095c13d8e5d1735017664a89290c7e001400b866d199a100c7dc8b9b00ba1ee401f825e868f00fc80943219a6612c217ac6c50d9638d40474243848624a415082af0009090e1218c7105ea332c5c7832119962e3c1a38b67196a0754664840108150bd66658c7104862e3c1a38b6705ea257a1a3c1c903a6313465a832198020e5c0c683290ef60c82192c17719690c0e42f818c85eb30041cb819285672d5c7eb859f0da90a9e56f80171461090e1538243054202da121cc71000a0acc1218c4d055e257c0e48b6703263002157c01712590a9e1538243016d0a9e13c82af125205dc4af4279854609de0028017127509462ca87b084971cf4400423f89d60cca119c5a50b0617147ab8f86846311f462b420b83e207bc105419b833617dc540422f8d36359210ac4e7042a013427390df007e085210fc9651296366c4764215842a172210ec545224508561758e5e841708541cc4069807e2be2032c0cd00ca01a2047c08b011e13ac4bf406580ca0332100cd3320c907f62da86d1094106c6138839883470f6439e90d0831f34ac10f40cf9f962d9a019c23704f200ca02ec05d0115028620180a0816b09e4661405980c207f42d64047860232d2019cc95212e0e6449d400786020a0c6614005808e0014019855111fe001c6638c4d008e0014019809f171e00c42178233015e31fc3a387430ee21ed42118cc5177a33242c18f87039631c41348ccd063a1392003cc4d11fe001400385470066011c332847507ee33141d184011992160c238843107b2113c04f8b8f0062063c217823318fe087466685a30bce14645cd8d590f0a1e243b887af0c2e1e7c82b83b30c461a2c77786e30d6e1fa43ef82c9079900ce0038c95034633240198cc70ca62434229866f0c66241a019c1a31992001405a803f008e166c64a8007164e2cac2278f85198a16040678b8f006608041ec820b0b6606c466681c303e2081432485a30b8e31c465a87f50fee1fcc3d68fab00b60ecc02c8303099a41c4777420b84020f6400280b51f0a331402380cf171e068c6648581192a001c2a382390ab1080602380b50b3608042d98ccd192a001401f81b103e231c40d18cc90c9208140e180cf171e001c2a3846d08623e242708c7f173641d413b909712050806003854708ea011c00280b5019e2e3c11c8c7f012e3e1466280330cb233347db87870e9208020d1c0b5000a011c7eb8bbd04a233142aa8047016a00147eb8251171e2ef466280330806068a05acc95000a011c62680b5198e082c5c78031084633145de882919920f6432982df03ba3d643b98775199a1d243eb8d4b11421422105cc95016a331c6268005008e30ec5cd820b1992160c32981dd045e0f6405b823f18fe026414b878f0f161fe43c088db0b8d08be64a8cc71992194c0028047000e20a466283dd144e3c14393420b800a02d46638c4d192a011c00383d1016d02d66268c95000a011c0038547016a2e3c018820b07b2100c66485830a91082e6268007000a011c05a8b8f006232542a38829198a0fbc10587730ede18fc33086590e921e346648ccd1a9607745cd85c118fe300413b829506fe425c0c9c13b031900160238b67000a064c122809f171e08bc663823107b213e466287ef040607b46648c7318e108be02380050326166c1228665203618442f6822f1d5238dc70e422f800a011c33281930b360914003854720362bec75186f9040630f40d781b10fde0f6416086a50092331466786971799064e0028047000e08bc663824b171e064c66482a70ad611ba0c9cb6704962e3c002842f03263132153c663090d092e002809f008d08be5b38c4d00560014023809f171e08bc2b58cc50b1a0ffa117c005008e1994003854708e9064e0158d7d05cd027e12580b6800b2d9c64a800503262e3c1178cc7054e33240f4865304620f642b1809e854f08bc6638c95008e0a9c6af8ccd0c9600140c98b8f046213e45088ed719890a9e5b3800503262e3c1178027008e166c0cb8239040213e463f8743198a025c3c083a71d523edc66686570b5e3dec34f8cf08463349c237422f96ce32540028193171e009c1178231199207a41ec88ff004e011c0038547047208042bb8c7f0e862e6c04b87810a4e12ca118cb8f008e19845b08346845f2d9c64a8193171e009c02380050b36349c66281a3199243842c085150e8e08042d98ccd0c92128a100c239015e025c63f41a3971e011c00385470cc22d842358c7f012e02bc3a187811f6e33346a1843f038607cc21d4193800a011c067c251016d027e3c88296800b2d9c64a8c4d03b6011c0038547000a2e3c47f88fd013e0f6427e8cc5019e331c2b1845f0ee6243416f85db1991033e1ec83f5019d027e003851d008e17ec2a3890508b6134c663854b08ea1f84330860b0f82))) (q (ReplayFast.packedGroup 6 0x3445c740078006000413a8033004e31346658007192a000c0008ccd0c8a070c64a8005002e09c414a83990f1e07e43b8839316cd00ce0028017127608840014027800e000c0008027044224a2013cc4d00663252003c00304c20002001c005002e332c0008c7f0bca000c31f8007004e3254328864f0c8a331c6648ccd014207cc128828116ce0f641fa8b9b00a2331404c8d4d1f26161401687850f0e07943d7873d0e9a109c1d9807502c202fa013c0070006332c00080270b1100d60f58324804f18fc32086431992331c2da878302f630f2003c003000a005c6658001189a001c64a82570c9e191449d8cc9199a016c49481db019d001e0008007199607dc66480030c821622003c007006a00042c4800718fe332c62680270001001e6658003000a005c000893b04ba001c54485890c82190c6648cc700b2024a003c005002e24ec12e80010b12332c00180010c82190c6648cc700b20c6a001c001000e00ec0e1800303da07bc1cc805d04fa2e6a001c03b0386001c6658c7f000a005c0008c4d0b0e011464a800300ae333202dc1fb00b5000e14a878f0f161dc43c0800280b709fc1cc4057838601742e9404585560ac44a2403b808a31fc01d8c95000a005c02b8cc9011a32545968b290002079c0f48cb516ce016c0308131027d016e034800080af00046658c7f000e00ec0228c9500ae00142da81b3039a0c8c2078cb480af1fbc4948cc503463f7c7ee8cc90aca07a420340459996001c01d803502ee0a8465a87ef198a011466481eb05662d9a022c783034500ee0008c4d0076325412b89290067076c0ee8032807731fc6268007000216246658001006a009e0bb8026806b0a844944027996a077c132826716ce0e6c5cd80610c5635645e68785059e3f32003c001000e070c01381ed03e601745cd8281199633242bf8c950386001400b8ccd0b462372013c0071996001400b80011276097412b81f5055a024c56f400798fe001400b8ccb0002009c64a800705022e6c7e18d4c80531e2c14c4007800a005c0008007004e24ec63f825b005232d44b18b2d165207f43344029800a005c64a800100522a2c0f381e50067033c6644029808a325466580010cd219b402c8b6703ca30d47b38b9a804f001400b827912c5001e002801718fe313449d825704ba001400b8ccb1276000413382a3000e2e6c5458cb51a9a077c3c28c0116ce1dc401a818c800f001400b893b19960a8c56f8c010326024a000c029038600146658c71002e001c0718c9500be00040138cc90c9e39745cd803300c6066a013cccb192a2e3c0e18027173600cc10390748067332c64a8b8f000a005c626885d04f61dbc666878d0c8a0a52013c191000a005c5938b2b0386015c04a82930f1e1e2c3b8872f0e7a1d2c42e8faf00b602fc62685610b56053c0858209040e2d9c65a8027105e0bfc395811f023a034c3964001992a31c466581c300663324327807317362d4c6648c7103863134109821100760cac00083d91d2101ce00280171cb900ce64a8ccb038601cc3228651199a331c0588207006502c664a82db198a001400b824280e732540e180b5173606dc5b3820d20e9017e0718c95000a005c6658029038631fc2f2805f171e025c7c0405f81c63254002801718e2332c01481c300be332432780731cba2d9c61d8b9a80bf038c058825718e232540038005002e332c01481c30412081c5b3839900ba017c5cd8283199902c60718007005206945cd832d016106960e1805c81c7001c1528028800f001400b8c71199600a40e18007199216942bf80e3192a193c46e419b9ee62e6c002801716ce08042764073999632543278005002e0c82003c005002e00a42ee80e3000e2e3c183893a800f332c0718c95000e19446638645199a00a42ee85d903860c045a9805d1e162e6a02ecc95000a005c6658c7f0bca3e4a003c0e3192a00a42ea85cf0bb2001400b8c710386233415388c9000e2e3c49d825f04b606941048207158a2d9c029802704020a74666878f033617dc39e8ae50e0a3834039822f075206d2003c0050bb232546388ccb038602ac05a822d00ba2e6c1048cb516ce325400280170402001c666430185b6331464a8005002e00a40e18243989a35740d0422d999631c464a80b51736001400b81c31276095c61281b7800a005c02f84ec816b001400b81c3036e3134104820716ce32d461a8c7f05361e3c3979065199a0c0405a41b7800a005c2c382950f1e1dc47c581a107822d9a071c005002e40cc0144063840a41d202ec01706620c9c4ef8ac521f2038c64e403788f62432014c24318e201740148cc9192a0744665864f126500a61218c7100ba32546658005002e00dc494802916ce018c86b822d15160c8c65a839906ba096c83a81b717350d764948237039a31fa116c6510c8a331c0508ccc839b325400b808d852a122c3c5406380522d9c6658c9500ba00dc494825f00c6331c201908680c7194454d806307fa1232031c65108b62a4a014c05d000a325401b8ccb002e018c0148cc700be333412883f5198a02340d1c427171d02360148cc7002e00dc02f8ccd125208dc63f85e51f263d045cd402980a600dc00b86511536080414e8ccd0f1e094439e81a307b201dc03c80291a1a3642031cccb192a001401b8017189a35741c9405f8c8a) (q (ReplayFast.packedGroup 6 0x10da00ccd79016e00641a888fe816f151c05b80ac817f3b6468986d4816f0d3c00cc0190a8e02dc05640bb9a2640f433840b7803202c600b88de812b0c5c187899680af039c5e740278216428a00cc0190df20d6438f40198032243c481891100ae00da00cc0b1121e238c4888027120e119c05d881300ea155c00c803592020d5447f4027921e240c013846900ea025402880350aae02dc02e409582d20252013c6e11206204c48f8051091e155c23b802700e902ee2338cd909c616742eb813b1b4900662948018816f05143558c66816324440588902816b44344a340b1a21a243a050cb4f1aae0eb406f83e70eae048204fc5470159006634880191ae5026626880e5024502565b4805081270ee41118022811b14bc860405180a2246203ac95b002e2412039c313142901a65a08bef03c62f62031c641168d01860aa815680bf387c4b34047808e186c0b5881a80bb426c480405b802e0a4447e405986aa284a02bce63008d014600b88fa809b0eb43e08da31add011e2ff830a806b0f1423b84cf1c5900a64f189e11c3e268a013c4cf229d00663e98522800b005c5048e47140d000600282a9000a011c1338047000a098463f8019000a2d9c0008035199100060138005008e2d9c5968b290002163c0148c4d03be0162014c2a11dc900665b38047000a009c5cd8029199a013466480510032331c1f1831d0496017a00cc005054200a400c404d8002163c717826118fe02641ec8001013e2e3c869873b0bce063a014c00504d2011a013c2a5000900660138000800b011c5b38005002e000464a80190c7e013402b81db03d2313466487550cae19845c78ccd198e00a45cd827318fe179c7e18f7c805318fc00b8051012a10cc060874b0051015e0268019008e015c5cd8281199a18fc721866f04e600144988521089e153c3f087c11b0e32540008c7f1f122e3c0b28755016e13ec4454057809a006431f8c9516ce001400b800100ae333402d829b0f1e1e2c3b8873d0e9601746648593012608e43f7405d80a200042c78661198e10cc02f80c107b20f7c04a8cc51d3a2e3a02bc0510c7e001400b80010cb2195c663806919910136023804d003218fc5b3806101623322026c1c3003218fc64a804716ce001400b80011736015c664805d199a164c14d805b0f1e1dc439e804d189a00ac16f887f171e0f641c6404d8be216640f7804d04723aa41d08399202a18544538373030d01765cd807300af070c000865700ba333200ccc95008e2d9c00c8cc903d2023402b8281199a19244994057992a2d9c00c8cc903d2011c00280171736015c0508ccc80af325402881e9000a005c2dc827504fe31fc04c8063192a001400b800100ae10c403a408d808e02345b38019199232541408ccd0c9202c664a81e9000a005c13e829b07321e3c0f78771012502365b3801919922e6c0468ccd192a07a400280170143192414d878f0ee2000402d8b6101270b9c626408d96ce0064039804680eb03043a5880280e7325466481e9000a005c1058063989a35741734019992a011c5b38b2d165200640e181e500b307f465a4019808e16d45b3801900b2018c033806180c2011a031cc95199a331c32580010b1e16d45cd843300ba2a5c68e85de80b316d402c8b9b00ce01860fd827d0731016600c8ccd0002163c2da8c95000a005c02e80590bbd01760fd839904e2016e64a8005002e3e9c63f40198002016c00c4047808e0aa4030404798e22d9c000805d00c2011c6648063199a01cc5cd826318fe01d404f8b8e80eb075c217886480e7075c0298fb1011a1df4663873f07c6017a031c26f16ce075c0298b9b00c6331c1f18b4d00bd018e000809f171e10bc5b381d700a612c43bb877d07b21d3403a80c0808f0184638806304d6330c6008397008d018e000858f00c231c45b38b9b00e633340498cc700c610cc02980011f7a1df43a680c1013219dc63f409380c60236000809f171e10bc0298fbd0efa1cfc3a690d301820f6403ac43108e501ce000858f00c20a848984063800207240e98c4d196a091419181ae80c331c45b38061199a16a40318c9480c331c402e8b67192a018466485a500c501a61f1829d1f2e017a031c1cf00a6001400b88110371018664a81cf00a6001400b80011a860f6445c805f8002434403b8b8f00561d5462640599172016202ec2a5181d009e013861280b30f641fa887f005a3312019c395130d00667e880190b6a163c2ef84e7033217ac23f8fad0065015e2f581970b361c92022c4dd0d361b4a01dc01715ad009e75080270a06144405d40278c22001e2f78ea08007165c87a40018002000c13a80070002009c001826103de06c40038001004e07cc6648ccd1996178c00182610cd215fc64a864f093a001400b88c7119623340f98cc9199a168c0f881c304c232540cc8593053616840de878f0c2e19cc6da40278002000c13a8003000209c466580010006001c1308c95199a19140028017004e00ec11b8b8f05321e3c3ca8427198a1dec026839905d60ba416c8ccf179a1f44650403b8fde33142138b53171d009e13a8277046e2e3c00280171996098464a8ccd0c8a009c5458225007633240f48b6704da0c1a01dc005002e23345968b29033216d42ca85df09ce00ce706806a804f332c1308005002e19a4336893b046e) (ReplayFast.packedGroup 6 0x29e1a8836d05420cbc0c3839c812301a40ee81db1685020622c890680ef0d4411089c502b60d0a038c6fd1d3501563bd8e872026126c0068bc31c95013637f868501be013424f403f97b60b145ee402d81be2f5a010c6e109aa034a00fc015182d00461b681a8801f155c0078c750aae003c1b88011099a14847b08958801f155c0088001122e03a41b88927108221142668ee1124a0d4c00784eb065e0db43f486850e1a034436b90c700063832007c0010a8e003a008cf0306460dc402c8557099a1484008814f0042007c74789911baa33e47b68d6b06c638541cc86771c7d00867b0898e803f155c1b88021003e0a844a4401f8aae133400883710a4233ac010810b1cea02f40a78dd506c621ac19187e11a22007c02c894921de088415d8285051616e401686370d3a15ec75681ab01561eec0bc402d92fa18f478785eb0f6d0086776801180b2000400889250d4a33e47b680d11c2a348a008c3710002249c420884512460c8c26685210dc2004407586b906da15343ef87e11b82368c4068e8b123a186448a82a104420a2c06480c50046156c404813e80230dc400089270dc22394010868d0d0e004200fc19d032e04a2008c4cd0a4215343f08d1105ca1f8c70780e5020e048c0168e2107461f7c6e08477000214dc35c80b10e321f542d3805500ee1ce43a083a50c3622641dd400f81fa061c5d24001801e029c00b803f0a8e00040538011022215142908017003e1af41be8f711bc208c44b180bd0c32110c1e1830912b9004600780a7002e004401fca4912cd00460538547002e007c35e8f710aae25947a6894b00b220da007c00122ca00040888011007e1bb4007871700e100fe38b801f814e005c429803e801f003c00f848880e300fc0538017026101063538de6807f00fc08f80a7002e259c04880a70002005c881894b12ca3d342ab85cd008245944ae4041800211f43709103017a0ddc27580a70222151429080170082256c038835f0c3224ec15189750a7901067ba8e6b0fbd00fe00b8001014e0ca408f81110a42151c29b885712ca259c42a88510dc203ac0ac86b9016e3abc38c8363109e02f406581450082257401280f10aae187c8858477099a33ac0378081007e1f7c3f1807502ee05e43e28c9b08ae38f415a868508320ec408483cd021902de42b8111106237bc4e3855701ea14ac3558c49024a442c05b83f70a9e114c16b895c823f029c00b80010a42440c8b280bd12ba259c08f8962824b03d419486ab1892349c0bc412198722fda053c17d000101c635f8e648003000426a8a4f00e1000600083b680e3029c0008017129500061ba80a700e20d4c00090bf02bd01c600084d51b221f8c707812500e2029c4ab4071800236443f18e0f09aa04940d280a712b200046c887df1b821b8435c87190c32041c053884d01220aa43f18e0f0fc2368c3e084d50a4204844958e2106320394093855700e225342eb8ab70cd219bc022894f1272402c227841506a2088410a888a83530d4480241a5800236443f18e0f09aa04940ac8373000236443ef8dc1014e25644aa86e112720d441108d93101a33d4065894e8347089c6c94121865a365c75e400186de3a34000410d8c3a1ccc08683cb095d0006053800106a642fc1d58001014e11e44df400191ee068c1b78159014e151c47c86e105e2155c26e812111ea23a41a8900d044200041968e3f0686364c40c80db002a3e32090c8f90dc20dbc29088e90a2604820d1c0a711d5066e6018bf505fa2fea098d07f1275047e30d84590871029e2a380a7031a016460040d18a0e385a053ced306ea04c40688547014e2512068c11f0a8e03420ccc1cb0465064600c8cca831f0cc47f74095802e02520bdc0590159011635d804482f3016417d417780b20bca0b5c05906c102462bc809082d30164383416580b221d20b0c059035904a602c812882af120c76f414b8dee052a08bc4c10979040635f88b481a304c406880a7129103460988101014f05e428683731c120ae428990430442016483181590542151419180d1027e0514741828b050a131c08b8fd30b72355425a8475014d051606580111d7104fe02c81a905f6010c12a4101826236443ef8dc106e6005c02c8159128e212c37086b9101a1c6449f861901961134794844b19ea3a0c28185110202045c115911508e904c61b9805906460e6415088e8824323dc47c86b90242153c3ef8dc1101a3a2c47786191dc504862278459014e23ba08fc05906de05643768f170691034634286ab0042155a02cc35700b1033e22d895a816311dc07282e50faa0f6c091407b86d2048202cd0c50162047c00b8d7900f6016205ac9ff002e297a03dc0cf0a3e01ec05a8355069e24ec00b89f706d212a46d583870d0a36fc7b08315141a134c49480f514163b9c68b40cf8262047c05a80eb02b20d5400b916506ee004402083671e9e133450640418652044435580f51892442c06880411d7502d61aa811f002e02d4067407b80f602c61a780b0823b297400b89fa816302c408e41218f4212a44b48dc109e613c438d407ba18a047c098807b0dc236ec4188def0716005c090899a826335e48714121871233ac516411f869e237a08ec01906aa283a071c3270d523ba2069c51f1b1903460ce819705f1033e1aa89948183136c1c240b789b6)))) (q (q (ReplayFast.packedGroup 6 0x71a070c035000208e40a790b900b23bd4095800104721af411e80111bf22b1c67587e11b0e368c3b490a7157e11647d2402d805a1af401a80010472053c2908011047a0164026c119158e3bd4095804d02c6361c3f090b3214e116455f404d8022016408c823d158e1374095845f01c2368c22f85ff009900b601a80010472004411e805915920414121802d115d090e11e801100b22b045648035099a00047478238820b016411e8011159200d400081050471072631881c88483137476a423d802e00d211dc335038d08e602c8011149a005c4fc409583122f7a039c09500e6266211bd07d210908d60ac83771e6908ce2ec866a833b2e2c5bd82cd172d003e0ce800e829b053400740938126003a118c53d001d06560ca800e845f412400741418282003a0efc1df001d08b64e1800e839f073c00741c5838a003a115d00f001d08a61ad800e844f40c400742259a0e003a111c24f001d069e0d3800e84430924007421d8482003a10ac253001d0846126800e841b0d64007420b8476003a104c247001d081e11e800e840308d400741fd8452003a0fdc603001d07de156800e83eb0a8c00741f384b2003a0f6c609001d07ae113800e80e314bc26c8019115e1a8c74b869f03d6061c386804b0dd6207c038849883d700645a486ad169d07a600c86a31d2e2d2466f4037802200da092c011054d01f67e9807c80e304940384061824a0182049c12501250076092801c83cf04942e641df824a0d120ecc1251b95074e09286c2822f049408b40b9824a02e20e7c125201507360928aba8393049437741c7824a22220e2c1251165068e0928e3082d704946a04155824a38aa0a8c1250d3902de0928e3a816304942084023824a008a03ecfd10cd101b618889b2800701b426e812502a2165c036815d0d36000c2f580b10af5000e001801102d6093c03e8019002201b40a8869b0b2e000c0b5824f00b215b40aa8ff90a02068c05b818b1ef102de23e8111028e006412780b7175e092402c8bc3001a0714840853c816f11d405b8f76838b16dc17a8f770bba02da0d1cbaf00b200640d1818d01562f0a0dcccf5178506ce09284c9043a05c468741a383123de20aac0110032000c0b5824f175e0cfc0a8806d08fa12440d1902082a3000c008816b049e202a01fc151072200fa0a8cb9f17420b0c5ce407d866a2eba036c003002205ac127805910162ebc2cb90ac800701640a880fd09d605440368059000601f20a8c06d09ba054426086da82a3054426e806d002205ac127823d0492094c02c801918d21aec5c18c5b034a17d40cb84ef000632fc62583391ef607740aa4151824a1374036801102d6093c11e824904a601640ae86d5008a000c36d8497098238345c185eb02a2069419c81b302a906de65f8c4b18fa2e3416f81b5812e23120d9c1d903ce31520d8c18b03562ff20d7c30f062228020d6d07b12c101b62b4806c834b30dc64982c3191905560aa8c4b18fa2e3465c80970432354c6eb415582aa0b0c6518cab034a31ea0d5c18b024105566178c4f034a3162089c01913ea28045048a071b562812036c12500b22e0c2c7801102d6093c11e824902ba15b420881ab069a141c285815918b6424c36286cb022603cc0368d4107a6177a089c011003206240aa406d824a142c28780f31a82044c4bf806c835701645c1801102d6093c19c81aa82d305a45898b2305962c720b4c16916222c5a0b4c2c305a22c7a0a8c05902d2054484941ab80b2316c84986cb092a13bc5928b1905862c820d4cc5105a233720d2c3810acd03465fe80d117c50556008816b049e2c345fe8be309de0b0c19f8bf68157055419a8d2e80ef02ac1f481d300ed068e2a0847100662cba0cec1250b92402a0cbc4950a6900ce27f8032830f00646f14181807a41da0bcc125222e05760ae801110a505de305800e82bf2f8c5fb82cb1839057600b883882b70a7c007413f8a720e7a095c011158a005c50c41299586005c50b4127a0fe003a092c125002300440074125907a005c42b41238442003a08fc365103901ee03d8df6813f43745f1400f801e027c4a1400f91fe000448a88ff002e24ec1b8814f001e42fc5b68946813f23fc00b893b023e048c0928371013d0496409832322721aac89a412391fe047c2a38b4f0d5602b447f801706e224ea08fc8ff002e047c00c8c00813f027c47f411fa19624ea086c6e1100904260658cf508363a0a07ac7a10f4e1f146f78fa081e30fb41fd84c88077117c22a803b145103ae58c8b3103c62bf2069cb3b170e078c5ca40d185a23072064ce7f20f102de243896d08ba261a058c6bf1df502ae6378b5b03be30aa053c56f0b9e1afc2d8407d9e221b6a02ac07d1e8d004602a801080ef071c5a840718c0a33c470690b080d70004056406980d2024459f81e917c101561b6805500d61bb403b406b86da01541a880d11a09019605b80b118c604aa02ac35106da08841a18e3f0542029c29f832d1a3e0c8c2718e79030202ac035806508ce10fc02a80c880cb1a4c066807100c9032629e900f0aca15bc2da86bf201101ae349828b050a16e47e9806b00e3005477e4055815614bc038877b00aa37c205bc0b116a207145ad40b196be318c61b40ab82ba006c0d140a7814e0dbc0ac832d06a20c8c11082a11b26006c00680b3203d) (q (ReplayFast.packedGroup 6 0x20a036c009004e304a005c15d0022009c004806d00e607b40658207044200640ef800b09ce11b4609400b80b20574016837702b237fc1a6800b0dea02c41c1833280e7032c00c8f5a80db00247aa400b8db619842ec806d19790026106820704420044004800b0ada01cc0ac805902ba00b40018377069a440c741828501620ccc2cb831e80e7002c004820d004e088c01680190022032c2388013031a04d46288bd1004b0b246534013800600b2005c01302e6004c0b781710196002c0048545004e081c111822102ba00b400c8011031a0d34282850d0dea02dc08f846d026e2eea009c00b041a00940008027040e0884008837700e63a0a005c37703da00241038221002215140ae801902b20d3428686f5016238a42de85bb06050026092820d0a8a009c103822100b200640088377001615a45c182bf00360e3c8b2812b0a6a053c004803680170884103820d024a0d040ac837700b21a4c2a2815d0032052c00585170a6a03040948111220604f4063808a80170ddc0a581fb02ba107c009800b003602945e180b9050a0c7c049414b8c663b2a092c0590d26083401280010a8a009c103822102ba00b400c801106ee05641a0800303f601cc8558e8322ca031c061841f0a2e14d426f80c10117052c08f4073805a000c02c811102e201cc1458659197901be6288cdd05aa2f42019c2d5177d00961068025022200cc092903d0a8a088c10a815d003200441bb853502b2213c6ff91650186022c09580b9009e01fc037412b82b215142418d2f1a6a0d04793408b803214d41038223044201640ae802d026a04dc00181fb03da107c0d1856f21262e0c0b4811e80df00cc00c8025002208841118027024a0ddc8b2846d109e031c05e8dff005a01640378193003e2f1c045812b1776430c611412b95222a6417b8a94804b0494019812b040e01641bb8159004a424c2cb90ad0dea0d32095c01900220ddc427412588fa00cc2a28207044201640ae802d06ee05640959103022245940f384df018e052c08f8003024a053e2b684df001a055c40f86c7093d052e2b786f507ae356c1a6412b82b20ddc0198545004e081c110805902ba00640088cef071e12e409281ed02523d745e1834d0cf602c46f38e29051606f40658171066611b40cd412980320ddc0ac8011071e081c02c8505069a2f0c4278025802200641bb838f19de009c1038223042a01640ae802d019605c40a2846d004a30445f38b7d17be162c04b821905a21e145fd87710666070c5a541258ad213bc15f88a48067151401382070442016400c801106ee056401984db018204942b484ef0a0a0d3400480cf871e0afa004c019005a000c1bb8dff220645942388193018e00242f5828711e23dac66d40c189b611f40ac83770a8a081c110805902ba033c881811103ce02dc282834d023e0af4060411f83da067c0e740c182ba02e45e180c0819f07b40fd84db08fa00440ac83770a8a081c10a822100b2057400c8cef071e1314263811f019e14141a68bc3025203040d980608253136c07c8181092600f4330840c819f136c0ac83770a8a05740d185cb0c5a16fc14581bd028a0ccc40c824120a500ce008815906ee151402c815d003214d401981fb03da02dc1c780fd023e068c2b79093019d047e55b83770022107c052884e819f07b41038223044201640ae802d0022073c71482bf037a0ccc5ae40b7956e07b40fd815906ee1514103822100b20574881811109d2030c20f81a30ade38a46b1805f8a1a1a4c1a64033803214d40088377044200b402c85690ada000c84980331bfe04448b28471032604d40048eab0bd608c2019c15906ee151402c801919de0e3c25c84bf098e0afc0a58178804f017c00e8033089e004405b80270ec60142013c02708a604a402f402780be005c01340b780be006405b8017121502de008845b00e9017e00c801100be033c4b0405f80220064019811903da07ec0bb805f02ba006450e80b702f5017e008801902320574229896512ba2adc48c8903016e017a08cc96108be258a05bc0b7213d041648d8461124500ce08286330066113c00c8119024a1174106817b0c6600647bd881514490466082863308be00da082c033020a046430c85fb00b20064008811f015a28d450e8a3306161b8440d8dc106ce1c7208fc453023e04a600b8906823f00444ae411982ee00da082c45f003205ec22a8a2881c30064082801d01c2116448e410592c211644ae40338c7618c400c803281c30064490801d12c101ee04f802c809b005c47140278032242a00ec02d061e005c00e802700f62442013c01d004d00ee0768022803b1bcc016830f02160d9400b815d003235fc279820d003a28cc3bc811f0d0a1a4451584dd056e08ec6ba401d86ca00b4187810b070e1e9c6f787a11c8235fc279854f009a0574016872109960d94085830f094a0c1415a801d002e24341bf8019215200ea026c365021600b418783870f42390439084a5060a0ad426587a71bde35fc279854f1b9a083400b815d145e047c34281c708be2432013c027002e006451a40278d72009c016403585120cdc146402d805a006402c8129005a016400c8a1706e202b2016c059047a00440268ac9006a000411c802d1dda2b02026c035000208e40a78521002208f402c86bd01c20134560401d803a) (ReplayFast.packedGroup 6 0x7ca01fc0070006008c02c815d007e03f434d86a7038900fe0168059178600f404f4023807a00b41988023021e374c06c804500460cc401e810f1ba603b406b9121196e006c275805503ee18fc003800300b2167c0f8803f019a01043fe80a70cf2055c5848b05160e3dcc580404182ba1c2476081170cd100fe001815d007e07643138668807f1504100810f090613ac00180590ffa19e426486330cd610f41444023807a13ac1988055000e057401f80410096069c011816b009d012e275833100aa07dc001815d009501060fb83310422085c03f8f3f013a013a01fc331007a07dc00380590082084410b807f178600fa025c21703e601fc0f58022808300f40fb80070006016400c8123029a089c0d38ec502ba0cc402580ff0d3611b46f38232807f13ac02a805902ba008c0b5804f03ee000c0168019042200fc0c7846d01fe08cc34d8040809f016402781eb00321504319841d018a089468480a90676131425d8ce7032e374a027c15d02aa2ee4762404b996e02140878d451ff9001e2ec85dd007a001a022c12117f9001e00c8011000e11d46094033932636e42ab402f805a0064519909b146900ae36a823f0da5009e2ab83af12b5003e0e184090fb604e4199400b975e00b2004c0330059001e00c81ad003a041408e4003804e088c0ae802d000607b4003800b1bce196433e806f0006002c32c800f0012009c0088c1300322c3a005c00f000e000c00480270442006400880690ade011419a819504622c3c0fc800b005e2fb2005c221000e003c034856f008a0cd41188003032a07e4008801900122c3c005800f0442001c034856f00b2011419a8231000606540fc80110032002458780d90056012c19880f8808b001c0348003040e08840308661066a01141438223000e01a433e800300c2198433f86d309ce40f410a800f00b20044275833303f2013c0dd8177040e0884145868102ba006415e85350146008a030c00700d215bc0078009004e081c111821504420064008833504620cc40c4806080d3003c003800303da0024103822100b2057400881cf066a38a414581bf037a1a4c19982bf09d6006c06d8d630a820332007c0070006009c111802d00b201a4330800f035232f2007c1ed02ee0574856867d09ba003a034c007000601640f6817702ba077c36d86d509ba42b2033c20f176d001e0038009007b0064009c0110315001e003822300f5001e0018007044608840168013005e00f409c81a4807b00241108019002235ea017c661040e088c10a8221193230dc5c48c7916be06d417340138006001c33086590012081c11080190022062c0058fcf00260a2401e81f9040e088c10a802d00320044017403d807a021c0e081390ae9004e02c80030022001c32c820704420064004818b00163f3c3308223042a00b40098139005f06ac0db402581620d32009c03d14361194748400b8cb2198431f820704460854110806918362fa47c48b80800f000c31f8009004e081c1118215044200640088007002617d4012800b005e06240998b6f00ce2e146168c410fb207943ff406783b60a5c3c7878b0ee21e040d08c810fb22e42017c007002600441108223004e0024012800b1a7600b2005c5f50022002401382070446085400c8b0f005604e404a8be716fa1f6400587848057000c31f8009004e088c10a801116de1f3c5ef8c0703b61634028801d153d009601680191866322c1618c8f161e2fb2009c027044608840168025002630ca012c223004e000c31f8207042a00945c28c2d1756025c3ec802f0f0e1e043a4878b015e005c14c4025804e00b4012802717a1004e64582c91769001e01382230025000e0138223005a01cc001800700561b34792402b8006083403980270446085411080131726325c66b8c510b2e077416f85831ef61dd466d87d70eb1004e792802c800f08340094003841a00b4001800700e60024366808a800f088c1108019000e00ac0c78474806304d40af402b812600241108019002206240364007812600ac1068073001200640458597000e183a015c20d00560884049856d040e019c1438011003201cc111802d1446027a015c20d005a0164008802b0666000a015c20d044600b4001813517c600b41068003027204d400c8093006e11d41118215044200ac0488078805700ac0188b33166e192459c4079805a08340018139026a046c1ec8207014a2d2c0d0857d0aba160c2c580b704361e1439e807916d63c8c5b940b799063c8c64240a5841a01cc103876d0ee61e0439f80a50c1e178410d8be8814b046c1ec802d0b2e01e45b182cb16f1024e1068f7b0b2e01cc004808b844600b400c801118b600cc587815f005900ce09f8c3f006632b2039c009040e0884016805900320044106833f066a0d042b4800300e6062409a8693057e00540454073841a088c1108072811715b42758331046207042f58f7b050a16642cb849f0882150c73740738ad201645c1802d0006022c3668072811700b4041ccc117c501ce2cb8f7b00db406401b4061803200b404a8be717da2df45d187d905aa1e14608800b8ee21b3416f8c0c8013016400c8011041a002400580610ad20ddc6ff80ce80c301b4330865900160024106805902ba006400883771eaa37fc7009137032a0e3c03080c3104a11b48618c9f0aa6))) (q (q (ReplayFast.packedGroup 6 0xc42e4805902ba00b4001812303e6010c78d81c1006a059c087814903160ddc01285d10fb601540358060806b000c00480711d0e048c0fa81f302ba1a6c353803b1bce026c01a4031805605740e4402b8022002c004807109d600b400c8d0b1d0e00ac35e8de5036100ae106800900e20064275800b1a163a1c01681b11d4a00ac147910304ce01dc002402b805a006401b8b65034a016c045400b802201640048071068e00b400c800b026637fc0d8400980220024039802b005a00c462d400980e600ac004407f9d0608ac065863c80f300640c58e88805700ac039c3351d1a01d2015c05900e201cc5bb802b0d7a01d2039c20100b201c43bd8161000600b403c819d00e601fc87884270f0a2f3c46c8ca480ff01fc0164073800633942138cd480e301c435e801100e901c619884eb0dae00440038de500e900960b5802480df2c145848b0303322bfa023c04718da072c623406d82460ddc881815901ba0d340a28505028101865038a03021a282200ec985002e00744c980e70aad00f62758111007900ee079803a808b0624022404f803228140278dcd1405012e025891080af321c5ba8ce118ee318462a40538022003a01fcbf1183230545f280531689003e36686c70d9e1a146bc8057001e056c0308139025a04d46ff803f096e03ac5858aa680c30bb4199400f80ae000c007822e80af0064176859f20520124003833106ee0e3c07c400f9af21b3436382ed0d9e1a140b2821100ae0cc409c812d026a37fc01f800f15ee2a9a02bc01905da353c19980d52156001a02aca89002e2812023c64100d901061488000806735e4000c0011232009c4b089030a4201042ab89670066214c0398fed12ca301408c4041804e2584266851b12ce3d840008918804f259c48180011232054c0198853004e155c6028070804f240c000891912ce01044ae802712b633b404489628083000407d80710aae14c481c895b004f000448c890312ce36dc3e58edb1b4203a44a54001826201045b48903008200042ab8d7912ce009c35c8477009a13440728107008e3364719895d12b6368471e87ca808f00042ab8d7912ce259401380928003026438b8041008e0244000896312ca025c04940478e2e01ac48140019206000438b8061129601046d8817f009a046c29786ab1cf23a643d58467125a01544ad895d00de015a013c04109c6240c000871700c2252c0bf804d0032214c24280e5013a0c34037892d008e258c74c859d0b92038c05f802702a202c45e781fd02b20b8c1a54047890a259431f86e10e2e0254023895c813b240c020817f009a155c4b286e1043e1ae438b81071382395434287511b823a2c738861906c602744b1880d012a257204ec4e31cbe3a640fa8230812f025c04ccd7912cd025e020809712ba10a40778964812f01040bf80410a5e00641bb809712ca02440848234812f056426c852f0c7e151437c85ff09de064204ac96712c6240c35c80410bfe1b842ab8b69009a041c07280950e3239c430c836301961134681844b0826256c2278694812b155c415882d1a22383c1728099075a40dc013409392ce258c37089671eaa44dc05e895d022a38e4406409180b213643589067228a024c07b809112c501c64298070812718fc4298071008102466768ed10e190016002804e80bb243c02e89108117062c027c04f1511021e62a8c2b03ae2d42042ca8f01922a3203fcca9059a2f5203ccc7b17660b3464440338066259a03ac03312ce005c488406f86320136026801111d9017600b88e306ce426c7a78069099a0e242ab4033802201bc02e800112060174037800100660e2c471406f80de00cc02e891907162392037c03300ba00742fc88ec80670174016806f0066000403a801100a2259463a836b02da155a03ac05d00660044039c0011c3e0142019c03300df005c016806f00ba00741bf8051002e05740168367061e45948818907017a0e1c6e680f508b2155c081803680bb006438b817b1215014e029805c80db01b462281cb18d501b60ea81e1184e19046144069802e240202ec1d102e9015e26b80a080970dfc025846900ea005c41c801900ba238c034890f03d240ac03685570d4a0ebc48080fd00ad01a600b805d221a238a02ec0170096119c483837f08d201d41e2805d06522404034806fa136243a034c0750eba07a402885570216133c034405d86fe012c2348075002e006402e8901011a155c05f8d3880bb0064604404b9cf2141400c822d002e39b473c85031026155c271837f0032061402e807500960ebc4838633088a130c1de405d802e39ec487859d06520172025c55706fe01d402581f50175012e1d7804a80db138c00c81870e1a397c37481cc80d301a427b84f5030501a629d86b9095e209a030c2c1015901561e388ec809f0004500404b88a2334a020c9610002240a01fc113002e2a3451c8e1f151d00f67438347028d008e5e182e31d9d001e0118037000e00f40018c151832193c0ad8bf08067004448140218032266450e8a210042287a017c019002e007408e8993016a00844fe402383ee000c0038669007e167c0088023007a1a1402c815d005a074c77a8de70d3603f45d28985002e0074019802e807f07dc31f8007007a070c0018669007e006c091804104260a0460c8be917e230d45cc40419e7e) (ReplayFast.packedGroup 5 0x240058ba50006001c10e81a7183a34941698e9300462ff2004c019000a06240168009000e020a004c019000a062426e802d00b200246058003000e30640af84271aa22e02006c4dd090a00640028189005a016400d80df001a070c056800b17c6002460580030072306422d84271861002e00c800503120bbc06c8bf7000e1cdc0168059183a002c1638bfd002a008e0f78205007d003600d800500b2003c5bb8e870019003e00c80050312007c016802305c6003c0224023803200140c4802d00b20ccc068401f89ba001401680590d4614cc74b8f5f0ef6057a00dc019000a06240168f2f000a22bc00b8028802b012445b400d86661b52005c20303fd002624b84931ebe057a002c00900b2002c0028019001a1b340098022801b0044004805900162f0c087800d0d260b8c002807109d600640c5802302861b1c00f8e49002a00dc58680e10062304a00ac003001201640058bc3002a01c400d81f500f9006e31f8003001201c402c800b17860034809801b067a0094104803a804b0064002818b001201c402c800b17860034809806f0012016400580050032062c01186c71786043c34984eb00e20b8c0a1801f000603c403c40058012002c03884eb00b215140888025041a0b8c5e18693067a0cd40dc817d1b16005400d800d015640bc001802b0d9a04ec00281f5007702cc0f94005803200dc01d80650116016c002403b806e000c00c828f04120014069826f0ae6018c02b402b841a002402c800b02fa0cd4001811109d601c42a286931786005481782e3001a362c0dc80250032342c08082f500760f9401e802b00fd00f600d8f3f029900ee08880710012151402c800b0d262f0c006801909d60b8c0be83351a160bd41068003002a40bc00d81b9067a009433e815d0d4e3cfc0f981c5005700646c5828f000a000c0168037005609bc0d78047197d0096170803d001a0b72005c059004a01c4001877b02c2002c1978079006b362c03a402b80b2362c0354025841a002c012813b026a00d400486cd065e01c400c818b1b16000c00c822f22060a3c1338005005a021c5aa802b0592072c5e94025804a01ea01ac00900160834029807b00160cbc00c818b026a0824004868500e200b402c820d1b1600d401b806b00ce0f54020805b22ca0204042403580160cbc00c818b1b1608347ce813b025e082c104800300121b34363830d00e213ac02c815d005a19a401a84c90dba1f6c02a806b00da018201ac15900b211f402f836304fe1f6c035804e80630fc4047402b96aa0b245d881e316790096106800900a6002e008820d005607d40048071003213ac0058d0b1d0e)) (q (ReplayFast.packedGroup 3 0x242c4888127000a0024007855680130014001800b002e2444780890a800700440018013000a0de41b28008802b35e44884011802200ca002c01100a100060088001002e0012001c0110d7a0dec0018fa31ee100366de88330f520d9c74f88ab0bf608a4006400f86d2003c01b8eff08be272a007c15d0205003600882af11f9002e00880008007000c72d400980062ffa003c0111af2009c00b804a800b017448540038006004401a4003802235e4002802d00b200640c4800301fa00745d24003801a001c00c8005031200b400f800317c6003c5d282d5005e0082001c00300b21dec0b08e88800f00640028189005a) (ReplayFast.packedGroup 2 0x4400b80010d720052000c001009a005c00a8003002e44fc1b380051b5e049c370890e8003000c00b800116d200140858d791fee2442001c0170002001c01b8d7912220c5c187804d00d2023476d8557121e149400640018006002c00b89110012243c485823700010026001800b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23908 : (runProg 6 (evenMask 217) (s23908,get4 s23908 0) p23908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h38 h64 h72 h78 h87 h91 h93 h102 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,(R Z5078 u78 78),Z1027,Z1027⟩,⟨Z1881,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1881,Z1881⟩,Z2762⟩,⟨⟨Z182,Z4118,Z182,Z182⟩,⟨(R u87 Z1193 87),Z5342,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7612,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1365 27),(R Z6108 u16 16),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 Z2313 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z813,(R (R Z4890 u8 8) u72 72),Z813,Z813⟩,⟨Z1630,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1630,Z1630⟩,(R u49 Z2525 49),Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5156 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u38 Z1955 38),Z7401,(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R Z2810 u23 23)⟩,⟨⟨(R u65 Z227 65),Z4264,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1229 87),(R Z5434 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2206,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2206,Z2206⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z586 u16 16),(R (R Z4779 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1450,(R (R Z6532 u64 64) u128 128),Z1450,Z1450⟩,(R u45 Z2333 45),Z3237⟩,⟨⟨(R Z906 u22 22),Z4924,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1677 u128 128),(R Z7178 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,(R u113 Z2558 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3982 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1132,Z5207,Z1132,Z1132⟩,⟨Z2038,Z7447,Z2038,Z2038⟩,Z2841⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4461,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1307,Z5611,Z1307,Z1307⟩,⟨(R u107 Z2236 107),(R (R Z7768 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z612,(R (R (R Z4807 u8 8) u22 22) u72 72),Z612,Z612⟩,⟨(R u93 Z1499 93),(R Z6767 u16 16),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 (R u107 Z2419 107) 109),Z3359⟩,⟨⟨(R Z986 u91 91),(R Z4956 u22 22),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1782 u102 102),(R Z7248 u30 30),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2628,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4030 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1175 87),Z5279,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2066,Z7507,Z2066,Z2066⟩,Z2878⟩,⟨⟨Z460,Z4732,Z460,Z460⟩,⟨Z1342,Z5781,Z1342,Z1342⟩,⟨(R u107 Z2273 107),(R (R Z7847 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z693 u16 16),(R (R Z4863 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1571 u78 78),Z6834,(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u49 Z2497 49),Z3456⟩,⟨⟨Z1004,Z5019,Z1004,Z1004⟩,⟨Z1853,(R Z7302 u16 16),Z1853,Z1853⟩,Z2681,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R Z5087 u78 78),Z1031,Z1031⟩,⟨Z1885,(R Z7380 u16 16),Z1885,Z1885⟩,Z2773⟩,⟨⟨(R Z189 u72 72),(R Z4194 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1197 87),Z5377,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2176,(R (R Z7632 u64 64) u128 128),Z2176,Z2176⟩,Z2953⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1385 27),(R Z6276 u16 16),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u109 Z2320 109),Z3203⟩,⟨⟨(R Z826 u78 78),(R (R Z4896 u8 8) u72 72),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6981 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R Z5173 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1964 38),Z7408,(R u38 Z1964 38),(R u38 Z1964 38)⟩,(R u87 Z2817 87)⟩,⟨⟨Z244,(R Z4346 u22 22),Z244,Z244⟩,⟨(R u87 Z1236 87),(R Z5442 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2221 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1455 124),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 (R u38 Z2337 38) 45),(R Z3262 u128 128)⟩,⟨⟨Z926,Z4932,Z926,Z926⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7192,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2588 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1136,(R Z5218 u22 22),Z1136,Z1136⟩,⟨Z2046,Z7451,Z2046,Z2046⟩,Z2847⟩,⟨⟨(R u87 Z345 87),Z4574,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1315,Z5616,Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3087 124)⟩,⟨⟨Z616,(R (R (R Z4812 u8 8) u22 22) u72 72),Z616,Z616⟩,⟨(R u93 Z1516 93),Z6781,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R Z2456 u64 64),Z3378⟩,⟨⟨Z992,(R Z4961 u22 22),Z992,Z992⟩,⟨(R u43 Z1793 43),(R Z7257 u30 30),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u124 Z2659 124),Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4046 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1181 87),Z5293,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2092,Z7526,Z2092,Z2092⟩,(R Z2888 u128 128)⟩,⟨⟨Z478,(R (R (R Z4736 u8 8) u22 22) u72 72),Z478,Z478⟩,⟨Z1347,Z5803,Z1347,Z1347⟩,(R u107 Z2277 107),(R u109 Z3137 109)⟩,⟨⟨Z724,(R (R Z4869 u8 8) u72 72),Z724,Z724⟩,⟨Z1582,(R (R Z6862 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2508 113),Z3465⟩,⟨⟨Z1008,Z5043,Z1008,Z1008⟩,⟨Z1863,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1863,Z1863⟩,(R u49 Z2700 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,(R (R Z5098 u22 22) u78 78),Z1037,Z1037⟩,⟨Z1889,(R Z7386 u16 16),Z1889,Z1889⟩,(R Z2783 u102 102)⟩,⟨⟨(R Z193 u72 72),Z4214,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1219,Z5385,Z1219,Z1219⟩,⟨Z2198,Z7647,Z2198,Z2198⟩,Z2965⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1415 27),Z6306,(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u109 Z2325 109),(R Z3208 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4903 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1657,Z7016,Z1657,Z1657⟩,(R u113 Z2550 113),Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R Z5183 u78 78),Z1124,Z1124⟩,⟨Z1996,Z7424,Z1996,Z1996⟩,(R u87 Z2822 87)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4356 u22 22),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1245,(R Z5477 u22 22),Z1245,Z1245⟩,⟨(R u107 Z2226 107),(R Z7737 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2991⟩,⟨⟨Z599,(R (R Z4794 u8 8) u72 72),Z599,Z599⟩,⟨(R u124 Z1459 124),(R (R Z6688 u64 64) u128 128),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u109 Z2358 109),Z3324⟩,⟨⟨Z932,Z4939,Z932,Z932⟩,⟨Z1745,Z7210,Z1745,Z1745⟩,(R u113 Z2603 113),Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4009 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z5241,Z1140,Z1140⟩,⟨(R u38 Z2050 38),(R (R Z7478 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2856⟩,⟨⟨(R u1 Z414 1),Z4588,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,Z5646,Z1322,Z1322⟩,⟨(R u43 Z2246 43),(R (R Z7816 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u45 Z625 45),(R (R Z4832 u8 8) u72 72),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1547 93),(R (R Z6792 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R (R Z2460 u16 16) u64 64),Z3432⟩,⟨⟨Z996,Z4985,Z996,Z996⟩,⟨(R u107 Z1818 107),(R (R Z7282 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2665 124),Z3712⟩⟩,⟨⟨⟨Z161,(R Z4064 u22 22),Z161,Z161⟩,⟨(R u87 Z1185 87),Z5301,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R Z2892 u128 128)⟩,⟨⟨Z499,(R (R Z4745 u8 8) u72 72),Z499,Z499⟩,⟨Z1353,Z5856,Z1353,Z1353⟩,(R u45 Z2300 45),(R u109 Z3145 109)⟩,⟨⟨Z755,(R (R Z4874 u8 8) u72 72),Z755,Z755⟩,⟨(R u93 Z1602 93),Z6875,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2513 113),Z3491⟩,⟨⟨Z1018,Z5050,Z1018,Z1018⟩,⟨Z1870,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1870,Z1870⟩,(R u113 Z2714 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5123 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u45 Z1905 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2787⟩,⟨⟨(R u1 Z206 1),Z4237,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z5403,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2202,(R (R Z7681 u64 64) u128 128),Z2202,Z2202⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z559 u91 91),(R (R Z4774 u8 8) u72 72),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1421 27),(R (R Z6348 u64 64) u128 128),(R u27 Z1421 27),(R u27 Z1421 27)⟩,Z2329,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1673 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,(R u113 Z2554 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5198,Z1128,Z1128⟩,⟨Z2020,Z7434,Z2020,Z2020⟩,(R u87 Z2831 87)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4448,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1286 93),(R Z5498 u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2230 107),(R (R Z7753 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z605,(R (R (R Z4800 u8 8) u22 22) u72 72),Z605,Z605⟩,⟨(R u93 Z1495 93),Z6728,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 (R u43 Z2393 43) 45),Z3351⟩,⟨⟨(R Z959 u23 23),Z4948,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1778 u102 102),Z7238,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u113 Z2614 113),Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4016 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1144,Z5246,Z1144,Z1144⟩,⟨Z2057,(R (R Z7487 u64 64) u128 128),Z2057,Z2057⟩,Z2869⟩,⟨⟨(R u65 Z440 65),Z4680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5774,Z1335,Z1335⟩,⟨(R u107 Z2269 107),(R (R Z7839 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4837 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1554 93),Z6803,(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R Z2485 u128 128),Z3439⟩,⟨⟨Z1000,Z4990,Z1000,Z1000⟩,⟨Z1837,(R Z7295 u16 16),Z1837,Z1837⟩,(R u124 Z2672 124),Z3719⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4100,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1189 87),Z5306,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7577 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z4750 u8 8) u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1357,Z5984,Z1357,Z1357⟩,(R u45 Z2309 45),Z3158⟩,⟨⟨Z775,(R (R Z4885 u8 8) u72 72),Z775,Z775⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z6883 u64 64) u128 128),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2520 113),Z3500⟩,⟨⟨Z1023,(R Z5060 u78 78),Z1023,Z1023⟩,⟨Z1877,(R (R Z7353 u16 16) u30 30),Z1877,Z1877⟩,(R u113 Z2726 113),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1028,(R Z5082 u78 78),Z1028,Z1028⟩,⟨Z1882,(R Z7371 u16 16),Z1882,Z1882⟩,Z2764⟩,⟨⟨Z183,Z4120,Z183,Z183⟩,⟨(R u87 Z1194 87),Z5347,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7613,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨Z512,(R (R (R Z4758 u8 8) u72 72) u78 78),Z512,Z512⟩,⟨(R u27 Z1369 27),(R Z6236 u16 16),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u109 Z2315 109),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z822,(R (R Z4892 u8 8) u72 72),Z822,Z822⟩,⟨(R (R Z1646 u16 16) u30 30),Z6939,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2526 49),Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1071 87),(R Z5158 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u38 Z1956 38),Z7405,(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R Z2813 u23 23)⟩,⟨⟨(R u65 Z231 65),Z4312,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1231 87),(R Z5437 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2212 43),(R (R Z7711 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z4780 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1452 124),Z6562,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 (R u38 Z2334 38) 45),(R Z3258 u128 128)⟩,⟨⟨(R Z908 u22 22),Z4927,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7182 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2576 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3983 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,(R Z5209 u22 22),Z1133,Z1133⟩,⟨Z2041,Z7448,Z2041,Z2041⟩,Z2843⟩,⟨⟨(R u87 Z340 87),Z4463,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1309,Z5612,Z1309,Z1309⟩,⟨(R u107 Z2238 107),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z613,(R (R (R Z4808 u8 8) u22 22) u72 72),Z613,Z613⟩,⟨(R u93 Z1513 93),(R Z6774 u16 16),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u109 (R u107 Z2420 107) 109),Z3372⟩,⟨⟨Z989,(R Z4957 u22 22),Z989,Z989⟩,⟨Z1784,Z7251,Z1784,Z1784⟩,(R Z2649 u60 60),Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4032 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1177 87),Z5283,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2080,(R (R Z7511 u64 64) u128 128),Z2080,Z2080⟩,Z2879⟩,⟨⟨Z471,(R (R (R Z4733 u8 8) u72 72) u78 78),Z471,Z471⟩,⟨Z1343,Z5782,Z1343,Z1343⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7850 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4864 u8 8) u72 72),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1572,(R (R Z6838 u64 64) u128 128),Z1572,Z1572⟩,(R u49 Z2505 49),Z3460⟩,⟨⟨Z1005,Z5020,Z1005,Z1005⟩,⟨Z1856,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1856,Z1856⟩,(R u49 Z2682 49),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R (R Z5093 u22 22) u78 78),Z1034,Z1034⟩,⟨Z1886,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1886,Z1886⟩,Z2775⟩,⟨⟨(R Z190 u72 72),(R Z4196 u22 22),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1198 87),Z5378,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2177,Z7637,Z2177,Z2177⟩,Z2956⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1386 27),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u27 Z1386 27),(R u27 Z1386 27)⟩,(R u109 Z2321 109),(R Z3205 u128 128)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4897 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5178 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u38 Z1966 38),(R (R Z7410 u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,Z2818⟩,⟨⟨Z247,(R Z4348 u22 22),Z247,Z247⟩,⟨Z1238,(R Z5467 u22 22),Z1238,Z1238⟩,⟨(R u43 Z2222 43),(R (R Z7731 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2988 124)⟩,⟨⟨Z592,(R (R Z4786 u8 8) u72 72),Z592,Z592⟩,⟨Z1456,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1456,Z1456⟩,(R u45 (R u38 Z2338 38) 45),Z3317⟩,⟨⟨Z927,Z4933,Z927,Z927⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7196,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2590 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,(R Z5221 u22 22),Z1137,Z1137⟩,⟨Z2047,(R (R Z7452 u64 64) u128 128),Z2047,Z2047⟩,Z2850⟩,⟨⟨(R u87 Z346 87),Z4575,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1316,Z5638,Z1316,Z1316⟩,⟨Z2242,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2242,Z2242⟩,(R u124 Z3092 124)⟩,⟨⟨Z617,(R (R Z4828 u8 8) u72 72),Z617,Z617⟩,⟨(R u93 Z1517 93),Z6786,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R Z2457 u16 16),Z3382⟩,⟨⟨Z993,(R Z4962 u22 22),Z993,Z993⟩,⟨(R u43 Z1802 43),(R Z7263 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2660,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4048 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1182 87),Z5296,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2096 u102 102),Z7527,(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2889⟩,⟨⟨Z488,(R (R Z4738 u8 8) u72 72),Z488,Z488⟩,⟨Z1348,Z5838,Z1348,Z1348⟩,(R u124 (R u107 Z2278 107) 124),(R u109 Z3139 109)⟩,⟨⟨(R Z746 u16 16),(R (R Z4870 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1591 27),Z6864,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2509 113),Z3467⟩,⟨⟨Z1009,Z5045,Z1009,Z1009⟩,⟨Z1866,(R (R Z7334 u16 16) u30 30),Z1866,Z1866⟩,(R u113 Z2708 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z5101 u22 22) u78 78),Z1038,Z1038⟩,⟨Z1890,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1890,Z1890⟩,(R Z2784 u102 102)⟩,⟨⟨Z194,Z4216,Z194,Z194⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5386,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2199,(R (R Z7651 u64 64) u128 128),Z2199,Z2199⟩,(R Z2968 u60 60)⟩,⟨⟨(R u107 Z547 107),(R (R Z4768 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1416 27),Z6310,(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u109 Z2326 109),Z3209⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1663,(R (R Z7026 u64 64) u128 128),Z1663,Z1663⟩,(R u113 Z2551 113),Z3555⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R Z5185 u78 78),Z1125,Z1125⟩,⟨Z2006,Z7428,Z2006,Z2006⟩,(R u87 Z2823 87)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4364 u22 22),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1253 u72 72),(R Z5490 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2227 107),(R Z7739 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2997⟩,⟨⟨Z602,(R (R Z4795 u8 8) u72 72),Z602,Z602⟩,⟨(R Z1460 u91 91),Z6719,(R Z1460 u91 91),(R Z1460 u91 91)⟩,(R u109 Z2361 109),Z3325⟩,⟨⟨Z933,Z4942,Z933,Z933⟩,⟨Z1755,(R (R Z7226 u64 64) u128 128),Z1755,Z1755⟩,(R u113 Z2604 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4010 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z5242,Z1141,Z1141⟩,⟨(R u38 Z2051 38),Z7480,(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2859⟩,⟨⟨Z429,Z4620,Z429,Z429⟩,⟨Z1323,Z5652,Z1323,Z1323⟩,⟨(R u43 Z2247 43),(R (R Z7822 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u45 Z627 45),(R (R Z4833 u8 8) u72 72),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1549 93),Z6794,(R u93 Z1549 93),(R u93 Z1549 93)⟩,Z2476,Z3433⟩,⟨⟨Z997,Z4986,Z997,Z997⟩,⟨(R u107 Z1819 107),(R (R Z7286 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2666,Z3713⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4070,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1186 87),Z5302,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2100 u72 72),Z7554,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2893⟩,⟨⟨Z500,(R (R Z4746 u8 8) u72 72),Z500,Z500⟩,⟨Z1354,Z5858,Z1354,Z1354⟩,(R u45 Z2301 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z758,(R (R Z4875 u8 8) u72 72),Z758,Z758⟩,⟨(R u87 Z1606 87),Z6876,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2515 113),Z3495⟩,⟨⟨Z1019,Z5056,Z1019,Z1019⟩,⟨Z1873,(R Z7343 u16 16),Z1873,Z1873⟩,(R u113 Z2718 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5151 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u109 Z1930 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2795⟩,⟨⟨(R u65 Z221 65),Z4238,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5408,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2203,Z7691,Z2203,Z2203⟩,(R u124 Z2975 124)⟩,⟨⟨Z565,(R (R Z4775 u8 8) u72 72),Z565,Z565⟩,⟨Z1424,Z6476,Z1424,Z1424⟩,(R u45 Z2330 45),(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4917 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1674 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u113 Z2555 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3979 u8 8) u72 72) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z2021,Z7438,Z2021,Z2021⟩,(R u87 Z2833 87)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4450,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1287 93),(R Z5499 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2232 107),Z7756,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z608,(R (R (R Z4803 u8 8) u22 22) u72 72),Z608,Z608⟩,⟨(R u93 Z1496 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 (R u43 Z2394 43) 45),Z3352⟩,⟨⟨(R u87 Z968 87),Z4950,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1779 u102 102),Z7242,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u113 Z2616 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4024 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1145,Z5271,Z1145,Z1145⟩,⟨(R u38 Z2060 38),(R (R Z7488 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2870⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5775,Z1336,Z1336⟩,⟨(R u107 Z2270 107),(R (R Z7841 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4859 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1558,(R (R Z6805 u64 64) u128 128),Z1558,Z1558⟩,(R Z2486 u128 128),Z3451⟩,⟨⟨Z1001,Z5015,Z1001,Z1001⟩,⟨Z1841,(R Z7296 u16 16),Z1841,Z1841⟩,Z2673,Z3735⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4104,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1190 87),Z5309,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7587 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4751 u8 8) u72 72) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1359,Z6012,Z1359,Z1359⟩,(R u45 Z2310 45),Z3163⟩,⟨⟨Z776,(R (R Z4887 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1614 93),(R (R Z6916 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2521 113),Z3501⟩,⟨⟨Z1024,(R Z5068 u78 78),Z1024,Z1024⟩,⟨Z1878,(R Z7356 u16 16),Z1878,Z1878⟩,Z2734,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3825,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,(R Z5083 u78 78),Z1029,Z1029⟩,⟨Z1883,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1883,Z1883⟩,Z2769⟩,⟨⟨Z187,(R Z4140 u78 78),Z187,Z187⟩,⟨(R u87 Z1195 87),Z5350,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2155,Z7625,Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1383 27),(R Z6240 u16 16),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u109 Z2316 109),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4893 u8 8) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6940,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2528 49),Z3521⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u87 Z1072 87),(R Z5160 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u38 Z1959 38),Z7406,(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2815⟩,⟨⟨(R u65 Z233 65),(R Z4318 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1232 87),(R Z5438 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2213 43),(R (R Z7717 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z588 u16 16),(R (R Z4782 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1453,(R (R Z6568 u64 64) u128 128),Z1453,Z1453⟩,(R u45 Z2335 45),(R Z3260 u128 128)⟩,⟨⟨Z920,Z4930,Z920,Z920⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2579 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3984 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,(R Z5216 u22 22),Z1134,Z1134⟩,⟨Z2043,Z7449,Z2043,Z2043⟩,Z2844⟩,⟨⟨(R u87 Z342 87),Z4468,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1310,Z5613,Z1310,Z1310⟩,⟨(R u107 Z2239 107),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3080 124)⟩,⟨⟨Z614,(R (R (R Z4809 u8 8) u22 22) u72 72),Z614,Z614⟩,⟨(R u93 Z1514 93),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3373⟩,⟨⟨Z990,(R Z4959 u22 22),Z990,Z990⟩,⟨(R u43 Z1789 43),Z7255,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2650 u60 60),Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4036 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1179 87),Z5284,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2081,Z7517,Z2081,Z2081⟩,Z2882⟩,⟨⟨Z472,(R (R Z4734 u8 8) u72 72),Z472,Z472⟩,⟨Z1345,Z5784,Z1345,Z1345⟩,⟨(R u107 Z2275 107),(R (R Z7851 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4866 u8 8) u72 72),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u27 Z1578 27),(R (R Z6847 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2506 113),Z3462⟩,⟨⟨Z1006,Z5025,Z1006,Z1006⟩,⟨Z1858,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1858,Z1858⟩,(R u49 Z2688 49),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R (R Z5096 u22 22) u78 78),Z1035,Z1035⟩,⟨Z1887,(R Z7383 u16 16),Z1887,Z1887⟩,Z2778⟩,⟨⟨Z191,Z4202,Z191,Z191⟩,⟨(R u87 Z1199 87),Z5380,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2178,(R (R Z7642 u64 64) u128 128),Z2178,Z2178⟩,Z2963⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1413,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1413,Z1413⟩,(R u109 Z2323 109),(R Z3206 u128 128)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4899 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7000 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2532 49),Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5179 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u38 Z1967 38),Z7417,(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u38 Z265 38),(R Z4350 u22 22),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1240,(R Z5468 u22 22),Z1240,Z1240⟩,⟨(R u43 Z2224 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2989⟩,⟨⟨Z594,(R (R Z4789 u8 8) u72 72),Z594,Z594⟩,⟨(R u124 Z1457 124),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 Z2339 45),Z3321⟩,⟨⟨Z930,Z4935,Z930,Z930⟩,⟨Z1731,Z7200,Z1731,Z1731⟩,(R u49 Z2591 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3998 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5237,Z1138,Z1138⟩,⟨Z2048,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2048,Z2048⟩,Z2852⟩,⟨⟨(R Z348 u72 72),Z4576,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1317,Z5639,Z1317,Z1317⟩,⟨(R u43 Z2243 43),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3093 124)⟩,⟨⟨Z618,(R (R Z4829 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1518 93),Z6788,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R (R Z2458 u16 16) u64 64),Z3388⟩,⟨⟨Z994,(R Z4964 u22 22),Z994,Z994⟩,⟨Z1807,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1807,Z1807⟩,(R u124 Z2662 124),Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1183 87),Z5298,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R (R Z2097 u72 72) u102 102),Z7528,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(R Z2890 u128 128)⟩,⟨⟨Z489,(R (R Z4741 u8 8) u72 72),Z489,Z489⟩,⟨Z1349,Z5853,Z1349,Z1349⟩,(R u45 Z2298 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z747 u16 16),(R (R Z4871 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z6871,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u113 Z2511 113),Z3488⟩,⟨⟨Z1016,Z5047,Z1016,Z1016⟩,⟨Z1867,(R Z7337 u16 16),Z1867,Z1867⟩,(R u113 Z2712 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1040,(R Z5117 u78 78),Z1040,Z1040⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R Z2785 u102 102)⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5398,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2200,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2200,Z2200⟩,(R Z2970 u60 60)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1418 27),Z6332,(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u109 Z2327 109),(R Z3210 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4906 u22 22) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1665,(R (R Z7030 u64 64) u128 128),Z1665,Z1665⟩,(R u113 Z2552 113),Z3557⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3974 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,(R Z5186 u78 78),Z1126,Z1126⟩,⟨Z2017,Z7429,Z2017,Z2017⟩,(R u87 Z2828 87)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4366 u22 22),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1254,(R Z5494 u22 22),Z1254,Z1254⟩,⟨(R u107 Z2228 107),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩,⟨⟨Z603,(R (R Z4797 u8 8) u72 72),Z603,Z603⟩,⟨(R u93 Z1493 93),Z6724,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2381 u78 78) u102 102),Z3328⟩,⟨⟨Z934,Z4946,Z934,Z934⟩,⟨Z1771,Z7232,Z1771,Z1771⟩,(R u113 Z2605 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4011 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,Z5243,Z1142,Z1142⟩,⟨(R u38 Z2052 38),(R (R Z7482 u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4674,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5760,Z1327,Z1327⟩,⟨(R u43 Z2249 43),(R (R Z7832 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z4834 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1550 93),Z6795,(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R Z2482 u128 128),Z3434⟩,⟨⟨Z998,Z4987,Z998,Z998⟩,⟨(R u107 Z1827 107),(R (R Z7289 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2669 124),Z3716⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4072,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1187 87),Z5303,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z2101 u72 72) u102 102),Z7558,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R u49 Z2902 49)⟩,⟨⟨Z501,(R (R Z4747 u8 8) u72 72),Z501,Z501⟩,⟨Z1355,Z5868,Z1355,Z1355⟩,(R u45 Z2307 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z773,(R (R Z4883 u8 8) u72 72),Z773,Z773⟩,⟨Z1608,(R (R Z6877 u64 64) u128 128),Z1608,Z1608⟩,(R u113 Z2516 113),Z3496⟩,⟨⟨Z1021,(R Z5057 u78 78),Z1021,Z1021⟩,⟨Z1875,(R Z7347 u16 16),Z1875,Z1875⟩,(R u113 Z2719 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5152 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2801⟩,⟨⟨(R u65 Z225 65),Z4246,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5411,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2204,Z7695,Z2204,Z2204⟩,(R u124 Z2976 124)⟩,⟨⟨Z579,(R (R Z4777 u8 8) u72 72),Z579,Z579⟩,⟨Z1425,Z6494,Z1425,Z1425⟩,(R u45 (R u38 Z2331 38) 45),(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4921,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1675 u128 128),(R Z7173 u16 16),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2556 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,Z5203,Z1130,Z1130⟩,⟨Z2029,Z7442,Z2029,Z2029⟩,Z2834⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨(R u93 Z1299 93),(R Z5502 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2233 107),(R (R Z7758 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z610,(R (R (R Z4804 u8 8) u22 22) u72 72),Z610,Z610⟩,⟨(R u93 Z1497 93),Z6750,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 (R u43 Z2395 43) 45),Z3353⟩,⟨⟨(R u87 Z969 87),Z4951,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1780 u102 102),Z7246,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u113 Z2617 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4026 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,Z5272,Z1146,Z1146⟩,⟨(R u38 Z2061 38),Z7502,(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2872⟩,⟨⟨Z455,Z4704,Z455,Z455⟩,⟨Z1337,Z5778,Z1337,Z1337⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7842 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4861 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1560,Z6824,Z1560,Z1560⟩,(R u49 Z2491 49),Z3452⟩,⟨⟨Z1002,Z5016,Z1002,Z1002⟩,⟨Z1849,(R Z7297 u16 16),Z1849,Z1849⟩,(R u124 Z2674 124),Z3756⟩⟩,⟨⟨⟨Z175,Z4108,Z175,Z175⟩,⟨(R u87 Z1191 87),Z5312,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7596 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4752 u8 8) u72 72) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1361 27),(R (R Z6028 u64 64) u128 128),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u45 Z2311 45),(R Z3179 u64 64)⟩,⟨⟨Z809,(R (R Z4888 u8 8) u72 72),Z809,Z809⟩,⟨(R u87 Z1618 87),(R Z6926 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2522,Z3505⟩,⟨⟨Z1025,(R Z5071 u78 78),Z1025,Z1025⟩,⟨Z1879,(R (R (R Z7361 u16 16) u64 64) u128 128),Z1879,Z1879⟩,(R u38 Z2742 38),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R Z5086 u78 78),Z1030,Z1030⟩,⟨Z1884,(R Z7377 u16 16),Z1884,Z1884⟩,Z2771⟩,⟨⟨(R Z188 u72 72),Z4190,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1196 87),Z5351,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2175,(R (R Z7626 u64 64) u128 128),Z2175,Z2175⟩,Z2952⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1384 27),(R Z6248 u16 16),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u109 Z2317 109),Z3202⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4894 u8 8) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6945 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49),Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R Z5161 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1962 38),Z7407,(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2816⟩,⟨⟨(R u65 Z239 65),(R Z4320 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1234 87),(R Z5439 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2214 43),(R (R Z7722 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z4783 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1454 124),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u45 Z2336 45),(R Z3261 u128 128)⟩,⟨⟨Z921,Z4931,Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7191,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2587 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3988 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,(R Z5217 u22 22),Z1135,Z1135⟩,⟨Z2044,Z7450,Z2044,Z2044⟩,Z2846⟩,⟨⟨(R u87 Z343 87),Z4573,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1311,Z5615,Z1311,Z1311⟩,⟨(R u107 Z2240 107),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3082 124)⟩,⟨⟨Z615,(R (R (R Z4811 u8 8) u22 22) u72 72),Z615,Z615⟩,⟨(R u93 Z1515 93),Z6779,(R u93 Z1515 93),(R u93 Z1515 93)⟩,Z2435,Z3375⟩,⟨⟨Z991,(R Z4960 u22 22),Z991,Z991⟩,⟨(R u43 Z1792 43),(R (R Z7256 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2651,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4044 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1180 87),Z5292,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2083,Z7525,Z2083,Z2083⟩,Z2885⟩,⟨⟨Z475,(R (R Z4735 u8 8) u72 72),Z475,Z475⟩,⟨Z1346,Z5788,Z1346,Z1346⟩,(R u124 (R u107 Z2276 107) 124),(R u109 Z3134 109)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4867 u8 8) u72 72),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u27 Z1579 27),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2507 113),Z3463⟩,⟨⟨Z1007,Z5042,Z1007,Z1007⟩,⟨Z1859,(R Z7326 u16 16),Z1859,Z1859⟩,(R u49 Z2694 49),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1036,(R (R Z5097 u22 22) u78 78),Z1036,Z1036⟩,⟨Z1888,(R Z7384 u16 16),Z1888,Z1888⟩,(R Z2781 u102 102)⟩,⟨⟨(R Z192 u72 72),Z4204,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1201,Z5381,Z1201,Z1201⟩,⟨Z2180,Z7646,Z2180,Z2180⟩,Z2964⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1414 27),Z6304,(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u109 Z2324 109),(R Z3207 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4900 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1654,Z1654⟩,(R u113 Z2549 113),Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1122,(R Z5181 u78 78),Z1122,Z1122⟩,⟨(R u38 Z1969 38),(R (R Z7422 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,Z2821⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4352 u22 22),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1242,(R Z5472 u22 22),Z1242,Z1242⟩,⟨(R u43 Z2225 43),(R Z7734 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2990⟩,⟨⟨Z597,(R (R Z4793 u8 8) u72 72),Z597,Z597⟩,⟨(R u124 Z1458 124),(R (R Z6672 u64 64) u128 128),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2356 109),Z3322⟩,⟨⟨Z931,Z4936,Z931,Z931⟩,⟨(R u38 Z1742 38),(R (R Z7201 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u113 Z2602 113),Z3635⟩⟩,⟨⟨⟨Z87,(R (R Z4000 u8 8) u72 72),Z87,Z87⟩,⟨Z1139,Z5238,Z1139,Z1139⟩,⟨Z2049,(R (R Z7467 u64 64) u128 128),Z2049,Z2049⟩,Z2853⟩,⟨⟨Z406,Z4586,Z406,Z406⟩,⟨Z1321,Z5645,Z1321,Z1321⟩,⟨(R u43 Z2244 43),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u45 Z622 45),(R (R Z4831 u8 8) u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1546 93),Z6790,(R u93 Z1546 93),(R u93 Z1546 93)⟩,(R (R Z2459 u16 16) u64 64),Z3403⟩,⟨⟨Z995,(R Z4965 u22 22),Z995,Z995⟩,⟨(R u107 Z1815 107),(R (R Z7277 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2663 124),Z3710⟩⟩,⟨⟨⟨Z141,(R Z4062 u22 22),Z141,Z141⟩,⟨(R u87 Z1184 87),Z5299,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z7530 u64 64) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R Z2891 u128 128)⟩,⟨⟨Z495,(R (R Z4744 u8 8) u72 72),Z495,Z495⟩,⟨Z1350,Z5855,Z1350,Z1350⟩,(R u45 Z2299 45),(R u109 Z3143 109)⟩,⟨⟨Z752,(R (R Z4872 u8 8) u72 72),Z752,Z752⟩,⟨(R u93 Z1601 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2512 113),Z3489⟩,⟨⟨Z1017,Z5049,Z1017,Z1017⟩,⟨Z1869,(R Z7338 u16 16),Z1869,Z1869⟩,(R u113 Z2713 113),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,(R Z5122 u78 78),Z1041,Z1041⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z7392 u16 16),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R Z2786 u102 102)⟩,⟨⟨(R u1 Z200 1),Z4236,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z5399,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2201,(R (R Z7677 u64 64) u128 128),Z2201,Z2201⟩,(R Z2972 u60 60)⟩,⟨⟨(R u107 Z556 107),(R (R Z4771 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1419 27),Z6342,(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u109 Z2328 109),Z3211⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1668,(R (R Z7036 u64 64) u128 128),Z1668,Z1668⟩,(R u113 Z2553 113),Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3976 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z5195,Z1127,Z1127⟩,⟨Z2018,(R (R Z7433 u64 64) u128 128),Z2018,Z2018⟩,(R u87 Z2829 87)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4436,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1279 u29 29),(R Z5495 u22 22),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2229 107),(R (R Z7747 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z604,(R (R Z4798 u8 8) u72 72),Z604,Z604⟩,⟨(R u93 Z1494 93),Z6726,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3339⟩,⟨⟨Z936,Z4947,Z936,Z936⟩,⟨Z1772,(R (R Z7237 u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2613 113),Z3652⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4012 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,Z5245,Z1143,Z1143⟩,⟨Z2054,(R (R Z7485 u64 64) u128 128),Z2054,Z2054⟩,Z2867⟩,⟨⟨(R u65 Z437 65),Z4676,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1333 u30 30),Z5769,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2251 43),(R (R Z7836 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z4836 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1552 93),Z6801,(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R Z2484 u128 128),Z3436⟩,⟨⟨Z999,Z4989,Z999,Z999⟩,⟨Z1833,(R (R Z7292 u64 64) u128 128),Z1833,Z1833⟩,(R u124 Z2671 124),Z3718⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4088,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1188 87),Z5305,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7560 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2916⟩,⟨⟨Z505,(R (R Z4749 u8 8) u72 72),Z505,Z505⟩,⟨Z1356,Z5972,Z1356,Z1356⟩,(R u45 Z2308 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z774,(R (R Z4884 u8 8) u72 72),Z774,Z774⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z6880 u64 64) u128 128),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2518 113),Z3498⟩,⟨⟨Z1022,(R (R Z5058 u22 22) u78 78),Z1022,Z1022⟩,⟨Z1876,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1876,Z1876⟩,(R u113 Z2720 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5155 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z1939 u102 102),Z7399,(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2804⟩,⟨⟨(R u65 Z226 65),Z4250,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1228 87),(R Z5433 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2205,(R (R Z7696 u64 64) u128 128),Z2205,Z2205⟩,Z2978⟩,⟨⟨Z585,(R (R Z4778 u8 8) u72 72),Z585,Z585⟩,⟨Z1430,Z6526,Z1430,Z1430⟩,(R u45 Z2332 45),(R Z3236 u64 64)⟩,⟨⟨Z883,(R Z4922 u22 22),Z883,Z883⟩,⟨(R Z1676 u128 128),(R Z7177 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,(R u113 Z2557 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3981 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5206,Z1131,Z1131⟩,⟨Z2032,(R (R Z7443 u64 64) u128 128),Z2032,Z2032⟩,Z2840⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4456,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1304 u91 91),Z5610,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2234 107),(R (R Z7762 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z611,(R (R (R Z4806 u8 8) u22 22) u72 72),Z611,Z611⟩,⟨(R u93 Z1498 93),(R Z6764 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u107 Z2409 107) 109),Z3357⟩,⟨⟨(R u87 Z981 87),(R Z4953 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1781,(R (R Z7247 u64 64) u128 128),Z1781,Z1781⟩,Z2626,Z3671⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4028 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,Z5276,Z1147,Z1147⟩,⟨(R u38 Z2063 38),Z7506,(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2876⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨Z1341,Z5779,Z1341,Z1341⟩,⟨(R u107 Z2272 107),(R (R Z7845 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4862 u8 8) u72 72),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1563,(R (R Z6828 u64 64) u128 128),Z1563,Z1563⟩,(R u49 Z2495 49),Z3454⟩,⟨⟨Z1003,Z5017,Z1003,Z1003⟩,⟨Z1850,(R Z7301 u16 16),Z1850,Z1850⟩,Z2677,Z3758⟩⟩,⟨⟨⟨Z181,Z4116,Z181,Z181⟩,⟨(R u87 Z1192 87),(R Z5314 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z510 u78 78),(R (R (R (R Z4753 u8 8) u22 22) u72 72) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1362 27),(R Z6040 u16 16),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u45 Z2312 45),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z810,(R (R Z4889 u8 8) u72 72),Z810,Z810⟩,⟨Z1625,(R Z6929 u16 16),Z1625,Z1625⟩,(R u49 Z2523 49),Z3506⟩,⟨⟨Z1026,(R Z5072 u78 78),Z1026,Z1026⟩,⟨Z1880,(R (R Z7362 u16 16) u30 30),Z1880,Z1880⟩,(R u38 Z2748 38),Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23908 ok23908)
