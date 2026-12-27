import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s26761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 11879686285) (lf 6715326497336932417564) (lf 11879686285) (lf 11879686285)) (node (lf 51132458639373) (lf 9298113888429124780108) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200477232) (lf 16778674226) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 918828892453732493) (lf 954870333855924252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 7895981169550786134046) (lf 16443187381) (lf 16443187381)) (node (lf 48933972369477) (lf 801730902282879012) (lf 48933972369477) (lf 48933972369477)) (lf 136905775554777)) (node (node (lf 1253401) (lf 6198790635077291409424) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 7895990184446622285868) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 78074452492296) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 105014032031887) (lf 6862900447727854010392) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450145) (lf 8043681235024925491252) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 1126015365093670926) (lf 778329) (lf 778329)) (lf 3326259))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719377) (lf 7600833263271384809500) (lf 3288719377) (lf 3288719377)) (node (lf 1504253957957607438) (lf 9372081014206750490710) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16846315731) (lf 127556637229126) (lf 16846315731) (lf 16846315731))) (node (node (lf 113810124955787) (lf 900827139132686376) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577405111) (lf 7527109338470707314718) (lf 16577405111) (lf 16577405111)) (node (lf 14832804037) (lf 1107983372787269665) (lf 14832804037) (lf 14832804037)) (lf 1144052860663513306)) (node (node (lf 50031738724379) (lf 8043483056850111528976) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 7896044227642150830124) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867162) (lf 8560181037701221892104) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260687)) (node (node (lf 1351717) (lf 9297933715856727310360) (lf 1351717) (lf 1351717)) (node (lf 116561924366530) (lf 9371909858729212428340) (lf 116561924366530) (lf 116561924366530)) (node (lf 1810649) (lf 134150485868566) (lf 1810649) (lf 1810649)) (lf 3195205))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 7379535384781250838556) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 1098966828892192776) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 16376512628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015049) (lf 900827139937992756) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 8855419026968287068190) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 130855171833889) (lf 135804250415303) (lf 135804250415303)) (lf 16980549821)) (node (node (lf 837756402579759242) (lf 7895981161854204739600) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 9298113870836938735660) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 7231862344203410636812) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 12215238824) (lf 7896026202248525037592) (lf 12215238824) (lf 12215238824)) (node (lf 44535120453641) (lf 7896134305132256542774) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361844068098120) (lf 97867541135396) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3162451))) (node (node (node (lf 80999653353768227677749252) (lf 878294296514854936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 8043744272225569259548) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 891790796242821134) (lf 14027399313) (lf 14027399313)) (lf 136905775538359)) (node (node (lf 47830836387863) (lf 1144024269602144328) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341787) (lf 7822320299542938452008) (lf 4228341787) (lf 4228341787)) (node (lf 9076798002144061472918) (lf 17248993398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881518900173848766)) (node (node (lf 121508719730843) (lf 6420169582758764707864) (lf 121508719730843) (lf 121508719730843)) (node (lf 466993) (lf 9298122879135705120814) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 135249326424076) (lf 8523604055) (lf 8523604055)) (lf 3326245)) (node (node (lf 15637881001) (lf 7822347312344609701912) (lf 15637881001) (lf 15637881001)) (node (lf 128107668906183) (lf 8043735281518988918842) (lf 128107668906183) (lf 128107668906183)) (node (lf 16913400012) (lf 16778559524) (lf 16913400012) (lf 16913400012)) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 7600770212876601507868) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 9372081008709192351820) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 9076897060438632464434) (lf 16175194321) (lf 16175194321))) (node (node (lf 43433863553039) (lf 1135014318951071772) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154597) (lf 7822203200455068467230) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 11007172644) (lf 64327135158341) (lf 64327135158341)) (lf 136905641238713)) (node (node (lf 10330573028833030774792) (lf 6715299469142098378768) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 8559982879317617229832) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 8043492068447412797464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 7896125296833490157620) (lf 1630403) (lf 1630403)) (node (lf 761937) (lf 9076536757075279380502) (lf 761937) (lf 761937)) (lf 3359031))) (node (node (node (lf 9740205152083120300036) (lf 3391869) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583703085) (lf 9297933718055750565916) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 134151224172660) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 16778838086) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786698) (lf 1135014319756378152) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135801968418967) (lf 8043618172535514284062) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 17248583748) (lf 1761367) (lf 1761367)) (lf 1144052310303523002)) (node (node (lf 50031738707979) (lf 6346391609265000529936) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564735) (lf 7822320301741961707564) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 1126008767621152776) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457297)) (node (node (lf 29140078338053) (lf 6715425574329711493144) (lf 29140078338053) (lf 29140078338053)) (node (lf 179226167279687) (lf 7527109351664846848054) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777873) (lf 90170288537626) (lf 1777873) (lf 1777873)) (lf 3162439))) (node (node (node (lf 122891) (lf 878294295977984016) (lf 122891) (lf 122891)) (node (lf 1378133375436881971) (lf 7896044218846057807900) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448785) (lf 675616912134291468) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863572) (lf 16779214964) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674638256168252850316) (lf 1144021519816441908) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 9372080983420424912926) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 17248698450) (lf 122609976631447) (lf 122609976631447)) (lf 1720445434923302974)) (node (node (lf 981886983952621706) (lf 7896026197850478526480) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 7305793435686459179020) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 1384489) (lf 7896044216647034552344) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 8043744286519220420662) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 107763145932836) (lf 136905372803273) (lf 136905372803273)) (lf 3293523))) (node (node (node (lf 112709673787531) (lf 878304192119652376) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363464596172608782372) (lf 9298140883638609985564) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1522266157846528083) (lf 945844441963970574) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204310421719)) (node (node (lf 1252047977422454807) (lf 963883583041880142) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001394393243) (lf 7600977385056530694184) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 2105594) (lf 5973401673) (lf 5973401673)) (lf 1056881)) (node (node (lf 1302559) (lf 7379400274593406222360) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 7527091336166825705524) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 7748326143371455447054) (lf 8523603999) (lf 8523603999)) (lf 3506473)) (node (node (lf 3959808045) (lf 7896161310237346398232) (lf 3959808045) (lf 3959808045)) (node (lf 119310502109321) (lf 9371909862027747311674) (lf 119310502109321) (lf 119310502109321)) (node (lf 16913105068) (lf 7305793456577180106802) (lf 16913105068) (lf 16913105068)) (lf 3514795)))) (node (node (node (node (lf 4630618117) (lf 3211639) (lf 4630618117) (lf 4630618117)) (node (lf 11879702671) (lf 9150296715071022415900) (lf 11879702671) (lf 11879702671)) (node (lf 13758931085) (lf 9372081009808703979598) (lf 13758931085) (lf 13758931085)) (node (lf 9445818464106941382832) (lf 15973515332) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9961593105864873598986) (lf 878300893987373086) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65425170161715) (lf 7896017198347805163550) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311307530437) (lf 130852889853985) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302006923448)) (node (node (lf 12416393353) (lf 9297843639466133225488) (lf 12416393353) (lf 12416393353)) (node (lf 8389107741) (lf 9371756731943835041836) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 9076536749378697986056) (lf 138003542139091) (lf 138003542139091)) (lf 3383707)) (node (node (lf 270367) (lf 6346436649659320827928) (lf 270367) (lf 270367)) (node (lf 46734143692805) (lf 7896134304032744914996) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056849) (lf 9002812831175090257942) (lf 1056849) (lf 1056849)) (lf 3375425))) (node (node (node (lf 110512261177481) (lf 3506557) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 7895990175650529263644) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491791) (lf 725162012505718792) (lf 131406606491791) (lf 131406606491791)) (node (lf 1675407239156768852) (lf 15973630034) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 26939175854089) (lf 954870334929666092) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388695) (lf 9371783745845017919518) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003799) (lf 1107993268392067105) (lf 65426781003799) (lf 65426781003799)) (lf 14020102025498824769596)) (node (node (lf 102815008792731) (lf 7379409277394614468624) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 9371846803936382615596) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 134149546344456) (lf 8389369947) (lf 8389369947)) (lf 3227927)) (node (node (lf 1315079681179164676) (lf 7822230218754297856024) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 113263121064130) (lf 7822320307239519846454) (lf 113263121064130) (lf 113263121064130)) (node (lf 9445732885817342951584) (lf 8560181047596826542106) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293511))) (node (node (node (lf 10403045515) (lf 900827137522073616) (lf 10403045515) (lf 10403045515)) (node (lf 102816619602099) (lf 9297996768450533867548) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 891801246301208588) (lf 14027448525) (lf 14027448525)) (lf 2023543)) (node (node (lf 14295474329) (lf 1144021519950659638) (lf 14295474329) (lf 14295474329)) (node (lf 12416622761) (lf 7527082322370501181480) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1949857) (lf 135804653068487) (lf 135804653068487)) (lf 140204578889919)) (node (node (lf 10478164998020239958042) (lf 7600977371862391160848) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516157) (lf 7896017207143898185774) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 9076680866765797359628) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 10920940896786848227336) (lf 7822320290746845429784) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 99135754527527676485877768) (lf 9372080996614564446262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355549880520) (lf 9002902910864219226148) (lf 136355549880520) (lf 136355549880520)) (lf 3539285))) (node (node (node (lf 95118293082253) (lf 878296495806578716) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025331) (lf 6862945487022662680606) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 10066599958) (lf 120410953392339) (lf 120410953392339)) (lf 1117028513516011702)) (node (node (lf 100615985504407) (lf 1117010368419266646) (lf 100615985504407) (lf 100615985504407)) (node (lf 138001260109979) (lf 9371864816135868874792) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 137453047652434) (lf 5973286937) (lf 5973286937)) (lf 2105585)) (node (node (lf 52228882915343) (lf 8043483061248158040088) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 9371765743541136310324) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 108861181181966) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 368651) (lf 8043744270026546003992) (lf 368651) (lf 368651)) (node (lf 8560262142083443769540) (lf 9371927876426256826426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773255855) (lf 1126007670928080946) (lf 140203773255855) (lf 140203773255855)) (lf 3260777)))) (node (node (node (node (lf 40133315338245) (lf 3342711) (lf 40133315338245) (lf 40133315338245)) (node (lf 16040452239) (lf 6862945485923151052828) (lf 16040452239) (lf 16040452239)) (node (lf 44535523106831) (lf 9298140914424935563348) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 9002956971651933814852) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938927759) (lf 954870333990141982) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437512784544570728470) (lf 7896026205547059920926) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16443416787) (lf 11945787425) (lf 16443416787) (lf 16443416787)) (lf 140204713140411)) (node (node (lf 17044376608779) (lf 6862891436130552741904) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091067) (lf 8043600165833586163756) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 8560090965708674318344) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 1319071) (lf 6715389545532692463640) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 9298113875234985246772) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 1126008768560676886) (lf 1827033) (lf 1827033)) (lf 3506497))) (node (node (node (lf 109962438246537) (lf 3408255) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879686313) (lf 8043591149838238384156) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200782) (lf 17248092168) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 139104933028083) (lf 15973810280) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072136) (lf 900827139535339566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 8043735266125826129950) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215052822) (lf 13288611910) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067245789)) (node (node (lf 102815008776331) (lf 8043492064049366286352) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 8043699245025388494892) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 78074720927756) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 11544101029) (lf 9371756720948718764056) (lf 11544101029) (lf 11544101029)) (node (lf 44535120453701) (lf 9371846809433940754486) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 134150754304026) (lf 66528037642313) (lf 66528037642313)) (lf 3457357))) (node (node (node (lf 24740957921293) (lf 1135014318145765392) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620331187) (lf 8043699236229295472668) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027432137) (lf 1157540562351046668) (lf 14027432137) (lf 14027432137)) (lf 1684412239320891446)) (node (node (lf 14228553880) (lf 1135014320964337722) (lf 14228553880) (lf 14228553880)) (node (lf 16711622825) (lf 7379517376979811090472) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 16375881844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310388959)) (node (node (lf 12684861595) (lf 9298122862643030704144) (lf 12684861595) (lf 12684861595)) (node (lf 1056831) (lf 7896161322331974303790) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 115458116829196) (lf 6376087631) (lf 6376087631)) (lf 3178789)) (node (node (lf 15637749925) (lf 9371846792941266337816) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147973) (lf 7896125300132025040954) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517069) (lf 127554355527716) (lf 16980517069) (lf 16980517069)) (lf 3359067))) (node (node (node (lf 774704907479523466) (lf 878304192388087836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12148170917) (lf 6862963501421172195358) (lf 12148170917) (lf 12148170917)) (node (lf 1089988771796639938) (lf 891797393312587802) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 113643749955258445950812216)) (node (node (lf 117658348617879) (lf 1135039060579942512) (lf 117658348617879) (lf 117658348617879)) (node (lf 1126003273486450842) (lf 8043744278822639026216) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885015) (lf 6051162634893771505672) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 86441664369572614550765582) (lf 6198817661073102192664) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 9297996781644673400884) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 134149948997646) (lf 17114587343) (lf 17114587343)) (lf 3162419)) (node (node (lf 1417261) (lf 9371927857734559154200) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 9298122893429356281928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144046262788145326) (lf 127555295051826) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3375473))))) (node (node (node (node (node (lf 17314168836) (lf 3506545) (lf 17314168836) (lf 17314168836)) (node (lf 103915460010125) (lf 6862900449926877265948) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495245659191222284) (lf 9371900864724097204300) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 13577380161131920359472) (lf 9076743938051301589042) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 8043555122140730982430) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610195) (lf 882795691481792545) (lf 64327403610195) (lf 64327403610195)) (lf 136905775554745)) (node (node (lf 10330428900450345598984) (lf 6346364587667236257808) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 6862999537914772619308) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 82472499068936) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 122606218076303) (lf 7379409281792660979736) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105521) (lf 9298059832039456702516) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 84672461881366) (lf 778321) (lf 778321)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703087) (lf 7895981168451274506268) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720590862) (lf 9372081016405773746266) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846315699) (lf 15973531718) (lf 16846315699) (lf 16846315699))) (node (node (lf 113811198828687) (lf 918841537642201128) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292339) (lf 7600896314765679738910) (lf 12819292339) (lf 12819292339)) (node (lf 16443482325) (lf 13153894433) (lf 16443482325) (lf 16443482325)) (lf 1144052860663513274)) (node (node (lf 32437673615371) (lf 8855139796094808195088) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091053) (lf 8043618180232095678508) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 1071965572092706824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375377)) (node (node (lf 29140078370853) (lf 7895990173451506008088) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9298140896832749518900) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 135249997512726) (lf 1810641) (lf 1810641)) (lf 3260741))) (node (node (node (lf 1812045835) (lf 878285499884830736) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 7527109337371195686940) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 1107974028146950152) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 16510730358) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059465) (lf 918841538447507508) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 1098987168514752545) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513900345000124)) (node (node (lf 981871590655615114) (lf 8043555114444149587984) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 9371900847131911159852) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 7305649320498383061004) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 1425576) (lf 8043600154838469885976) (lf 1425576) (lf 1425576)) (node (lf 57730333745223) (lf 9298086854736732602422) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621361844068098088) (lf 7748434241857140441124) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195219))) (node (node (node (lf 81000834017446539126980612) (lf 878296495538143256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 9298122869240100470812) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 9529729038) (lf 16174948497) (lf 16174948497)) (lf 140204444672215)) (node (node (lf 47832447000599) (lf 963882483530252364) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840795) (lf 7896107275837910876200) (lf 3959840795) (lf 3959840795)) (node (lf 9076798001593970114710) (lf 2048033) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056895)) (node (node (lf 12684861581) (lf 6641530511643681980440) (lf 12684861581) (lf 12684861581)) (node (lf 466977) (lf 9298140893534214635566) (lf 466977) (lf 466977)) (node (lf 6376054815) (lf 16778362892) (lf 6376054815) (lf 6376054815)) (lf 3375401)) (node (node (lf 15637749897) (lf 7896134288639582126104) (lf 15637749897) (lf 15637749897)) (node (lf 119310502125705) (lf 9298113878533520130106) (lf 119310502125705) (lf 119310502125705)) (node (lf 16913399980) (lf 9076743930354720194596) (lf 16913399980) (lf 16913399980)) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 7895918118056491204636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432077) (lf 7896161339924160348238) (lf 14027432077) (lf 14027432077)) (node (lf 16175194289) (lf 108864805060676) (lf 16175194289) (lf 16175194289))) (node (node (lf 43433863667727) (lf 1144021518205829148) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429731908) (lf 17248321572) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9445854497302812360920)) (node (node (lf 10268893321) (lf 6862873421732043227152) (lf 10268893321) (lf 10268893321)) (node (lf 8389107765) (lf 7896017206044386557996) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 7231862342004387381256) (lf 51133398278171) (lf 51133398278171)) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 8855148807692109463576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 8043699249423435006004) (lf 1728707) (lf 1728707)) (node (lf 761889) (lf 1125990076862726166) (lf 761889) (lf 761889)) (lf 3424567))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288670225) (lf 6862972507520915324956) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491847) (lf 16778535041) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727597867061) (lf 1108016363505369158) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354318991) (lf 878304193461829676) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819292311) (lf 8855274911780210950174) (lf 12819292311) (lf 12819292311)) (node (lf 48934106587207) (lf 945863679390810145) (lf 48934106587207) (lf 48934106587207)) (lf 2072701)) (node (node (lf 10404224882845128286218) (lf 6420178585559972954128) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341815) (lf 7896107278036934131756) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 115457848393736) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 10773132750418941878276) (lf 6862999526919656341528) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 179226167328839) (lf 7822257256844736544822) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 97866870046746) (lf 1777825) (lf 1777825)) (lf 3211591))) (node (node (node (lf 221195) (lf 878296495001272336) (lf 221195) (lf 221195)) (node (lf 168228903354419) (lf 8043618171436002656284) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965257) (lf 738667307118895116) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863540) (lf 16779231350) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7674638256168252850312) (lf 900827140072210486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 7895981175048344272936) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 15570575464) (lf 135804116164807) (lf 135804116164807)) (lf 14093889002893308837950)) (node (node (lf 1286173) (lf 8043618164838932889616) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9298140892434703007788) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 107761535320076) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 57727649128485) (lf 8043618169236979400728) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 9298122883533751631926) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803241) (lf 7748515306650433257508) (lf 136905372803241) (lf 136905372803241)) (lf 3342675))) (node (node (node (lf 95118293049483) (lf 963877532842246168) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950966136882) (lf 9371927859933582409756) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823237144659) (lf 738672804677034006) (lf 185823237144659) (lf 185823237144659)) (lf 140204310192311)) (node (node (lf 1252047979033067543) (lf 1135020368882270286) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015911276699) (lf 7822338313941447966760) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401625) (lf 1044950573076250706) (lf 5973401625) (lf 5973401625)) (lf 2105599)) (node (node (lf 17044242358287) (lf 7526974227183351070744) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 7600878312461798129716) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 90169483231246) (lf 14967070935) (lf 14967070935)) (lf 3522857)) (node (node (lf 385069) (lf 8043735262827291246616) (lf 385069) (lf 385069)) (node (lf 128106595131529) (lf 8855419042361449857082) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735759) (lf 107764085456946) (lf 140203907735759) (lf 140203907735759)) (lf 3539297)))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 9297870667660967264284) (lf 16040468655) (lf 16040468655)) (node (lf 14832738445) (lf 8043744303011894837332) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 134153572876356) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365067) (lf 878304192522305566) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258007) (lf 8043591150937750011934) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804051) (lf 1098968479837356068) (lf 14832804051) (lf 14832804051)) (lf 9445854496202495295672)) (node (node (lf 14563877001) (lf 5829873768000938803216) (lf 14563877001) (lf 14563877001)) (node (lf 12685107381) (lf 7379517379178834346028) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 1125990075923202056) (lf 121510733439131) (lf 121510733439131)) (lf 3178761)) (node (node (lf 270365) (lf 6715371531134182948888) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 9371873829932193398836) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 663585) (lf 107762206408726) (lf 663585) (lf 663585)) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 8043564128240474112028) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200838) (lf 738678858701897736) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1675407239156768820) (lf 134154512400466) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 26939175837705) (lf 963877534184423468) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 8043681222930297585694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907479) (lf 137452108128324) (lf 65427317907479) (lf 65427317907479)) (lf 1711438235534327868)) (node (node (lf 120407194837147) (lf 7526983229984559317008) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 7600977387255553949740) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 135249057988616) (lf 6241869853) (lf 6241869853)) (lf 3277079)) (node (node (lf 1315079681447600132) (lf 7896017195049270280216) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117661167575234) (lf 7896107283534492270646) (lf 117661167575234) (lf 117661167575234)) (node (lf 1990851) (lf 115459056353306) (lf 1990851) (lf 1990851)) (lf 3342663))) (node (node (node (lf 84671925944459) (lf 954870333050617872) (lf 84671925944459) (lf 84671925944459)) (node (lf 133602945179827) (lf 9371783744745506291740) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448521) (lf 10805673996) (lf 14027448521) (lf 14027448521)) (lf 69826975031351)) (node (node (lf 12080873624) (lf 900827140340645946) (lf 12080873624) (lf 12080873624)) (node (lf 12416622745) (lf 8043591156435308150824) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1949825) (lf 122609976533143) (lf 122609976533143)) (lf 140204578824415)) (node (node (lf 85837127663781805736280076) (lf 7896125277042280857616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 8043591159733843034158) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 1126007668377944076) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 11879653541) (lf 7896107267041817853976) (lf 11879653541) (lf 11879653541)) (node (lf 99135754527527676485861384) (lf 7896107285733515526202) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355549880488) (lf 9076689887159191650340) (lf 136355549880488) (lf 136355549880488)) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 878297595318222876) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915996995749) (lf 7895963155152276619294) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605092925651) (lf 10805755926) (lf 133605092925651) (lf 133605092925651)) (lf 1144050111280234678)) (node (node (lf 118209782161559) (lf 1135024766928781398) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295844221082) (lf 7896161319033439420456) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901657) (lf 1108019656671526945) (lf 8120901657) (lf 8120901657)) (lf 3162371)) (node (node (lf 52231030431771) (lf 8855139800492854706200) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 7379535397975390371892) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 115458251046926) (lf 14967038159) (lf 14967038159)) (lf 3359023)) (node (node (lf 385035) (lf 9298122867041077215256) (lf 385035) (lf 385035)) (node (lf 7969930299079227113608) (lf 7822347338732888768584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139654084813006) (lf 108863597101106) (lf 139654084813006) (lf 139654084813006)) (lf 3309929)))) (node (node (node (node (lf 40133852209157) (lf 3408249) (lf 40133852209157) (lf 40133852209157)) (node (lf 1071961176731410574) (lf 8043537106642709839900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104501263) (lf 9371927890719907987540) (lf 52232104501263) (lf 52232104501263)) (node (lf 16846348531) (lf 1126027463345635396) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124972175) (lf 963877533244899358) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639155) (lf 8043600158137004769310) (lf 12416639155) (lf 12416639155)) (node (lf 14564368581) (lf 11946696754) (lf 14564368581) (lf 14564368581)) (lf 139105067229403)) (node (node (lf 32437673631771) (lf 7379400270195359711248) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356763) (lf 107761266884616) (lf 138003676356763) (lf 138003676356763)) (lf 3244301)) (node (node (lf 1319069) (lf 7527046284777389129752) (lf 1319069) (lf 1319069)) (node (lf 954875284611965122) (lf 9371900851529957670964) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827025) (lf 115458787917846) (lf 1827025) (lf 1827025)) (lf 3522881))) (node (node (node (lf 109962438312073) (lf 3441023) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879686289) (lf 6863008536317934354460) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 945844441561317384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641320661) (lf 134155988795496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 82209907429036952849055752) (lf 963877534318641198) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 9371900839435329765406) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 17248600134) (lf 119311441748167) (lf 119311441748167)) (lf 139105067245757)) (node (node (lf 120407194820747) (lf 8855148803294062952464) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 9371864818334892130348) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 7748272099076415275020) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 12080971941) (lf 7379517368183718068248) (lf 12080971941) (lf 12080971941)) (node (lf 48933166964805) (lf 9298077847537477845046) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 135250265948186) (lf 66528037642281) (lf 66528037642281)) (lf 3359055))) (node (node (node (lf 42333143965709) (lf 1144021517400522768) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053122248883) (lf 8043708243428550230044) (lf 133053122248883) (lf 133053122248883)) (node (lf 16174948557) (lf 1044923633632083980) (lf 16174948557) (lf 16174948557)) (lf 1684415537855774774)) (node (node (lf 14228553884) (lf 918844288233209928) (lf 14228553884) (lf 14228553884)) (node (lf 16711622809) (lf 7896026211044618059816) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 16375619700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310388927)) (node (node (lf 14832345243) (lf 5829873772398985314328) (lf 14832345243) (lf 14832345243)) (node (lf 499769) (lf 8043735274921919152174) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 127552744914956) (lf 8523604059) (lf 8523604059)) (lf 3195173)) (node (node (lf 11879653513) (lf 8043699234030272217112) (lf 11879653513) (lf 11879653513)) (node (lf 110514274869385) (lf 8043699252721969889338) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517037) (lf 15973253156) (lf 16980517037) (lf 16980517037)) (lf 3391835))) (node (node (node (lf 918820095555379338) (lf 900827138327379996) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443154611) (lf 7379472335485979164702) (lf 16443154611) (lf 16443154611)) (node (lf 1089990970819895490) (lf 10335035418) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 113643749955258445145505848)) (node (node (lf 117659959230615) (lf 1144052856904466556) (lf 117659959230615) (lf 117659959230615)) (node (lf 1126004372998078618) (lf 9371909852132142661672) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384921) (lf 6567671468958578475016) (lf 14564384921) (lf 14564384921)) (lf 3227907)) (node (node (lf 87421577519247) (lf 6346391613663047041048) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105533) (lf 9371783757939645825076) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 135249460641806) (lf 14966972575) (lf 14966972575)) (lf 3195187)) (node (node (lf 3020201997) (lf 9372080980121890029592) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 9372081006510169096264) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139654017433774) (lf 15973367858) (lf 139654017433774) (lf 139654017433774)) (lf 3408241))))) (node (node (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 12684992677) (lf 7379409283991684235292) (lf 12684992677) (lf 12684992677)) (node (lf 12249052440094493409292) (lf 9298122895628379537484) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13577380161131920359472) (lf 9003056040948131495986) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 25840603766799) (lf 981891931620196380) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 9297933719155262193694) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995625029) (lf 891802890870751265) (lf 51132995625029) (lf 51132995625029)) (lf 136905775456473)) (node (node (lf 10330573028833030774806) (lf 6420151563962208682000) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 7379508371979579588652) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 7305604282303086018568) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 7010483411371519295630) (lf 7822131139562495524888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 9371846808334429126708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778273) (lf 7305649325995941199894) (lf 778273) (lf 778273)) (lf 3424565))) (node (node (node (lf 9740061028098951421956) (lf 3219847) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3288703017) (lf 8043555121041219354652) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 88520082333708) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 134153707094086) (lf 16309182643) (lf 16309182643))) (node (node (lf 783713206245908618) (lf 954870334661230632) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282388631) (lf 7822257243650597011486) (lf 12282388631) (lf 12282388631)) (node (lf 16443416773) (lf 13154656324) (lf 16443416773) (lf 16443416773)) (lf 1144052860663316666)) (node (node (lf 50029859659787) (lf 9371648630159615164432) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091037) (lf 9297996777246626889772) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051418) (lf 9002902895471056437256) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3408145)) (node (node (lf 24741763391493) (lf 8043564126041450856472) (lf 24741763391493) (lf 24741763391493)) (node (lf 47834058006599) (lf 9371927873127721943092) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 16778444822) (lf 2105565) (lf 2105565)) (lf 3293509))) (node (node (node (lf 106507) (lf 878287698908119056) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 7600896313666168111132) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 137449759113224) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 2048238) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316510998665) (lf 954870335466537012) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 137452241600545) (lf 122609976631495) (lf 122609976631495)) (lf 2089087)) (node (node (lf 981886983952629915) (lf 9297933711458680799248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 8043744281021662281772) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 90169349013516) (lf 16980353243) (lf 16980353243)) (lf 3244315)) (node (node (lf 1491112) (lf 9297978751853001097240) (lf 1491112) (lf 1491112)) (node (lf 48933166964745) (lf 7896161326730020814902) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551554600) (lf 9002812838871671652388) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227987))) (node (node (node (lf 86321394720907) (lf 878297595049787416) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 8855419025868775440412) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 10805690382) (lf 1728595) (lf 1728595)) (lf 140204444672183)) (node (node (lf 47832447049751) (lf 981896882039767116) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648923) (lf 8043681228427855724584) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 2048161) (lf 1777753) (lf 1777753)) (lf 1056893)) (node (node (lf 14832607389) (lf 6715317487938654404632) (lf 14832607389) (lf 14832607389)) (node (lf 1056825) (lf 6863008549512073887796) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 82472901722126) (lf 8523604047) (lf 8523604047)) (lf 3408169)) (node (node (lf 128104447385737) (lf 9298086838244058185752) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 9371900854828492554298) (lf 128106595147913) (lf 128106595147913)) (node (lf 16107798700) (lf 137454926725156) (lf 16107798700) (lf 16107798700)) (lf 3473761)))) (node (node (node (node (lf 4630585349) (lf 3342709) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8043492070646436053020) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 9371900865823608832078) (lf 14832738501) (lf 14832738501)) (node (lf 16175145169) (lf 115461874925636) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961448981879765196810) (lf 878294296917508126) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1499191) (lf 9297942726354516951070) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 945846087204503585) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445854497302812360888)) (node (node (lf 12416393367) (lf 7526956208386795044880) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 8043591158634331406380) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 7305649318299359805448) (lf 52232909905947) (lf 52232909905947)) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 9297870665461944008728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 9298077846437966217268) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 97866601611286) (lf 1056857) (lf 1056857)) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 7379481341585722294300) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 725156514947497992) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528305913909) (lf 137454927003718) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354310794) (lf 900827139401121836) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16577454263) (lf 9150422816960100646942) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003847) (lf 945863684692525124) (lf 65426781003847) (lf 65426781003847)) (lf 1711438235534524508)) (node (node (lf 10404369013426501148682) (lf 6641539514444890226704) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 8043681230626878980140) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 127552476479496) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 1315079681447624741) (lf 7379508360984463310872) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 7896044233139708969014) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 107762474844186) (lf 2105553) (lf 2105553)) (lf 3227975))) (node (node (node (lf 9597722763) (lf 878300893047848976) (lf 9597722763) (lf 9597722763)) (node (lf 168229171789875) (lf 8855274910680699322396) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436416017) (lf 738678858970333196) (lf 5436416017) (lf 5436416017)) (node (lf 1117027414004367540) (lf 137454927282280) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674638256168252833928) (lf 1080971125167358006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 7527055300772736909352) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 17248878696) (lf 118211661586583) (lf 118211661586583)) (lf 140204578889967)) (node (node (lf 33537051025421) (lf 7822320286348798918672) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 9371927868729675431980) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 7748515293456293724172) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 57727112224777) (lf 9297996766251510611992) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9371909859828724056118) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 9076680879959936892964) (lf 132506789159081) (lf 132506789159081)) (lf 3391829))) (node (node (node (lf 112710479093899) (lf 1135014318682636312) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950966136868) (lf 6346436652957855711262) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505580115) (lf 882787994900373526) (lf 185823505580115) (lf 185823505580115)) (lf 1144050661371822294)) (node (node (lf 10256777044239291973655) (lf 963886881576763476) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 138001528610995) (lf 7896125290236420390952) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 1098993768604794962) (lf 5973385289) (lf 5973385289)) (lf 2105597)) (node (node (lf 34636696870935) (lf 7600761203478323494936) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 7896026217641687826484) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 97866064740366) (lf 14967070927) (lf 14967070927)) (lf 3195179)) (node (node (lf 3959791627) (lf 9298113859841822457880) (lf 3959791627) (lf 3959791627)) (node (lf 128107132035209) (lf 9150566947541339553850) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203907735727) (lf 7748515314347014651954) (lf 140203907735727) (lf 140203907735727)) (lf 3178857)))) (node (node (node (node (lf 1122313) (lf 3277175) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 9371657643955939688476) (lf 12819226767) (lf 12819226767)) (node (lf 990906280989720716) (lf 9298122900026426048596) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16846332147) (lf 135253084520516) (lf 16846332147) (lf 16846332147))) (node (node (lf 96216999387275) (lf 900827138461597726) (lf 96216999387275) (lf 96216999387275)) (node (lf 11437260579666835947542) (lf 6863008537417445982238) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134704470319301) (lf 1107975676205760545) (lf 134704470319301) (lf 134704470319301)) (lf 140204713140467)) (node (node (lf 7969822190145161576584) (lf 6198808649475800924176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 7527091331768779194412) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 7305712368694143107080) (lf 138003542139035) (lf 138003542139035)) (lf 3211529)) (node (node (lf 270361) (lf 7895963151853741735960) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 7896161325630509187124) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 106390194915959185433296928) (lf 9076680872263355498518) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440961))) (node (node (node (lf 92369178460297) (lf 3359103) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702673) (lf 8855220867485170778140) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378695822) (lf 801729253485199368) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675405039931916340) (lf 135254024044626) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44533509398537) (lf 1135014320024813612) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 8043699237328807100446) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 13288128545) (lf 65426780905495) (lf 65426780905495)) (lf 14020102025498824769596)) (node (node (lf 102814874558603) (lf 7822131135164449013776) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 7822338316140471222316) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 16778330120) (lf 6241820749) (lf 6241820749)) (lf 3326231)) (node (node (lf 99517413531813) (lf 8043591147639215128600) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661570228418) (lf 8043681236124437119030) (lf 117661570228418) (lf 117661570228418)) (node (lf 1982658) (lf 127553684439066) (lf 1982658) (lf 1982658)) (lf 3490121))) (node (node (node (lf 1155085) (lf 963877532305375248) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 8043681221830785957916) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948559) (lf 17248124940) (lf 16174948559) (lf 16174948559)) (lf 1684415537923154006)) (node (node (lf 14228357272) (lf 918841538850160698) (lf 14228357272) (lf 14228357272)) (node (lf 16711622837) (lf 9371756729744811786280) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 2105582) (lf 135804653068439) (lf 135804653068439)) (lf 140204578824383)) (node (node (lf 10478164998020239958028) (lf 7896161305839299887120) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 9297969756748374245422) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (lf 3490079)) (node (node (lf 12416524453) (lf 8043681219631762702360) (lf 12416524453) (lf 12416524453)) (node (lf 114912455614661) (lf 8043681238323460374586) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033337000) (lf 1126008769500200996) (lf 131957033337000) (lf 131957033337000)) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 878300893853155356) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058227) (lf 8043537107742221467678) (lf 12685058227) (lf 12685058227)) (node (lf 133605361377491) (lf 137449759227926) (lf 133605361377491) (lf 133605361377491)) (lf 2039929)) (node (node (lf 118209782210711) (lf 1144031966183538774) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261234) (lf 8043735271623384268840) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 137455328985121) (lf 14564384981) (lf 14564384981)) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 9150287705672744402968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 7896044232040197341236) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 127552879132686) (lf 17114587351) (lf 17114587351)) (lf 3457327)) (node (node (lf 483339) (lf 9371909843336049639448) (lf 483339) (lf 483339)) (node (lf 8560226109437932765320) (lf 7896161336625625464904) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139654084812974) (lf 8560181060790966075442) (lf 139654084812974) (lf 139654084812974)) (lf 3342697)))) (node (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 6862963500321660567580) (lf 1450033) (lf 1450033)) (node (lf 1504253957957607494) (lf 9372081013107238862932) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16577880275) (lf 137454926987332) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198713999) (lf 981891931754414110) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669491) (lf 9297978755151535980574) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443449557) (lf 11946434610) (lf 16443449557) (lf 16443449557)) (lf 139105067229371)) (node (node (lf 50029859676187) (lf 7600761199080276983824) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 7379535393577343860780) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 9076680864566774104072) (lf 138003407855771) (lf 138003407855771)) (lf 3211535)) (node (node (lf 1319065) (lf 7822194189957278826520) (lf 1319065) (lf 1319065)) (node (lf 112163609419970) (lf 8043744285419708792884) (lf 112163609419970) (lf 112163609419970)) (node (lf 2105567) (lf 127553416003606) (lf 2105567) (lf 2105567)) (lf 3547567))) (node (node (node (lf 900812294652559497) (lf 3473791) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686381) (lf 7896026204447548293148) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770998018190) (lf 1044923633363648520) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641320629) (lf 135255500439656) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 79724190736521) (lf 1080971124630487086) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 8043744273325080887326) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 945864784204152902) (lf 135804250415315) (lf 135804250415315)) (lf 16980599005)) (node (node (lf 120409073901723) (lf 9297870661063897497616) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 7896161321232462676012) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 82472767504396) (lf 6241755165) (lf 6241755165)) (lf 3473689)) (node (node (lf 12081004709) (lf 7600878297068635340824) (lf 12081004709) (lf 12081004709)) (node (lf 57729259987013) (lf 9371864823832450269238) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 16778477594) (lf 62129453998121) (lf 62129453998121)) (lf 3457359))) (node (node (node (lf 42334217707533) (lf 878287699444989976) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053390684339) (lf 7896161312436369653788) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432081) (lf 1098966829160628236) (lf 14027432081) (lf 14027432081)) (lf 140204444672243)) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7379535391378320605224) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 17248977012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099733975230)) (node (node (lf 103914386186381) (lf 6198808653873847435288) (lf 103914386186381) (lf 103914386186381)) (node (lf 499761) (lf 9298113871936450363438) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 15973056524) (lf 6376087583) (lf 6376087583)) (lf 3260709)) (node (node (lf 15637815465) (lf 9298077831044803428376) (lf 15637815465) (lf 15637815465)) (node (lf 128107132035271) (lf 9371864826031473524794) (lf 128107132035271) (lf 128107132035271)) (node (lf 16174915757) (lf 134151425392676) (lf 16174915757) (lf 16174915757)) (lf 3318163))) (node (node (node (lf 918828891648401546) (lf 918841536836894748) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622757) (lf 7527046288075924013086) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970954113218) (lf 10805788698) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 113643749955257345633878072)) (node (node (lf 963870386419859607) (lf 5756068777307456864272) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548349) (lf 9371927866530652176424) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 7231754255613330292744) (lf 14564368585) (lf 14564368585)) (lf 3260675)) (node (node (lf 105014032031895) (lf 6420178589958019465240) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 7822320306140008218676) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 16778379278) (lf 17114587295) (lf 17114587295)) (lf 3277107)) (node (node (lf 97318390243469) (lf 6198817663272125448220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 7896161338824648720460) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 134152364916786) (lf 1974385) (lf 1974385)) (lf 3441009))))) (node (node (node (node (node (lf 1589386) (lf 3178869) (lf 1589386) (lf 1589386)) (node (lf 11611185293) (lf 7526983236581629083676) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 9298140910026889052236) (lf 14027432133) (lf 14027432133)) (node (lf 16175194345) (lf 9076843017243103920178) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789811215) (lf 1080971123422527516) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443220149) (lf 6862972508620426952734) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045651) (lf 11006148641) (lf 64327672045651) (lf 64327672045651)) (lf 136905641238745)) (node (node (lf 84628054252200188107210760) (lf 6641512492847125954576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 84671522357256) (lf 16711884953) (lf 16711884953)) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 7895918115857467949080) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 7822338320538517733428) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 90170020102166) (lf 761945) (lf 761945)) (lf 3506485))) (node (node (node (lf 9740205143287027277828) (lf 3375485) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3288702993) (lf 8855211860285916020764) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1319041) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 135253218738246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394321764490) (lf 1080971124227833896) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16577388723) (lf 7896044219945569435678) (lf 16577388723) (lf 16577388723)) (node (lf 9003002018649834406084) (lf 13154394180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135045111048782010)) (node (node (lf 50031738740763) (lf 6198817656675055681552) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298010295745849426076) (lf 9371783753541599313964) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126020867820241050) (lf 9076689871766028861448) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3440913)) (node (node (lf 29139809902597) (lf 9297942723055982067736) (lf 29139809902597) (lf 29139809902597)) (node (lf 179225630408775) (lf 7379535399074901999670) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810593) (lf 137454926610454) (lf 1810593) (lf 1810593)) (lf 3342661))) (node (node (node (lf 1812062219) (lf 878288798419763216) (lf 1812062219) (lf 1812062219)) (node (lf 32439284441139) (lf 7822257242551085383708) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 725157614727577612) (lf 5436448841) (lf 5436448841)) (node (lf 139104664330421) (lf 135256305746036) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 1135014320561684532) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639513) (lf 9371927861033094037534) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 14094180434) (lf 135804653068499) (lf 135804653068499)) (lf 1720445434923499582)) (node (node (lf 981886983818403978) (lf 7822230214356251344912) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 9298122878036193493036) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 97865930522636) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 1491118) (lf 9371765728147973521432) (lf 1491118) (lf 1491118)) (node (lf 57729259986953) (lf 9371900852629469298742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598065704) (lf 7305793448880598712356) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277139))) (node (node (node (lf 95117487743115) (lf 878300893584719896) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299813) (lf 9150566931048665137180) (lf 64325524299813) (lf 64325524299813)) (node (lf 50033618231379) (lf 17248141326) (lf 50033618231379) (lf 50033618231379)) (lf 136905775308983)) (node (node (lf 1252030385236410391) (lf 1135019269370642508) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001394393267) (lf 9371846801737359360040) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 2048129) (lf 5973401685) (lf 5973401685)) (lf 1056889)) (node (node (lf 8117414157133615939724) (lf 6862891440528599253016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 7379517383576880857140) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 84671925010446) (lf 6375989279) (lf 6375989279)) (lf 3424553)) (node (node (lf 8560118009301034107016) (lf 9371873814539030609944) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 8043744288718243676218) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554572898476) (lf 9076897052742051069988) (lf 138554572898476) (lf 138554572898476)) (lf 3490145)))) (node (node (node (node (lf 2483134469) (lf 3162487) (lf 2483134469) (lf 2483134469)) (node (lf 1360121175547961358) (lf 8855148809891132719132) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 121509793800333) (lf 9298122896727891165262) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145137) (lf 127556503011396) (lf 16175145137) (lf 16175145137))) (node (node (lf 9961593097067841052682) (lf 878296495940796446) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 31339772796951) (lf 6715425577628246376478) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262711230532) (lf 945846092506480676) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9445854497302812229816)) (node (node (lf 14563877015) (lf 7895891089861657165840) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 1558297154291458074) (lf 90169080578056) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3547567)) (node (node (lf 1318945) (lf 9371657641756916432920) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9371864822732938641460) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 8560090973405255712790) (lf 729121) (lf 729121)) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3473789) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 7600842270470639566876) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 725157614459142152) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 127557442535506) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 918841537910636588) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322647) (lf 9297996769550045495326) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 945863682545041476) (lf 47834326425623) (lf 47834326425623)) (lf 1711438235534524476)) (node (node (lf 87421711769739) (lf 6862900443329807499280) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341883) (lf 9298059827641410191404) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 15973023752) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 1315075283132653572) (lf 7527082313574408159256) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 963883583378350274) (lf 8043618185729653817398) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1712289) (lf 108861986488346) (lf 1712289) (lf 1712289)) (lf 3260743))) (node (node (node (lf 10403029131) (lf 878304191582781456) (lf 10403029131) (lf 10403029131)) (node (lf 168229171806259) (lf 9150422815860589019164) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965201) (lf 882782497342234636) (lf 7583965201) (lf 7583965201)) (node (lf 1135041812513849524) (lf 137455329984628) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12147990681) (lf 1135014320695902262) (lf 12147990681) (lf 12147990681)) (node (lf 16711622839) (lf 7379508369780556333096) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 1949729) (lf 135804116164759) (lf 135804116164759)) (lf 140204578889951)) (node (node (lf 51129237069837) (lf 8043681215233716191248) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 1071964472849498124) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 10920724719606218129416) (lf 9371783742546483036184) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 57729796874249) (lf 9371927874227233570870) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 108862657576996) (lf 136904835670185) (lf 136904835670185)) (lf 3424597))) (node (node (node (lf 112711552835723) (lf 878288799225069596) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622771) (lf 6641584558137745408030) (lf 12416622771) (lf 12416622771)) (node (lf 185823505596499) (lf 891795194289332246) (lf 185823505596499) (lf 185823505596499)) (lf 1144050661371822262)) (node (node (lf 1252047979033116695) (lf 1135023667417153620) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610971) (lf 8043699242826365239336) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 1108000967859552338) (lf 5973385241) (lf 5973385241)) (lf 2105593)) (node (node (lf 52228882915351) (lf 7895909108658213191704) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 9297978767246163886132) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 107761669537806) (lf 17114587355) (lf 17114587355)) (lf 3260715)) (node (node (lf 483373) (lf 9371900836136794882072) (lf 483373) (lf 483373)) (node (lf 128107668906121) (lf 9298140900131284402234) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507191861423) (lf 8560172053591711318066) (lf 132507191861423) (lf 132507191861423)) (lf 3211625)))) (node (node (node (node (lf 13745036271621) (lf 3309943) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040583343) (lf 6420223628153316507676) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 9371909876321398472788) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 16778821700) (lf 16443662547) (lf 16443662547))) (node (node (lf 113809185431691) (lf 918841536971112478) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544570728498) (lf 7822239229252087496734) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14295916741) (lf 891810587452260385) (lf 14295916741) (lf 14295916741)) (lf 140204713140443)) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 7822239236948668891180) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 97865662087176) (lf 138003676356819) (lf 138003676356819)) (lf 3178765)) (node (node (lf 270353) (lf 9371702677753190219800) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 8043735278220454035508) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827037) (lf 108861718052886) (lf 1827037) (lf 1827037)) (lf 3473729))) (node (node (node (lf 109961364504713) (lf 3383707) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686383) (lf 6862999529118679597084) (lf 16174686383) (lf 16174686383)) (node (lf 1071971074416623758) (lf 10805641224) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1675407238955171892) (lf 16778936402) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849072140) (lf 878304193596047406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 7896134291938117009438) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 13288874054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980599029)) (node (node (lf 120407060603019) (lf 7895918111459421437968) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228243487) (lf 7896125292435443646508) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1108016359344619528) (lf 8389369941) (lf 8389369941)) (lf 3375385)) (node (node (lf 98967590600869) (lf 9297969744653746339864) (lf 98967590600869) (lf 98967590600869)) (node (lf 1646665) (lf 9298059833138968330294) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 15973171226) (lf 1908841) (lf 1908841)) (lf 3391821))) (node (node (node (lf 15944059559941) (lf 981891930814890000) (lf 15944059559941) (lf 15944059559941)) (node (lf 102266796671155) (lf 7600977378459460927516) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448465) (lf 945844441829752844) (lf 14027448465) (lf 14027448465)) (lf 1684415537923153974)) (node (node (lf 116560313417880) (lf 981891933633462330) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416524441) (lf 6863008542915004121128) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 16375513121) (lf 135804116066455) (lf 135804116066455)) (lf 140204578693311)) (node (node (lf 10537361549) (lf 9371900831738748370960) (lf 10537361549) (lf 10537361549)) (node (lf 516129) (lf 8043618181331607306286) (lf 516129) (lf 516129)) (node (lf 6376087639) (lf 1071965572361142284) (lf 6376087639) (lf 6376087639)) (lf 3522847)) (node (node (lf 11342749833) (lf 9298059816646293913624) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125765) (lf 9371846811632964010042) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355079848104) (lf 115459727441956) (lf 136355079848104) (lf 136355079848104)) (lf 3473751))) (node (node (node (lf 112711552966797) (lf 878301993364799516) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460787) (lf 6641602572536254922782) (lf 134702859460787) (lf 134702859460787)) (node (lf 981902380739748034) (lf 738675003700289562) (lf 981902380739748034) (lf 981902380739748034)) (lf 66528440393833)) (node (node (lf 100066162573463) (lf 1144034165206794330) (lf 100066162573463) (lf 100066162573463)) (node (lf 1126004373065261210) (lf 9371900844932887904296) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 137455329091700) (lf 14564384969) (lf 14564384969)) (lf 3195139)) (node (node (lf 86441664369572614550798350) (lf 9371648634557661675544) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 8043618184630142189620) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 15973072910) (lf 14967038111) (lf 14967038111)) (lf 3522863)) (node (node (lf 1342104577880981514) (lf 9298140881439586730008) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 8560262138234951729288) (lf 9371900862525073948744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957436039342) (lf 115460666966066) (lf 131957436039342) (lf 131957436039342)) (lf 3285391)))) (node (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 7379472334386467536924) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 9298140915524447191126) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16577880243) (lf 115462009143366) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911371) (lf 1135014319085289502) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639127) (lf 7379535385880762466334) (lf 12416639127) (lf 12416639127)) (node (lf 134705007206597) (lf 17248436274) (lf 134705007206597) (lf 134705007206597)) (lf 140204578660539)) (node (node (lf 50029725442059) (lf 7895909104260166680592) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091061) (lf 7527109346167288709164) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 108860778528776) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244303)) (node (node (lf 1319057) (lf 7895981166252251250712) (lf 1319057) (lf 1319057)) (node (lf 116561655931074) (lf 9298122882434240004148) (lf 116561655931074) (lf 116561655931074)) (node (lf 1826977) (lf 15973138454) (lf 1826977) (lf 1826977)) (lf 3178821))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 11879653521) (lf 8043600157037493141532) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 130852689346568) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576181) (lf 16779116648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316511015053) (lf 1135014320159031342) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639465) (lf 9298122870339612098590) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 1044943972181000225) (lf 119311441748119) (lf 119311441748119)) (lf 16980598973)) (node (node (lf 120409073868939) (lf 7600833256674315042832) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 8043735273822407524396) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 84671790792716) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 12282355881) (lf 7822239225953552613400) (lf 12282355881) (lf 12282355881)) (node (lf 40136939708425) (lf 7822347328837284118582) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 7231925407792333471780) (lf 66527500509225) (lf 66527500509225)) (lf 3539279))) (node (node (node (lf 42334217805837) (lf 878288798956634136) (lf 42334217805837) (lf 42334217805837)) (node (lf 133053390700723) (lf 8043735265026314502172) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948553) (lf 738668406630522894) (lf 16174948553) (lf 16174948553)) (lf 136905775538391)) (node (node (lf 30238650343447) (lf 1135017070347386952) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124059) (lf 8043618178033072422952) (lf 4094124059) (lf 4094124059)) (node (lf 9076770979996205891734) (lf 16510099574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099197104318)) (node (node (lf 121506572230797) (lf 6346382606463792283672) (lf 121506572230797) (lf 121506572230797)) (node (lf 499745) (lf 9371900848231422787630) (lf 499745) (lf 499745)) (node (lf 6376054863) (lf 134149814779916) (lf 6376054863) (lf 6376054863)) (lf 3309861)) (node (node (lf 12416524425) (lf 9371864807339775852568) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 8043708259921224646714) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980222125) (lf 135250937036836) (lf 16980222125) (lf 16980222125)) (lf 3375457))) (node (node (node (lf 918828892453707914) (lf 927848736091652124) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025317) (lf 7822194193255813709854) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 801730896981164065) (lf 1744981) (lf 1744981)) (lf 136905775554793)) (node (node (lf 117659959279767) (lf 5829855753602429288464) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124085) (lf 6862972516317008347180) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 76974940848136) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 122606218076311) (lf 6641539518842936737816) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515681) (lf 7896107282434980642868) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 9002956941965119864846) (lf 778333) (lf 778333)) (lf 3309875)) (node (node (lf 11879686309) (lf 6346391615862070296604) (lf 11879686309) (lf 11879686309)) (node (lf 44535388872717) (lf 8043735291414593568844) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657395039200673840) (lf 135251876560946) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p26761 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1447be4437887a166c21b4773906e1dca7cdce530eb53e66146824e9f2f33842568cc89eb31bb43758f589f2b394c3bd4f93896a0eaa54cca99010e25227c8c6770cb13e3e1d58f8d8cb23e2e3d788158fee20527c4c089011624da7c3c3fd0bc13e162578f7e9f0705ec07f4f81896a3dfe1d587ab80061eac41286f6978312d41498bc09efb05ec0564f7b803e089c02c8f1a9ef308ec0644f778ade1b827bac57509b13dce08880d887ef118c12180ca87eb0fd42d483f69ee3114421a4f6f88b2150c2d846038dd2180a7b6c46101913dae323854b0d853da637682d50c861a3a7b3c3110d653d9627b857308a616c27b1c193060604840a84f6189d603840824155832e016c29e81549ebf064c186805902a93d7637285370c5e1ad2380c0030e0204aa7adc6170716126423d4f3b858e13cc2ca8f3b02093d6630d86a29e33065c16384f31e3202e2387c70f0ead3d5e78f83949eab14e47984f5390061cae3f4872a9ea308bc22780b69e9f0c44386c1930a7e1c32358c1930d612b1e26680f88d6314fc18886b0956320c43a8c7e90ea129ae30985b494a72ac45358a53024e2852558cac7156204745f84f4d8c3209ec12e4e518712185c72847578dda1bac352470f8dda1bac2d2859d0a4a148431086a28b771c3c3ab42c58b760b147444ac78242046c5634f4b87b600da7a4c82d0e131c247a447118e221f6428746b18d6205427a4c7cf09193d1e0c981549e8b1bbc37582a70c3e19ba798c1951e611e561b481070f2a1cee40e873a9e871e541b44f1b832a3c6a7a0c73b103a1c9a787c82105321e36387878c8f1320dc3c4470d9e1e1ac63a8870d10621ac239fc2c70cf2042440f86058fd21cfa111c2230c093cfe37886eb043217d2787c31102a918ae3158f0e9e7b165479dc73b103a1f8a394c47f01a91c2e38587289e731fe43a9c8370ea53cde09d80069e6b02840034f099e121f3a1d0c38707413cce0e485d29e6304243a581549e5f196c796c77b102320944084f2b88d639ac1254f298f8e11aa37ec6fd00051e163c2826a9e4f042c07d4f25870e12941d04f2387d60e723eec7dd03611cb6387872c9e431bc437781d90ba53c7e3ee81ae8e971d2c41587388fff1c2c3ff4f1d840e178a3b5c70f0ed51ede37886ef0ba11c1e38387b708053c6e05d8f198e4e1c2439d81089e2f0ea478ac3951e27398c3d44f11845e113c3024f0f86161ad2786c3110a7e19f435a881b105320ac41447dd8ebe1e963ee87a49e17185c2da47858f0a3c2640e882c8e831c3c3a04f078c420bd2737c6211cdd3c1631182f104bd3c0e02881489e0311bc3e3c0030f8e1fdc37e4eff85e20502389c8230e2539be37686eb0d4214747374efd899a3bca77dc051000d3be637585790b6104de2a3813702cd3bde1a0813903153bd62e5869294533bd4182830114513bd650e830f14a13bce1c483b49dcb11647724ecd9d9a0552778c453000e3b5c1c383f2826b04d40034eef8a5a3b1a776c137000d3b1e2ca8ec7091d1e0e383878304d93bae37586f10be920d641a8837104d3ba60cd8317067a0e1276ecedd0a413b9e30a85b49dcb0e641f94ee3809e001a770c59d0b3e0e1276fc3990a9210523c9c79306d13b7623b84790c42149276dc005076610d276cc387073d3af675e83689daf0e240034ed58c3e0972769c5b3000d3b4602780789d9f1c3c3f54ebf866a3afa766c5950e9620ac3f0448b8a5a155c2454269865609a2765c85f000d3b260cd855100ee059a245c4e708ce16542458ec78fc21f3641587cc8fcf1c343f385949d8b16543ef8711106a3a3a761c59908693b060f4812a9d7f0adc32983691d1e3af63c88ebb906e20d2397c8250e5d09a617f82b7048e0da4134878310561e4a75cc5030d211f1609687c50e8b204c3a24eb785da0a8c75ac62304bd3ace2e786929d6308e418d81b504153abe40e87849d5b186c2da4eab836a0c6c1454ea9863608e41c2418583320612753c6d50be93a9619e82f29d4709f4750c1d503753a7e0698e9f01b53a1e1c38e869cef11bc73b872e9d3f140474b4e9d84f2034a74dc387000d3a6631185b4822b067428281149d2f067408a4e958e3e1eb2746c3111d191c7e409871e8d971b8c2b086ca9d271b3433943af87120eba748c6e30aca1b2a747c6e30d953a36372853f06d205543c98e8b90561d2a744c60306d21ffc40087969d0f125c23d4e858c3e16d23e9c8370fa51eee41b87ba9d070e1c2da4e81851206f2399c7f70e6539be37686eb0b4a167473786231ceb1a842908e65871616d23d8c7dd0f611bee37d80028e0339943a246ff80061c0437f46f98df21eac1d547438e861c76412871c9cdf0dcc37686eb06f639d41b986ed0dd616942ce837b0a4218847374e7f8de21bac2f94e7d895a0eac73dc46f1cf31eac73bc8250f8539d617986a48f3f0e5c37ac79f0dea1bce37980028ec3004c0d947058e0a1d82739ce630f81395e0018e5703651f263ee87c89ce31fdc3e34e6f85e61a8a736c46f049e39ae3e487dd0efd39a63bc875990461d62733c26304991c5e41187168efb1fdc3be4e6590261bea731c8230f3d3986171824e9cbf013405e80a89cbb09ec3254e5b836239660018e578eb2208c3794e55809a001a729c8250f553946266847c8897112c11685bd0c05) (q (ReplayFast.packedGroup 6 0x1fac3c085c7039206ec1309062987333241c3846f08da32ec23f842f073e319c1ed8fb31871418e83d824a8edf0e1c37886ed0bc617842088c5503f23bac106838306f60b7410580450b6a07dc311876d0ede327c3f5877d0b8e09340e490629e3b1bc43768f1c9f2f1bc437685ad0b4a10542f04cbb9f2e32ea851d0a30c0142be7f583aaa15b19dc32a50ab808e1bfa854c8290f31413682685c69f8701047e150a780823eca852cebb0d91428e3ff883ca1431cec084509f999a32ec1de8ca89dd73bac66a509d8be21b8284dc2cf0d21426611a8ee30191425e0b3831d01b142562a6831702cd424e0519090a0eb188c83a50918696062a847c6210a3a11ea846c7ab074d422e33b85c2a11302b40539087846a0332842c4ad0755420e7ca824aa103060410a80aca0ff20a43c9507d896211aa83dc28d038941e60ec81c4a0ef11fc23c507584f20972839c51d205541c62bd818aa0df075c0e1506d8526093a835c38b1dc541a61c58efaa0cf0c6c118838498b3316462b83849d4f085c75350658cee171a323c6150c8e1a9a31bc4890c6d3f6e26c80f884e7188c1398fdaa0c709840dd5023a04606ea830c5fd0b89417e0858036a0bb0efc684505b895a0ea282cc4550761415e0ec81c29d7b3af43645055848602a2829c50908d94146254846aa09f11ac826c3b709520eca825c4a90cb541263be86fca08f109480b50458d4e1a8c1a48f76a087078c7fd50418a5a0e5a81fc2cf0d1d0f7621283dd076140f631084789e3f3c7c1c9503ba0261d7a81cc3db076540de24a8ed8a06b125c76c503385b21a3a818c45f09fa0fc2817c5110a2e16c2816c49508f140ae310847ca05302fc03c4fad809e055c766814301aa036c17482ef03323eb2813c6f5072540960f0829f0389408e130824aa0431b1432d501f842640760ee81c282bf050c0cd815f0b61406e1499004a0330f6c76c501787aa0ec280ac3d90761404e00586fea0231cbc077500f8eaa0da27aacf55102d40363118e82a0170f641d950099db20e7427a85490b61401e16e8140a00b098c1255003876e11fc76c5001877a0ea27ffc6590caa1b8c19a8f7b9ef61b227fec0bd00713fee085803a9ff30f1c1d44fdd9fba0e7a7fbc28d1feb07240e24ff3879a34127f8c1d7036d3fbe33b86349d433f4c7504fed873a0e841db847f07523fae73c846a9fd30a2475180d90c9a141c3484fe781d63f9639986fc9fc7003437f4fe18dfe1dfc1254fdf82f602927eec47f08d53f6e173825c9fb3071c0e181811faf0b2c1594fd385d23f4a750c6150d521a9c36a86bb070909fe13f8ea09fab11740654fd385de0e127e8c50701b13f3e14181bc9f9b1a542da4fcb8da617ca7e4c2131f8f074c0e14fc58c6a1f943bc440f881e0e827e1c0af00c53f06130824c9f7f11fc7dec2610c993eee1df83a89b0b12b42588d849f73073400581ae9f6f12a420b8ef29f6b08640e146b98c2a1ae43534fb3815e002437d871b00c53ec61258faf9cd206ca7d6c2d307093eae31182a504bd3ea61528f049f4f013c74d4fa5870e3b9a7d1c48908d53e8608580d49ef71f9c41f4f6782ae01fa7b0c62305e209727aac7c908d53cee37b8f0d9ca60ea277ac46b1ce60e5a76dc62f04993b360278fa09d670e247714ea98d8a1952746c601106f1ffc3f0482b8cb611bc36285090d510b1611682c4904b064c7664823889a3dea40ec1951e75204e3728f0c8e7f1b9c39f480989de3d52403c0511db520060c98e8c8fef06547b047ef8dca3d9a315c6e70c55088e37482228fd31bbc77a47b585a23aa23cec6ef1d6519f6373867c8cf71b9c33d41538326054a0a8c19302a11b2637186c88d8f1b8c36346798dce19e2357c6e50d5d02ee0cb80ba816f065c05b45ff8dd217fa084c195021104160ca8104820706540814107832a041a35ac6e50d691ab637286ac8d671b9435946018dd218023bbc79d0eed1e3e3f487b48eab1fa43aa40038f1e000a3c0c78f0f011cd63c787348f7b20043de47b990021ee23bac8010ee91f5640e87d48f9f20743e7478b903a1e2a3edc82b0fb51f6641b87d88fdb1fdc40447478fee1d1a38dc8130e351fae41287ee8e2b209438a47e59046201a3f1c8230fd916563f585948fc31f942ca47df8fc616523ccc7e10b291e5e3ef859486d31e641b447038f2e0da2001c70300051bde37b80029ef30e1c72a4175832205d20bbc19102ed02e60cb80b882f306440bc4f718ada3dc27bbc6eb1eed3dae3768f6a9d731bbc75c4f6d833e3de27b1c19f1ed93d761858f5c9ea3065c7a84f238a663d8a788c6e91e213b9627e8ee4826f066c09b4ef783323bda76fc4591dbd3aae1688eaa819b067c06640cb833e032a1cec387073903260cf80c882cf066c0b3418d833206320c4c19903111846378861088f30e2c23c4477871611da225c6e908950e6e1c3839a87670e241d943b187120ec223dc38b08f511f61c5847c8d271bbc34946e18dd61b82348c6ef0d211a3e377868e8d1b1bbc346468b8dde1a2a0c3c199030d062e0cc818a8dbf1bac36f46dd8dd61b72361c6ed0d850fde0cf83f69d9f0e1c7914ec986423b223b3c81d0ecd1e6e1b485951d9e1e6a7d0c157028d1e463c883689f3f0da43ce879a9f3b05ec05343b587120ed27bec17b1e050ed621783b4887b) (ReplayFast.packedGroup 6 0xac46fa51518766114c779514f82d6039a8a6c3230462082a8a5c61b0d51452630a86b70d4d451e3f5875aa28b081c89384111ed717947b585e89e170e2c7855143892e0e828a0c4891fdd436619e81bd21b206ea89bc3d71db11d4e2d3859f0ea61194290851f02ea067c0cd803f00f200fc0cd81990282081c16e82f1193644dc64446f98df21f0a89fc6cd0be544f60cf819d006d44ee0cc819d056203da89cc04918c944de0cf819b033a00fc03c81f91f5e09840694faf80023ebc12647538ea605d48358cc6958f06640ce8ac68ea7012c63e47498cfe192a0bac04518a505460a881750ea61d223a5c1050e763d0a1a8c35106a61d2c7a341778ad20cec0bb513586221ad2899c61904b544c623f826101ad44be31182e70d45027622b809ca25b0b4416481c4a2570c6c18f85e8a2530f3433b839519ba171a893c2070379449613c81ba993f15042b58c9ea2470bec17282b2a2430f941d84937926e037c487511f859206ea88ec03b006a13dc2308384a237001411f8233015144661c485eb08aa10ca7a0c5b30c92193418f82d105f5138e16384f3020e3d0405c44df89c6166426f511789ee136288ac38908a610d2889c57d031939ce27e84f5076507fe10281ff05f5080e0fe820305f510b623584279ce60e521cfc427085a0e7c1c283d7076533763d287f2873f0e241d68cdd073a15241cf5059a1d64164308476590521d92888c237217e43ac1d8510f82160aca886c2ab038d442e257846aa213055c0a0510783ae415c0dd87b7220b07141a282c906e5440e16681c4a2030d3c2be818aa1ff11fc06c4ccd9fe20b2466650fd83b243ee16781c4813b08d404e80c8a1f315e487bc3490db9337666e8573073e13d41c250f587623bcc670c56b19c143ce2bb9090a1e342a435a50ef88da33547f750ed815e00a2875c45f0c2143a60eb90e89beb08640e34def9bea0efc6f750e983720c6c0dd50e78cde19cc27c8692a13b15e484e50e585ae03da871c677217a171a870c3bd0729437e0f181c2a1bb20543f84ce189ee338286dd0672135436616590d2a1af0d1c07a8577031943561a3857b086e10e40c6845301ea0eca869c239062a0bea868c1d90bad432e0cf819d21951bbe0cc819d0ddd432e0eb80349d3b066c0ce8e9c872f432c1cb50cf8f9611aa866c0490005432e739846ca1930bd40a050c78336067406a50c5833e067401a50c38c4a11e27b5c31f0bb23dac1d050c18bc6179418f854f0d8542fe22a85ef046e184285ec7b10fe542ee2f485e32173116c30850b780121bda85ac577030d1c6607783ab0e6a1eca031c06300521c5438c50b38c460972858c3410ae204f40c44f5780263d5a84fc62304b541ee81f90678cc216d2817c667207d402627c86908f3b0b643ce4fdd89d604127e9c53f1f6f20a4359422984521802055c0ab015215dc07a834700a206227d9c24301993eb627b850501f53e760b180d29f2f135c779474b8e9604127b7c5070d253d9e08983e9006d3d96208839c9eb3181c7a2834d0be53d1630385f69e7f124c06d80d505a63a5a790c6070bc91c7638e872f01223edc0774f1f83c23bae15081c486e70dcc8334ee986e63eb2750c3731d4139fe1b9900882bf0dcc0af4e7586e640ba674c3731fa533861b98f6e99bb0dcc7b247b586e61ed22d8c3731dd10e161b985b085f70dcc1c242f985f20dac17d470f8e1e2b12528c11d14a133563e4880a8fbb004c3ee8394999b075c0e24cc986761b2265dca0b01be25ba500ca0101c22592654ca59156a046c5ed4a838a3a050a53cc9ff1506048453c4c9f88e21482633c70b0e9d29a63f588110b8e3fdc32c476f8f9211b23abc0511f391c3e5f7811b14d11bc6266847c8ddf0a9407b46ed80260e4a375c489072916b63be824a8b4b013c7b3459d82ae036a1c1caa7152a038c4c0437b8ca23a3a1b9c757199a0e0c1db86f10dda1bac2d685a519d21bbc67083730d461c3c35285b30c2a188c31085090bc2178c66e8c9f199232ec33b846f0f861f0466a88110fca39fc7c8876f1e3e319c20a82471db211fc31a437399d21bb437585a50b3a0dcc64f862305e239d21b9c2dd19d21bc4376837b06e609141798ca90b6618842f085e319aa39fc3b78c67997639fc0fc8cc907060edc775820d0b5a16942178c67009207dc78f8771082a1f247ee4cbb8dde0e0c1db84a9076632ea654ce830eae0e0c84f8eb31f2d1bbe6748f590dde32a278fc757070610440278ed7213d3c7600983968f6f075c0dc476f8b5a16742198f3f08691d5e1c183b70f6d0e0e1c1876f0eae0dec37886ed0bc617842088f2104151d5e3ab8ccc9cdf004c78f47578eae39bc3778f5919d11bbe12286ef0dda1bac1bd837305ba0bd4179861b0d4219b433785090a3a12a41468e6d199139be3ab8ca99e8a327a645c4b11f2131563c08e668eaf1d5c3b7cce90ede39bc6644c3988fe3fba3b7cca90dda1bac2d2859d08ca3e5c78e8c8b002630e43d387050f021dbc64f86230d461a8417885208edf1bb4375876f05ba07bc35181b30c2a098c66e4c398de21bb47c383928edf1bbc376824d1cce098466e86150c951d5e67486eb0dda33841c386f10bc617842088ee719ba19dc3b786a30c46327c31087570a1231541fe81f907060dec022820b19aa39fc61c87c30f96))) (q (q (ReplayFast.packedGroup 6 0x6744e5833314ce13cc37383090232067c4a581991552466c0c7819b044e08845918b57035a17742f6870f17b6294c29f86b5089215a485444038dce204c33e8bef1042176c7cf822716450cce1a883090232067c4a5819d1396466c2d5837f031e0ccc2018c290d2616dc7448beb0fd2172456f803d003a3102201d19b06660d441848119033e252c0ce89cb03322aa446b818f0336452436e8a530dc6100c5f5822f02e63e7c2c384ef10662f8435a864117dd100e46b914917d90d461848119033e252c0ce89cb03322aa446b919b031e066c1b282bb058e0b0451d8a6716ee45ec529856906a2190c322870f17c214fc27786b50e1a20c402c805b0fce2c8c654844f0bba2faa1a8c19d13960b1c53382bb1476235c2d5907a861306744e588d70b5618a418482bb058e28ec83d8a668613067c4a584031646089c08c819d1396466c0c783090b1a161c2798f5f14ce1d44199836886130de42d3862906122fbc361819f1296100c591819d1396235c8cd85ab0332066c4118bd506a214f429c8ca917c20e64253874d8c4216d21a8c19f129606744e584031646208c5ea8059044e18a408c81991552466c2d5818f1ebe3cc43a68751003a1cec56f81050f3a05b453386e706d10c260cf894b08062c8c02c8227033a272c0cc8aa9233614fc1848a6709e60b1c400816d06a10c26314819f1296100c591822706122fac3728119033a272c8cd85ab06fe063c34983330fd2172456f8bd5058646141b444038c5204640cf894b033a272c0cc8aa9233616ac1bf81ad0e1e1b9429f814d06c208ac1178adf17d61fa42ee8a6717b613cc224805b1e8e20943a6816f0e7604120a6c1ad0e1e14fc0cf894b06122fac2ee8bdb0892016c0a684028c7f17bc21c4403833e252c0d6870f06122fac2ee8bdb02321d3c0aa43098a7e1b9408c819f129606744e581991552235c8cd85ab06fe063c0cd874b089e299c34983330b6e3c4440188050ffe1cac7cf919d05762b7c51d879d22f62f5452984f10ad21f820d6c119033e252c2ed85df17d62f6c02d853d035a1d3c7a341ad833e252c227814d8f72100a08cd19b03322aa408c819f129606744e588d706f2169c1ad835d061a0534184831116462ddc5f785db17d618fc00e81ad15be18a47558e990d8518fe0cf894b089e06744e585ab01763c6c39584ef09e6200c5f08a670c0616dc8ad41ad96462ddc0cf894b033a272c46b801d002e2b7c37f81b50ebe06b42da863f1925468e35a844921513a26117844f1d1146860cd819f1242292c8cd8227045e28942ed8a64906f113c41b8f108e0f112402d87070f312b068cd919f229218a40cc819b033a21e436e8a5322ea06640cd8a0306761574176853115821ab28cfd1490c52466c0cc819b0242049c43786dd14a6156c1978a7514260c143578ac1a14a209a53ac19d033645d2532c1990336299408d8ac0929f466c2d5837f0d2226240cf819d0b96172401e8a75188a0074011894e94eb06640cd8a1b023629d25f6ca6b17d9467600e82c3017605347cf4bed8b560dfc348819f129606744e585cb0b922b7c01e801d18891b762cf837114d61b72533d19b14ce2fb2387d19b0332066c3874a95865e3a3a533c1990336299a51dd19b0332066c5d78a95023a28ea8cdc1990336051463e4a698cee29a28ccc4ad1fd9465e3538fcd0d5146562f086950be5464e30385b523221a542f051918c0e17d28c7c22f0c013a36117844f1d19319e63380baa31b14c4287518b8cfe174a791c7511e45428685087dea2e31b848b886dea30f066c0cc886f033a256c27584f3141645745084f518e8204222dcc199075a2a7c2dc8cca999315a4664417382e6113c117879b06d2053c39586051ea205ac0824173845e05ca3a5c22f09e60b1c188918702e705cc0b7874aa31318140825187862214fc227822f09e60b1c3cd816d10390cce46b81991552066c19d833314a645ec5d751858c0a13c48bb51838a7e1ad28c0c5ab03320b0c1608a75152619143ce51798b560dfc0cc884110663a3c328868f0c5219048bc515d8b56167c1bf83710cc64574347517fa2f6294a8bec1990236067c49c83030b560dfc7b48691207e2abc56285b70c521ad441787ff1e2145ee2d5859f06e219948ae903ea2f31ad45625177803e04228bac6430c82035a8b9c01507f145c630d86a6a2df191452f516d8fbe12de3ea84b6a2d7067c0cc892f045e2aaa807c19903362ab408e8a4e85db06640cd82ec9dc3067c0cc892f089e111455585eb15452b0e0cc819b033a259c08e898094cf299c08d8ac2955f046c29f8ac4931306640cd819d1312046c4b84a5181be0aec807817885db29445574259854e187c12d861f054e1b3412c866f1e0a3a4c16a8ee122d61a84176856b0b6a0e2c29081c70b4e084c17d4ee18d9a0a9c30f866f0c860714153861f0d9a19bc74984f90d2645ac17682591bea1fa40ee85b50be60bec77083890b5e10d28b5c2a722d3187c12f425985ce44bc18f82588d73150c35c516785ca09728b2c1fb035d458e0c981970322244c0178a04a2c315ac26d4ca1832a064425780e88e87064c0cb819103de07ac09587430119325665082631929457e2a38166a2bb3b9c36e40f581ea15dc0c4515b85aa19143495159847603328abc047000545560258002a2a7) (ReplayFast.packedGroup 6 0x28fa0a6c0b7010a4684387819b033e24841138a252336292c1178a650bba296429d835d1f6e1ce208cc16b02e202ce79e81068163066c0cf89210456286c1108a33044e28940ce897106fe16bc1c08015003e02cc0588a550b9a079c30882070432311a042c199033602dc506819d12e2067c4908a4b2336053c08c808302d602140438a3314b60b7c0aa835b05fe28e40a68a6709e604140cd80b70232020c0cc8a0d033e24840428a33010e296c16f8a4b2336294c0b8832d214a1cda0aac1990336466c05b814f0232020c506819f12420214519808714b60b7c52986e302e205ac525832d033a25c42d5837f031e05cc1848a6702aa1e447a18ebb0e763a3c083865109de1a3c3208a5e861313cc163879485bf0e041b885f1043505ce0cd80b7033228340cf89210232466c0b8814f14960cb40ce8971110a063c00e801f143629540b98a670dce0b1c3c88ebb06121b242c64119833602dc525919b05be06740cd80b712e2053c0cf89210232007450d801f14aa05cc53382c70dce292c0cc8a0d065a22140c783690f221d5475d83091f9a066c05b8a4b03322834196819d12e2466c1bf818f06e2294c8a586a90ad2188c0bc8a5101ba0acc51f4309833602dc5258199141a0cb4442919b06f2169c36186dd14a615a43644173833a066c2d591750f3904660a78119033602dc5258199141a0cb40cf89210b560dfc0c780b90e5605cc1848a670d1e05547b49149147230ac17f83688613066c0cf80b71242046405c872b14960664506832d033a25c42d5859f06fe063c1b886e7058e138c1b480dd01be038417f8a3f14c228e415984dd04a639920b9c19b033e02dc490811901721c8c75d872b14960664506832d033a25c48cd865102e6299c27180df01c205bc51f8a611d1e19ac5294173829e066c05b8a4b033228341968885031e05540b9836905fe28e40a6865d0b6905ce0cd80b7110a466c0cc86e30b1a30aa0aac19d033602dc4b8888505760b0451f8a3922f605320a7c119033602dc525919b03322834091832d033e2484387814f0afe14ec29b8ca914be055452986a502e60d4405c872306123aec1bd4351833a066c4b8819f1242007c00b8a55204e0cce1cc8cb28613066c05b8a4b0e1e0c143728199141a0cb40ce89710b560dfc0c787250e5620a41b486af058e18a43478a6682e706640cd80b7141a067c490838106e2020c0428a33043602dc0cd8199141a067c490808714b60214519919b02aa294c08c8a4b0bde33248518a6482ab066c0cc80b7141a067c49088850b3e0dc40aa8a5b02e6021451985f1213a1b7c30d919682e702dc0cd815514b61c3c0a7853714be06648cd853b195215fc52583050dca0464506832d033a25c40cf8921110a063c5288a3f22f6299c163870306d21c2c3aa80b902f2005400f80e114aa29841d68ee482ab066c05b870f029e14dc52f8199233614ec654857f14960c143728119141a0cb40ce8971033e2484442818f010e294451f917b14ce0b1c381870b0f7a02e400a801f14aa3b941d1841e829f1c3c0cd80b714960c14372811903322834196819d12e222148cd85ab06fe063c3598827106220cc75d8f9f05760b1c1608a3f14ce28e48bd8a530ad23a3c3f3865109de45bc3474119833602dc5258199141a0cb40ce8971033e2484442919b0b56063c2c885890892113c6548a650bba17643878a290d6620cc7cf82c305760b1c50d8a3f14ce172c86d40b7a33602dc0a7815505c204620aac19f0332466c05b811b1272066c37486e514ca2b142ec85db156a020402d8c24829f067c0cc919b016e046c49c822f14ca066c1138a790bba2ad42ed8aaf0e1e0c0c3f788310ea2055208cc199233602dc08d889d060626240c7819b023216042c384eb09de13cc2788abd1572299c559915d2302294c7cf9178823306648cd80b7023622744c4819b02320aec16382c11536299c549917b14a605343878aaf0d4a1fbc41888271d76053c2b08abd0cce253c8be8a64829f067c0cc919b016e046c49c818f0fce113c7478a650ca2253a0a6c5ab06f2169c7b4864322961b0a08cc19f0332466c05b811b12720c0c4c485ab031e066c2d787031f3e1e4c1b487ff10663a2c3029185156604640a6879b155e14f429c8ca902122ae42ec8015073229941fd85b71d1105368cd80b7060615fc3008a65029a067c0cc919b016e046c49c819b0bb63d7c53c414d8d661c3a08cc19f0332466c05b811b12720c0c0cd8449089e32a453285d91fa61c3a05bd19b033e06640c7819b033a235c55489cb1296046418483510666299c37384f3029a452436e8a53067605cc5f584030b6e02dc5ef90bf16ae088404287030eea083a05bc18f23360664554819f129606744e5833314ce1b9c27983510232066c0a688d722921b74529833b02e62fac2b48309088a021c05b82271646176c387853f21e102de381879b0e16053c05b414d833a272c1998a6709e61b9c1a88119033e252c0cc8aa911ae466c0c7819b06f2169c0a68beb0e9605cc5f7833b0d8616367e68a52829b066455488d72336167c0cd8371029a0cec19b8a5316ae17b40d6c6df1d5a1b820a6c19d13960ccc53384f30dce0d441848119033e252c0c7819b0b5e0e0420185b70c2206b47cf814d10662c8c02c8c5d010217648c1870e835b)) (q (ReplayFast.packedGroup 6 0x33c2044c19b010a466c044811d024a2b0c1bc85a7029e14c4297852d0a160bb452386c3035a466c0428089023a066c0cf891901762934227822f01622b0c16384f302e605ac083873d0ffe18020d6c19b148621e40cf8919003e005c52090270b6a0e643108cac82e7067c0cd8919089e08bc78c414f833e066c042919b0112047448c80bb149a15740588ac309e61b9c0a74103833602148cd811d033e246409280b115860b1c00b81bf0dfe28ec3bf80df049a0a5205dc19b010a466c044811d0aba02c456184f30dce063c0d681731432040c2ca87e10fce1cb43a087b910620b0c50e80bb0456290a161c1ad033e066c48c8ac3058e13cc1bf83810bb60bb43158a37036a042400a801f03ce173452040bb833e066c48c85ab0b5e089c02e80bb080a005400f838d148217341fd422b835a066c2ee85d914521acc1764103810a466c044811d033605cc50c819f123202c456182c70dce06642248445089a290c5228a410bba173450e8103044e294c19d80b682e7466c04280b115860b1c27986e7023a066c0cf8919031e2b0c2ae81ad02e6112452185d905da1774514801d045602dc359816d105a1cec08341ad833614c429782ed0bb2290a0b9c01d0456046608c85950e5a02e205bc19f033624640c785890892290c2ee85d914520bb47cf88330d650226058919b010a2b0c16384f3033e06640cd892f140614cc0448a71003a02dc0b98449089e2a8455581558bba29e418680591e6102de0cc808914e202c4042919b158606640cf892f003a066c501853311260b1c27983790b4e3d4441980b681130664449819f125e466c0cd85af070202248b58227044229e454385dd154211240b981550bda1842044c0850332066c5018533033e24bc058919b15860b1c27986e7031e0224529855b01fa2a7c0b881730892113c2228aa115562a8c2ee85d9217e29e41768a87061a1acc19c907e82e7466c04281990336294c2ad8a030a6602c456184f30dce16ac2cf837f031e0de42d38371033a1f9c41887ef05da1b0c8a586a90c46188440e80dd056613741c141718332067c497818f0b6e17340b840fd803e11348504089810a06640cd8a030a66224c0cf892f0162466c56182c709e61b9c0c780fd011216dc0aa8171906e2aaa0aac59f06e2181c0d640898332067c49785ab031e16bc1c0814f155618440818ee10bda2a8c3cb8595150e1eec3a08f510112108c8bb801507460fe454f414f831e3a3207ec1992336021456180b10b0615642ab8aa3154e03f40818aab0332067c49782c709e616ac2d785b9231e200c40291851ea245cc54f41038b5e0e042f5861081fb06642ab8aa70b06224c2cf83710b6e03f43018aab0c0e1b8433485b481fb06640cd8a030a66224c1bc85a70ff620a405bc7ef05da3f3436140b1810a466c2d5837f033e06640c7819b033a02c408e8533024224bc4c08893155a03f4081879d0d261fa454f85b7016e2aac27886e91e22200c8c287e70576156c8bf8a3a820702148cd80b1023a06640908aad112614cc0cd862922921b7453a8a5305da156c18886b5104e3aec08183550d91040e31480b123360214090811d03322ab453a82ed062214cc35a882f0ffe209c75d819b2292224c36e8a530ab603f40cf892f0b560dfc08183531d1e194434885b70b9602dc3018aaa820718a4058919b010a048408e8199155a29d417683110a661ad441880fd0332224c0ce8981033e24bc2d5837f230a2a7c2e7814c81fb02148cd80b1023a0664090819d1302067c4978a71003a03f48a490c5188903f68cd8085016204840ce8199023a2ab444985ab06fe1a3c2da86610cbe186c1c180fd18e902de227844d1556172454f40b1810a466c2d5837f033e066c0a78ac1016e1a4c0588155158624640818171089e113452685c9148105c60cf819b1232286400e822b02e202e2081c19f0336246450c801d05860664501837f0b561a4c2db808302d6021c5228173149a3c444018605020505ce2cf819f0b5e06742e48607007a10ec61884d7076505c60cf819b1232286400e822b05860dfc2d586930b6e1c9c395873b1006180c52685c9148213c4084415586fe16ac0428ac10d2616dc05b86512336067c0cc819b033a049c489886f12b605544fe801d02e2283c2e48607007a30fa0b8c199033a066c8cd8085024e256c0cf8913003a3c443fc88031d7605c48c38a9514a505c630282c3021102c68cd8085029e0dfc2d58ac10d2616dc0cc819b01621e740b9812710de05c20b9c19f0332063c0cd8ac31232280c5268a41024a1574374822f089e3c44278801f10061cac3c787e701760f4c297852d00221e7a0b8c37f0b56021456086930b6e466c0cf8199031e066c0ce8129024e244c4ad8a0f140a1ba4117844f1e2213c400f88030ffe1cac3c780bb07a6004400187a702aa1f84297904082ab02148cd81990336156c2ab8a5322ba282a0a7c1990336403c0938a10816f02142d5837f15821a3a058c0850b560dfc0cd80b1149e2b043f440b1810a466c2d5837f0332066c0938a11233e1fa2042d19b0b560dfc0cf819b016e22145258921010a08ac1178a1b14ca02c453387e90b9605365358690816302dc042919b0336292c0cf8921045e2994058822b143608845198361033228340ce897109e6053408380df037e) (ReplayFast.packedGroup 6 0x3aa509c59501d203bc3a08a1294370a840e34a1981d203bc509c2bb0211283603980d6940b12bc73d88209407070c0e382cb03cd272e01b8035076e072473741238f8639b4397812301dd26261498f2e929f0ac40e245878562161a4a5c7cb08d9208e1df848910450e9e1df83a69233165c2d18432913b08d417d4893895e0eaa37cc4af0df2442a0b8c6f502e120de3e3910a90470e547898821895e0ea240ec29b038d206e2cb85a109b5204e20983849003042c79390f301ed1fee0ab80d48ff3169c2d584a7218d01fe03c8fd500fd1fbe145831d01a91fa627d84f701aa019401b47e18336067c03c4755863a0c6c3aa8377063a0c6c06580788cfb004c33e4427a21600341df84268f9b39ac23547b9877e1f7203ec40b018e01f23cec3bf204d1e5e1568793842e071a3bac3ed00711d5603f845d00f11d4619e82fa8e9f071c7eb81c28e97078c0e24743867a1caa39fc36b06ee0dd415981e703890436085810d01e607140e3823303cd1cf60e685328e5b0a7c87281c48e570cfc0e347278d9a1a82392c1df03891c8e02582e30e1f4124126470d86960632385c4250c1217da383c19d0336034a1f0c4bb07c20eca0aec15d05f516b60d885ad0eb91c0e104820105f51b763d386b18e0a1e0433446af84c619a233ec7591cc61f940d883950b7e18d2335c75f0efe19a60d881c920c5197e153825a8c5712ec1d9460387c2130c1d94501894e140406946019af212246b945ef84c61f722dcc0d90b23040401541ad877a06b22c6c7590ef2399a2c4c3e50765161e25483528b03012c17190491ccd15fe1718e668af30ff478e455d895e45548674533801a44a2031c00900c514a63718ebe8a4f1ba441b44f180961d0a271c33d2245057e027815e858b1b9c162443b832a1cfa20fc61720591016007916488070b2c88f43ad80123f0a1c1c041216d0dee1608fdc86c31b9435840b58c8602d2058c2d901610d7629f913486ab129476c43538c363a4a1a8c2d90fd103d61a380f4866713fc8ad432d8af24462186c34f22250c26865910685db140c3ce42e185b63dba16fc4f9205d0b0e2318fb28457189412f41ad891205ce82d84ad1fd505c600683cd0729055622b80c8829f0e242da41218c0e174a08fc5290b2e149a08ec36f0415046610981c6820712d41d440fd8562071a05dc61f0552096a05ac31f05aa1b0c2d08692816313fc3f4408986321a743614085840e06e200ec59f0332066c1b8919b010a00740908127016a294c044857f0b06156450480b114260c14359882f0ffe45c40cd819f0332244c2f5918f141d02c60cc819b233602d45298085003a049c090886f1f9a0de42d386dd0d8502268cd801d05c206640cd919b0162021400e8121033a049c4ad84f3033e244c37380bb100a03f453c8301044e02242c485310a5e284c50385d90c02283a044c8330332063c0cd85950d66022450940fd8336067c0cc8913031e03f42ca8449089e281c2ee8a0e81fb06640cd8102817702c48cd8085003a04840cc819d0336049c4ad82c7033e244c373818f01fa29e405d81038a6214bc50985df140d02ee8cd819b0332021400e8127031e02c43738121033e244c0ce895b058e03f453c84f30176284c2ed8e8d141d03f618082271f3d02ee058919b010a00740908199033a066c093895b058e13cc0cf89130dce063c18286b31f3e20c411782270fce283c53c84490bba281a05ac0b12336021400e8121033206740cd812712b60b1c279819f12261b9c0c7855b065e02d45098531060a1acc41888330fce3e7c224844f044e281c50785dd14f102d600e832f010a156c058919b024206640ce819b024e256c163819f12261b9c0c780b50a5e281c2ec85df141e29e411783011d7902d68cd8085003a04840938089065e156c0588199033a066c4ad84f30dce063c7bd40898336067c0cc89130892113c50385d9141d007605886e7010a466c0cf8199031e066c56184f3058e02248a480b5023a14cc49788930dba294c2ad80fd010a06640cd919b0112452405a811d11261b74529855b033e24bc29980b1158613cc373818f0e0e02148cd80b5023a06640cd80892292224c36e8a530ab6067c497811f0a6618a40588ac3058e13cc3738aa1003a05540cc819f125e063c555844f214102de3e68738803b06645508a9f033e24bc27986e70b5616bc00a801d002e29c437f902702e202ec1fd881b07321f342478aa4816b02248a4919b010a2b0c0cf8199033624645018125016e007c00b8a41016a14bc2968a43204e0ccc52340b5810a466c0cc819b1406067c48c8ac3016e005c09286ff003e0074044914910f21b74529833b0aba18a405882c709e61b9c0c780b50176207c41087e71f3e11242278a43149a17742ec8a2881771fcc16384f30dce063c33e8e8d0b8902d60cd819f1232466c0428ac3016e007450c8199140602248a488790dba294c19d855d016213cc373818f045e089c11080b5149a287451587970fce176c3c4883105da18ac08140b78332066c8cd8089229221e436e8a53010a280c2ae819f123218a40588ac3058e13cc373818f0176053c52680b706ba089c50e85dd0bb6290c8d182ec816f066c0c78ac3033e24640cc8a030aba053c526833b016e04620a7c22f089e046205dd19b01124524042850b1eb6)))) (q (q (ReplayFast.packedGroup 6 0x3e643db838d022e00441c480071f6633c47de816b0e3a449c1448d31188a30c238ec1d720de0714106828d0e393ef67498d009f67014c27b8d5c8f6f332c3db8d2c9f331c0400987cd1f663e646ee4fb39a5237827ccc70100261f341c483091bb231146ef8f2f9d5a3782678c3891ca91f36380800d19e21f3468f8e9383ae02123e6c7cd0e0133c638080131b9d1f360088d548e031f343808d291e5e012c7498cf09e8f34a47204f2f8e022ace30d814e8e031c046be8309071a13dc722414b82962aca755c5990a41286e18a82f28f9b286c1848e211c52389c2588293188a389430a82e30f9a11fc7d94a9b8bb61a8a50dca1b008e1bf43be811701ba09142328e290c360b8c54d824f1c46142414686cd0d521a84339866f063213e417984db042e39ee2b985fa96af1adc3504aab96ae19a250dcd7100960b8c7148a1b1b9e388c10c8df520de0a3468f8eab049d286e30d804b1eae32dc1848e21022e11945558e250d6e388c10c8fb50d9a286c2fd86a30d4210c486985211ba3150c2f44d298c2a053a376c3b70dd92fbe1e681cd21d90c261848bef002600346948d0f03b23742694cbef06121d2c14682e31a52093a730c1d901092fbe184812317de012c2ae82e30dfe11fc244877f1c8e093473d8e4a97df0c245f783091cc2012c41b84891a4a34c2730c74b051a012c37f877f1cc139ee1308dd38c2a39ea6e8c1bb04c20b8c1268d299e5e1dfa5f7c6130096157417186ff08fe1dfc7e08bee9a4b0efc3d54ac384c2040406c430981ba11945618fbd002600341848aaf1a4a3f5c8164d259a22310c5f543099f7a00340098ac31ba634a418486151f323d1c68643099a4a0c248078dd09ba7374c1848d269faf0e247738d349f7b3ef47eb502da01e34c27ebcfd707122b0c8168ee71c952abe890858907ca078c2b985d709f21372380c04702d6455c37f86fd150e1dfc399847f05c62a6c3808aaf049940b67eb8ac319e345546788e46a02312240018a869f33037412281e303861d2c1a282b3225a1a24326847f1f313f5e7de8fd69a4b3494807c4891f313f5e7138ac39fae186c0a78ac29fef00fc0034ac3996e2b0c5f58dce95873f5c06e84651586389435b8ff708fe3c627fbc67f0c361adc78c874904c23fac146866f0ce21b3c27a84da9fd7004c1258fb10efe07e43d285790bd13f5e7228e2907123f5c7eeca6b1c913f5e2448fd70efe0b8c1278e67051a41e46f04fd78f9211ac2548589076a34d46be80471fc51c2e89083e503c61c2a694cdd5061234a23a4c6130e913f5635b85e88ba3181c2e84fd3877a381a7e6c4ad02513f0e35b85e29583122456090ce94530ef40b9442d86de0bca094c0130859049e14681c0824b12bc149812307223cbc50288210efe1ebc8368733024e03ba091c4af05263a4c0918129024a28a48364123895e048c2374f15877a3c545304fb38d6e3eca7dec04b1d253ece327864904c219d41258f2d9e5a19627ccc2e30f993e3623f864e9edf19d42eb4f69837606f40ea82029eaf0ab410a81c69eab06440ca80e69ea312b42354f4785123cc60ec81ba9e5f1ec43e488210722442a525c01114953c66309867f0c913c4e35b85e09dcb01046a3470b8386027401c44f7885e0ed410c8a9f076213dc38583fa9dc318642da4ebf8c0e1752755cfe30efd3a561a786e09d2712c414986fd1e021ccc3be80ef024e41b2746c29309623caa745d04920d928ae5158bdb8c0e2f6a744c01309122b045434bdf8d6e2f7c8a44e7b8d6e193a299c4890a6539e6290801c9cd707640dc4e69808a34e269fc0471ae504b60b5812c99e312245434a75891229d2659c5750dbd32b6023816b188f311c37e4ca99d2e035a54dc04702d62a6c37e4c938dc63dea63ac741108128de0088a3698bb19d47de4c478e6603ba622c489152930fe0068170986334cc615cead1a691f3625887cd20d930a686587b6984b184c5f7c67f0c992fb633f866c8f6f43a483781d70f6e07140dd8231068a44b417d4beba0ae07640dd910503712f86896837297bf1a841a186e097b710bc10c85f697ab0a140de4b778c9e192416a900896af09843274b238cea192a56fc1f91ead1c9614f87248e3b1c741274ac588fe0e52409c40b10252b0e009858095831c143c086ae8ddb0ff43764aab8912004c1318aaa95730b8c7cc44d189a22ad62158ef29567040406b4aa389122a8a557c2610296119c06b810101d12aae33e86f29553010c69c4aa7808a34fa552c0451a8d2a8e8668a86954302f403d4a2b876a10bc10c8df51f6a2a7c51580aa953f0ed421782191bea3ed4055803107612a6e3a3812c8e3b1c743bd4a9589620a4c7aa8f9095271f2440b43e387c60eca3e2c7c508d92a1e3e587a714e929e63d287c914eb413c1ca44c189820eca538c243048200e2533c2cf0d2509267fb824894cb03bc093824e94c30ef44104a5f877a28123d5c7ab1041296e00980111a8929667c6810294ab003c02281fb1cad294e2bd818894a30edc01d4a4f8912442a525c0430005291e4108e792215290e25784891fd6208251fc0351ec600ea51dce69049920160e8876b100928e624490e0946f010c37f47118e22209a047c047112605ac0474a33838e0b2c0e14a2b847e280a514d0110ef5023e74a808e944b1b342fa4a1d8202) (q (ReplayFast.packedGroup 6 0x25f43a282cb14a2260c7b18eed1e051d96190820a8e3f065c0c8819501da23fc11d823512f625f40f48981018606440ca80ed10be04d2076c0c3031e0b340ac876501d90f4e3a281c281db0d7c2c580cf0322065c49683d3127a034449a862f06c603b40d0871e81db033c0c88197125a0f4c49e80d1126a18bc42380c302b2055c3ec813501da24a411c820a8fb3162c1b1835f032e064449387d91252068c38fc71f0d691f6610585df8462070a1e9c0cf0186055c0cb8191111a1f6449483d3006606ec8a681c287a7065c0c8888d0fb224a40688935019e030c0ac81570b26163c00a893107a6075c0dd43d3841608f411c85df1276249c22589330b7a200c1c7878f07a51f660cb8191111a211c061813501db07e40cb80d1032224d4067892d108e042c0618195051a24bc0f481ed125606fc49381b7034631ac3ec8eed00a224e462f808d0e421ccc07684a908ce11dc646488d818605640c782cd0ecb1e143a2c345113908a622e8414839f08ec10541a9839e1d943594137871e32aa061c137018608a40c880cf0e8a1f64190823b00e200b40dd820a818704dc0ca81910186033c76540c3826e06a406180bd0fb1030e09b81a9045203443ec80c3005e0e440fc8191005a00bc0db839b0e622234447838f112e001a447c899000d223644a8006845304dc0c881951d9504de0d48195031e065c0c8804d026e08a447f80c1012a25f40f48981062e1d448174229835208a404a8785805a070a398cc4f03f6320a114c137035201340cb819104520c5c192831d127a06440cb892f03d224ac496836306be03440df8935124e18bc7ae81a30e3f20b4757826c8453163c2c5836306be065c0c88167019e03442a88553125a24d4499893d0c5e3d744168eaf0f9e09b424781a3071e249c0198930826f06a40268195032e064409b88ff12520c843c24137835201340c780c104520c84105813702ce100c2a985b105f60d243528ce2845306540c8897b005a08a21c8c551082a034476c4229832206544bd803f051a08a40858c70845306445368fcb045206e46434229832206544bd81a7019e29da0d4c191051a08a44bc8731005a00bc08580cf01a206dc1c8803f00ca06a453d8a7f0e3e0e6c53e838f189e31b4641800f1f951c7e22e8ca106ee03220d4c1910e3e07ec62481a914de06947e541a983523f2a38fc193032e064463b8c5f18d61c7c7aa439192f208a4398802d019e06dc068810b005e06441468745000e0e1c44c888d112a22440d18c7718d6320c02583911f951d1644780068e63065c0c88979125208a4166828d0216033c39881bf125607a449781db0b611cc60c88197125a24a40ca8193124e06dc0d18c7718be31ac025914f0e3f1cc438f87451d8202324bfc1a3191925e6114832112f21e1403587d9832e064442380068f0b162c1b1835f032e06448af8167019e034449c8553125a24d449e862f0fb224bc19e82f3048a1e1435a47d98c5e162c1b1835f0b0a1ad4413882d0fb23abc13582e3231908a60ca8197032223fc1148979864201c482485a302cd08a60cb8191032a23fc2c9836706c60d5c2c2818f002a25ec82b898103d225f40df8345046a086c4bc8ccd05f60c744bf81a3039e1d9c41d87fd0d9208a44c785ed131533360c8819512f60b2414d8ccd12fe068c63b82e318fd415e0c88195032e23fc42f833d062e0bcc128902f00ca001a824c0711ed941060f4897ca05f425406c4ca180e63282532c03505963f5a231c46314c940b60d18de09faf0c8417d82391fad403e11d823f036d3f9609883171d493f5e11d80349f973f947aa475185921d427e3c2111f8d3f0635b91490d4615bc2a08520853b0a74137825a9f7b085c8864fb381a603642a681669f3315042b78384825b011c0964f4fa1aa15ec84881c69e37187c15386729cef39dc0774e9382820d1c12f4a53814a294c0544c3185fe30c2670c4630c211e363c68840994315440b34c31857e1e42555c10b01f1299612180c89433185c23d47e984961dec72981028fc70d1411b82fa8f9b140c34547b788563f2a3d6c3c721191c762a084f50ad60e12380ceb10ba914a62948ed88c9b3f4432646e988be1782300c2c9059e192a294c3a119c211ea293c4890251110e0a08571028d10ee0ab807e86131584294428f89ea1fa2111c1970a4d08863728f4e824b110c11140eb81d62b0c1254091820243fa047c701095e024411083bd14c2291c5218a050f521eb43d787b3090a1204092850d0fc61c7c399877d149645545328001001a0a34147808f08fe11941848007087601343008a6b1af510ee6af8a6b1ac10c260e281c7185207240e98d01186e34c42e382150cea3d02110c09106120884006843b1d2634b221dc0111ab5088604887010612012c2ae86f708fe122438a8e3b051206ec3db80d903920efc2c841238512449a048c701095e02441de8a61148e290c50287a90f5a1ebc3d984850902049428687e30e3e1ccc3be8a4b14ca0a3414791550002004c006808f1ad637d46ed4091861202440098dd881231c041848dd9024638f4025855d0b021bfc23f8e3b0ebe1dfc71f86130d6e2aaa047cca1095e05ac04780e91432106421d873b0b821ba43ef408f895e05ac047809101d2088421d8f1b089e1702380c701001a1f34184800105c6) (ReplayFast.packedGroup 6 0x1940c981970322244c437808d012a001a04bc3a5084502360c8819300ca00c40cb8785122501c604b8006805f00c40328193032e064400a8071005e244c8b1802d08c627f450785bd06ce0d8c402844a805f01c4018806506ce0d8c1ab85850326065c00a834701e2063418681850b360234061802f1236249401989150d9207443b58840818700c40788347030a063486b857b1de6166c186807100ca064c061846301923db411a85f901ce03b443f8a2f1442001c0f48139148903b61d28cc081cf220c5118a31000e07a409c8a4881870edc046803101e20d1c0c690d70af63bcc0328193032e247c48e83a5197e078c01c408d806203c41a3818d21ae15ec77980650326065c046802d0066247c48e80ed1235023601880f1068e06140c681170ae2166c186807100ca162c1ab85850326065c046802f124a2484364883901831f6c287402f805e03247b6887b046a287c0038a2d03d204e4520408d806203c41a3818d0b3601c40328193032e023448a80c9046a030450b408d876e00c40788347030a06342cd807100ca064c0cb85bd011a118c01c408d9246221c0648f6d000e08d45138139146a07a45264071806201c4046834701e215ec0c6408d806201940c981970322244c4379163005a27f404685b70b7e284428390da811b064c03281910062065c489802d22c601c400a8193032227f42c9858f06ce0d8c0e887630ed21d9c75d878f0ffa0f441d18437032606444fe83570b0a112c50785eb01cd01c60188065032601c4061916300e2064c0c880650062065c04680c3141600b44fe80c5059a0d9c1b183570b0a00540aa81c303a20d14095821a82ab16dc2df8a110cce4022095c7630ece3aec3fe844b141e17b4073c6c91429030e1a380f121ae06144418ee2811b244c86b891e80e312a4779803100ca064c0c8807122c628241d28c610062065c03281910326244c01680c1009221bc146808d0e421ccc3a380c31dc60a9463c8c9705c604aa061c1950322039c63740c1841a070a038c4a91de600c416680650326063c0cb834701e206340c285711d9a3b8c422887f005e031443d8ce900e100c603280c1032606540c8895b21ae25bc0cb88fd10ba001c018895f0476019c0aa8f6312da0ebc0768968806306540c9806510ba06444ad80c1000e065c47e80c3006211844ae815d08c603241bb823512c207a44b38ef702723a942be857b04a217e44b1900f034632420aec193032a019442e80c11dc6318c2788c7a818706540c9806510ba06444ad80c121ae25bc0038969007606fc4b081e912ce3bdc2bd896d075e03b2060c193032a01940cb88fd0322256c049885d000d01c61d28cc480cb030c1a3806502ba0c740c782c905f607b40608403025e1d1411d81a900e20f4a201c18b0b2e059a0f6c07101860c740ca819703520d1c0c782c905f61cc47eb81ec835309447f2415d80e2162c1b3836306be06540cb801502ba177c192871f0352179c2ef831708051c7e2f385df062e057403880c3032a065c0df81ed0126200a2f3c5df062e0ddc0ae807100ca030c1a38195032e1c7c0df85e68e3f01c40328a3e8353241c48189011222068c0d4440382ba01c420180c28bcf07b4064859b031604bc40145df8186177c0ae807100ca0d1c0ca818f0bce3ecc17d812f0e3e1f6411a8731846600d22efc15d00e20194061837d059628fc2ef85e7826240ba2efc0350807026404983d3832a200a0f6c905120607a4485415d80e201940618347031e0c847eb837d0806082a038c0c3068e063c166807106420bec0ed85de80e3030c0ae812f031e01c40cb81ed1096001a0f6c0c300ca033c1a382cd01e205740988ff1025e063c038819707a60c9417d800703b63b5c1c3838b109a213c42480390e6207b40d183b7189632146468c6b00221eaa1e9c06501860574097800707230e1c2f185e90aa2116c20a415d831e030c0328071068e03c40cb81850312165c2b8857d02ce033c1908317064a1a940ae8ff1013e06fc0038849109a40b4425415d81860d1c07880650312165c0b3832506420ddc2bd857d0b36070c019839103c6179c2fd861080e303c41a3802d00e2061409ac099038501c601682cd02b20f4a032c0c3068e063c03282cd01e201c405e80c502ba0612038c0c300ca03c41a3807102ae0622038c0c300ca03c41668347031e065c2b8857b0aee055c06780d102c6061423b82fb1caa397c429911b10aa215c4268231037a119c424897f109501960ca819700ca02f40268843000d01960618347031e04d403880c500e6019417d83250bd10196061813500ca01c486b819505920b2c0db8847000e41ac1c4886b10c6218443381a3190a3234150829f095e36146c44847868e0a7c0c248038e3e1f66003886303d2219238fc869000d04d60618347032a063c0cb8a65006a240c16581bf120a07a448581310b6244040c582410af617e466740ed874a32d2061c0ed02ae030a076c1970322065407688ff10be030c09a897b04761c7c52889831df63d8a38fc1d70e3d04d60c8819501da217c06187d9026a26040df90408fb307e438f8403032e06440ca80ed11fe217c061818f036e0c743a2897d03d204d44c0471f8186056406180ed0322065442f8135018603b40c881950e3e1d944bd819711fe217c0c7898103d2))) (q (q (ReplayFast.packedGroup 6 0x66c0ce801b01a900f601e8e9d0086179c2018009187630d43b184730b56167c1bf83710566137462184b105260ffa01ec043033e06741f581e50079005e1b1801718a6010c3b184730b56167c1bf819f0332066c1b8819d0bce3a7420182b309ba0b9c1ff80e11402015c48443ff833e066c51e805712910b9e3b1819f0332066c0ce80e51976015c49b401b88fe291a00bc36307fe005c0218ed908fe1d8c8658c3d0bce3a742528c3b186a310454a8c4300330b9c2c740178332067400d80170032260a1ffcc530086066c0ce80d507320f440b643cb8bce136a1b1cc89001e314a037c3fd0f3d010e0218ca5081e169c2d784150ed20d8c0374267807e050a132c1fb214d017e02f89028397067c0cd819d02de257c02e88fc8087010c652408184c62952021c04300220202021c08107a2010c0e58ce50336067463e8fd50ff216fc28e8c9b003a034c16e82610e1d072e02a817482db05b43bb416f833606744b5819f033a266c02c890c82db067c0cc819b02da281c02c893282db067c0cc819b00be0174489404399ca0f447ea90c707a2020423f80430bca181c6684043808605b46448ccb02e2432c61b416d87a21d8c51b875f14961e9c0c78f1d072a0ffc2008c2719b2332c0fd8a55080a0f2c3bb826704ca072c0b7816d0f3502060cf819b07a20204629478f895e3c023c2c4b11e011dde0cf8199033629f44ff805b12511db60cf819b12a22ccc02c8a568ed744c41264769800a1f823b3c3d10fc11d8e2398c728e8b003c72b401b833e06640ce8931003623fa398c2630b5900a601487298e261bca2efc1990336177a393c3eb22791c1e12887068e431ebc40a8f908ddf247c4a0805f12a511ce37784728e3f3a7464746798c4a39922fcc0130361153e1cc80d488d31f1c234406f833e066c3f0806f00f511ce2398c9a89e30ff4813447388e613c40cc819b033a153a239c19909e2067412280f90bf211cc732465f9e1a1dea2fcc37906e20074783847a8bcf066c0ce849701a9161624487b889e71ca423642c789e60b1c33c9189103d13c627883a3227616ac2cf8199033a3f6a278c4f10336067406a870708fe09840cc819d01ee03e414684a91e5513c60cc819d197a13c414680f689e313c43fc82451a52163a278c4f119de09142d5837f0332066c1bc819d0e0e03e406a8261095212941258ced0d1e0a2c3bd88111f2233ac1ec90d088073a7420182e70b09100e00284030b6914960cf819b127e017c48e44038c3e179a1e8c40307a20b9c29285f90806197c33dc61d0bd6001a32fc5250806167c0cc819b0b4e163c28f861f0bd6050a2fcc59f0332066c2d380050716147c0a142e79d5a0e1c1c582e68bcf187430d858e89e306640ce84d701f1100e20185e70a4a41a427845e789e2143e3108e6489e3100c28784f107a7014476b83d28bbf01440a1444b98ca30dc8538c528807143c20185df0896001a2efc4031dae0dc41bf82b30b56167c2d7843509c232dc6398c9b22720f4466f90cb033e06640ce8293096a2f042f389c112922a6437b8017185d11d60ec81c088070f442018199033a177c23a80f68bbf177c639447587a211d43bd8c9b051a06fc811447588ea0e041b8821b0bbe16ac1bf8199033a204465b8c7319be2b1c07b80f90b1e0a340df84a91a5233643478f910242332a2f5c0050b6911d62ef8c73074616ac2cf8199033a03dc07c828d09b2337c254820d000a44e41e881f90bce1db40fb82dd0b6a11d400e45e79ca6204432c867521960ea461b83b7078e434466544038806070a2efc37f06e2037415983d1080607122dfc2f10a3a00722c2c5250b0a163a2dec3891d3114962cf83790b4e0dc429242558712167c2d38e990b6a147c12a801c8b1f167c1bc85a706e20bd428f801c89e3167c1bc85a706e213c22c2c19903360de41b88a832191149617b85250039143e74e83d18a1e0e041bc820b06cf067c0cd807b000a0d8e02785b506c6167c2d383670c4214841e8454f81f211c406a43638b3e169c29283628a1f103c1bc83810416104465244f185e639e2225c5ab0b3e06640ce8389071603dc07c82b109b1108e30d8726881f169c2d7838d00de1052201c1b50e0d0d8e00e85ab0b3e06641bc85af06e20d8a037c20700dd0b9e2d5819b0b4e067438380d50512129a037c06f07fa177417343d38b3e067c0cc85af014a029c10c843287a316ac2cf819906f216bc1b8801d02be0bca1b3c5ab0b3e06641bc85af0b4e0dc431186250a3e00741b1c15f05ed0b9e0fc8c8906c6322476b8c37071a16ac2d783f3196e0efc73781c9039a0b9a1b1c19f033a272a173c5d519950b36087849d01a908ee0f6840f226e0e120f6c49b09420e120e8cf0f0cf506a630f825a832707540e2415d89fe3f420aac3c70b8e42f41d4413981ea071c1a582fa813b027401e41358a0640fa095c2a701eb071411981c681db076c10881c281cf187c32f40cd87420fc2061c23f019903060da864e813f13d42a5838481270adc123826a811b158474788350d69019620a854f0bc500ce17390b2806303043cc402f806202340cb819300ca00bc061800700620234017808300ca164c1b383570b0a064c0cb809f0142014404989170386247407a891f0066246c1d28423041e1ddc3df40c3908a00b409a408d805e) (ReplayFast.packedGroup 6 0x7ec7d840ab885e02ac16185f684a70944129904490070a8415682028ffb0ec477983d709a604fa164c0d905921f6a3f7cec90aa20e1c00381bd00da1fba3fcd12b03791fbe18e81668fc717942f486c10ed51f8688682ab069603da3efc7df077a41723efcff31b611f66085846088f71d7c2fc410d821a036406a912d0fb1118601d803508c20fc20cfc10b08f611e406c80d509920c742a3828b05a2067a3edc7ef01b11f6618e828a8b8717f42e147c786ee0df4145412f8216035406c8159025e0a2c16480f687c7130c1f147b9853e021a3dac497211d126624c908e8f3f425c06a4777854a071a3b6c5fb1de61b148254707869e1c1a3b5c2410596021a3b4cf5f00b2319a0bccee30315025e2208096824b1b8c17f8ebc81170494045833702f10a5e747878d052d054e29f831102a50dae1b5837704351d9e11a80c88ec717848a685e483370cf40cd450187160e1c28080da81733c447a980b88ea715943a8c4410fcd173612085cd21d51ce6276838f1d8d1cae2e48eb88e4f156c7bd471f8d0e04fa38ec57103151c3e233855722d91c2616d85071d2d03c607887078afa0622381c459027d007622e801c812f157c04b45638dca14c42ad90f0889f0e9407184b882a3158c07281508173113c05c46e98dd21ce2377cf490d691ba64148f5c8d5314c435a469d838e0d2c07b80ff04f204322f8c313067e021a12bc1bd0376095c395819a815710bc05583b48bcf070c0e281bb03720d141bc4139827203da2efc6070be516fe22b80c28b5f00340088cf88b57262483641799e7205e22d3cda11b0e098c6c6459f87fa3f522c7c4590dd1153e6f783c7079a37a2294c57701ee137a292caf30a6a2bb2212c425027d13d620883a089e7131409f44eb88ce32bc24544e38472178a084c2c10211047618a811d05e50d76558835c89bb0d747918830899f155c233847389ce1c243ef446989d61e62117c4ff01ad02e611780b8802f125c00b444b8716187415884cf01fe3cdc23e44358216034c03583211f65103e0bd80f88807050c18b82f48803076c0ef808682eb15cc1ce845102e90ffe30b8495002d0f4e1f2803887a33b4c12f43cb86ea0b447d9439f89ea13621c2c0d301aa098423f8f2a802f005c23c438191b616d21bfc313010d005e00b852886f3005c5f041ed802e07b204fc017013d0dce00b87e28477005c11d4371802e3e621b3c0170e390d8e00b87508273005c09c42fb802e3da217bc01710250b1600b8bea8553005c3814267802e43d212ac017073d080e00b820283ff005c27141e5802e3d020e5c01703fd067e00b911c833b005c86c419b802e434a0ccc01706e5063e00b8ea082eb005c73f416f802e39d20b6c01719d1057e00b8ef8828b005c3da413f802e0e12043c01705f50176006882280af08f48754043a0421aa201ec2a922d1007603a9158803706e41ce85dd0ba9006602881832111005e0218019002e006c00e80570086179c00187cb033a066c06a805d073211fc3b1859f0b5e331c885846b196e12a440383ae803b00f4043801b0332066c00e82dd19ca3bfc64d876300ae005c37f877f033606743b58836803b00f43b18087095e015c00e850902bd021e00d8199033633945418cc680bf0e1c535403d807a006c0cc819b0a12050a02ec13f18ca314c0a2813f008611cc2d5859f0b5e0f4421a816d00ba021c1e5876302da017c070819f03361bba0a2c043070e006c0cc819b074600f4284814507a233942f4869d0b69017e0cf819d02de017c0e5413f87a6006a02ec19b0eda149402e805b144100f601e80578ea6006c0cc819b04cd00f600b8003007a015c3e58043033606742f384f31979015e254801b00861d8c0cd819d02ea013c1e883b300ae0384629854f02d9015e00d817507a2013c0cf81990336067409f895b11fe015c4bd413f89520ecc1db8175033a010c0cf8f4b002e1d8c072813f0dee1c540138c36827f006c0288ef307660f44021900b009e06740cf8f4b06fe0e0409f81e70806314c0ce8043033e3d2c239837f03360dc41b1896503960acc1cc90c304a904fe2cf85af0036014421c83d1009e0674021819f1e960e1c2d5818f0336070c0e281b9217e17c40f282f706c625c44bb895f12e604fc19d844f12ce436c18082c512e90d8e02d805908950bde6168c5b039a31320f2c3d1033606744ae8057132105d60ce8043033e3d2c25485ab02ea3bc41d9417589523bca02bc05918a500f602b801b002e06640cd803d03ca01440ba8a831e02331a01ec03d2272066c0ce80d508fe0bdc66342e7899641ca0afc0171e01015e01e819d0086067c239859f0b56015c26d8f4b0b4e147c00d81990b5e163c2ef815f07a205d4863847f05ce0bdc62b8c3b0e3e02bc0fd894285ef005c23442e7802e3c0463440578b3e169c28f801d06f20dc417a819d13e21d8c0cc8abd01be2f24383801c8037010c00d859f06f2169c1b882f700ae00720f2c04d0ecd006e00d801d06f20dc4179900d0085006e00d804280af179c291403d8bce010a00dc59f0b4e179c2904017802e010c00cc41106cd005e00b80430032006c00780090e4e30ca00dc0190086313400587271859006602185e71d3a006c1aa80190b560dfc34790d080370dc41bf80430bce0de41c0803d18b21d8c1ec8c51076e)) (q (ReplayFast.packedGroup 6 0xafc33388dd0cca23842b086290ca2176c4568e8f03461e0c41c42db859e090415684ee8517057405ac0230b660c7c16a80b50c860b6c34984f90bb6162c0dc828b0b2a06e478d828a8b2b199434c825e8b1716cc12086110db6021a292c6e31d8913be360808689d71b8c2b28594821313bc084435d8ac20ce436443258dc60ce47a143098dc63af216dc2d50c861a3215ac50705b61a42117c4470a6a1ce2112c7e50c65008e1128ead0045089601180b50b6a184c170822506ea0c94117869284d31b8c2b084471d89089617080b50d86152c2a980d6836f31d4044c3350d95008e011868d0c7216d2011c6ab0cea0dd415a82db05aa0b6416785d90bb616d40db86390f9a1a2c2d084e509f213fc361808907361a5431086230d360d74011830904d22dec56a8b85171e2e945b88b9b17420c041958225088e14bc1c7855708ce32bc3cd426989d609a45dc8bbd179e2f1c2458bcc89d72bc457e8af715ce2bec245c447071e13aa134c225034609a45f28bd717e22fa45ee8467071e372a134c247190209a2184c195138e26e44cb89cf0346091c63f402391fa149401183090916194c64a8cf2891706544c989bf1386068c2338c8c86130c1c2b086e30b1608941848593175e2ea45d58447071e122a2c9c6e3065e4294618458b8dc6162c364883f10823e7c10f85930c6214bc29a8af48c632bbc2968aea8b271b8c3f38753088e2ba485f8acc8b170cbc19a8ad68047158437187270d9220fc2c5802315a62b4429784470fcd162e0ca858b0b2626a44d789b1071e2402011c2250ac21c9c36488410dc63e7c18089ab004618c2393c32f066a2d92318c5610dc61b2441d88410e763e7c083830101c62d92292c6e30a4a08943188b9d171226cc5ba855b0a5e111c0ca832f06021e6a292c6e315b62bb4292899515f20cd422381950e4d18c61838225034618c45d68bc913820cbc2ad8195024918c637183350c622f9c5ec89c90ab614bc22381950f3518c61238dbf1b8a370c244846b19aa18c247ec6e311fa2ecc5bf89d317a62b8c0ca8225034609a247ec6e30ac223f45b38b73159e26b419a8301044a065475e48fd91fe2b7456c8ae111fa2b9247fc307044a068c48288ff1762240c4e84905976a2754481c195061123fe2b084671bc632343298ba7065e04921aec35d16362c445a68b4916762c9c5988b43048e119c1c78dec86bb0d745898b29160a2cac58e88fd16590d76371835d133e2cf45658b37168a2c2c0ca80230a6a111c2ad8f3d02110d76371856111fe111c1ae84470dc60e3c29a890113322c640ca848a9203158437183350ca632c476248ff966a2ce458a8b1f160e23f62338653048e380a1aecb17133a2cfc19a8653032a14bc762415386ba054a115c625054a08ac12d44db8b3616a426d48dba0ea09e40ce909e866713fc199909b04b5227630a8b5690871874421422b90d208aa448c4951431223e1de8102911b0ef479d486b8ce219bc1a18cb290d30c4c3a180f510c5219e13a803290cb055c0694769844e1da2431d12d010d1c363558e710efa186c36684230d46142416e8edb08d9028e2bd80a30e19005e312801690bb188400b4857821603da429cf270216039c29491171db110962158424909740e40ba83b09007128406c474d8a9204fa140c165010d04e608580d9050e0a0409c454d8a9a129a074c195032212bc37b872f01d118b613d913288eb12b47c783ab215e18b484142fb8712347a12bc2791da901fe3a6847500fe003412b884b009e34bc6958d071f92023c17d8fbd1a05095e23a800d0022200c67d819304f206f412b82a30395200e23a800d109a345a39ac16b1f2203bc39a88188eab058c74f46db8db60ab4873474d80fe0014006874d1a6911d6009800d1a1d080e3aa828a83fb1dec1c2872f143907067ab80f5010d01fe006801300fe343a091cf9d010d01fe006884b1dae219c03f884d1a2901fe42b8ed7001a219c425886510c6023c682815700fe3a8c74f407f90ce003442b8ed71096219423a8d210246122454a8d27011e34140ab827d038206e40e982fb1eae01fa0e0c1fd036a080c401885d038111d676b8f311cd63a8c13c81fd0406345423a885290cf212c730885710ca048c244910b0f86394c53087cb0f02212c0068207010a449c0e9826104f20bec68c808f049a342416e81570282060403f486590c60034681486390ae3b5c09186291096003416280070b66218c6968489001a347c5148d3290c73a8c07e82b121ce03d41a682fa90c3085488642fb9d460bea42bc85710bf0e2c003447584fa055c42e8475067a0d1c0a0485d8be20d2c0a04857801a34aa426c279224d048e42681231095214e0478d04909b003469842fb85f60a0e14180868fd30a4c3f4484b8022003467f484985620d4a423c677096a0a4c52c445d877a416a065c3f7019611742f24845809a40a214ec04b154d064e14d8192825716a4761406983c601a2073c61f053a039c153812b04be17c40e348438996208e23e881f88f23bcc8a8856d0a8239cc09f47678576038c0824469832a11a21b1c31306c51cce2b68451027d0fae281868e81d71ccc3be80ea80d3070c1c383eb1d9e00e422e8007012a01a43b3481384220702403d00b202a0f640ba48059f263e54836442f9ce63b62161c263001e) (ReplayFast.packedGroup 6 0x2cbc0ca82c10dc6133c246844d0fa225143a087f7020a2a1406e834701360632095c2fd010e0cf409581a3060e0bfc59241a382562c3c1808b7882570c3c185830516050496092812b061e0c2c586412b96960c1c5d14125824a2d8c4fb8c23169609745d141258a6e1ad44138ebb0ee604945a98ba5161a0ce410f820f010604aa092c093134a0d744fc4037848218442cc8dd30c9e030c1d98617006e06fc0d081a3029a049459f89eb172e306c5ad825d832a0b042b08339043e0c220a6c14d16820c1c5cc414d861e0c2c5844125829a0654092414d93de09744f641258c9e18643148125168630745cd8b5f0dca1aa4160821f10663e7c19483370566053455d41258aae193c30c86e304ba2d045cc8b5d05820ce410f8369024a18145f1833d056603741bd425d8aae193c30c86290d52209c75d8cc90d920ca419c82b31512053606e814c8347305459e8b95182e27a45ac8c13061e06541608339043e156c18441a18b32168428f414d84820d1c04382fd0c2217ec2f48629029a3a040f3414d868e00bc79a801509ca16647b881790316118c08b814d0342307460d89570dca155c29886a910522fdc226879883431b8c2b0825d03422cfc4f581a316b509763718b4113da2d740d1c2c10672087c3ca41a18a621c44354414d97322df45cd8b97128e11342b14037848218442f48df5037a00dc0f3411f81f6063201bc037141a0322083c3a508821072068c0e101c62a5a061c5ed21ee071a058c2d9018501c602d82d9016201c427280c3829a0d42058c2d90e5629ac176407180b6008c03880b10c7616d2058c64f0c260ad406c409385823d741858107105a005475781e7034209b2038c2410bba016c30882d900460b843468693016219442d0859909f20e6c2da861b0c3a1974330851f023e005406b8321010e0ca403880930a5a14dc29a8c068127030c0d1809301a23d740aec827026f3aec36340d181a226cc4da89ad08ce04dc0ae40d1832a03442c184471d1e2dfc5b38b811076119c07184b681a31b8c0688ec50ab62e72049c1b71d1e20ec39d8093032a042429284471705024e4f9809313ee275c233813701a106de2ad8561183d068e0d18c2313f62fec61081950915068e37281a313722e945d08b8516e2065422380e30e1d068e7ae862f105a1cec08489f513f22764233838f1c31030e0618b8f13be041c60440c381862e3460289dd177606dc08440c381862e2c4ed81078dd20422061c55b1d1e20e441d88290e761acc7ae835b171226bc5b480e3020d01c61908087065201c45ff8c0318022e1c298855b1d1e0c2c059c8350d6501c61908087065200540d180b3018610fc223904900e22fca059c0b3182a304c60b89e90dca156c0ca8ec48167097460d8c1d13de2f1c5cd85570dca065415b80e3016509762b080d11d1e06541af88391f6e27b20d1c52f0a7630620aec9af135a09a44dc411f83ce1e4c0e540d18ac21492061c44708922532049c9dd088e275a02dc0230b66016c3278630811b0ba4351405b8162128c16c82410c22034427f8389070e40c4348815d016218a4011813f01a6016c01680c3224e079a02dc6d90aaa17741c585b304820b640d1809305fa081418a81e70d46110c08f805b11ce21f447284dd11a9016e1c5811f0ca2111c02d8667037e00bc046835904ba14bc14587e710621ad445f833911f5097646b832f11ed016e223825d0dca14ec02d86b506ae20c43f3828b870e0e2470b83bb1c51097647d88cf118e236419a82b7048e0a5a049c241010e085c12e405b8a76024c427887900b60882049c3050d6a209c4168ebb1d5e3a3c464809311a1097636c85b30bf615cc1568672811b097443a88851112220c445830b0a5e023212ec4470a7a097402d822111e623ec274852484bb216442a885b062202320d1c5b3070221ec05a805b10a105761908797010d03461c385b30712090430882d9004606f42f481e70346097432785492062057420a80d100e600da12ec2d9037a079c1c385b305c21a3434982ed006e1b6c2d08229010e01cc19341a385b206f40f38743010e0c5c06d815d870e00142a4841501a600b403c40b590f6088446f4023816a05740d1831900460e1c05a838b07120fc416d859504ba0a2c15f803901b20ad438480bb09aa036c17c813101fe0abc17a42bf83460c641458023016a16cc15f869121360db412d82f4857f090c670825d0b2e068c18c828b0d86008c2d986830db213bc19e833f1cf619ca145c6b700460e1c1c5863284bb008c1c3813f0aa60e2c2ca80b501b5068e3208023070e17641c5828b0b2a068c35b8e1b0c82008c35b82bf04b91906011838707160a2c319c595016a18c617080d88b2b19042a584a683470a2c16d90fb0d260a2c35b8023016a097416d85db034606f46f042db85b209041a8869109de184410b82db038d068e2ca8631034623141c788c28c6322c41c788ae8b2b22941c788a288870014221458b8d9e1b4c348837d0c210afe1c383891c2e0ef4714425d85160afc12e8351038909760118389070e0a2c1f880b51182234c15f88cb048e16cc12e858b05b2090427787930c21162e1c4838707e223040dd88a10bb622b40d18dc0857f008c1c4838705160fc405a88c111a60bfc167909b0d261994470832f004602d446082db1142))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8a0aec6150d6e19247ea85e308b63b9c1c48387031a06240ae418d8a060fc20c4c0390076118c28382f682bb3b9c1c583871faa1adc2f1845b0c2a192438483f702ba150c20a80890a4105767738fd50d6e178c22d86150c92374c16a889d22920c4c1a1808701aa182c1c88157020d053613d8dd2824b3f5435b85e308b618543248dd305aa05342cc81250ce61a420a6c6b70bc6185432485cb038904de44e91490dae0dfa02cc059044104ae29b848f1e121ab2092c5990b15047e09f850701a904262a1856d0a41041e216861081c71adc30a80e30a3615bc351810584a20c4c75240e38b3222748a486cf06c6426c30781dd0ba9038628c813e81bf0e2474240d78a26124c23b40d1854a01440bd872d01a20f4417580871026084411f80a481a30564172814081870ab41508086816f09c413b808681671e943e48a7481630e841ce845303d9026e02680bd14a5025e15280f50d3a021a049c08508223d9410385cd0bc902260ab8ed080e31c04348405b9d7e048422c850307e5015e35b839d1faa015c2f04037871619ea011c3e91ece044c06481db0075007e01182d90482184402d80710162166427284f909fe141c28180370d1a194404d801f012e15841d980b7018642fc0df821704320d4c07d818d012602cc4df89e113a2261404483a501ca20ec3ea84b88167038c0688bbf17620e946cc4093810e0bf405980930c5e04aa059c53705fa1584059833b066a047c54740b381663a3a05bc0b10a060b64346801f012e194428384e50b3202dc2b090bf037e085c10c80d7066a0224071883b136e1e2c15b829901ba03940c6898c81af27145b78bc3176e049416083a5020a12e43e98736812f0b64346801f0136194405885030a0e13942cc80d713f62fec05b90bf1822157c1d280df0e6e1eec3e98097089e12e40418bd101ba03841a2818d1591037e3b381bf17a1035e16c868d003e026c05885030a0e13fc27c84e50dca035c4f789d9137214dc3178f5d1062030c85f83af13ce157c1d2844119861f9a06bc2d90d1a007c06b80b70162140c27f809b17ee194427290bf181a157c0df8bc7089e1f5c3de810681af1b9416c868d013602c428182410a6e024c5888b85061e030c85f8b930abe11047db846881870b6434680b7a0ce071a00fc09b0162141c27f84f904820b6400f8c1718422e8404989f4813719942f681c6803f194405885030a0e13fc27c84e50b3202dc0618c15173e2fe400f83350672035a00fcb47032a1b8c362824101be2afc00f809b16c2307c0db90bf0a5a065c60740df85820c1c0ca86e30ad23a3c41d88410e763e7c082821f01be035e5b081bf1795026e16081950dc61b14120801f16c242fc1a58c0f0aca11047488525107614e439d8a63020a04cc06e8188803f0b045a38307032a083410f85fb06d218140848015003e256404d80ca818702c427284f909fe141c28180b7032a1b8c32882410186035c0ae814d167a2e5410f82c1026e1e420aec241016213e427f80c30ca20b6429b809316160c3c0ae86b281af0654371824105b2035c29b809316fe2d4485f8b910aca065e2208ec481af0654371814d167a2e545fa8b59058242fc605856508823a4429288410a7614fc7cf8bfd14ba089c4aa80730432118a061c2d9066a0ce40618093178a06fc5ac40c396da06fc5a840938c5e024a05bc6e313d226cc4e989f31eba14dc41388311d7602dc1ab83390ea6268c85f89e2816f194436340378482184402d80b10a06141c27f84f909ca166403882d9004618a4340864f1ba6185c0618037016e035c0f489b313a627cc7ae8537104e20c475d8197217e06844d181a313e1065e37185fb13c608643a98191032e261c4879099212107a6120862901ae13942cc85a103d22d1c5cf8bf9060e083c2fd8c0f037e085c5e5808704ba14b429c8c1f14c60564291425d866a11042b282c1032a1b8c3a984eb1d8a1e1c3a0826b05260412107c2c1060e065437184e5217e06845b08c1f036e0ce410f852d1f3e0da43cd87d10c0a123c1e4810883d3065437184e5048214dc0498b0b16fe0c3c0f4882710623aec3a98b91217e06845a88b9d03470ce42ad86c881af30845d0809313e902de01182d900b601c41208611016213e427f85070a061a0401b85991ba6193c06183b30c2e186431484e5016e42fc0df82170432021c17e812b0346083c06b8bfb1822157c12e876681af0654372853703d2024c06b88311726157c3a8420f96e2024c5e841a3810e0bf42b080e30346083c5b7812517860b04082825d8e6e1eec083420f8dc6065429b81e9012620c43a98b6a83472edc0498b6681c7194c19a82bb01c602243c68298825704ac0d189bb13ae022441a81e8834715840d1882703d22714044883d0f7a041c4f241e98a6e1ad20d1c5611d761eec0448107137904ae4fd80d713ce14dc35a855f074a110441387bb083902263298088824b037407080e3031a2a7205bc4e50b3217ec0e381a1024a14b4233812b016e3d2435440d7970a024c4ec40b7816e068c2d880d683472d5458781e916f102de09584670a5a068c12e82b3067a0d1c1078195058202dc24680e10f9e2b24546821f0649083e10789a684bb119c29680dd016e269c06b85b1041f07a44e640b78582123405b81048347119c29689a1169e) (q (ReplayFast.packedGroup 6 0x45608a8ed88337098c0ae41978c96193c27f909a832b19dc8268f90832321a412f40a1814241c20c6c211018607020c4c2b101fd057e13c8257224a06a408381bc82bb073400581b082a73f040104151893a1932011c5a900450536006879c828b0f5c21740198b36006209ecf6b037904de1ed884a82630bac74940f1834203c200fc5cb003d04ae3098bec824b004c2d7411f8512067208dc0130729041e165819a81e3150c39940e58cfe184c324831f1849038e0f086890ba5032e2da86390bc1030688881c28173136c1b340b58ce619bc40d84db0aee13e409f409f8ae615d42fd408b9cce098c112877880b7029c218805a810704fc04f84fb0fb501e61df8f3a80ef1aec04640758d7e1a8a039c47f004101c60b7902a80b710a409f40598ae20d0409e818a8043185401085b4805f1a9c2b786a28043374c010831b0c2a1adc32482d507120e1c1c58071005e01cc03a8059095201dc1b7805a80ef0b5430a808706c60d0c44e86730d22168475540758d4e1a8c2b785210b42168c2a186910bc21b3411e861080e7163c0c640599ba6008403880590682016e13d8a1a80b300bc30a86b71ba61924010807107160e2418d862904f60a241798ea506de0d0c105889d00aa0164764840b01aa049433982b480b30e2c1c4807500b2064427c916101ee033c05a805b11de23ec47386e30ad208ba02dc221110201cc43e402f8c2a1adc6e9864905aa008418d805b047a021c3a1802e80eb226444f8897112a01ce276838f0255016644d88e311e623b446e88f5032215a403a402f9ba6008418d805b047a185435b864905aa01cc1058055010e0ca42e4860d0c0e17743438f1907160e2431486a70d4641142b7832d1eea3a54017852b0a8e02d402c889b11c623cc47688e90322159c03ac6e5045d016605a84e900ea21bc0c8805880eb088446c88cf113e0c0c08d815080e70a246e9405b8c2a1adc6e9864905aa00841c385e100b603040e580850baa116420a85430d720d0c44e405b8d6e178430a86490d0e3c6403883870042374c16a805b00e6020c2ea83ed00ea0aa420a85970a862f7a03ac6150d6e19242f0838b0712374c16a80210d0e01cc04185d507da04940388ec90b6e0c6c314836f0416015403a82f70aaa04dc36b856d0ae21a8c1b1833f00ee088447788f911e621642738078810701c401086b70bc23b2430a86490d0e16dc1c583891ba60b5431485cf028a08e47588055081601d417b81250aaa04dc36b856d01c615c4351833f016a01dc11088ef11f2216427680798a72088a03bc86f110e21cc43f888310ee039404540738bc201cc2ea81451d620bdc3a186d70d4501ce1c3838908b20fca02dc6b70bc20e1c1c4831b00ee073c758807300b501de154820105ee3d642b6813680e7005435b85e10b6e001418d862904163ac41b7821d0462175401a85f51e8a114c369911502be020c0528a530a561ae405c80f101ba286c3568245104e20bc3c487ff0bfe233445388bd05720cc414a40719ba6008418d86150d6e192416a80730bc201c403c80cb00ee070a05cc8f90172216203bc31b028a06d403b40cb869a066203bc00506de0d0c1a7820b00ee050203cc3870d6e1854351889d05de150c154841480e31adc30a86491ba60b54010831b00e6178420580710d460bbc758807880e3178422c840b0b520b54038814500f306640e1407185aa1b4403840738d6e185411e816d010e1a9c35186d50dae1b4428a802f0b521834348402f8e3e1842010c6150d6e19246e982d50c523f542f1845b1dce00141c48387071604940398107023e0cb42be834f00421a9c35c8415027e148402a84e50a0e140c3408117081e04cc07d8f7700f2182c0658087002a00bc17e805902a6237c47788eb11e621b440485390abe11041b2882480b32204444888310f621fc37285370d5a157c22090a8804301cc7ea8ee70716047c1a7857d0d6e178c19686150c92116c1c48125070e00146e982d50c520c4c34f80870c1e182c12082370486063474a80a90d02062c09f8117026214ac02c8021110a2204438888910f6119c276830f0ddd00861b088df11d622d44548859088a00843b44059916623cc42a80591105047e35b86150d4622742a18571027a1482083c0730d6e185408386a321622272083c0731dce001435b85e30c2a19246e982d5065a1c1c186810702da08dc82a410780e6185435b86491faa178c22d86b90e0e1a9c099857d023d01ce30a86b70c923f542f1845b1dce0e241c581251ba60b540838073029a1a9c351856f0692199437082b30c1602da0a6c313067a0dcc3b581c2820f116c35b861501fe03e4283814d0d462274189836304a2150c307860b027e146c083414d85aa0d24332872b2136038c30386e0824b13e4092889d0cc63dd2092c5430ad604fa039cdd30c2a1adc32482d51faa178c7738073029a0492039c38b0712116c35b861502ba01cc35181890ada0424219860b02d9062600280ad014e08d42f8407388b60e1c2a1841507160014196856f0d3e029c290807302810576002889d22920cb41898343015a029c11a8086829b0e2c1c484df09f24584331889c824b3f5435b85e308b618543248125029a057478c86070d0e2f7c2a1813e82bb3f5435b85e308b618546e9815d0482184443481c70bda) (ReplayFast.packedGroup 6 0x4e4146803d1b7200ac13180971fc104e601583871b7a3ab401e8db9027236d46dd86771b5236f4015838706b611940bc8daf02aa341c74c8dab036e360c793810b0a520e7c08641799b5236f401e8db900560e1c0e281c91d3236ac1318db71bea359c02481371a0e002c72d41399b5200ac0348d07001600f46dc8dbd201a36ac13181c50392396c04bc03f1d3500f66de8fa5005736a41ad8dad005605e46d781391b72122404b803d051a0a9c1588dab1b06098c2578f2a812f36b41ad81391b7212246d4802b02f236bc0098db5077a3c546c1894f012e07242f78daa807b0d6c24481791b5e004c3a58d0700ba0d946c187a7007a1c143c083f0827336a46d6802b02f236bc009835b02720a3415382b11b56360c25781e51b6a3c540ae8a6083cb0d6c33f81e51a0e078c1b041e5895e0efc213882102bb11fc1b641399b5236b401581e51b6a05e46d7835b038e05746838139095212bc1b341399b5e0ef4009835b025236dc23f82190272359c6c180490f55057601580f5038a36a46d681791b5e07946da83bd0c260d6c00a81e705b219c4254812908fe05720f2c61302f236bc1ad867f14d61d2c338866f1a0e12a40e281c701ea0efc1a6812908fe07920bcc3f3073636e2015c35b1b5a36a46dd802b051a0d746dc848902f236bc25682b706d23d4415083b71a0e1f0c6da81e310220d620bccdb9051a36ec009835b05be0d0c6da80b30542202c25891411b06098c0bc434387120d6c1b081c907ce0d0c6d5435d9b7600ac1468da91b5a004c1cd8daf06ba36d41de838186b612b478b80731b790d761ad84ad00260d7468381e31b6e3ed46b380491e760edc75f435d86b612b41ef87af1ce22054237865b0a121b1444e8dbc805736b46d4835b038a07240158db906ba36bc15b8369077a341c0f18db486bb0d6c1f383419b560d040a7402b86b636b46d4802b1b6a0e046d784ad0c5a36ac514847f06ba341c09c8d8320020a4c1b6c0eb0f5d0d761ad802b1b6a12b41b6835c870336a46d6802b00260d6c0e3840b085a341c1c08dab1002360c25882931dae00fc17fcf2905fe1bf2216c0f51b5200ac6da81c506b600541e681e7225a078420e8d83096243fc094441d81ee43cc07d440b89ee36da015c1c50392004c1ad874b1a0e0e6c6d784ad077e0f7c09487a908fe1c4c3ac802b158617e212fc1cb218206f20eec0fb039216420bcc2a51b5502ee003810b1e4e01343f080f709aa05e204bc0bb04de09d404b403d929e03f405d803d03ba097a204c4a92072341a201c3b702e90fde2088fec87e70fcc0e483f6852b3adc14a43f786b60f9c0738daa87e70d6c00981c501660a9c3af877f07e31abc6d543ed83c60f9475f43e78912004c1318a7908f50f7e2568fba826b3afc09a812087b73afc090813503890f661c3810b000e12941d08fa101b20c740b343d1a1c6416a1e4c4ad078e438c7fc43afa006416a0aac4ad02a90e9608590fe87370db40a7438f8dd63374832438187123b821bfc38906b60dee2448a871fee000a1b7c3751d3d0db630a8dbc86d30efc15b43679e4e360a1b2c3bf02350896151822482bb055462e815c86c304846db419f892e067a1afd065228e17e21aec3bd002605540ae8f170cea3efa1adcdb30a1e36f21accf6f0cb10c3e26584c5097612541878307027d0d5e31285b484e709cc04343518c2e207c728434b899a207c378434987b240d21a1c5b50683188c6de40a19e4e2aac1a380a11de50cee158874a867317442ef86751d510cde09f842507be0ec2185c3e90615096e434825a866b11443a641678aa201b40b341db83ba021a01ac0c503b600d2198cc550f950cbe201814882ef1efc2dd817682770d1c09d871c865b0b940dd432b8cda299c339432989ae03fa193c3b301c30c9422c839907ae038423b43118622125c2a1856d1db90c962a1854908ed0c5e146874a8623125c23b430f8c2e2ddc2a28890861b411c09f430787aa0c1c1cd430b87ce04fa184c3d9206d0c1e2289016860b101c1f3839c860714b401843018c4204fc0b784c908f90bfe23f80ea85fb084c396808685df0bbc00780091a150bbe6a0800b19f90bb61d88ef309a61c0a175ce5908090b960e981d5010d0b7e16f82cf07d60eca0b2c0db02ca056429042e18c2a1aec32542db94d21f0a16ac8212006442a168cdc11b52375c0478d8685830a24200429982160a6215fd04f02350af624484b11e510aee35f912e82bb057415ccf9b1ff10ade2448fcc855f012479d4155839a0552150cfa315263e420f7c1ef1cad0a6606c80d31ce6153214bc6f30e2616e214ac0b7044d025601d8035012a08d47b1428b83b6204a144c27522cd09ee0b58277895e03ba0e8c63506560af40e8426d94761d82135c409073506460c8825a84d30b5c0168e9684bf0b442f8425d80a202b212bc64f0bd211fc2bc420186de0802128c58d0335090e20081c2847b013c8844175876205d41d9422f8d7e178a113c033213e089614d808684470024794422187ae18aa10fc4b10e690876394802a841f01246b64201847e294a0f4c3d70981061e85a81870af63bca0f0c2d72205073e0e38a3314060dbc15941b78cee12c41498f2d203506d60fa81f11f5d06a63f28634825b0b8c09641a38526322a0d0d03b02b906764088e711055))) (q (q (ReplayFast.packedGroup 6 0x4ec0034187802e3c2c6148e010526061c25484b307660edc70b807f1c7e012486682711d16338c72487f5103219dc0ca85c10cae08b42c941879c2e01fc71f8293219a392440c8f90808711fc81e401781ae061c00b8042830f061c12488431c95061e0c3804301c208d20c3c02b0ca2010c1248e0105f20b8c070819b030e36947248221100e05ac3458e3f0cee2ab2124c85d0087010c0c5c625029d04e62878e168087010c096c50f1c01010e02180d78a1e35f2021c04301ae361c19c8de081af1234021812d0092062c4218249099a3bf41d9833901ae2ad41db81391c9638fc13182ed06be34d40e4906b07c60cdc0e1832505de1d8a124c3551b4904b6021818b005604b4171804705da404c09c8249067234a42d3412d86aa36940968d348273369409c8e488317364c19c8e16825b062c77e4043825a12340218de11b92188428e908f05ce11fc6ef80490926433474587a705ba0e5435383b70a960c9a249d06b08e1123e7598470808704b4421848f0086392c149906b1ac60b0c7858e488087010c8358d6114aa098c6948e46808741cc254851d052618841c48007007e1bfc745881705ba010a096c12d0a1e3782096c02b091e210c09680470dfe1dfc65690050952208c28786171c9104b602386fd0e8e0a4c09685810a123d6c723448f80260d5470b448d8a1e3912238ca5b1a96003c6e4437f9ade004c6b5418b83160dfa183c235060d094e14d82a3044e021c18f8252887708e40e142739f9209ca1f0c0870426090a1d8c3b714d1062e7a7857b1f7a062a183c1e504420c1a1d7c28303790c9e1d983b109761092183cea3092e450c74b87ef01a908d609b8497228608d489b830709e60c9a1aac3af1dad08d62d083e081770ac405d41db8596076a119c3550469080611982008797013c21d42d785ae0f2a22ac01117dd089e75b822685df115431f4125824a0bba05cc4710171075e152885281c313341d980e103ad035e26680d71de5038626680e122850dae1b58372891707ec0a943e182b63cfa06bc4cd07c2035c212447d8716395223dc2e3005511a623f90530845118e72a8d5a88b309848a04451801e0baa227ca5519fd11360288e9a8893398c1b2444780a2055c550444580a2146c0c1814280df008435b847f00de178221fc5811c490cce23f876e82a7098c199411d8c2a054c08e8fc2887312b42578d948867382c7bc8d54885f003c69c442d9dc634e220fc40b0ebd104e2878e1e88171e943e48f1d023611ac23685570a5e13a42238030829709840a5440980421adc1f9cedf0bc106fe0df813487e316f46b843e78b7a387a1edc62107b30efc00580031e761e9c254907706c90f4e2c08d788793419486e8f90875f18842f5439b802638421c0c3770f8e3eca1bfc4cd15550b3631182cc86db160472040c7a24216241e98573018e10e21b3c0731c490d8630a815286bb014c76b435b804238921acc04715510d462578718869b1f2c3d9834b875e3d421a1c4891ea10cce2c681b28653098c3a2430b8c0e1d8c8c942cd8d6e00841998e5c84cf099c010426b83c2079a0b7c61b092e11e474384c7097a14440b7830b04d5059e07e82b11f2e0ca42bd9092821f0d542528e9b07b20e8422c83f90b42043c166879f02c6059a184c4ad1e01066e184819a868319dc7ff42b985723ee219cc62106950c4650d8256861f084480e42af88260aba176c2630016404c335425b8c460a9412d8faa85bf105c1db833884931d7c3bf82490bf10b660e483da855f109417642a78dfe205a138c2931fc1099e23f811a846b3b642e88ebf093640ca0f2c4972031075e8a18387099a0c4477e419b861e107a0bccf4521f246420aecebf0dda3c8209cc4cd06a102c623f8a288143008413880b70c8a183c7e185d305523ac201cc3bd06bd00ae6de80a1033600e46de80a10562360c1ad80b11b5e12bc01582c51b6a0a9c6d5828d077a20840ae8a46816336f455980a19b7600e4146802b06b602846148fa51a0e36e40bc8db5016236bc25687211ff102c66da802b00720a342f381c9037e36dc0ba83b707ae41943f888150eda10ac212840d016102866dd8039051a0d6c6d681791b6a04e46dc82a1095212c42568d831b5e0e240eb80a1000d075e01c835b051a36d46d682a1095a36bc03f837e827336ec6d6817900561854614814f00fe36bc3ef8380807336f401c8139033700f46d64139805600e46de82c51b6a04e46d783bd185201fc6db83531bea12a41578d66807336f4015835b1b7600e46d68c291f4a341c6dc81391b5e05e46da8ff5079105e6162802a827300ac6de85e720f2071c0ea81d31b6e085c04381cb0d7e06f42f485e310d242fc2f682670d4900e61ad8dbb005600e46da81391b5e28a423f84891b7218547f44139807236d4015835b0712071477381c903ae36e42998d06807341e4015c0391b7a00ac01ec3871d5900e609c828d007a36e46d4835b1b7605e46da819b1b5e12b47c888190f0240146d58dbd033636bc1ad803d1b7236ec09c828d02f236d42568f91102e1ec46d4867702aa341c14d82a50546219c6c18087048610044108235076e00e20cdc34102f236d46dd8139051a00f46dc802b1b52098c125877b0ef220443ac8f91033610220bcc02b00d2341c0bc8dab201a36f20bccda90016) (ReplayFast.packedGroup 6 0x35220cacdc71a1a06546a141ff824a09042d68d8a817f08645198e9e81733d5c36f8e2d0a12014474d8ddb064e3d5c2848051061e3c7c05c808702b2059c6d384af08de1f2c3c086b1048e02fa0b3cda7095e09047368169200d04ae028817b0e5a0ac48a9818906720704254815908de05043e582dd06260c643c087491bb602fe7338e4e80f7056c284805102ce055c15781ff04ee03c4173807b043202fc09542779dc6055c0289081068e0c1a0ffc17b10c23e0c11e828d05ba0bd4189824f0b3a0ccc3bf416783fe38b40ff815b02ce142413b43279c3a393452f8da684ef07fc0288e9b024a387413b8da7140a0a4c1df8d3684ef369c257878f03ea39b20b3c01905ce147c2d1816683ff0864072c0e502f60d220adce2900a23a6c1ae81ff06be3d5c1978169024a0dbc13b8e45043237d47da8a03064e0a341bb8239082e10a417a814702b610541a881c9051a0e662d687e30b4d09de0288f57065e05a474d835d03fe04941878f1f010e05640a382dd06260c643a48e451bea3ed414681c9049e16b43bd872f04ee169a1b7c0511eae0cbc0b48e9b06ba07fc0928ddb1bea0a346c384af04e6311a0ffc1571d9a1d0c0ff435f86ba039410c8e4486bb01440bd8f7d0e860cba1abc0db0a821402070c1ff0886147c2d0854101c21fea053c0a706ab060c28f403b83c244b40ef803b1ee613f423042e792320b9a1a3c1ff047a110c04c851f0a8601ea0ffc2f506260dba095c1c714661d3c0ff8347047900662b6801881cb071c3a78347069102e607280b902550d26028825d014a16fc0e1433981fa253c396821103cd03967ab830f1e3e039404340c78432437c0634337878e346a063c21914663ed46fa8051039e03b419b8307056607fc2188347018d0cde028817b02860294157802d081d073e7da821900a2280c0e7823f1fbd085686f82150e96078c1f7820d0bae1a1415943278386280c11f80a8864b0ef41df8d2c860f3f6412e4241895e39da0a4c1cb0bc9050e0a485b102850306060824120b10bfe17983150b3d0bbe36085e8853f0784261829f01f50b9e2b6851e818f031c079416782ce10f2169c47f091200846ee426b8012351207ac2b101fa253c07a826b08390abe2b5851f0b421362106c74b059e078c2eb4127841a049a05bc0b722650a6625481dd856207744a741d7854a039c08581d71e4e14a41cf42038ff60b4c101405780ae0082139c0451a89015e02b811d073229c485c41e58012053a0c0c3871d323782038c49100e1059e8438756829f0f1c79d410d82020872079c0511efa0602032c60700ca3c82063c51f0a8e0502045c137018e3804063808b00560e2400380511ada3b8c6a38deb0022005c6fb8ee7154637f2063cc29013902ce86687a6813b04dc086809d0166377c1c48f2e816702cc1c48e89018e03cc7568e4881e70e2453540c79c8e34a472540b39c2a2acc70b409d821a022c015809d0712005c1398ee31a8a0114247865103ca376411680f307c6042c0b386290166031c4058458813b022c0158ed7007e0e240a78013021a3a2400b82350b6a02741168da10e4a0f8c085812f1f7a031c253854922560f8204ec615045a02746d2422d852612c417f414f8ca20794707810d011600ac76b848f1c2e34a47098263036e1ac46c9880d187204ba086c017071238340868e351d5a38da086c14f002e0e24045802b1dc6356471883ed002e38bc6eb80131c6e185471982c304c60a3414986b1038a366c3fa880d039241947f783b708fe04341d940c781b21534069409184c2024204ec72502163ef41f08159050e034a045c137011602741c48ead1c0102760458dff03ca37e404e8c291b8102760458deb0026012c11680171c0234a46fe8489016619dc405863504c20af414c8d8c811708b4045808f018e027407942499f8a093204ec3e3022e30a43928de11bb62a7c7de809d07c1059e1c485b51852378430a8ddc81e730a46c340c7845a023c08b80f30492059c116808f01e60f8c1c485b5002e045c3928235153e3ef41f082af018e189a157c3e3022e027635f809c846b3d1c72240f39b4a34a47448da0818f1b0404ec0c706b9022e08b838904e608d40a78e1705c6185430d8e111c26385404e8e0f036e19dc6c9808b0e4a0f8c7de86ab01e507960f2809c84e730a46e44249802602cc3bf857e846b2a7c708422d826e005c6fb8e0d045a0e242da80171852375c00983ed1c5e2a7c69f8e3705c608d430a8e351c663a2c33b81531b36022c0fd87251f7a0f8c35580c71ab108d60098017071216045358e32845b005c7184221809a150c2a38aa083cb0f940f18ffd0e1503ce0c380c785520abc2f4409d802e16241f2912107da2abc3a581e321be03cc063809c830f014c00340358fc200d4043401786aa005c0c384cd076a39120c3c843030d05860b08146831728ac70841878316061a0cdc04b0055061e0cd83490336005c11081e501c20c1c6789069030d066e00b822d17b6066a116c01709ee066e1aa8e4483030acc0c08148832b01147f14187839e1cfc108821510c63eca07cc1cb037903860f08e96802f005c1aa8d7c802f005c07c80e1060d03e600b82c506aa210c725838906ae03e209dc19304e503e61aa8187002e0e246d284cd0766454461483fb1f5a13f4282847701f2)) (q (ReplayFast.packedGroup 6 0xbc06380a5015a08fc22b816d031e1a8c24e8370816300746e04083803a37ea016c7151ca60efc21383a90532363200ec02d003a02c4041408d8c2a0d8435b808d020a28943258609003d02c67da81c91bea0a3400c802b1b9e0b8c127877f0ef21e943ac80b11c4a098c16185f9086502c67d2861506c21adc7058105020e095a00ec019005a020c00e802f843228cc7da8df50c363d5c51286cd005d00766e78df5051a08645198fb500a2031c12e80a5085208fc0b681430282145400e81cf089a02f46aa84150eca0b0c7ea8e24810700b4711407588fe12241ad402f8c161dac0b68074803b464430390df0d2e178c00e85e0805b0064041802f043237d47da8a33051a0724016802b0162186c7ab9153144a1b3474186070c161dac2fd81e70d7e026c21186a3009611c42848109020e1e3c1cc40b1803200ac7da8df5011a3ed40e48df5051a0864519819b05c6093c3bd877f0ef2204480987590132101405880ed017203c404785f904c2098c2d38d5f1f7a042c09140f19c26383c0798e1481730e1c7bc84631abe03cc6b040b19a6634c40798d2c8133464486f86c501e234ca046c61506c21adc08381050bc6181c0cb402d805e3ed46fa8219003200b430d8f57144a1b343b580578d7e0232016c02f010600640638219146601446fa8fb5014a08fc0a1851502da05040e4828d01fe11340f1802d017a08a423887650b5a3f5413187db1c76391c0588e12805f006402b861b1d063d5c041802f005638440478d9f0562253c04c833b0e4a0a2c0e081c91c721afc1de80b91c82098c24487dc81730d8450d90ba813338440cd80e51a5e0db40a682ff06c100be00c80570c363a0c7ab8083017203b40988099023a11fc01d816d010e1f6c35f815902261a9c01780db0a2a0c6c09f85e308b617a2098c61b1d06008423f8099023b38440098e39077a3c540948d9f095205ec0c440b98032186c741811d026202e470883251c82290c6cf41318c363a0c0728f57061e3c7c0b680870d7e1a9c0178509026211b43e08e11089234ba098c50900a211fc0b2815904c205040bd81b50f1e367a08ec61b1d06039401086b708fe047405c81311b3e3c5419b8a46826334b470784271b39047623f830f1e3e1d240b682610c8e1ac4284894a80af020c00c811d00560b8c02b81311c8612b470881331c820cc47d14133802612b41b0802108fe3bd40948a2907fa0edc71c8fd51e26083486f874b062a0dca098c19b01ca390c2568e1100f234ba02bc01900560b8c1c38f79026201a402b8d5d1c82003c24541319a5e002c2c08ee71c8104760418019089a045c0988e43095a3844009811d1582390208ecccf19a612b430a80210d6e11fc2058a290efe205c71c8317023904c672184ad1c2234bc1df8369025204ae0398e40823b092c32c8261164503fe10c8a3300a23ed4052823f02da05040ab8348813303b40288f571e3e437c0f1833b02da021c0ac8215088a051c0a0851501321dd409f40e58026002c68d40b982f60ce2041c0191bb603946fa8fb50432020c30d8f5722a628943668e830ed6182c35f8a0308461a8c28482e90336026c05c40839bea0a3407f8083005604741c38dc91bbe37641698a28823b0b8c127877b10223b9c6ef8dd91bba03ce2568f90810703b410c8a331bea0144226816d01e6142428a851b018e09740528141085202f47768765082a09cc1c88fd501062aac05c40c78432031a07fcdf5051a08645198fb503ce182c11c85f71f86105c07f40e59bb637d414682191466006418791911e8a181c86f86cd0daa105c04386bf0bc60824072811d01ff377c23a8ddc81e312b432d40e180fe3722063c17b1fb102fe78f8086815311fc1b2407b88223c9200cce37003201ec72282191bea3ed440e802b054a0a8c0e48de1009a012c054404d809a026c100808704ea1d5205cc4710f1e361a03dc0b91bc20064722802b1f6a07246fa828d043201ec72a82f91466380404782e31b4a22dc7de81eb055222aa05ccde11c8a385c7da81c91d363de401f80a988a2358a03dce0105c6093c3bc8759080a358a02dc2ab01fd006602d8e3700f6006405380511d3602d40928e451f6a07240548d62816b014400385b301da0644144822481530114175407b8032029c028807b1bca001c6fa8fb50b660a8c16040a780a23b8c0ab85b302620644144829b010e084421d884480f7006406880511d3604946e48dd51b16344c1398d24803338dc00c805b9456391200cce0100a20064054805b017a111c11080f1014d016e0548509003201ec05c8f5700a2001c07685b3016a08646fa8fb50486056402d835706c63ac418f84431ba2147a02dc15900a20a1c0a880d301b609a42a0835500b502d67168e9b064e3c7c3a58087051a05640b340a980a201ec7ab832f0306006405c800701da16cc05a82191f6a090c0ac814706260c5418c80d301b6044c01680a9066a17a205ac6df016a0a340618159028e0b74189824f01b61dfc23f87c91c5a442c6d340b982f60ac442b407b8032031c722401982b601ec7ab80191dc6055c0708ee30b66055c0bd872d01fa0ac48a9823d0672063443583130cfe0d5a00cc50900a23a6c0928019025602e410c8df51f6a0d2414681c902d204cc05f826104961dfc3bc875903fe06542fc81ab03f6) (ReplayFast.packedGroup 6 0x1d2c1468e251c16098c00984890d62203431b86ab1fd502b601e8049015a389203ac075016b029401e8e1f10ba382c835802b1e16004c21f4075814a00f403a40b18f2e015c2008eeb07c101f630d86cd0562439a03ac049196a32e471080b11c16004c03a81711a3e388c05a8e250c2a3b9c35b807d0056102c3af877f0cd20984325886500760ad436687970d460ba41f0407d800a1adc01086151c16119408b808f06c2365c3a182f314360c4c7e1807d0c9640c400f8ffa816b004c131867d0d621de440686691fde18dc3ae870d1c4d02c671083871d5a104471383a108fe3e9471282630cee0924771847a814b029401e8412814b00f405a8d5501e202940588049018f388c303806f1c15029605880f103f618547118cb51972382c01086b7014a11fc06382610c9613fc01d86910d9a108c3cb86a30a120f8418a859f072d031e3b080c704d903c66aa80b103f632d465c8e0b1c4a098c24481530ec2031e171841e816b3e9401e8d5503f601241948e24805302bc01440b18026003c6a4408183f61d7c3b8877f080a07dc12781c9024d00f601e8d6b013a020469480b4810334a40408fa7100e00ac1718d011af209446ba40819af2020469c403d807a34a400b809d1a56375c02480c6807b00f40588d29013a01246e4807f00061bcc73187cb01e103fe10583231f0e0eb2078cddd14ea3722058c03d1a52027402480f10162002c176901300061d7c3bf80ff0cd2384c11a8261150e407c303847f1d4e036406d81e102c6021a07fc04920261dfc3af82ed001619a4130800b0006384c71d8a87039a03ce1e6847f052d03c6024812501620bb480986f30ebe1c4c07883891abe08d42028ead05b103c67098d5f08aa38ea01ec049002e022c01e8dd71a563e94063c2ed1c6500f604580f1100e3e940798ddd208e3764063803d1bbe104411d83a10b2e10ac23f87fd152a361a063c0f31f4a37640458d0f1a8a02f405780c701f700f46ef40c780921bdc38a8ddd208e05d411683b71b0e29a401384a90202031c07d40f381e6201c02490130fe61d7c1768fa51c7607347dc840503f2357c7b28411076e41842f240f3900e3e940458d3104c634b40798fa700560b8c01e84111cce34cc1d087790cee11fc0d440f39a62098c22740f19bb634bc694804905da3902076c46b1bfa12246f540d587fa1d8a063cab503da0b2205ec26b1a1d02d600b8d791ade3a246b940b1802e346c6958e891a6102b61768d1e80ab098c314800f00aa042c1c08a3f0392077c0d885ad0fb61d7c146847f0f92414479340a7850e3e7201ac10b0e4a00d2052c041001e347c710872908a9026e00c8039014a380404d8039003202961c58eac8137391400c838b1caa3ed40e48df5051a00e46f0861d1d06026c2d68a6b04c6392204dc013001e354a01cc0390a1e006201cce010032005c72282191bea3ed478581790392378404d8e291c92098c70b8e4b007238fa04dce451bea0064785828d1f6a07246f08f791c92098c2d68099801e358a00ec17b0281006600e8019145638c200cc01d003216f400e8a2b0132026c6fd8e890469026e00e8a2b1bf6007404c808b013600745158389100e3bec01582e3046a34bc1288e388137062c00e4099803a28ac6ed40839cb23ee2026c00f001633fa019c51502da0582017c1ed100603548968280803b006400e809904b2096c26f802f1c3e006412c8e35003202b43118e8304b237d47da82a30432375c12d881d009a07246cd809b07c200cc13081b10eb6394c041409b803202b412d8df51f6a0a8c10c8d9b096a188c7418dd7103a0134501860b0bee105c7c987a90eb202d204cc02f1c610136009800f1a9a029c02640839c6a38bc4478e0c805f020c00c801d01323ed401780ad0c463a0c0738e271bea0a3412d8d970962388471282a11c1502660418e22811b122439e4083803a039c00c808d04b6137c7da8df504323adc0418623014a3a0c05680b10d8a02f404c825b1b4638f470a809b1c8d02660738013001e002c04c40bd9bea0a3410c881d1d6e12b432d880f0eb202d407280b990ce0f8205acfb5039208640d781eb11763a62058c5f505761daa056cfb51bea3adc187860703b6089c35f831b0bc502960178fb48137122478a408d803a039c04180191c86023404d8ccf1c72390433b81551a5e096c6cf80b50056066c0528013001e38447bc8d5c814b12b437f8f850f1e15743d588170ab214b424184411ffd026e0738623061e094c0c840999a3a354405a809a8107020c6e7408d81ce0a5418782cc8107376c00c801d0c4637d4151825b0432207412c8fb51d0600bc6c380831bce3734433805d07c23442041c4af051a376c433876b0bea17dc36284170cb63e2c449402f852a1adc30584e2803b00746fb8083003a00bc04c80131f6a07246fa828d011a1cc471940999bea0a3400c8e0d1ef23e946ac82c31c65020e00e8dd6805f38c400ec019003a020c058808d005e02646f9402f9f6a37d410c861b1eae454c51286cd005e181c3b585fb0d7e10c435085210b42206c1954099811a026410c8deb1bfe37f415b8369077a345c86f8df8813311347bc8fb5039237d41468219053a37fc6fe8d47095a10143ad875f1022404c7c880991bf1023610c8a331f6a37d400c86150b6a008435b808d000a)))) (q (q (q (ReplayFast.packedGroup 6 0x1360138069005a00f41d1802b1a720d640268d65021e01546bc404d906e400c3d5402d809a3e9c026803d004e00b437f875f0efe017c357805880bf00b437f877f0ebe10441d0847f070e466441b86af1e4a368405d8e46809b00f40138387009a01240308d59000e012437f8a550ebe098c02f40618dfe1d7c3bf86af070e000c1a68e9b01fe017e20281c9038a070c10b80950222042c1598ead1fb901367188097009901660828e32809b000c1a683871c863ab4722402d808e00aa013c04d004e35b4013812d00be00f4013806100c6345c0168deb1bee01d470087970c261adc01086cd084611fc03b86a3084e01646c682fd01f901d66fb83bf1bfe12b40848f16805b00f4013805f1a2e37ac6fb8dfd018e12241b487a1005a37fa031c0271bf5017e03183ff00c6017c01e80271bf6345c6fb8dff095a0124866814f0f6620640408df880c7018403180270f6a3802031c02700c200f47008387022e3ab464c8c9d1a2e37fc6fb84ad1bf6012403a8d8d1dc6351c05781fb057237e43039025061608cc1fe83b707d63ccc0314075895a1e3c3d58f851e520f041e2841b0605009e01380db00c201d424c8d7c81b701d4013803d01b634046b98d6f020e11fc0108d7c820f0efc213811b025235943d084a9095a1c540ee8d7a81b7009c03a8fa51af901d6013807500c200f41ff84990092185c06d40f3878e383a06dce1707b234d203ac03d004e03cc03a90cd1c6e1e9c010847f1c1a0d94695407581b6012437987130c52391403a80651a6a1eac79d82991b49036e86687a70f961adc010847f08da3d4428480db084638541b28d3281b7036c70840f3807a009c07981059f4a38da079c3870c523e940798a6b00eb433440c87b3009234d47258075010238fa079cfa51c890206256908505be416a03ac6f71ca61bfc3f980f2804f009c06b803d00c2009c6808d791ae6098c0408d6f070e29542164027807a018403a80490dfe1dfc08390cd0f4e01247098d3106ca0efc23f80271abe013c101859c80eb012437f877f020e01d207fcd611d5a358a03ac03d00c23e9c1c38d311abe01d41328e411c9238ec1fe830a81030efc131858501fe122402e83690a4e07343d387a309561e043f68e6703a24012030c08100c2002c68b4061805602046b6803d00c202048ab87a7020a345c6f58365021311fc0108e00820b3e947004061810235b4040803d00c2041468b804b1bd60f6c70041058102018401e91570f4e345c063cdfd1bee03fc6f5406180c2020442e8e0080c3020401e8e01070e3ab40638df6804f1bcc38b8713015e07ec52a80610296009a07ac3bf0151031e8ab87b30f960d2c6ff40a98dea1baa03ac3c700e90206040804d807a0394054804d018b10448a140a9801601340728387082230ac69591991a6502060158081007a0f4c6be91550f4e34040548fa51add02060408f0b010200f401580c501ea00ac855877f22ae1e9c3d98e37071a00ac171808f049a09840328da50236416c23f80c71c9503d601e802b0102031485582e30efe455c3d3803d01b603d40548d2a81eb00f4015808f049a098405486151a063ef41b086b70621036e69780a981520082062c0c51c6e455c3e587b31a6a385c1c3862919c6339c06d8a6b1c9503160628fa51c19031631491570f961ecc0628fa51946346c65380db00421adc2348e14818b3e947084081807a00ac023808108ca160406280f50b02041469840f58c420f6469840c58b0239242c086211d06384a040c03d005604242c08e411c6600ac2c080472156455c3d98e4900560b8c0478d311b420f7c723808101ea03146af4109807a00ac2c08e130212160472441098b0238cc698838722ae1f2c3d98cdb19ae036c7568e46820f098c0f78e66820b011c0a691570f4e0d9429a83bf0b021ecc1d383a919ee33d420d841908e503ce1e381cd20b603ca07fc48906c903ce1e385c7043a1eac16340db808e0c24842905b1ea2142c2868419078a3b1a063cc2501e9019669a83bf1c2d00f6032803d1bc10276792862680f703f4158841c80cb019401e8e2880db0a4c25881fd04950196032803d1c0101ae3e587a7057d0196032803d1af9019601e809d0092005c71b807b018e004c69a90130df643343af877f0e362a1c334847f04c20e3472283dd203e019476b80db00da01ac79040658c0e358c03281fb01fd031e04e807b0107201c70b407b809238fc69a81a1001607341768261010639240fd8d6300f6385c079817080eb0734014c041005100f603a803d1b8103163038ea7204a407c04382a9045d0226010849d0b4a022417b80c50a36063a05fc5e9225610d203ac075007a37ca03acd2900e9023621287fc80eb005c01e8df7071200f403a8d6d1d5a01240458d17001637f46ff808d1bf2181c1ee88070f6e37ac24482bd1b1a180c812868f027e04842e886bd03920edc56f85e2811b022c68b80bf011a37aa05fc0490116345c0e690130fe6100c83240759bf600f601e80751b9d01de30a8076816b084c05f40ad83c604d43a540a588fe119c1d88ed880eb00f46b880b500ea029405680c721be1d2c1a28615020a1adc30386010552178a082c21b046e08c47e140c7815a01d401e80c681e3181c75380e305523f0a063c0491a3e002c7d280c6815b01d401e80ad00d2) (ReplayFast.packedGroup 6 0x46646ef4023800a378200fc01f000a02f200fc0051bc200f40028dd71a8a010403a80fa800b007c002837f004e007c01e83a3005a00ec0118d7c8077007c2178004805b007c002803d085e35cc6be838708223ab48cc8d7a803f007c00280131bd600b4013801f007a00ec1d180231c0100ee00f8005001e351a016c02700d2007c002800f007a351c6fb8df9070e38047d28f6509ea37f403083b708fe01da00fc005003e00b40098138805b007c01680c501320012016c50f003d008e310885f07fe125c743816f033e40f428b828f09c1007e002801f0046004c70b4023803e38dc013801f000a003c01e8d6300460e1c1fb84af01763692011c005001e358c208802c803f00f40138005003e008c02186cd0c3611c4009800107463834052802b05c6015420b913f0bbe17ec305803b042e01340438021113a029c23f850902161f140b58d9280ab01647ca802b00aa0b8c7338e1280b30eac44984a91092364a02ac6cd0042227423f8c9f0f2e1c7437c81891b25013670990e71cce0a34158877b1b261cbc13d4043807a001400f84710046004c7068e150086106c20c803d000a004c7068e15095a009c1d180551dc6055c2d9804d0d6e03c401d8063011208f4351834f0551013670a8e0d1c2602b402682631c1e00ec16e806d0cee1a342218d9311e20e7c7d04055807a00140098e0d1c2a12b401383a300560b8c026802101e20d8424e803b0e860bcc189869105c1013670a8ca31c2602b41318e671c1e1dec33b881114d2092432c8655009a13b429682911925010e25690851cfa42bc3d7850908fe1df40108e131cce0b741718ecd0055008e002839b003f009c01e80231f4a10441d0847f070e3ab40348ee300560b8c00f8e351c5e0154719401f870e3b8c756841107ee036c74d801f0069008e0138005001e00f46ae8fa5070e3ab41828069001e356c6ac8d611abe06dc01191991a7a103474d8fbd0e4a04fc02983e100c6146c36986bf0d4900b604e8e82803f1afc05f4005808635f428780431afa00f4013802d0086016400f806f1ae601f40f180050c0e3afc078840880fb0e8c01d807d0d9a186c02b879707c101f66ba8d7b077a28a415b805f88fe00846bc401f808635b40218d7d008635cc01e802700860164037802b005a0e8c047805f1aca0d8401086b71f7a0bcc50d831305c2178c27f86090c0e007c3ec405f811e017c0638d6480bf35e402f8d7480df010c6bb405f84c61b7451c4059808600b46b7404380de0e2c02c8027007a017c785809700fa02547008df900061e9c1de8f3b023612a4021407d80de0164016850f1be101be02c8df700be009c0378059007a00b402480030f661f2c3d38deb0146380403e80a58c361b34058407d80fa008423f8f511fa6046a037c05f00b200f40168027005637dc0238deb00de028e00187a703c61d2c86f86071d7e04840ae8345076e0b3c81382a901a901be02380031bd61e9c3e587b3014a380430d879700de0d8435b80a280df03b42c3806e814b000c3d387cb0f6601f470083610c2a1adc3a180a394360bcc189825680df01bc6c88a391b1d01f603e8e070686381203eca3908ba3822037ca61149e381202fc0591bf500163a581e302420b3c75f901f21be02b404b894f0cca00142ef80a3222a15b40a1405980be00b4013803d0196035c02486ff0ebe1dfc33586af04c2016400187a7074638cc037861301fa1e5c717803b07c20ef43608f8d023501be1d18e370c2a1adc03781510c96181c01d869080b31bfc335826100061e9c1d180a500b2184c07e879700760f84360864f04ae11fc1908395106e034c1de810b1b39016600187a70dfe1d7c3bf86af014a1bf402c81e30e96181c80f833b1e3e3afc0ae828d055a030c6d08323055212bc1f980ea80b31bfc3af877f0d5e000c3d983a31c7600ec530805900fa3682052c6ff0cd609843af877f0d5e000c3d387b3020a041c0f1874b21be181c80f80a51d7e05741a280e3010e16cc19182a907e6193a083c0030f4e041c71e83bd04ce392a083c0030f961ecc22e8f51045a0e946ce41059c8e02b422e8e3a81af383402486ff0ebe1dfc35783a31c26035c70a879701fa00ec1f086c10c26000c3e5866b04c2385c234864e81fb078c33f812081af329c65180030f961ecc37f8817010212b4842905b1ea2383c780841b08320f0c77740cb8196009c01e804901ae1bfc3bf875f0d5e000c3d38e4101fa078c3a590df1e3e0dac8c540fd9c720ef41338e4481af035c71840db895e12b46d140d780061ecc721905b08ba08b41db8e392086367a065c02d1c21025e04b85b4818f0cec05640a583c6181c75f8121076e13c4065409783c61d2c0568661024102560238ee520d600aa031c2e90e860f82016c02d00c635b203bc4ad05b63d42031c02d025a00b40248063007901d6001834c80c737dc1c38003069a01867008ead1bfd00b601680d7005a017e785850f0092016637f875f0efe1abc724404d84c619dc877848709063ffa016c02d1ae60134016802700d20e1c01e8d75085a0e1c0fd8d7d1f4a3ab46bc8d7b04c612b435881b30f961d6c7a880a508dd01360168027009a01a41c3802b1aea10441d0847f05c635f47d28ead1af235ec02ac2630cee0922026c02d009a35a469d82e303f6054c6c08fa51afd)) (q (ReplayFast.packedGroup 6 0x5cc0398d3080cb01946148d351a5e143c30d8ead15663a0c69582c505f6346c19283f500fe019c68091530432340c45c81f30f55019e02487ab1e76161c6814065806e003a031c62100e211e2030c27f039606e40de828505c900f601e827f02ea411c1eb8fc9027e2ad404f821703962f54043405f83b206ec1c385b50036048487e863d07d501663fa85c480ab01246b8404d810e182c0a44047808a3552021cac5004101067568da2807b103424f83a0807709f416b81ba8073022c68b403580923592019c1cb075d00c66fb8d171a8e00b46ff402f83d21344186402d801201d2014d047028a0232013c3750065008e004802880330124734401381360012008c0390009003e00c80048017103425083a0800b001433c800b1bae0014073800b1ad6002c6ef800b1bc2004c008800b000a003c01a825b1b0e372403f8f05051a0bc4311802c801f00140088013001600d412d8d8701c2003a009c00b03020012007c4b1005632b46f0828d001d00466ed800b800a19e40088d73002238dc0058011000a00ec01e400b802238dc0058011004e0012005c031000a00f475b80110092008c1d1865101ba137c25a800b005e3d847828041082e004c7178f45014206fa009c013111901060098f80805f03740178004807b0044718403b84b238d2011c0230063004471b402784b6366a011c01107ce0012008c0111afa00440028027002200140118d7b04b235da011c023095e0374002800b1d6e0e8c00880130ca2137c018819b1e0a0bc414d8e6903ea07c41548b20806312bc15e805f1e51009e12d8d64804700446be800507e2004600280e70022008c002800b1c96009c12d8da2804f004c86687b30f96390c5308a4f1c7a391c80f82948047004400580050046039c72540238026433401887cb0f4e0964713802714ea008a018c049007600c4011403b891200f47114031804e037c71140279a52389a011c0e71c8d0046011800b00260014013803100220e346d282a51f7a046405b8e49056e0ef403280c71c7d00c60248027004612b40058013000a096c00880311b420da401d4031800a096c0058eb700260a541bb837d07c201e46814011809212b407490cd0022206437186e70ca90046256878f1f0a1bdc3d580110a1a142c20c872f07760efc0b58a12804f3914011800b000a009c02484ad00260af40958f288047008c7148049000a002c0118041071200c2020c489007b004c001806a80633b847244023800a096c01880231b2d00ee01a8d0280630014311800b002600c478282f1051a00b6024802c8063001412d86510b7a137c2588eb7005f00ac0c2816b11363a62016c4b10dee067437e402784b6367a008c4af1e521e1479d8f7f090a12041dc841b0061003e75a8869213d002e0078e0d001e35bc00280e7001e385c005800f000a004401a80e48023003c708400b8016003c70b80051c22096c21c8d931c2a012437b88111ca603a47948785210a416c276852d194e106c20c83b71ffe19d42e88e0f07860d04763400f8016009c0078011000a00b401a8e36805b38c4007c01100d2003c1c383a3000a0c147428e991ac63d9420883b707d2033423f81731c95009e0028027201a38da013c00b000a3a0c311861f070e392c003803f00e9002e013802d1c1600140738e1f001600140178e29006a347a017ce451aee001401d802f086e0e1c0eb80071dc6219c75b84df005606142008d9702d600f42588e2a807b29cc55b81a5034e2a04548806704de06647c48a8a8077003c6ab402f8016348a016c005004e00b401780e51c2e00d63118eb703220a6c05c402f9c2200b609b80270023002c0088d34804f009c6b780111af9009e01680271c5100b600280df005a009c71b402d805a009c041402d806a009c0028e3f1c2e392c823802d1b4a1ddc1528fbd0426071409b81e7053e0784396808d083a05fc017402d8092338c1c484b10f0a1bdc794881108fe14b477090191c9234d433b90ad14d2120c2ad802c806b009c722402d879e3ffa013c0050046403470540238b7a0012008d00d000b00146e080051ad600140088de0803f12d432f906c8023143c0028dd7000a008c6ed801f004e01fc0088035005a008c01e8005003e009c03f8011006a376c86f82170e960a346ef8d45095a055c1c28111221d00d63a5828d007a001401a833b05a100d61688ddf1a8a042c01a84ad02c60e12013c03d000a008c6ed8027005600b46ed8ddf219a1ecc40c8080804f007c01e80050046376c04780270c361b34020803b0676361a020c67f0cde0ac46c3403b808e343c07a8ddc804f42ac3bf802722ae1ecc6ef83df1a1d007e002801f1b9100b6366861b0c0e464402b8ea70169009e55c874a804700146ec803d000a007c0138dc90046376c6eb82d3014a28a46ef4027800a3764002801f1b92008c6eb8005007a0b441698a29021601ec6ef4023807a001400f80e11b92375c6ec80b3077a0b4c1ca401f8046007c0348387007a00146ed8fa51d5a143c0168fbd0e4a0f8435f8027055210442f44027803e00f40028ddb00d23e941c38ead0a1e00b47de872507c20ddc182802701923a6c6eb8ddf233204bc76f905e805b375c6ee8dd91bbe361c54a9003108d009e1c38186803f00146f0885d004600146eb803d003e0e1c00284111d5a) (ReplayFast.packedGroup 6 0x840de806d0086009c2ee8ea7005a38c2021c26110ba00862878021002606ec0de806d03aa081436a8ea7042e176c2fd80430d4a0cf40e34043802200040099127007200542b6915f0a4216842a08ca8807700d400985b3070e0e2c010803b04c206f403686d51d4e1d0c54d403b80020e2c1c3819b00260b1401c803b001a00a201dc013058a0e1c00880391b26382c6f58e1500861fa201ac0131d5a143c1c380210f2e3f24036912d050500a60088001005600e439180611b1a37cc2a787aa804300040cd8028800300840098001006a00ec711805503e607d40f880471bea086410391271f8e0d8c57f40358026004401a804503e607d40f88d9f1bea3ed410c8d3d1f920b2c103816d15fd00ee010803b0096000400980210072005402481f303ea07c40288387009901467568efb1af5013616283f51172234c456833f06f20ba4196404b802600e41db804500960b14021404b870e3d9407f403b8042045c01c803b078e0f040258293096a01240fa906d100a16ac3bd85650e5e10840bb80ee8097004c1628df8807712d432880010026008400881030f5e1df40f981f503e241b46fd8aa5041e143c103821909be2c02000c013004238a47008025003600040fa801e8037004c01c83b7077e0f1c70b8e3f03b2006a000ce4b000200ec70b8387228a3bec00c403b9c8a00dc71b88210f52398c01c805d072639241fe879704fe072c177804c804300e401080130076385c714800d077e009479d87ab096a01c471b403b804200e42878029058a00ec7058e1f1c4200341e68c3f01520d9a01dc2c5002200e4021803b001a00246c98e0d1a96281452380850a1211fc0e98ee880870efc079403b8022010c01d8d92808700e43d58e2f0f5a3cec20b84a9096a38d430d86cd227e0d4c02b860b018500ee0088d9b0152000c6d087a7008500a600880391c463844718800d077e1eac6cf402180421ed400880391c8a38a470080371e16004c725805f1c9238fc03b8da48043004401c8027082200847148e371ac6002437b80031ca61f2c16a8da48043009c208800f070e004401c8ead004238d470f8d9b1ab20b1425a81e51c5d00861c38ead004e10440078011007200a423f80211db20edc16280331b2e37cc7128e271aaa388414984b1001201ca019c3871d5a004401c80db006636346a380090f5500ce01c838700223cec00480ff1abe34f403b8d5a805b009c208802d007100a601983871d5a009c208800f002200e41628fa500520f1c6ce8d5b001220da019c3871d5a009c208800f002200e41628fa50052036c52382231a7900a60088d971be638947138a951c41009e0078387073a0e841db847f004e3ab40198e23005238c2019c39d074213f401c80151d060b1403c83f88053004406d8fec804f00447148e37148e3692012c0111b4900765ed84f68023004400e80251d4600cc1628039004e3844006808500ca07240158e39079a012c08687e0804b003c23e8004803b00440128e45004e0044012801d033600a4232800f00760b1471c80511c463b5c2f3805310c20192028c039004e38441e6814f0de612a4256871303ba390a012c025007600ca014c50f1c61009e0088027081a101c208805100b600a4007803b006638c2014c011004e1034203805100b600a4208838700723ab40078e9b007600fc019802d9aba390c0168e2280c31c8c6fb405b860212fc031405180a2009472240518052009c208801100720b147228fbd00de179c03083750392097c2fe819b1ac638a471f800900a100a60ba8027081a101c014801708220ff401c83d7027e134c00785e71de609542bd805b037a07e46ae90a71aed016e896805b00c9009e03a8e45004e0096012822b001d01e622f8453232901d603a8027070e01d474c802480eb21740078011070e00e4049839d033635741db80091c620b147568e4300ea388c2f380c103920754011814910c235da013c06f040a1fe200ec039001a00246a74011803a009c122800f08960042013c0271c8a3ea46fd4027803a009c0124059879a0e3a027c6791c6d009e0688004804b00148a98010803b3a8c02c8079003a081c0e582ab02fa03dc0808861038a0724012401d809e3a8c00e802703a606e2013c16d010e0aac0be80f70282033c0de401d809e00e400a8377004e1afc17485e30bd2116c00e4079809e3a8c01c80151f7a3f240e5816d010e009c35f85e30bd2182400ec007037a0e1c18e801d082901667518e4500673ef47e48032803b00741e5404f9d46179c02782ab00c9014601c83c700060162027c5e71d46013c07b817d00c9013e08085e70392013c0288ea300ca3ef4012c0391aba35dc00480af004a1c541c14077878e211a039c2a71f2101c601b8e4a80df3ef41728fc90f720712034ceb70275019617281cb1f9d00e603280391852003c33c80108073019469a803900cf143c00740399a5e34cc2878d2b058a34b403382fb1a3e3b9c74c8d31007201ac0348d0080db3a8c07c406b89ee37d410c8f79015501a62f381c900d2346c0ba83b720ca1fc440a800b0052068c681406980fe2a8a033cd2f0a1e34ac2568d2d00ce346c7d28d311fda101c7518069039206e42ee8ea7039501a633b84ad07a20edc76c847f03da11ac85786d30f86105c3f585c30be5019e6968325035a))) (q (q (ReplayFast.packedGroup 4 0x2acc00e80411b3a01646d0401d801a40441168e468037006c00080131a52005c0078ab30712004401c8e11003a364c70a8e0d1c260b146b782930962383c10f8f910056204477183831a95006e0008013002e007c00d800b1c61007e00080130022002c6cf401b8002007c0098d290036002c720401f8002004c559800b1c85006e0008175076e005c00785e70392201c009829309620f2471c800b82ea0f5c1ea8017001e179c0ea800b00ca04fc36b8217084a17ea009c0010712005c00785b50072391470080251c6e004c7258627052612c401e8e17003a0034047802b1dc600641388f2901223f9a009c0171c6e0e2401c8a6b1c92004c70b800d06f5004e0ba83b71c8a005c00780390bce451401781c903aa358c2068023027a35f47ab81ca800300e40008013005600847148e01004a006c171801f1c9600dc71b808f1042385c3d991451ac600248aa40218a1e008401d80350002004c0088039058a3b9c013819b005200346c98e0b1bd6385470780771c25009e01d80351dce004c1628001002200e400a80270822066c018802d1c3e366c71a8e3300ee38ba018c0311be500b6000819b00763b9c00982c5004200d40158039005a35540048722805b004401c8033076e0f1c76c8d9d1c7a11fc7464021806a004c00082610336) (ReplayFast.packedGroup 3 0x400c884d001d000e23280010022002c0018da5000e367a005c0011c923904003c069001d000e00187cb08ca0004003800f11b6057c725400788ca41f415e847f001e00040088039002a236c13c8e1701b2064c08a4001802200e400a8001002e003c0098ab31a52001c6c68dfb1bee37fc6fe82c500d6083c0058deb001a0af2003c01b0002004c6948017001e2acc00882c5000e38c47218e391b3e311472040078002005c00782c51d460e242f380650392006c003803f002634a455980391d4e17f400e8e351c6638bc7f187f3211500760088001002e003c16283890bce072400d8007007e00e400680131a52)) (q (ReplayFast.packedGroup 1 0x2001c4650002000c00788db04f2391403682a31be9000e00080390006002400288db04f2449c6b1400388ca001c00080031e9a18b408f800e800f) (ReplayFast.packedGroup 0 0x800311b6019c001c003009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26761 : (runProg 6 (evenMask 217) (s26761,get4 s26761 0) p26761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h83 h85 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s26761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u118 Z1137 118),Z5061,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1942,Z5800,Z1942,Z1942⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R (R Z7711 u37 37) u61 61) u101 101),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z299 u66 66),Z4164,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1349 74),Z5216,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2138,Z6359,Z2138,Z2138⟩,Z3081⟩,⟨⟨Z565,Z4735,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5425,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨Z764,Z4926,Z764,Z764⟩,⟨(R u96 Z1655 96),Z5612,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z7157 u61 61),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3561⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,⟨(R u32 Z1209 32),Z5094,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2001 u37 37) u55 55),Z5862,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u113 Z2936 113),(R (R Z7770 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z341,Z4276,Z341,Z341⟩,⟨(R u83 Z1395 83),Z5259,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u74 Z2180 74),Z6525,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z3152 u117 117)⟩,⟨⟨Z628,Z4763,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5458,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2343 u101 101),Z6850,(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3386⟩,⟨⟨Z883,Z4964,Z883,Z883⟩,⟨(R (R Z1763 u66 66) u114 114),Z5642,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z7374 u37 37) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),Z5138,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z6018,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,(R (R (R Z7812 u37 37) u55 55) u101 101),Z2984,Z2984⟩⟩,⟨⟨Z385,Z4432,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5303,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,(R Z6585 u55 55),Z2223,Z2223⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z665 u73 73),Z4807,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z5492,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),Z6949,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4996,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1825,Z5681,Z1825,Z1825⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7514 u37 37) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3697⟩⟩,⟨⟨⟨Z268,Z4060,Z268,Z268⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6133,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3029⟩,⟨⟨Z519,Z4588,Z519,Z519⟩,⟨(R u21 Z1480 21),Z5375,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2240,(R (R Z6624 u37 37) u101 101),Z2240,Z2240⟩,Z3262⟩,⟨⟨Z707,Z4907,Z707,Z707⟩,⟨(R u32 Z1636 32),Z5575,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R (R Z7014 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3496⟩,⟨⟨(R u83 Z1024 83),Z5029,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1852,Z5733,Z1852,Z1852⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R (R Z7545 u37 37) u61 61) u101 101),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1141 118),Z5065,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1963,Z5816,Z1963,Z1963⟩,⟨(R u118 Z2869 118),Z7730,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z310,Z4184,Z310,Z310⟩,⟨(R u74 Z1353 74),Z5228,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2144,(R (R Z6370 u37 37) u101 101),Z2144,Z2144⟩,Z3093⟩,⟨⟨(R Z591 u10 10),Z4739,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5436,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z6787,Z2295,Z2295⟩,Z3333⟩,⟨⟨Z773,Z4932,Z773,Z773⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5619,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2462 48),Z7318,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3572⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3874,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1216 32),Z5100,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2013,Z5943,Z2013,Z2013⟩,⟨Z2946,(R (R (R Z7775 u37 37) u61 61) u101 101),Z2946,Z2946⟩⟩,⟨⟨(R Z349 u67 67),Z4308,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1402,Z5263,Z1402,Z1402⟩,⟨Z2189,(R (R Z6540 u37 37) u101 101),Z2189,Z2189⟩,(R Z3157 u117 117)⟩,⟨⟨Z638,Z4769,Z638,Z638⟩,⟨Z1572,Z5466,Z1572,Z1572⟩,⟨(R Z2347 u101 101),(R Z6855 u61 61),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3395⟩,⟨⟨Z900,Z4979,Z900,Z900⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5654,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z7403 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3988,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5142,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2045 48),Z6037,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2993 u114 114),(R (R (R Z7816 u37 37) u61 61) u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z403,Z4468,Z403,Z403⟩,⟨(R u96 Z1440 96),Z5312,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R (R Z6604 u37 37) u101 101),Z2228,Z2228⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R Z670 u73 73),Z4843,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),Z5498,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z6992,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3451⟩,⟨⟨Z989,Z5006,Z989,Z989⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨Z2671,(R (R Z7523 u37 37) u101 101),Z2671,Z2671⟩,Z3704⟩⟩,⟨⟨⟨Z277,Z4080,Z277,Z277⟩,⟨(R Z1328 u10 10),Z5185,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6142,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3037⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4628,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1502,Z5382,Z1502,Z1502⟩,⟨(R u48 Z2247 48),(R (R (R Z6628 u37 37) u61 61) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z724,Z4911,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5589,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z7075,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3514⟩,⟨⟨(R u21 Z1044 21),Z5036,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1859,Z5742,Z1859,Z1859⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7688,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3852,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1180 83),Z5070,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u118 Z1969 118),Z5837,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2891,(R (R (R Z7744 u37 37) u55 55) u101 101),Z2891,Z2891⟩⟩,⟨⟨(R Z326 u3 3),Z4204,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1373,Z5241,Z1373,Z1373⟩,⟨Z2164,(R Z6385 u55 55),Z2164,Z2164⟩,Z3103⟩,⟨⟨(R u74 Z605 74),Z4749,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1535 32),Z5442,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,Z6804,Z2327,Z2327⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4937,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1727,Z5626,Z1727,Z1727⟩,⟨(R u48 Z2468 48),Z7350,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3614⟩⟩,⟨⟨⟨Z186,Z3878,Z186,Z186⟩,⟨(R u96 Z1229 96),Z5109,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2023,Z5966,Z2023,Z2023⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7799 u37 37) u55 55) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z4344,Z359,Z359⟩,⟨(R u83 Z1406 83),Z5267,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2205,Z6561,Z2205,Z2205⟩,(R Z3181 u61 61)⟩,⟨⟨Z647,Z4774,Z647,Z647⟩,⟨(R u32 Z1577 32),Z5472,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R (R Z6860 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3425⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4984,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5665,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z7455,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1281,Z5146,Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z6066,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2999⟩,⟨⟨(R u74 Z498 74),Z4512,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1450 96),Z5343,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R (R (R Z6614 u37 37) u55 55) u101 101),Z2232,Z2232⟩,Z3250⟩,⟨⟨(R Z694 u10 10),Z4868,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1627 32),Z5515,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),Z6999,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩,⟨⟨(R Z1014 u19 19),Z5014,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1843,Z5707,Z1843,Z1843⟩,⟨(R (R Z2675 u114 114) u115 115),Z7536,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3715⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,⟨Z1337,Z5197,Z1337,Z1337⟩,⟨Z2110,(R (R Z6261 u37 37) u101 101),Z2110,Z2110⟩,(R Z3049 u115 115)⟩,⟨⟨Z544,Z4684,Z544,Z544⟩,⟨Z1511,Z5389,Z1511,Z1511⟩,⟨(R u48 Z2260 48),(R Z6650 u61 61),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z739,Z4916,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5597,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R (R Z7137 u37 37) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3524⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5042,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1865,Z5746,Z1865,Z1865⟩,⟨Z2833,(R Z7696 u61 61),Z2833,Z2833⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨Z154,Z3857,Z154,Z154⟩,⟨(R u83 Z1193 83),Z5077,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1984,Z5845,Z1984,Z1984⟩,⟨(R u113 Z2928 113),Z7751,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z334,Z4228,Z334,Z334⟩,⟨(R Z1385 u19 19),Z5252,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u74 Z2172 74),(R (R Z6501 u37 37) u101 101),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3135⟩,⟨⟨Z620,Z4757,Z620,Z620⟩,⟨(R u96 Z1549 96),Z5449,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,Z6833,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4954,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5636,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R Z7369 u61 61),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3882,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z5122,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u101 101),(R (R Z6000 u37 37) u101 101),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2973,(R (R (R Z7804 u37 37) u55 55) u101 101),Z2973,Z2973⟩⟩,⟨⟨Z378,Z4384,Z378,Z378⟩,⟨(R u32 Z1418 32),Z5293,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2214,(R (R Z6571 u37 37) u101 101),Z2214,Z2214⟩,Z3190⟩,⟨⟨Z658,Z4779,Z658,Z658⟩,⟨(R u32 Z1581 32),Z5476,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),(R (R Z6893 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4990,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨Z2645,(R (R Z7465 u37 37) u101 101),Z2645,Z2645⟩,Z3675⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,⟨(R Z1302 u81 81),Z5160,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2067 112),Z6076,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4548,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5353,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2236,(R (R Z6618 u37 37) u101 101),Z2236,Z2236⟩,Z3254⟩,⟨⟨(R u74 Z703 74),Z4892,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1631 32),Z5566,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),(R (R Z7009 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3488⟩,⟨⟨(R u83 Z1019 83),Z5020,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u118 Z2774 118),(R (R Z7540 u37 37) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3733⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4148,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1341 74),Z5211,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2133 u73 73),Z6313,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3075⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4716,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1517 u85 85),Z5403,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2274 112),Z6717,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3320⟩,⟨⟨Z749,Z4921,Z749,Z749⟩,⟨(R u96 Z1650 96),Z5606,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R (R Z7149 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3553⟩,⟨⟨Z1095,Z5050,Z1095,Z1095⟩,⟨Z1869,Z5777,Z1869,Z1869⟩,⟨(R Z2837 u117 117),(R (R Z7706 u37 37) u101 101),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3831,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1138,Z5062,Z1138,Z1138⟩,⟨(R (R Z1948 u37 37) u54 54),Z5801,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R Z2865 u55 55),Z7716,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z300,Z4168,Z300,Z300⟩,⟨(R u74 Z1350 74),Z5217,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2139,Z6361,Z2139,Z2139⟩,Z3082⟩,⟨⟨(R Z586 u10 10),Z4736,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1522 32),Z5432,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),(R (R Z6771 u37 37) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327⟩,⟨⟨Z765,Z4927,Z765,Z765⟩,⟨(R u96 Z1656 96),Z5615,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R (R Z7299 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R u32 Z1210 32),Z5096,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2002 u55 55),Z5868,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2937 113),(R (R (R Z7772 u37 37) u55 55) u101 101),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z346,Z4280,Z346,Z346⟩,⟨(R u83 Z1397 83),Z5260,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R u74 Z2181 74),(R (R Z6537 u37 37) u101 101),(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3153 u117 117)⟩,⟨⟨Z632,Z4764,Z632,Z632⟩,⟨(R u96 Z1560 96),Z5459,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,(R Z6852 u55 55),Z2344,Z2344⟩,Z3392⟩,⟨⟨Z894,Z4973,Z894,Z894⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R (R Z7375 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3976,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),Z5139,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z6022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,(R (R (R Z7813 u37 37) u55 55) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z386,Z4436,Z386,Z386⟩,⟨(R u32 Z1430 32),Z5304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,Z6589,Z2224,Z2224⟩,Z3207⟩,⟨⟨(R Z666 u73 73),Z4808,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z5493,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z6950,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4997,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1826,Z5685,Z1826,Z1826⟩,⟨(R (R Z2650 u50 50) u51 51),Z7515,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3699⟩⟩,⟨⟨⟨Z270,Z4064,Z270,Z270⟩,⟨Z1316,Z5181,Z1316,Z1316⟩,⟨(R u112 Z2076 112),(R (R Z6137 u37 37) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3031⟩,⟨⟨Z522,Z4600,Z522,Z522⟩,⟨(R u21 Z1483 21),Z5376,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2241,(R (R (R Z6625 u37 37) u61 61) u101 101),Z2241,Z2241⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z714 74),Z4908,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1637 32),Z5579,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z7015 u37 37) u61 61) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3508⟩,⟨⟨(R u83 Z1025 83),Z5030,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1853,Z5736,Z1853,Z1853⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7550,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u85 85),Z5067,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1966 118),Z5817,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2870 118),(R (R Z7733 u37 37) u101 101),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z320,Z4188,Z320,Z320⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨(R Z2158 u10 10),(R (R Z6372 u37 37) u101 101),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3099⟩,⟨⟨(R u74 Z593 74),Z4740,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1532 32),Z5437,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,Z6796,Z2302,Z2302⟩,Z3335⟩,⟨⟨Z774,Z4933,Z774,Z774⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2464 48),(R Z7319 u61 61),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3575⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3875,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1218 32),Z5104,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2020,(R Z5951 u61 61),Z2020,Z2020⟩,⟨Z2959,(R Z7792 u55 55),Z2959,Z2959⟩⟩,⟨⟨(R Z351 u67 67),Z4328,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u83 Z1403 83),Z5264,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2191,Z6541,Z2191,Z2191⟩,Z3158⟩,⟨⟨(R Z639 u9 9),Z4770,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1573 32),Z5467,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R (R Z6856 u37 37) u101 101),Z2348,Z2348⟩,Z3397⟩,⟨⟨(R Z904 u17 17),Z4980,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5656,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z7436 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3992,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5143,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6045,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2994 u114 114),(R (R (R Z7817 u37 37) u61 61) u101 101),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z404,Z4476,Z404,Z404⟩,⟨(R u96 Z1444 96),Z5321,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R (R Z6606 u37 37) u101 101),Z2229,Z2229⟩,(R Z3236 u55 55)⟩,⟨⟨Z671,Z4854,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5501,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R (R Z6993 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452⟩,⟨⟨Z1002,Z5007,Z1002,Z1002⟩,⟨Z1832,Z5696,Z1832,Z1832⟩,⟨Z2672,Z7524,Z2672,Z2672⟩,Z3706⟩⟩,⟨⟨⟨Z281,Z4100,Z281,Z281⟩,⟨(R Z1330 u10 10),Z5186,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6237,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3044⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4644,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1504,Z5383,Z1504,Z1504⟩,⟨(R u48 Z2249 48),Z6630,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z735,Z4912,Z735,Z735⟩,⟨(R u96 Z1643 96),Z5590,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R (R Z7087 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3515⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5037,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1860,Z5743,Z1860,Z1860⟩,⟨Z2821,(R (R Z7689 u37 37) u101 101),Z2821,Z2821⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1181 83),Z5071,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u118 Z1970 118),Z5838,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2921 113),(R (R Z7745 u37 37) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z328,Z4212,Z328,Z328⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨(R u74 Z2169 74),Z6390,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3104⟩,⟨⟨(R u74 Z606 74),Z4751,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1546 96),Z5444,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R Z6805 u61 61),Z2328,Z2328⟩,Z3351⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4940,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5631,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),(R (R Z7354 u37 37) u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3615⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,⟨(R u96 Z1232 96),Z5110,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u101 101),Z5974,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7800 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z365,Z4348,Z365,Z365⟩,⟨Z1409,Z5272,Z1409,Z1409⟩,⟨Z2208,(R Z6566 u61 61),Z2208,Z2208⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z648,Z4775,Z648,Z648⟩,⟨(R u32 Z1578 32),Z5473,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R (R Z6861 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3427⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4985,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5666,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),(R (R Z7461 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4024,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1284,Z5147,Z1284,Z1284⟩,⟨(R u112 Z2061 112),(R (R Z6070 u37 37) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3018⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4516,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5347,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,(R (R (R Z6615 u37 37) u55 55) u101 101),Z2233,Z2233⟩,Z3251⟩,⟨⟨Z695,Z4870,Z695,Z695⟩,⟨(R u32 Z1628 32),Z5516,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z7000 u61 61),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨(R u83 Z1016 83),Z5015,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1844,Z5711,Z1844,Z1844⟩,⟨(R (R Z2676 u114 114) u115 115),Z7537,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3716⟩⟩,⟨⟨⟨Z288,Z4136,Z288,Z288⟩,⟨Z1338,Z5202,Z1338,Z1338⟩,⟨Z2112,(R (R Z6262 u37 37) u101 101),Z2112,Z2112⟩,(R Z3051 u115 115)⟩,⟨⟨Z548,Z4688,Z548,Z548⟩,⟨(R Z1513 u85 85),Z5397,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2261 48),Z6701,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3317⟩,⟨⟨Z740,Z4917,Z740,Z740⟩,⟨(R u96 Z1647 96),Z5598,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R (R Z7145 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3536⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5045,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1866,Z5761,Z1866,Z1866⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7697 u37 37) u101 101),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨Z156,Z3859,Z156,Z156⟩,⟨(R Z1198 u85 85),Z5083,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1995,Z5846,Z1995,Z1995⟩,⟨(R u113 Z2930 113),(R Z7758 u61 61),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z335,Z4232,Z335,Z335⟩,⟨(R u83 Z1388 83),Z5253,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u74 Z2177 74),(R (R Z6502 u37 37) u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3137⟩,⟨⟨Z621,Z4758,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5453,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2337,(R (R Z6840 u37 37) u101 101),Z2337,Z2337⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4957,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u114 114),Z5637,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2474 112),(R (R Z7370 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3883,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5127,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2028,Z6002,Z2028,Z2028⟩,⟨Z2975,(R (R Z7805 u37 37) u101 101),Z2975,Z2975⟩⟩,⟨⟨Z379,Z4400,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5297,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R (R Z6572 u37 37) u101 101),Z2217,Z2217⟩,Z3191⟩,⟨⟨Z659,Z4780,Z659,Z659⟩,⟨(R u32 Z1582 32),Z5480,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z6894,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4992,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1820,Z5678,Z1820,Z1820⟩,⟨Z2646,(R (R Z7466 u37 37) u101 101),Z2646,Z2646⟩,Z3680⟩⟩,⟨⟨⟨Z262,Z4048,Z262,Z262⟩,⟨(R (R Z1304 u73 73) u81 81),Z5167,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z6078,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4556,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5357,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,(R (R Z6619 u37 37) u101 101),Z2237,Z2237⟩,Z3255⟩,⟨⟨(R u74 Z704 74),Z4904,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1632 32),Z5567,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),(R (R Z7010 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3489⟩,⟨⟨(R u83 Z1021 83),Z5024,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1848,Z5720,Z1848,Z1848⟩,⟨(R u118 Z2775 118),(R (R (R Z7542 u37 37) u55 55) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3735⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4152,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1343 74),Z5212,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2134 u73 73),(R (R Z6317 u37 37) u101 101),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3077⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4732,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1518 u85 85),Z5407,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2275 112),Z6720,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3321⟩,⟨⟨Z761,Z4922,Z761,Z761⟩,⟨(R u96 Z1651 96),Z5607,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R (R Z7150 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3555⟩,⟨⟨(R u21 Z1101 21),Z5056,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1870,Z5788,Z1870,Z1870⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7708 u37 37) u55 55) u101 101),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1139 118),Z5063,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1950 u54 54),Z5805,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2866 u54 54),Z7720,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z308,Z4172,Z308,Z308⟩,⟨Z1351,Z5220,Z1351,Z1351⟩,⟨Z2141,Z6365,Z2141,Z2141⟩,Z3086⟩,⟨⟨(R Z588 u10 10),Z4737,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1523 32),Z5433,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨Z771,Z4930,Z771,Z771⟩,⟨(R u96 Z1658 96),Z5616,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),Z7311,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3566⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3868,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1212 32),Z5097,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2009,Z5879,Z2009,Z2009⟩,⟨(R u113 Z2939 113),(R (R Z7773 u37 37) u101 101),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4288,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u83 Z1400 83),Z5261,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u74 Z2182 74),(R (R Z6538 u37 37) u101 101),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3155 u117 117)⟩,⟨⟨Z633,Z4767,Z633,Z633⟩,⟨(R u96 Z1561 96),Z5462,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2345 u101 101),Z6853,(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3393⟩,⟨⟨Z895,Z4974,Z895,Z895⟩,⟨Z1770,Z5646,Z1770,Z1770⟩,⟨(R u112 Z2479 112),(R (R (R Z7376 u37 37) u61 61) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3980,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1254,Z5140,Z1254,Z1254⟩,⟨(R u48 Z2039 48),(R Z6026 u61 61),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R (R (R (R Z7814 u37 37) u55 55) u61 61) u101 101),Z2988,Z2988⟩⟩,⟨⟨Z391,Z4444,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5305,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z6597 u61 61),Z2226,Z2226⟩,Z3211⟩,⟨⟨(R Z667 u73 73),Z4811,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),Z5494,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R (R Z6951 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5000,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1827,Z5687,Z1827,Z1827⟩,⟨(R (R Z2651 u50 50) u51 51),Z7519,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3701⟩⟩,⟨⟨⟨Z275,Z4068,Z275,Z275⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨Z2083,(R (R Z6138 u37 37) u101 101),Z2083,Z2083⟩,Z3032⟩,⟨⟨Z531,Z4604,Z531,Z531⟩,⟨Z1498,Z5377,Z1498,Z1498⟩,⟨Z2242,(R (R (R Z6626 u37 37) u61 61) u101 101),Z2242,Z2242⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z716 74),Z4909,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1638 32),Z5587,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),(R (R Z7060 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3509⟩,⟨⟨Z1031,Z5034,Z1031,Z1031⟩,⟨Z1854,Z5737,Z1854,Z1854⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7563 u55 55) u61 61),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨(R u118 Z1967 118),Z5822,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2878 118),(R (R Z7741 u37 37) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z321 u3 3),Z4192,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨(R Z2159 u10 10),Z6373,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3100⟩,⟨⟨(R u74 Z594 74),Z4742,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1533 32),Z5438,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,Z6797,Z2308,Z2308⟩,Z3337⟩,⟨⟨Z775,Z4935,Z775,Z775⟩,⟨Z1712,Z5623,Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R (R Z7345 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3579⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,⟨(R u32 Z1219 32),Z5105,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,Z5954,Z2021,Z2021⟩,⟨Z2962,(R (R Z7793 u55 55) u61 61),Z2962,Z2962⟩⟩,⟨⟨(R Z352 u67 67),Z4332,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u83 Z1404 83),Z5265,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2203,Z6542,Z2203,Z2203⟩,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨(R Z644 u9 9),Z4771,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5468,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4981,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z5657,Z1796,Z1796⟩,⟨(R u112 Z2484 112),(R (R Z7445 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4000,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5144,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6046,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2996 u114 114),(R (R Z7839 u55 55) u61 61),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z405,Z4500,Z405,Z405⟩,⟨(R u96 Z1445 96),Z5331,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R (R Z6608 u37 37) u101 101),Z2230,Z2230⟩,Z3248⟩,⟨⟨Z679,Z4861,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5502,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),Z6994,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3454⟩,⟨⟨Z1005,Z5010,Z1005,Z1005⟩,⟨Z1834,Z5697,Z1834,Z1834⟩,⟨Z2673,Z7529,Z2673,Z2673⟩,Z3708⟩⟩,⟨⟨⟨Z282,Z4116,Z282,Z282⟩,⟨(R Z1333 u10 10),Z5193,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6253,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3046 u115 115)⟩,⟨⟨(R Z537 u3 3),Z4652,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨Z1505,Z5384,Z1505,Z1505⟩,⟨(R u48 Z2253 48),Z6642,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z736,Z4913,Z736,Z736⟩,⟨(R u96 Z1644 96),Z5592,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R (R Z7120 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3519⟩,⟨⟨(R u21 Z1050 21),Z5040,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1863,Z5744,Z1863,Z1863⟩,⟨Z2822,Z7690,Z2822,Z2822⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨Z141,Z3855,Z141,Z141⟩,⟨(R u83 Z1191 83),Z5072,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z1972 u101 101),Z5841,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u113 Z2924 113),(R (R Z7746 u37 37) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z329,Z4216,Z329,Z329⟩,⟨(R Z1381 u19 19),Z5247,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2170,Z6393,Z2170,Z2170⟩,Z3132⟩,⟨⟨Z616,Z4752,Z616,Z616⟩,⟨(R u96 Z1547 96),Z5445,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,Z6830,Z2331,Z2331⟩,Z3352⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4946,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5632,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7360,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3880,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5111,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2025 u101 101),Z5986,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7801 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z372,Z4364,Z372,Z372⟩,⟨Z1413,Z5280,Z1413,Z1413⟩,⟨Z2209,(R (R Z6569 u37 37) u101 101),Z2209,Z2209⟩,(R Z3184 u54 54)⟩,⟨⟨Z652,Z4777,Z652,Z652⟩,⟨(R u32 Z1579 32),Z5474,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6862 u37 37) u61 61) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3430⟩,⟨⟨Z920,Z4986,Z920,Z920⟩,⟨(R (R Z1817 u67 67) u115 115),Z5667,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R Z7462 u37 37) u101 101),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,Z3658⟩⟩,⟨⟨⟨Z247,Z4028,Z247,Z247⟩,⟨Z1293,Z5152,Z1293,Z1293⟩,⟨(R u112 Z2064 112),(R (R Z6072 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4520,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5351,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2234,(R (R (R Z6616 u37 37) u55 55) u101 101),Z2234,Z2234⟩,Z3252⟩,⟨⟨(R Z697 u10 10),Z4883,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1629 32),Z5519,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R (R Z7001 u37 37) u101 101),Z2401,Z2401⟩,Z3465⟩,⟨⟨(R u83 Z1017 83),Z5016,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1845,Z5712,Z1845,Z1845⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7538 u61 61),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3719⟩⟩,⟨⟨⟨Z289,Z4140,Z289,Z289⟩,⟨(R u74 Z1339 74),Z5203,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2121,(R Z6290 u61 61),Z2121,Z2121⟩,Z3052⟩,⟨⟨Z557,Z4692,Z557,Z557⟩,⟨(R Z1514 u85 85),Z5398,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2269 112),(R Z6705 u61 61),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3318⟩,⟨⟨Z747,Z4918,Z747,Z747⟩,⟨(R u96 Z1648 96),Z5602,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3540⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5046,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z1867,Z5768,Z1867,Z1867⟩,⟨(R (R Z2835 u115 115) u117 117),Z7699,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨Z1201,Z5091,Z1201,Z1201⟩,⟨(R (R Z1998 u37 37) u55 55),Z5852,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u113 Z2933 113),(R (R Z7765 u55 55) u61 61),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z336,Z4236,Z336,Z336⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨(R u74 Z2178 74),(R (R Z6503 u37 37) u101 101),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3138⟩,⟨⟨Z622,Z4760,Z622,Z622⟩,⟨(R u96 Z1557 96),Z5454,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6846,Z2340,Z2340⟩,Z3384⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4959,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5638,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2475 112),(R (R Z7371 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3620⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3884,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),Z5132,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2029 u101 101),Z6006,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2976,(R (R Z7806 u37 37) u101 101),Z2976,Z2976⟩⟩,⟨⟨Z380,Z4408,Z380,Z380⟩,⟨(R u32 Z1420 32),Z5298,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z6574,Z2218,Z2218⟩,(R u118 Z3192 118)⟩,⟨⟨Z660,Z4782,Z660,Z660⟩,⟨(R u96 Z1599 96),Z5488,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R (R Z6924 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4994,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1821,Z5679,Z1821,Z1821⟩,⟨Z2647,(R (R (R Z7467 u37 37) u61 61) u101 101),Z2647,Z2647⟩,Z3684⟩⟩,⟨⟨⟨Z263,Z4052,Z263,Z263⟩,⟨(R (R Z1305 u73 73) u81 81),Z5172,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z6090,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3026⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨Z2238,(R (R Z6620 u37 37) u101 101),Z2238,Z2238⟩,Z3260⟩,⟨⟨Z705,Z4905,Z705,Z705⟩,⟨(R u32 Z1633 32),Z5570,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7012 u37 37) u55 55) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3493⟩,⟨⟨(R u83 Z1022 83),Z5027,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1850,Z5724,Z1850,Z1850⟩,⟨(R u118 Z2776 118),(R (R Z7543 u37 37) u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3756⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1347 74),Z5213,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2135 u73 73),(R (R Z6318 u37 37) u101 101),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3078⟩,⟨⟨(R Z563 u67 67),Z4733,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1519,Z5411,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6721,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3323⟩,⟨⟨Z762,Z4923,Z762,Z762⟩,⟨(R u96 Z1652 96),Z5610,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7151 u37 37) u61 61) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3559⟩,⟨⟨Z1133,Z5057,Z1133,Z1133⟩,⟨Z1924,Z5796,Z1924,Z1924⟩,⟨Z2840,(R (R Z7709 u37 37) u101 101),Z2840,Z2840⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3842,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u118 Z1140 118),Z5064,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1962 118),Z5809,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2867 118),Z7721,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z309,Z4176,Z309,Z309⟩,⟨(R u74 Z1352 74),Z5224,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2142,(R (R Z6369 u37 37) u101 101),Z2142,Z2142⟩,Z3092⟩,⟨⟨Z590,Z4738,Z590,Z590⟩,⟨(R u32 Z1530 32),Z5434,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),(R (R Z6785 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331⟩,⟨⟨Z772,Z4931,Z772,Z772⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7312 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3569⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3873,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1215 32),Z5098,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,(R (R Z5923 u37 37) u101 101),Z2010,Z2010⟩,⟨Z2942,(R (R Z7774 u37 37) u101 101),Z2942,Z2942⟩⟩,⟨⟨(R Z348 u67 67),Z4300,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u83 Z1401 83),Z5262,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2183,(R (R Z6539 u37 37) u101 101),Z2183,Z2183⟩,(R Z3156 u117 117)⟩,⟨⟨Z634,Z4768,Z634,Z634⟩,⟨Z1570,Z5463,Z1570,Z1570⟩,⟨(R Z2346 u101 101),Z6854,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3394⟩,⟨⟨Z897,Z4977,Z897,Z897⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5653,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z7394 u55 55) u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1255,Z5141,Z1255,Z1255⟩,⟨(R u48 Z2041 48),Z6030,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2991,(R (R Z7815 u37 37) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z392,Z4464,Z392,Z392⟩,⟨(R u32 Z1432 32),Z5306,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R (R Z6602 u37 37) u101 101),Z2227,Z2227⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨(R Z669 u73 73),Z4831,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),Z5497,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R (R Z6984 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5001,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1828,Z5692,Z1828,Z1828⟩,⟨(R (R Z2652 u50 50) u51 51),Z7522,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3703⟩⟩,⟨⟨⟨Z276,Z4072,Z276,Z276⟩,⟨Z1325,Z5184,Z1325,Z1325⟩,⟨Z2084,(R (R Z6140 u37 37) u101 101),Z2084,Z2084⟩,Z3035⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4616,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1499,Z5381,Z1499,Z1499⟩,⟨(R u48 Z2243 48),(R (R (R Z6627 u37 37) u61 61) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z721,Z4910,Z721,Z721⟩,⟨(R u32 Z1639 32),Z5588,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),(R (R Z7074 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3510⟩,⟨⟨Z1041,Z5035,Z1041,Z1041⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7564,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3850,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5069,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1968,Z5826,Z1968,Z1968⟩,⟨(R u118 Z2879 118),(R (R Z7742 u37 37) u101 101),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z322 u3 3),Z4196,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1363,Z5235,Z1363,Z1363⟩,⟨(R Z2162 u10 10),Z6374,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3101⟩,⟨⟨(R u74 Z595 74),Z4745,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1534 32),Z5441,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z6798 u37 37) u101 101),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3339⟩,⟨⟨Z777,Z4936,Z777,Z777⟩,⟨Z1723,Z5624,Z1723,Z1723⟩,⟨(R u48 Z2467 48),Z7347,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3613⟩⟩,⟨⟨⟨Z185,Z3877,Z185,Z185⟩,⟨(R u32 Z1221 32),Z5107,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2022,Z5958,Z2022,Z2022⟩,⟨Z2965,(R (R Z7797 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z354,Z4336,Z354,Z354⟩,⟨Z1405,Z5266,Z1405,Z1405⟩,⟨Z2204,Z6543,Z2204,Z2204⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨Z646,Z4773,Z646,Z646⟩,⟨(R u32 Z1576 32),Z5471,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z6859 u37 37) u55 55) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3424⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4982,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z5658,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2485 112),(R (R Z7453 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5145,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6061,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2997 u114 114),(R (R Z7850 u55 55) u61 61),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 Z497 74),Z4508,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1446 96),Z5342,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,(R (R (R Z6613 u37 37) u55 55) u101 101),Z2231,Z2231⟩,Z3249⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5508,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z6997 u55 55),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3455⟩,⟨⟨(R Z1010 u19 19),Z5011,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1837,Z5701,Z1837,Z1837⟩,⟨Z2674,(R (R Z7531 u37 37) u101 101),Z2674,Z2674⟩,Z3710⟩⟩,⟨⟨⟨Z283,Z4124,Z283,Z283⟩,⟨(R u74 Z1336 74),Z5195,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6257,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3047 u115 115)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4668,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1508,Z5385,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z6646,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z737,Z4915,Z737,Z737⟩,⟨(R u96 Z1645 96),Z5596,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R Z7129 u37 37) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3522⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5041,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z1864,Z5745,Z1864,Z1864⟩,⟨Z2823,Z7691,Z2823,Z2823⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨Z152,Z3856,Z152,Z152⟩,⟨(R u83 Z1192 83),Z5074,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1977,Z5842,Z1977,Z1977⟩,⟨(R u113 Z2927 113),(R (R (R Z7747 u37 37) u61 61) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z330,Z4220,Z330,Z330⟩,⟨(R Z1382 u19 19),Z5251,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u74 Z2171 74),Z6497,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3134⟩,⟨⟨Z618,Z4754,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5447,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R (R Z6831 u37 37) u101 101),Z2333,Z2333⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4951,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5633,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7362 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3881,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5116,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u101 101),(R (R Z5998 u37 37) u101 101),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7802 u37 37) u61 61) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4380,Z377,Z377⟩,⟨(R u32 Z1414 32),Z5286,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,(R (R Z6570 u37 37) u101 101),Z2212,Z2212⟩,(R u118 Z3189 118)⟩,⟨⟨Z653,Z4778,Z653,Z653⟩,⟨(R u32 Z1580 32),Z5475,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R Z6879 u55 55),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3432⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4989,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨Z2628,(R (R (R Z7464 u37 37) u55 55) u101 101),Z2628,Z2628⟩,Z3672⟩⟩,⟨⟨⟨Z258,Z4032,Z258,Z258⟩,⟨(R (R Z1301 u73 73) u81 81),Z5157,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6074,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4536,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5352,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,(R (R Z6617 u37 37) u101 101),Z2235,Z2235⟩,Z3253⟩,⟨⟨(R u74 Z702 74),Z4888,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1630 32),Z5537,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2402 48),(R Z7005 u55 55),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3467⟩,⟨⟨(R u83 Z1018 83),Z5019,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1846,Z5716,Z1846,Z1846⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7539 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3721⟩⟩,⟨⟨⟨Z293,Z4144,Z293,Z293⟩,⟨Z1340,Z5209,Z1340,Z1340⟩,⟨(R Z2131 u73 73),Z6293,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3054⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4708,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1516 u85 85),Z5402,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2273 112),(R Z6707 u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3319⟩,⟨⟨Z748,Z4920,Z748,Z748⟩,⟨(R u96 Z1649 96),Z5603,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7148 u37 37) u55 55) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3543⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5049,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1868,Z5773,Z1868,Z1868⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7705 u37 37) u101 101),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨(R u32 Z1203 32),Z5092,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1999 u37 37),Z5855,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u113 Z2934 113),(R (R Z7769 u37 37) u101 101),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z340,Z4248,Z340,Z340⟩,⟨(R u83 Z1394 83),Z5258,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2179,(R (R Z6504 u37 37) u101 101),Z2179,Z2179⟩,Z3147⟩,⟨⟨Z627,Z4762,Z627,Z627⟩,⟨(R u96 Z1558 96),Z5455,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2342 u101 101),(R (R Z6848 u37 37) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3385⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4960,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5641,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2476 112),(R (R (R Z7373 u37 37) u55 55) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3632⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R u96 Z1244 96),Z5133,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),(R Z6014 u55 55),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2979,(R (R (R Z7807 u37 37) u61 61) u101 101),Z2979,Z2979⟩⟩,⟨⟨Z382,Z4416,Z382,Z382⟩,⟨(R u32 Z1424 32),Z5301,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2219,Z6577,Z2219,Z2219⟩,(R u118 Z3193 118)⟩,⟨⟨Z664,Z4805,Z664,Z664⟩,⟨(R u96 Z1600 96),Z5489,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R (R Z6938 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨(R u83 Z967 83),Z4995,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1822,Z5680,Z1822,Z1822⟩,⟨Z2648,Z7512,Z2648,Z2648⟩,Z3688⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,⟨(R (R Z1306 u73 73) u81 81),Z5173,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),Z6113,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3028⟩,⟨⟨Z518,Z4584,Z518,Z518⟩,⟨(R u21 Z1474 21),Z5368,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2239,(R (R Z6622 u37 37) u101 101),Z2239,Z2239⟩,Z3261⟩,⟨⟨Z706,Z4906,Z706,Z706⟩,⟨(R u32 Z1634 32),Z5571,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2406 48),(R (R Z7013 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3495⟩,⟨⟨(R u83 Z1023 83),Z5028,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1851,Z5727,Z1851,Z1851⟩,⟨(R u118 Z2780 118),(R (R Z7544 u37 37) u101 101),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3758⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4160,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1348,Z5215,Z1348,Z1348⟩,⟨Z2136,Z6357,Z2136,Z2136⟩,Z3080⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4734,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),Z5420,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R (R Z6723 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨Z763,Z4924,Z763,Z763⟩,⟨(R u96 Z1653 96),Z5611,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z7155,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3560⟩,⟨⟨(R u118 Z1134 118),Z5058,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1937,Z5797,Z1937,Z1937⟩,⟨(R (R Z2862 u54 54) u55 55),(R (R Z7710 u37 37) u101 101),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26761 ok26761)
