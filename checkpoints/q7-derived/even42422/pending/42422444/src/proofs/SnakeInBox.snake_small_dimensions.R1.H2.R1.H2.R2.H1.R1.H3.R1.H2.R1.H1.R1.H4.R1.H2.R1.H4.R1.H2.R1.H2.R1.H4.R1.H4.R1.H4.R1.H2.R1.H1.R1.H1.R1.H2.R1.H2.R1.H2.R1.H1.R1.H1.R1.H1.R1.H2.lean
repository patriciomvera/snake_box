import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s11515 : Store4 := (node (node (node (node (node (lf 90117) (lf 1663171) (lf 3457357) (lf 108864805060676)) (node (lf 100066162573463) (lf 64327135158341) (lf 1116982328255512604) (lf 100066162573463)) (node (lf 57727112241161) (lf 132506789159081) (lf 111063828299809) (lf 57727112241161)) (node (lf 135802505322647) (lf 140204578889967) (lf 13557153806) (lf 135802505322647))) (node (node (lf 109962438312073) (lf 113263121064130) (lf 3178857) (lf 134153707094086)) (node (lf 50031738707979) (lf 5973401685) (lf 837764099630121004) (lf 50031738707979)) (node (lf 385035) (lf 13577380161131920359472) (lf 1044909887320277000) (lf 385035)) (node (lf 16711622825) (lf 3449251) (lf 1126034057596928026) (lf 16711622825))) (node (node (lf 112160656195725) (lf 113263389532354) (lf 3187075) (lf 135255903780982)) (node (lf 87421577519247) (lf 2072795) (lf 1080962877555081268) (lf 87421577519247)) (node (lf 130854635831471) (lf 9298276040563618513108) (lf 78074720927756) (lf 130854635831471)) (node (lf 8389107771) (lf 3178789) (lf 130855441039396) (lf 8389107771))) (node (node (lf 96766755192972) (lf 131405532684431) (lf 1134996725959720976) (lf 96766755192972)) (node (lf 1315079681447600132) (lf 1876163) (lf 1135017068199903304) (lf 1315079681447600132)) (node (lf 32439284441139) (lf 136905708437688) (lf 115458116829196) (lf 32439284441139)) (node (lf 12819325111) (lf 3326259) (lf 127556905664550) (lf 12819325111)))) (node (node (node (lf 2483101701) (lf 46734143692805) (lf 3227987) (lf 130855441301572)) (node (lf 10330573028833030774806) (lf 1745093) (lf 837759151492251678) (lf 10330573028833030774806)) (node (lf 101716168319113) (lf 1080992018976014504) (lf 127556905664545) (lf 101716168319113)) (node (lf 135252682399894) (lf 1056893) (lf 9002902903167637831702) (lf 135252682399894))) (node (node (lf 1812062219) (lf 48933166964805) (lf 3457393) (lf 14094516306)) (node (lf 119857371906203) (lf 8120901705) (lf 954857689941966892) (lf 119857371906203)) (node (lf 97318390243469) (lf 16175136944) (lf 108860778528776) (lf 97318390243469)) (node (lf 34638576115739) (lf 3244303) (lf 11006165028) (lf 34638576115739))) (node (node (lf 43433863553039) (lf 44535388872717) (lf 3416479) (lf 135254024044626)) (node (lf 104464276209806) (lf 1745053) (lf 963870386754863158) (lf 104464276209806)) (node (lf 3288702993) (lf 1684412239320891446) (lf 84671790792716) (lf 3288702993)) (node (lf 8389107757) (lf 3211559) (lf 1126015366570065956) (lf 8389107757))) (node (node (lf 12080873624) (lf 5436448841) (lf 774708756574732316) (lf 12080873624)) (node (lf 1026915284316102818) (lf 16443580645) (lf 981897979403911246) (lf 1026915284316102818)) (node (lf 1482805) (lf 1144052860663513306) (lf 738668406764765198) (lf 1482805)) (node (lf 12819292335) (lf 3473729) (lf 16778870822) (lf 12819292335)))) (node (node (node (lf 4630814725) (lf 1026932878649893058) (lf 3424597) (lf 16778821700)) (node (lf 101165338640520) (lf 47834326425623) (lf 774711505823563816) (lf 101165338640520)) (node (lf 828759099802157192) (lf 139654084813006) (lf 76974940848136) (lf 828759099802157192)) (node (lf 8120639541) (lf 3195139) (lf 1098989369820086294) (lf 8120639541))) (node (node (lf 24740957921293) (lf 57729259970569) (lf 3309941) (lf 130857454616680)) (node (lf 1279055281669775386) (lf 16846119123) (lf 1135001675037114412) (lf 1279055281669775386)) (node (lf 96768634421388) (lf 16577880275) (lf 13557104648) (lf 96768634421388)) (node (lf 138001528610971) (lf 3424537) (lf 137449959637028) (lf 138001528610971))) (node (node (lf 95668115996815) (lf 112713499443340) (lf 3359103) (lf 95668115996815)) (node (lf 270361) (lf 1135026967093543068) (lf 954865386523361338) (lf 270361)) (node (lf 11879702673) (lf 1144050661371822294) (lf 90169349013516) (lf 11879702673)) (node (lf 12685058221) (lf 3326247) (lf 1099009161968910372) (lf 12685058221))) (node (node (lf 1237015) (lf 1728595) (lf 837759151358033948) (lf 1237015)) (node (lf 161631296618535) (lf 16443547813) (lf 981902377450422358) (lf 161631296618535)) (node (lf 12685058213) (lf 2072701) (lf 891790796242862094) (lf 12685058213)) (node (lf 1564857) (lf 3178821) (lf 134156391448614) (lf 1564857)))) (node (node (node (lf 110511187435657) (lf 179225630408775) (lf 3440993) (lf 130855441317958)) (node (lf 50031738724379) (lf 135254360342726) (lf 981877088682983464) (lf 50031738724379)) (node (lf 385069) (lf 1974385) (lf 909817293809418248) (lf 385069)) (node (lf 12416622761) (lf 3293443) (lf 1044946174559977498) (lf 12416622761))) (node (node (lf 42334217805837) (lf 127556839325892) (lf 3309943) (lf 16376217716)) (node (lf 1286299) (lf 16846119067) (lf 1135002774548742190) (lf 1286299)) (node (lf 4228243495) (lf 68727597867061) (lf 127552476479496) (lf 4228243495)) (node (lf 137451705688218) (lf 3277083) (lf 9002902910864219226148) (lf 137451705688218))) (node (node (lf 82209907429036952849072140) (lf 1504253957957607438) (lf 774708755769425936) (lf 82209907429036952849072140)) (node (lf 29140078370853) (lf 8523604047) (lf 1135009371618508858) (lf 29140078370853)) (node (lf 16174686381) (lf 2039929) (lf 909834886264160268) (lf 16174686381)) (node (lf 1564735) (lf 3162419) (lf 130855171833894) (lf 1564735))) (node (node (lf 1252047979033116695) (lf 185823505596499) (lf 954852741669879836) (lf 1252047979033116695)) (node (lf 26940786663461) (lf 1621361844068098088) (lf 84671052791834) (lf 26940786663461)) (node (lf 1499191) (lf 16980599029) (lf 1107963581577871374) (lf 1499191)) (node (lf 1515697) (lf 3211591) (lf 115462277578802) (lf 1515697))))) (node (node (node (node (lf 17314168836) (lf 1728707) (lf 3539279) (lf 945866985576218692)) (node (lf 117658348617879) (lf 1531287650886656082) (lf 1134996726765027356) (lf 117658348617879)) (node (lf 89464347826477860678565896) (lf 136904835670185) (lf 111063828799556) (lf 89464347826477860678565896)) (node (lf 104465954168982) (lf 140204511707326) (lf 15973072910) (lf 104465954168982))) (node (node (lf 1006739467) (lf 117661167575234) (lf 3309929) (lf 135253218738246)) (node (lf 10404224882845128286218) (lf 5973401673) (lf 900814494413422636) (lf 10404224882845128286218)) (node (lf 483339) (lf 13577380161131920359472) (lf 1107960283042988040) (lf 483339)) (node (lf 1531963) (lf 3482023) (lf 891802890870767652) (lf 1531963))) (node (node (lf 112161729937549) (lf 119860459299010) (lf 3219847) (lf 1108019662308687988)) (node (lf 105014031999119) (lf 1794205) (lf 1135006073083625524) (lf 105014031999119)) (node (lf 3288719401) (lf 9298276040563618513076) (lf 82472767504396) (lf 3288719401)) (node (lf 4094074909) (lf 3260709) (lf 1098989370759610404) (lf 4094074909))) (node (node (lf 96766755176584) (lf 113813011087502) (lf 774708756306296856) (lf 96766755176584)) (node (lf 99517413531813) (lf 1876131) (lf 927853684363739212) (lf 99517413531813)) (node (lf 168228903354419) (lf 136905708339384) (lf 127552744914956) (lf 168228903354419)) (node (lf 12819325103) (lf 3391797) (lf 1654822) (lf 12819325103)))) (node (node (node (lf 4630585349) (lf 1459208065542299652) (lf 3277139) (lf 1107996572161851460)) (node (lf 10330573028833030774792) (lf 2007253) (lf 878304192522305566) (lf 10330573028833030774792)) (node (lf 128105521160357) (lf 1117020815994978472) (lf 127556905869416) (lf 128105521160357)) (node (lf 1515577) (lf 1056889) (lf 945866982489210902) (lf 1515577))) (node (node (lf 122891) (lf 57729259987013) (lf 3482023) (lf 130855978221650)) (node (lf 119859250954395) (lf 8120901657) (lf 981879287706239020) (lf 119859250954395)) (node (lf 103915460010125) (lf 16577896691) (lf 1126008767621152776) (lf 103915460010125)) (node (lf 4228341787) (lf 3490065) (lf 130852889870372) (lf 4228341787))) (node (node (lf 9961593105863934074890) (lf 182524299550732) (lf 3473789) (lf 135255500439656)) (node (lf 104464276177038) (lf 2072781) (lf 963877534855512118) (lf 104464276177038)) (node (lf 7583703057) (lf 1684415537855774774) (lf 738667307253137420) (lf 7583703057)) (node (lf 8389107741) (lf 3227943) (lf 15973253156) (lf 8389107741))) (node (node (lf 14228357272) (lf 7583965261) (lf 783715955829489692) (lf 14228357272)) (node (lf 1026919682362613922) (lf 15638241477) (lf 1135020366734786638) (lf 1026919682362613922)) (node (lf 64324987412517) (lf 1144052860663513274) (lf 909817294212071438) (lf 64324987412517)) (node (lf 17114325151) (lf 3506497) (lf 137453047005222) (lf 17114325151)))) (node (node (node (lf 1122313) (lf 1026937276696404162) (lf 3391835) (lf 945866985710436422)) (node (lf 1269787) (lf 65426781003799) (lf 810740302842593320) (lf 1269787)) (node (lf 1044936280432255140) (lf 139654084812974) (lf 6051171642093026263048) (lf 1044936280432255140)) (node (lf 8120639513) (lf 3219847) (lf 90170288537626) (lf 8120639513))) (node (node (lf 42333143965709) (lf 110514274869385) (lf 3211639) (lf 1099005865984163944)) (node (lf 10478020867438799962124) (lf 14698569883) (lf 1144008874291871788) (lf 10478020867438799962124)) (node (lf 103365905588364) (lf 16846315731) (lf 1107996568135319560) (lf 103365905588364)) (node (lf 104466222637210) (lf 3490073) (lf 11006263332) (lf 104466222637210))) (node (node (lf 113260302041231) (lf 1695823) (lf 3383707) (lf 113260302041231)) (node (lf 270353) (lf 6376087639) (lf 963872585778118714) (lf 270353)) (node (lf 16174686383) (lf 1144050661371822262) (lf 1071946880663191564) (lf 16174686383)) (node (lf 12685058205) (lf 3408169) (lf 1108016361223667748) (lf 12685058205))) (node (node (lf 1252030385236410391) (lf 50033618231379) (lf 900809546141335580) (lf 1252030385236410391)) (node (lf 161631833489447) (lf 1908841) (lf 1135024764781297750) (lf 161631833489447)) (node (lf 16443220149) (lf 1711438235534524476) (lf 9529769998) (lf 16443220149)) (node (lf 1564849) (lf 3195205) (lf 135255903092774) (lf 1564849)))) (node (node (node (lf 110512261243017) (lf 179226167279687) (lf 3473761) (lf 115462009143366)) (node (lf 32437673615371) (lf 118211594469526) (lf 1134999476013858856) (lf 32437673615371)) (node (lf 483373) (lf 1657395039200673872) (lf 90169080578056) (lf 483373)) (node (lf 12416622745) (lf 3318163) (lf 13557252122) (lf 12416622745))) (node (node (lf 95118293082253) (lf 110514207752328) (lf 3342711) (lf 16510435446)) (node (lf 1286285) (lf 138003407790235) (lf 837768497676632116) (lf 1286285)) (node (lf 3154436111) (lf 1675405039931916340) (lf 1108016359344619528) (lf 3154436111)) (node (lf 1548349) (lf 3391773) (lf 1126008769500200996) (lf 1548349))) (node (node (lf 79724190736521) (lf 131405532717255) (lf 837759150552727568) (lf 79724190736521)) (node (lf 29139809902597) (lf 8523603999) (lf 918844286085726280) (lf 29139809902597)) (node (lf 11879653521) (lf 66528440393833) (lf 107761535320076) (lf 11879653521)) (node (lf 4228341815) (lf 3195187) (lf 1098987168514752550) (lf 4228341815))) (node (node (lf 100615985504407) (lf 1089988771796639938) (lf 963859940924637212) (lf 100615985504407)) (node (lf 31338833174565) (lf 1621361843598065704) (lf 137449288507418) (lf 31338833174565)) (node (lf 30239992635415) (lf 139105067245757) (lf 137448483241998) (lf 30239992635415)) (node (lf 104466222612656) (lf 3260743) (lf 1654834) (lf 104466222612656))))) (node (node (node (node (lf 1589410) (lf 1613893) (lf 3162451) (lf 1044946177378549828)) (node (lf 117659959230615) (lf 1745107) (lf 774708756708950046) (lf 117659959230615)) (node (lf 97318121808009) (lf 1117024664621449416) (lf 115462277578785) (lf 97318121808009)) (node (lf 135252682408119) (lf 140204243271870) (lf 90170020102166) (lf 135252682408119))) (node (node (lf 1812045835) (lf 117661570228418) (lf 3285391) (lf 16778838086)) (node (lf 10404369013426501148682) (lf 5973385289) (lf 918828892922937388) (lf 10404369013426501148682)) (node (lf 1342104577880981514) (lf 132507192074417) (lf 137448080588808) (lf 1342104577880981514)) (node (lf 33539064487963) (lf 3514795) (lf 111061680570404) (lf 33539064487963))) (node (node (lf 112161730035853) (lf 119860593516738) (lf 3375485) (lf 137455463907446)) (node (lf 87421510402190) (lf 1745101) (lf 837769597188259894) (lf 87421510402190)) (node (lf 7583703087) (lf 9150688575524852891828) (lf 7231817308207136849932) (lf 7583703087)) (node (lf 8389107765) (lf 3309861) (lf 1107996570014367780) (lf 8389107765))) (node (node (lf 12147990681) (lf 5436465229) (lf 734173611149213724) (lf 12147990681)) (node (lf 125905692598437) (lf 1990819) (lf 963882481382768716) (lf 125905692598437)) (node (lf 168229171789875) (lf 136905574121656) (lf 134149814779916) (lf 168229171789875)) (node (lf 12819325087) (lf 3350935) (lf 134153975529510) (lf 12819325087)))) (node (node (node (lf 2483134469) (lf 1459212463588810756) (lf 3293523) (lf 115461874925636)) (node (lf 10268893321) (lf 1761367) (lf 918823944785068062) (lf 10268893321)) (node (lf 128104447385737) (lf 140203907735759) (lf 1654817) (lf 128104447385737)) (node (lf 3825655849) (lf 1056881) (lf 1044946174291542038) (lf 3825655849))) (node (node (lf 221195) (lf 40136939708425) (lf 3506545) (lf 137453047988306)) (node (lf 1286173) (lf 1794139) (lf 1080958479508570156) (lf 1286173)) (node (lf 846773498580074636) (lf 16846332147) (lf 945866981549686792) (lf 846773498580074636)) (node (lf 3959840795) (lf 3211543) (lf 1098968476816818212) (lf 3959840795))) (node (node (lf 96217938927759) (lf 13758980237) (lf 3506557) (lf 2048238)) (node (lf 270367) (lf 1679517) (lf 981884785264377910) (lf 270367)) (node (lf 11879702701) (lf 140204444672215) (lf 7305649320498383061004) (lf 11879702701)) (node (lf 12685107381) (lf 3260711) (lf 135250937036836) (lf 12685107381))) (node (node (lf 14228553880) (lf 5436448785) (lf 810737553593761820) (lf 14228553880)) (node (lf 1026919682631049378) (lf 15638241445) (lf 981901277938794580) (lf 1026919682631049378)) (node (lf 11363716799950966136868) (lf 1135045111048782010) (lf 90169483231246) (lf 11363716799950966136868)) (node (lf 96718788214909369626001440) (lf 3522881) (lf 16509747238) (lf 96718788214909369626001440)))) (node (node (node (lf 40134926016521) (lf 1026937276964839618) (lf 3318163) (lf 1044946177512767558)) (node (lf 32437673631771) (lf 135804116164759) (lf 837761900606865448) (lf 32437673631771)) (node (lf 1044931881915941000) (lf 131957436039342) (lf 738665108229881864) (lf 1044931881915941000)) (node (lf 12416639129) (lf 3227907) (lf 111061009580058) (lf 12416639129))) (node (node (lf 42334217707533) (lf 128106595147913) (lf 3252619) (lf 1108013065238921320)) (node (lf 1279055281669775372) (lf 16846119115) (lf 810743601377476654) (lf 1279055281669775372)) (node (lf 103365704188044) (lf 2007157) (lf 137452510576648) (lf 103365704188044)) (node (lf 137451705696443) (lf 3522841) (lf 108862657576996) (lf 137451705696443))) (node (node (lf 113261375783055) (lf 44535523106831) (lf 3539327) (lf 113261375783055)) (node (lf 1351843) (lf 6376087631) (lf 981886984287633466) (lf 1351843)) (node (lf 11879686313) (lf 1117028513516011702) (lf 9395552268) (lf 11879686313)) (node (lf 16980091061) (lf 3506473) (lf 111063962533926) (lf 16980091061))) (node (node (lf 1252047977422454807) (lf 185823237144659) (lf 918823944650850332) (lf 1252047977422454807)) (node (lf 161631833538599) (lf 62129453998121) (lf 1135026963804553306) (lf 161631833538599)) (node (lf 16443154597) (lf 208915800236092) (lf 130851413475342) (lf 16443154597)) (node (lf 1548473) (lf 3293509) (lf 1108019656671526950) (lf 1548473)))) (node (node (node (lf 109961364504713) (lf 179226167328839) (lf 3514795) (lf 127556637229126)) (node (lf 50029859659787) (lf 135254360342678) (lf 783720904101576748) (lf 50029859659787)) (node (lf 368651) (lf 1657395039200673840) (lf 9002749773083725561864) (lf 368651)) (node (lf 16711622837) (lf 3326211) (lf 115459056353306) (lf 16711622837))) (node (node (lf 112711552868493) (lf 1044945627757707400) (lf 3408249) (lf 2048202)) (node (lf 1302559) (lf 1794261) (lf 918833290969448500) (lf 1302559)) (node (lf 131404458745999) (lf 1675407238955171892) (lf 1126034056388968456) (lf 131404458745999)) (node (lf 4094124085) (lf 3490077) (lf 1044946175231066148) (lf 4094124085))) (node (node (lf 97316511015053) (lf 113813078204559) (lf 918823943845543952) (lf 97316511015053)) (node (lf 1315075283132653572) (lf 12987084340326780502048) (lf 918844288233209928) (lf 1315075283132653572)) (node (lf 16174686377) (lf 113643749955257345633878072) (lf 1044946173620453388) (lf 16174686377)) (node (lf 4228341791) (lf 3277107) (lf 1107994367903711270) (lf 4228341791))) (node (node (lf 118208171548823) (lf 1089990970819895490) (lf 981874339434151964) (lf 118208171548823)) (node (lf 22542605918217) (lf 136905372803273) (lf 137449289293850) (lf 22542605918217)) (node (lf 65424633258023) (lf 2089087) (lf 909834886398377998) (lf 65424633258023)) (node (lf 1614019) (lf 3293511) (lf 2048050) (lf 1614019))))) (node (node (node (node (lf 872488965) (lf 46734412161093) (lf 3195219) (lf 13557596228)) (node (lf 1253401) (lf 14295916741) (lf 819744752982736926) (lf 1253401)) (node (lf 128104984289445) (lf 1117024664621449384) (lf 115462277963858) (lf 128104984289445)) (node (lf 135252279746710) (lf 1056895) (lf 909834886935248918) (lf 135252279746710))) (node (node (lf 106507) (lf 1646665) (lf 3408241) (lf 1099009164250611782)) (node (lf 102265185861787) (lf 5973385241) (lf 927836092177694764) (lf 102265185861787)) (node (lf 3020201997) (lf 16175186096) (lf 909834885995724808) (lf 3020201997)) (node (lf 4228341811) (lf 3547567) (lf 1044925280483065892) (lf 4228341811))) (node (node (lf 25840603766799) (lf 1679437) (lf 3391869) (lf 127557442535506)) (node (lf 104464276209814) (lf 2072789) (lf 900819991971561526) (lf 104464276209814)) (node (lf 3288703017) (lf 9298262528114529304756) (lf 7748326142271943819276) (lf 3288703017)) (node (lf 4094009373) (lf 3162407) (lf 137452510806052) (lf 4094009373))) (node (node (lf 14295670937) (lf 5436465225) (lf 756694358065217564) (lf 14295670937)) (node (lf 810742502202319010) (lf 133056209371298) (lf 1135019267223158860) (lf 810742502202319010)) (node (lf 168229171806259) (lf 140204578660539) (lf 16778362892) (lf 168229171806259)) (node (lf 17114325179) (lf 3408193) (lf 135253487173670) (lf 17114325179)))) (node (node (node (lf 4630618117) (lf 1459212463857246212) (lf 3342675) (lf 135253084520516)) (node (lf 101715094462601) (lf 65426781003847) (lf 981874339568369694) (lf 101715094462601)) (node (lf 128105521160329) (lf 140203907735727) (lf 1654913) (lf 128105521160329)) (node (lf 3825639465) (lf 3162371) (lf 13557219350) (lf 3825639465))) (node (node (lf 1155085) (lf 57729259986953) (lf 3277173) (lf 15570911336)) (node (lf 10478020867438799962124) (lf 190221820583962) (lf 1116987276527599660) (lf 10478020867438799962124)) (node (lf 103365905588388) (lf 16846348531) (lf 1044946173352017928) (lf 103365905588388)) (node (lf 138001394393243) (lf 3277079) (lf 1107975676205776932) (lf 138001394393243))) (node (node (lf 113810124972175) (lf 13758931085) (lf 3539325) (lf 16779214964)) (node (lf 270365) (lf 2072733) (lf 918836589504331834) (lf 270365)) (node (lf 11879702697) (lf 136905775308983) (lf 909817294077853708) (lf 11879702697)) (node (lf 12685107373) (lf 3309863) (lf 16778559524) (lf 12685107373))) (node (node (lf 14228553884) (lf 7583965201) (lf 819744752848519196) (lf 14228553884)) (node (lf 30239724216359) (lf 16443547845) (lf 1135023665269669972) (lf 30239724216359)) (node (lf 12416622757) (lf 1144052310303523002) (lf 1071946880797409294) (lf 12416622757)) (node (lf 1564861) (lf 3547567) (lf 2048038) (lf 1564861)))) (node (node (node (lf 92919001391241) (lf 1630279) (lf 3408225) (lf 13557612614)) (node (lf 50029859676187) (lf 135804116066455) (lf 900827139132686376) (lf 50029859676187)) (node (lf 1044936279962452104) (lf 139654017433774) (lf 7305649318299359805448) (lf 1044936279962452104)) (node (lf 16711622839) (lf 3260675) (lf 137449288646682) (lf 16711622839))) (node (node (lf 42333143932933) (lf 128106595131529) (lf 3277175) (lf 1949898)) (node (lf 10537361549) (lf 14698504347) (lf 837765199141748782) (lf 10537361549)) (node (lf 1433647) (lf 68727597867093) (lf 1126015364691017736) (lf 1433647)) (node (lf 137451571470490) (lf 3244315) (lf 1071965573971755044) (lf 137451571470490))) (node (node (lf 1187857) (lf 52232104501263) (lf 734172510832263184) (lf 1187857)) (node (lf 1351717) (lf 6376054863) (lf 1116994973108994106) (lf 1351717)) (node (lf 11879686289) (lf 1144050111280234678) (lf 9395650572) (lf 11879686289)) (node (lf 12684992669) (lf 3309867) (lf 13288128550) (lf 12684992669))) (node (node (lf 1252047979033067543) (lf 185823505580115) (lf 927831143905607708) (lf 1252047979033067543)) (node (lf 1384489) (lf 66527500509225) (lf 1135039058432458864) (lf 1384489)) (node (lf 1098981675520925860) (lf 1711438235534524476) (lf 1098956382188912654) (lf 1098981675520925860)) (node (lf 1548465) (lf 3342661) (lf 137455328985126) (lf 1548465)))) (node (node (node (lf 109962438246537) (lf 118211393167559) (lf 3539297) (lf 15973531718)) (node (lf 50031738740763) (lf 1108003719927611542) (lf 810742501865848876) (lf 50031738740763)) (node (lf 483375) (lf 1657395039200477232) (lf 111059801522184) (lf 483375)) (node (lf 12416524441) (lf 3350935) (lf 16778477594) (lf 12416524441))) (node (node (lf 94568470151309) (lf 120410416455883) (lf 3449251) (lf 134156392153204)) (node (lf 17044242358287) (lf 1794253) (lf 981883685752750132) (lf 17044242358287)) (node (lf 104465417232526) (lf 139104933028069) (lf 6051171644292049518604) (lf 104465417232526)) (node (lf 4094124061) (lf 3522845) (lf 13557334052) (lf 4094124061))) (node (node (lf 97316510998665) (lf 131405532717199) (lf 981874338628845584) (lf 97316510998665)) (node (lf 1315079681179164676) (lf 1990885) (lf 981894680869027912) (lf 1315079681179164676)) (node (lf 16174686353) (lf 136905775554793) (lf 13557137420) (lf 16174686353)) (node (lf 8523341855) (lf 3309875) (lf 137452241600550) (lf 8523341855))) (node (node (lf 118209782161559) (lf 1744981) (lf 1080953531236483100) (lf 118209782161559)) (node (lf 57727112241189) (lf 136905372803241) (lf 16777625633) (lf 57727112241189)) (node (lf 65424633258007) (lf 1720445434923302974) (lf 108861181181966) (lf 65424633258007)) (node (lf 1630403) (lf 3342663) (lf 909835989533900868) (lf 1630403))))))
set_option maxRecDepth 524288 in
private def p11515 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bde1ac8294844708d411146f5875a01da215c16b08551bce01681ad0d42196a378c3df055a0ed412182470d851bbe12682428d4b054401f4431857e09121c5c25b0269099e156826685bb0a4437186a484cf091c121423384ce0b72044c38b0111037600680dc839307242184117871208ca08ac11703f2045233ac32f0ce90a561978294819707ac0654231801608c4106420b8456082a376c1f302591bae0a6813e841f083c37183f68dd3097c12246c785d20d7c182430785d20d7c18346c5851e1b1216dc3bd037d07b636381ec83bf0b6c0ef443d887a0d72212c2bf08491b9e2c980bf0ad9037609380dc80e705ec03942dd85460b5c16e46e58052000a371c02d00050e4e1c9840686230e0418846e18526198a36fc25d00a51b760e583768db71a840b34135846a0882098c13103ee04d2095c15b029e0152094c129025607ea1f8c27507e2083236cc25d04811b5e14882748dab05bc07346d3862e054c19446d186ca0d4a198c33105f51b3e0aa81cf03f51a962078274884703f407886a5078d0cc61fe8422852b0e041a8427b852a0cc413d46cd87ea0dd2218c03901661a5c1ba41b9857e0b1413e41b7836e07bc0dc402380460e6a19ec33d04ee103421846cb8cc20592364c0f701d5077e0ef837e803b016c00e46c7877a02c2080c10101e110ae0bd816283130624215420b8022082a170c2e305c20012362c17d07611b0e008820e864703fc078414b80520e6a02cc32302960162360c01101b91afe1ac83488d7b0fd41f346a382f21a8a35dc17d01e51ae60bf81668407080c00246b783a205340fd46b585820daa214c0d508511ace0be81628d5f05f407980f70d5d1ac608680ea8d5f1a8c07546ad811a0072355c28f04351aa613a8227051a088a337c28d043908de11b866e8d430f741cb41898d420f120c3c18903e2061a353c1ad0cbd1a9632e842a8d4705a40b14683865a1a0a215c0fd08551a86004839a8d3f0eb403c469d827603d234dc2ad04f11a46113827f04250bde1a482f701e519ce115821a8893016c00f4441811a00820d8c66704e906be0d781b103f510f621e83f506ed093e1278214887f05a40b2442f845a086a215c00901b91096196837906d90e860fe832d074110860e78132883f0a0413a43ef811a01aa1f2c3910caa086a1bec0d5065a19ca068c34b04f20df4156836e815f033c057408981a202221ddc0cf077505161c68144838f0e240e34387871610fa1aec38b06b902ce06780b28163033c058437f870e0dfa18ec38d06390c6e1c6831a81170344045437787120dda1bac38906e90efe1f783be80070f9400143e187ca0f82200c42b0801104e22484128837109421743b9884a0ee220cc44108410b7620f82dc882f106c16e43eb88320b721f4c41705b907b61f581ec873b0fa40f64003873a000a1c8c39100051a2606a869080b3034c02c4323871a0c8a342c1fd0d1119be0fe868484830804120421583fa085213dc20304f5088e0ff8222844307fc110427d840609f2122c2010489090e100824281d3035407440eb81aa03aa073c0d501cd03b606a80ec87830f041e343ed83da0fbc1f6422583fe0984112435b86b60d2221bc425086d110e0bc83c8878311041e080dc87e7194c1f9442d81ea0e660018399079d107610e83f980060fe42218390876319bc07a431f82ae01820a2c145063d0e560ab8132838f072c1ba41bf819e06fc04c80b0816b033c0e3803101690aae0018395014502260c982ab05ba0ec4044432182720c821d5c3d101e5052e216841d075501660a5826f00b10e96195868286e7072c06783a48467033c1b9421183fe08cc108469981aa00121b9c1cb06e51a5e22683bd883a0ef2208c32b05cd0e8617782e685070e84141437386e602c2141c411050519c60e58447819e02d21d2c44706e70ef41d2844d06e50ece20e83b280ff01fc0484447839602d221fc339088d0ec61d8843f083110ce2218432872f0e5c0014085811a0212336c0d505e203aa214c2f10ce10e8e1d184288647052c1378322888f07141bb4415887a0fd62248446876b10541fa43a7874e0ed2205c2790006102c212839687a30f44336821a8d2b05ec1e4469383fe0892348c2ed01d51a3e19682e68d1b0534099468b839a06ca344c2bd057e085211fc23f04c50f9e1f381ec842707f4109468781aa0442229c1ff000902be33e80ae88a3114c22843ad88860eb21f1c44907c510d60528409076f10d41db468585d6084a341c2e905cd1a0619782e68cff07440bb467d877a07b41d283ea8cf7035433b467983c206ca33bc20100090f2e0fe80048777072c1dd43a9879610d41d4467587020d5a1ddc38903da02d41f3844907750c861c6832103da10a421583e88ce70bc4173467182ea03b21d7c425075d0ff620a83fc872b0e541db439b80060e661cd8398873f0e7c1e8466f87a20874336c39f07fd0e4e1c983f904390f261e480f48cd70ff420a83ce8cd309e4333c3f90886101a202c01101c10fc61f884048ccb05943308276881b1054206466384f2059c330c40d082a0f7a1e4c3c907260f6c0b3465f82fa059a32ec4410781196e0b5816487bb10941ee4395886a0e521f8c44107e119660d681668caf016c02a438f80060f04220838e8cab110c1fc465388860f22328c21f0471) (ReplayFast.packedGroup 6 0x1ce41ef405b86be0cac10b807104e21b5c20783e102ce05e414d835480a7080417980250136022c005801100a6145406a82ed0d021492029c20105e6009404d808b00a60354176810d0d0203ac0b486cb050217da029c011001e0a442d6854b05021c540d684070812103c1d683b707c2059c0b2809d017a02fc2b4805b00a5027603a80870139014e3888052813b00040b48161014601a2045c00b00220a440bd8739079e0f7c07a80f302ce058c0a181a5031e040c1ea83d307660f8c0b687150362101c114808a8137009409a82e9065600b416e81ad073609fc1ef843f0e5101e6148817b00f2026c050809d0e4101e60bd8291072e102c03c86da82bf05a4043806c826b009409a837105020b7209ac02d00060ffc20782910d350316043806a804b0094038818702be083c008800b026a088c0bf81ff0016004417980c5074a1a0c1be81ad0e5608d410484c6818b05fc0ff8011012601c4122868306fa097406286e7090d091604981b7035a05fc2628452844707fc00882230b8a0df4322422380220dbc123413585d201c40c38271053e188c149817f099613243478134841f009410785d50e66179c12085f2841f0094399845482bf009411182810716083c008800b0ae20a04122815f081e0f8432c817b0bcd057e140827502be14ca122c24506de16ba122c17b035a059c1ef840d048a09d40af853a848f09042e9420f8716088c1408025041e15c439985e6841f0a042b882810e6600b40d6820f048e1b642bc80bf0df210d21c5c223050200942b8862284470094310852b044618e4005836f0a3a0e2c2e8452b8022088e2ea822286df035422942238e6617d209ac2e90a5616ea012c135004a0dbc29e82f30e3614f40ff8553001615bc111827f050215dc1bc87368adf07fc2b785a4844706b40ff817b02ce0f7c2068275051a088c2b785188aef170c2b7c0d50d01154e29e832f0e620dc437186a904fe1ca439981750b4914f600885358e66178a1b8c02d0ade17921b7c1350c2e0096012836b85c619da012c02504021a041b5836f065e0044393827f0e5205a437f436b86d60dbe12080d506de003c1dc855286df1ccc2d5436b80220dac14082410e6617c21b5c0110d52176c3728733041e091c2bb402580e209c4012835f06d60a6c14a436b840200941be85b700220cf639985d6804b0094176833d0e4a16d219ec723004b14d41c08201065e01c434080d50b120a040388589067a168c0bd81ad004a059c2a683df081a09dc15686ee867b05ac2dc81a306de0dac1568371067914d629e82ed0a69176e0d685b982d61994378865a84cf103c1fb82668a7b080434080d50a6b189c39285b6826b193409a863c874b004400585c70a6a05d40868688826b080409a83a501aa09042dd87350bbd04d6312825b026a16e4140853c8b730974122840f035a16e2122c25b04ee0ab412245b987c2059c0bd857b0a4a002c372453d8bee14f40058732804b003c01286da8b1316e400885888aef176c36c85768bbb05f434e45d9873e1aba1f8c28f0cc10e4e00883f086ff05ec07a811f02cd022e04586f486970a440bf81a904121ce4331870907be0fec35c8079875e027c03c42d9845600b41fc41a9852205fc1d3809b0142027434f86b881370a4404d827883270e4c36b840708660eb4148872b02fe06a41a5834900ee0b640c9837e8bab00b41d34571835a1caa22ac5dd035a0a4c0bf86e108aa0ab42b885d50dd21762330c66104ea101c207865307c21acc0b481610d7d198614786610cbd1cf6185815d064d1cee14782748d630d641a9452b82ea1ac4295473987fa103438482090dad1cde195835f068116262c487330bb51b860bf86e08247048c09083c88e6b0044399438583d60e12399c02d0adf06b436d43658ade06b41b243a7852605fc1cb840b075e0f7403c809f0d71064e0c983a68e630a04393472f85021aa2396c1570e0d115601480bf0e5a0e5a052c029017e02941cb43a781160e9c22a472d875e01e2395c2930cc21ae22dec32b0e5108d62de82350a311ca61af83448e4f1b8c35446c985160d1a35fc6c901e510b635f8344852f05ec2164225852e0892051c0ad01451b6e0bd86da8e4b0044379472385d2188234bc2bb0485195e1bb86970ce10ee615a86ee814b0ee4052426184c2195a21cc40d08711c3e0f4813e886b10d413b46a9881e0fdc354820c84cf1b0c1338276886306b4387436582760f2212ec6d904ba10c20cbc19706c9105e20084168e431a7c0b3471f80f2027c0b3411b8236059238ec22b0e111c6e31782ed0b7d0fe61fc87088cdf094c337471987020dba38bc0ff01b90f0607f83c106451c5614086d68ccf1c2433386d683630a4414081b10e111c4e0ac83288e1f04ec34a46d581fe1c3a34fc69f07b5042608486d48e23094c1c9431387020c4a387c17b01e51c361ff840f0d3519a60be83aa8cc70a4433487088137101c33183ad013601e2385c1370cad1b4e1c086d306210e4e14883930dad1c26148821a867f0cfc1b5415f851a088a021c15902be010a383c1d1025d1b2e36b81ad0d951c160cd806a8e0702ec03546fd85be1bf2330c66104e91c061c083688dff00b40d686a102c91bf61c083528df70af416282428df30ab4121424184b6091415f82408d370874129869b0489)) (q (ReplayFast.packedGroup 6 0x76c0c683ba807b15141408546802f033c031808d002e060c0638499099a123c0a381db031a02540f64019802a011401a80d5006e01ac0cd817703ee00f425284a90ace00cc22c80630032128c1038610807b005402c8045006e0b4401a80d500d6066c0bb81cd037607dc0f7803d099e134401c85650ab6155c2aa808905020d842b0827b0306150c0bd84c4807b159c018803908ba139c030806300320e2401e808d01260254063848c807b0b94171817f019e02c401e83bf014e0acc02780c10442138c14d823309c900d603f80d5006e01ac0cd8177039a06ec0fb81ef00b20054171846908fa120c23c8471057e1a141c48045009200d401e82b3056e011a01ac09300690126171868505620ad4023c1950aca156c1408560807b03540248592806b01ac308806708e600d40ca8566806b11d401e8467028e027c23280cd03ba011c04680190306115c237826d006a063412584010739011e23280630476115c36f8035027e1504023846a813f031c064808d0db208ea03fc0d5006e01ac0cd8177039a0ab405582e500b20db40fb81ef00fe027c056809b09a102b60cd836101aa05dc0e682e500b20ab41b6803704fa07bc04d859f012e040c06380c900fa01ec1ab84d3070609cc374862c813f0ab405582e506da09f403580d508f211c42cf809f08ca031c046807d022211ec23382730bd6172407e853680ff035401b806b033605dc0e682ad0156016403f80ad0902120c19b8478815b00dc02c81cd01120b94156836d013702642cf408989b2135c19b84d080ff035401b806b033605dc0e68059055a0b941b6864e80b300dc06a81d5059e0164382817680cf11e4103847480b30b04165837900ab090c31e4049824e152201ec01b0d0d007e01880330949005606a801f002a0b2c16780e0803f074401b80d50cfe07e40cd87030259005601b8089055a005404d81d6802b0354383803d015a00dc04481b102ae05340aa81d705c6093c06782e5055a09f419a807109de13dc23084b9071a09bc0d284f3002a016418a84eb00aa01242c140158936118427b82e309c2007c184801505ea14e202cc65109ee0bcc18380590532012410f84ea807b0b34056847f09060e2401b847901aa074417282e3068206740358089055a09f419a81310e0e093c01e824d03e605340aa845708d6119c069826f034a11ec03f8473036a0c1c0c2829d08de01f407780a900cd06d6235845705ca0d8c328834f069a11dc02a846f06d20124077857a80ff119c22b847f05c6089c00a82f5003e0c24290807f01de11ba056c0d502b21c1a044c0ad01120b3415f847c8113075c05d8088815b0cd405681b509ea0afc04481d781aa04c20dac071036303540178130834b0b4c13982a105060faa033c1b3084a17a201bc0d50512019c0178131006d0386044813080cf0b24162806701130354020872d0089019e37d855e806f035437d82c5034a12942df82c908d200dc15e84ab04fe05a42f185fb0c0e092407083c5078610341ee841b051618e41428067085618a4231833b01120b4c13a41a585920b1437d81a48353157c0cac0d50329069606a80450abe065609385be832706fc05884a1012607943454079850e01e2041c0c10105063e31c816b0b7d061e197871882ff136c26e82e682db09fc36b41638276008a0afc28d07c9054e1e880f480470e640784007800e008a06fc01101bd012e02583a901e105161978700828704ec07840e585da1a2436780ec81c7038c0728346823f047c1f4413582a61c3a08fc413055d00ee0eb803b0729040e244848b0009031620a835c80ff065403f40bf87460512052c4330ca61954147817d05ee1aaa051c6a7005a1a82050c28f0cd102760468082813702ec168408b836e06d40f280a880f3085415f827c80ef05d4336402582f6048c012407584021a02038c38906e5016e174873680a701dc0af8162804b1b6c08f82968007000c0298291004a016c115871d0cc61ce41fd83df075e1c7c0bd85e2804b000c029802500f20b642f0405b80a6016c00180250bc1000e33d8053005a000c115871d07f20fec1ff801107ba0e7c1bf85a8800700b40298291004a016c2d3801100061c32029c07503fe1a6403a80710016004402985150862144c12e851880a701c40088075001e022c02985a502f610c40d683c90b8215ac09b826080a70974029817b04820d92045c54b086214fc12e854e80eb185c1008071002201d434c85a280eb01c40078011001601d4218857e80eb080434c854d0a2e16dc0d6825f0e161a52038c53500e21ccc03a802d04820e9c2f940758e661154038c02500ea0cf4399807104ba17bc04585ab05e215cc372872f0be101c6399833d00ea080403886810cf616c2038c0d500e1022e12e82df04b60e04188831702a604fc0f881e903c61b4419f86fc80eb0cf43998241005a09740d68575017e1b9405283970556099c13983af015a09fc062807480e31ccc029c2410b550096179802500b6014c045809b05da002c179805b00e20434291834b0ae1026e00580110b5e0d2c0c982290ccd022e02982f3004a016c0d485ec80b7022c03c4053804a0bcc04d800b0116014c02d82ed0a3e0434038c0eb02d206b4038405b85e6022c00885a480a7009404d805306560ba40d6805b04fe1ca40b4807182ca) (ReplayFast.packedGroup 6 0xb8c364800701aa01bc37d801b831e17ea00bc017000e11b400d8015090600bc17982ff0602120423982a9003d00be00b801b000e057406a8113033e01a200fc191070e0ce4062401b800e11b400a8483038a11fc00b80d500de0b1423a801b04d607dc0fa811305e60c6c36684268037001c23680150906071423f801700d201bc145819f057a006c2fe816b0c9d006e23a826b09060b941b6836906ea079c22581fb029e02fc2354017800e005c163806e802b0b1c00a4017800e005c00a86fb058a0af400f801b098611b424981cb019e03e407d80ff005e18f400384c307120b941b4837503ce112c22783a307da04e425a8141061e0c74260402f800e11b40f981f7003306cc04980188037007c00a82bd058a1bec00b801b01f203ec07f80d9005e12c423484a509560e240e280cf006a079c01881f70366024c1ba844d089e0ef41f680b3027200cc24e815108b100d625882e506d206dc2fe809302d6045a018c1c50712079c0188035095a0c3c186849d094e04ec09c82d504ca0fb42018258806b071418e842707ea0ddc0b585fa80630c9c0a084ad093a09ac190402f81aa073c0eb804102ae04ba00dc2e50936119c0e2801b005e00c40e7808b06d20dd40f3844d03660ef404980b2806301142ab402f805e049c0eb8490803f005415e8017000e0b941b680ab003e124c2338495093202642cb801b82d6006a00fc2bd05ca0db4162800701f203ec00f80450062036401a84a08063127c0938566803f03ec07c82bd000e007c261846d0976072c01c81a70061007e16282bd01f203ec00f80ab0df600d426c847109aa133c0e2803d02d6165423880cf09b20e2404b8103019200fc25b8139006d00fe06a804d008204c201ec0cf07120ddc0388117089e00bc019809707da116c0818139063e013425b4035857a02ac172836d037a00c40b581ad05161682018c0ab05ca0db4018803507120dd427f86bc80730e24067803787ce0fd40e34035890613d40678099037e13e433e40318356165a00fc1d903ae00bc05582e506da001c00f84c30906136427a81c3013213f4057401f8156001c1c483bb08da11c40e28375089e0fb427f81ad09f5006e06a849b08ce00f40388093035a00bc09384950922073c37681b28033001c25e84c3039607240e3849f089a075c1de802f0165005e003806f0df6178a00ac06f000f00d40038019003e0afc00b8031084a073402c82e506d2079c0d980a9012600dc06a82e3068201ac0d1833502d200542aa855702ca0f6432e8039007a037c2ad82130606006c08a403981fa03fc28880390ac5005600a801905ca007c00b8031084a073402c803705c60d040ce82bf06d2079c0fd80350366024c19a824d007e056c02f803d0bc603f4298403d8936045c2334039811a08dc1af80cb04a21ba41c24035806a03542d94035806a001c00c801f057e005c0188425039a0164172836903ce00dc1718341033a07ec0d1801502d205941ed8653007203542e5403981aa05142a885cd007e01742ee856c806b03542d44007806e006406a82e500b2005c00f8031084a073403582bf06d2079c0d981a3006a05a409385a9015202f404380d50b6605941ed83df075a001c0398584800f0304046856d000e146a018c0350072035401840398032007c15f803d00b200e424184d909ea026402340398072006400f82bf007a11c402381ad0bf9011e00c801f057e00f4055859e806b007c15f8019002e0cd402c8015096200d400a80590962006423481cb003e0afc25582e5002e0cd421283690dba07340f3844d03660ef40c980a8806b00d4250803d839a022a01ac4ab08d21b7416d844c803f006402c8015006e0b4400f8035094200f42fe81ad0b3e0adc31e403d856a0ae42fd81ad0b3500e60e58017066a195a01ac01500b20064022803705a200d415a81a8806b006400a804501aa159c018c1270b9d007e00a80590032011401b82d1003e06dc15b81a9003e016400c81b70126005c00a83350962045c234401f839a005402c803700320b4400b833506ce0ae40d981e5003e12c423484b3090a1b74222845103bd007e02c803700320b4415a819500b200dc00c82d1056a0054022855e80330b9402c81d3059a0b0c05c8019036606dc0f3836880330b941b68054802f016400a803705ca035400b81d3059a0b0c05c80bb00ca05dc12181f1031606740cc81b306da006425884630952128425784910bd2171c15381c1066e03fc21e401985ca0db42b382430329005e06a8059002a00dc172806b033605dc0e6801706da0afc0228019096201242774019802a035401b806b033605dc0e682e500b2005c1b682bf008a0ae401a81bb03ee07bc00c844d077a19c4058801f007a00e4267845d012a018c018848c807b128422c809500c61214018c08d018d00660e38034802f00d403f80d5006e01ac0cd8177039a06ec0fb81ef00b2005417180190d0a093c27a80ab095613541c4801708be00c42b34019806a033c03f80d5006e01ac0cd8177039a06ec0fb81ef00b20054172801903720afc27a80ab095613b426a8389007a00bc01f8447077e011c24780950b3d011e06380c9009e023403e869309d213c411d823309bd00f61c480d5002e117c0188149016a0ef42268377007a025424780c7011a01ec08884cd0932))) (q (q (ReplayFast.packedGroup 6 0x4a001c07f0c2e01fc314807f002e008c17680030c7605f4147801107fe10ec355805b0692089c1ac830b021a14c2001c009065e0e04054802500060c4c18b832504a606bc00686790cea0d4c14682ff05fa107414d800b088214c2011c07b00461832010c07f0041008e176807b004201d4014860e804301ec303400380120bb40f18021000600fc0744017802e01fc30c401785da005c015802300fe18aa011c07f0c7e008c320402b80f601fc304401785da005a014c01100b9008e14083f08003008c03f8000804b07bc0b88020804701fc31e402181ca00260858008802b05f4052803307b6101c1fd80150cbd00761b18064802b10dc0d1801480370aec34b82cd0155005e03a8636802b0a3c06840138476013a008c3e10bb1000600085be801b00b42cd400982de1a22002c3810069000e0a780168003035c03f80090042000c03f862f011201fc004807d0c2600342c580ff00020014296808d0022180c11580130182020c01b828d02f20eaa009c00900fe01f430980110c061414283859b0dc600e40304011840a0042002c07f001201f430980ff0006004c117811500f608f424b8004801b0094044800c802301ec301400d801201fc2fc400980f600540598003000201fc0158009001a004430285590a4e006c2c3817b05221b541e783cd081a00a200dc217011a08e400e401581660094059807f002a03fc00d8023018e01241c8860b009a1822011c01b01fe008c1cd81190109006e08e81210781005601780b3000601fc302855d0a1614242c6807d002a14bc00d8047005a00f200dc00300fe185400a852f00020e6c1c883c507be195405f8631006205ac31a8633009a03dc00d402f805e00e6013807880630a3c355821d044e094c00e8449011e04ac089402f800601fc317402b8022031a001c089000500a60b6802e800701ec03f805300fe000c2988015802a048408e8422800701fc303802900fe17ec314800300fe00ac02280930a1a157c287803d0b1d00ae0228003000201fc013839b078a037407b858f0182110405e809c805301fc03e86168043022403d80b88007022403f8629000601fc05a400380060bac0fe80b300fe166c0438059014602b2001c0b300fe166c014802d035a028c1cd839107ae0f7c0b2816702f218dc00a8003015e013406c8094800714c40018606802b062408c8014800709c400180210c7500a6059807f0b36000439986370c2e07fc03386f30b2208940518642800301fc015800100f602ea000c07b0056004403f80cf006200ac0048011000202cc014807f019204ec28085030a4e181430480cb01fe0c8c30583cf078e0ff420c803904a6027c02582190b0e015c11386ac80730e041978311006a0c640394031805602cc03f8031019a025c01c8628812f0bac0fe80590c7602c404b85dc819f022430140cd8056004403f8606819702c40be828f0d8a1cec13c815304aa095c152811e806300c401540c98056004403f80c780fa17fa024c17d014a048c1c8402b80f601fc0158580807b02dc04683ef007a09fc0b48049078a0f7c05f40c583420d4a015c0b300fe181c015839b07be0f5c1e783c50276050c07a80bf01b2058409240bf82361012024c3b5081a1b0c024827504ee0b4c1518269023d025e3358096817b089c0af40bb802215f205cc0110c0500a603f8029016b01ec02940b380fe17ea058c40f07c2101c32986bb01b61aca054c381065e1ad40c3403180fe00240088030811701fc31b40538022181a018c6170a6200c43034029805202a200dc08b003500a603f814b07be0f5c01480530bf602540d680d902c902be35380ad8de6190a054c07f0b01029e1008066813f05ec14883b081371bdc17d409984be1b4a04ac1ad0129025e39d86910d5502560b380ef0249022e0fe82ef011501363298655070203cc0788179026e19d43378316800f001c026408b800e104203ac00700e902260038202810f001c1d04085878a1b0201cc2eb00710016003800480b70a3c2174021810a0a3401b8021044e0e4c13f805b059e0fba010c6c7088205740878020810308c41f9810080ff001c33b407d800e114a03dc007079501e61c7871680e71ac417c407186a2065c1ab406b83a204ca034c1550841019e003868280cb0cb41bd83428033055400c40038b36163c2fd80030c51018e20f843906b501861fb83ff0456086410d820b00920b5c132824b0542105a02fc36b0abd0176147870c80b3001c3404055803e1a3200bc199002d014e0158162809f1cf4182404d84021042024c0110419011e0168598808b0044012404183c6007c0d9403f83c61ada01ec0b700d100e61998078806f0234040402186560ba41af835303d607ec0b98020806b0c4409a8316806708ac355403185d608dc1628210805f0ebc1ee805280430d7c19585bd058e0d0a00fc1ef03ee04fa00dc08d0472008200cc1a103f5005e0e681e303f5005607e80090045001e00386fb0029001e003806f05860b341218015802a03542df4015802a0b34161824305ca0b241718007059e0d1c06a801b002a0b341618243000e035405d81310062127a00ac00700de005c00a8007003e1bec16282bd005e006424f80450063049c2af402f897e0b9425d836d0156026a00cc2e5039e022c1b481e70031007e00a800705ca) (ReplayFast.packedGroup 4 0xbc430380070c1e1834004c2f100190016002807f0c2d00160018005004201fc314863b02fa0a3c31780630c71001600180050012185c04c861e80130014001808b013218bc00583db05c20e0419780a903460022005c07b0132181c1c0832f0caa19cc1468070800b000c00286170c36187c00986170402187c02c807b00be187430086210afe009c007828102760e6c04083df0a520044005401380261bbc3698313002e0ca2002c2e10009005e11f8042802702a402081e3016e1bac352813e80230e041978137003e1a3405481090346110c368400b87020cbc18987130652042408286d10d46039a002c075065e000c0028637070202a40d1800907b6013407b80eb01d205bc09481e10da100260b2816702d205e407580c50da1001631b80a90346001407b8069009a03b41ed843e800b03ac074806b00aa05641894003800a000c03d800b014e185c1768637001209fc31d83f10c5100260ba832d05da01dc08684290012038c1a2806f00da0dec00c803b012204f40618050801b05f41f8828f002209fc21d842c800b000c05380050c2d002e03b8107021a05d4196800905da0d7c005829500ca0e040fd835303020a6a002c00300ee043407b807b0c6e0014303863b0c5202841168530800b0cb41c0835f06a6098c002400b86be)) (q (ReplayFast.packedGroup 2 0x185c00383b9026607d400e4009800a01dc07b817508520bc4196800300f6002c045800d0012003c31486490d760f341ee86a707721674034801a801f0cb400a807f0c75002632380090c950036196800d000e18ba006c22b070200340bc867506a60a341ac83310ce5003607983ab078e0a3420c809a8017) (ReplayFast.packedGroup 1 0x140018000800b01fc2f140038cf618f404480b300fa000c00282f1085201dc0ba81550012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11515 : (runProg 5 (evenMask 217) (s11515,get4 s11515 0) p11515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h69 h73 h74 h83 h85 h89 h110 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s11515 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 (R u65 Z1704 65) 113),Z3675,(R (R Z7736 u54 54) u118 118)⟩,⟨(R (R Z559 u67 67) u73 73),Z2144,Z4178,(R (R Z559 u67 67) u73 73)⟩,⟨Z999,Z2673,(R Z6537 u37 37),Z999⟩,⟨Z1405,Z3248,(R (R (R Z7147 u37 37) u54 54) u118 118),Z1405⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1814 u67 67) u115 115),Z3793,(R (R Z7788 u54 54) u118 118)⟩,⟨Z638,(R u48 Z2243 48),Z4326,Z638⟩,⟨(R u53 (R u21 Z1058 21) 53),(R Z2865 u55 55),(R Z6812 u83 83),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R u96 Z1457 96),Z3333,(R Z7487 u61 61),(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1920 u69 69) u117 117),Z3866,(R (R Z7813 u37 37) u55 55)⟩,⟨Z761,(R u112 (R u110 Z2377 110) 112),Z4454,Z761⟩,⟨(R (R Z1196 u83 83) u85 85),Z2993,(R (R Z6896 u54 54) u118 118),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u32 Z1523 32),Z3488,(R (R Z7542 u37 37) u55 55),(R u32 Z1523 32)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z2022,Z4042,(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z908 u17 17) u50 50),(R u113 Z2509 113),Z4582,(R (R Z908 u17 17) u50 50)⟩,⟨Z1255,(R (R Z3101 u108 108) u128 128),(R (R Z7017 u54 54) u118 118),Z1255⟩,⟨(R u96 Z1599 96),Z3561,(R (R Z7606 u37 37) u83 83),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1727,Z3701,(R (R Z7744 u37 37) u55 55)⟩,⟨(R Z588 u10 10),(R u110 (R u74 Z2180 74) 110),Z4210,(R Z588 u10 10)⟩,⟨Z1029,(R Z2677 u115 115),(R Z6605 u37 37),Z1029⟩,⟨(R (R Z1412 u83 83) u89 89),(R u48 (R u32 Z3280 32) 48),Z7367,(R (R Z1412 u83 83) u89 89)⟩⟩,⟨⟨(R u1 Z205 1),Z1820,Z3829,(R (R (R Z7798 u37 37) u54 54) u118 118)⟩,⟨(R (R Z666 u69 69) u73 73),(R u48 Z2259 48),Z4342,(R (R Z666 u69 69) u73 73)⟩,⟨Z1133,(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R Z6851 u54 54) u118 118),Z1133⟩,⟨Z1478,Z3385,(R (R (R Z7496 u54 54) u83 83) u118 118),Z1478⟩⟩,⟨⟨Z310,Z1937,Z3875,(R (R Z7825 u54 54) u118 118)⟩,⟨(R (R Z774 u80 80) u111 111),(R u112 (R u110 Z2387 110) 112),Z4490,(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 Z1215 32),(R (R Z3023 u51 51) u57 57),(R (R Z6941 u54 54) u118 118),(R u32 Z1215 32)⟩,⟨(R u32 Z1534 32),Z3500,(R Z7551 u61 61),(R u32 Z1534 32)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u48 Z2041 48),Z4130,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z932 u66 66),(R u113 Z2550 113),Z4630,(R Z932 u66 66)⟩,⟨Z1307,(R Z3152 u117 117),(R Z7082 u83 83),Z1307⟩,⟨(R u96 Z1603 96),Z3617,(R (R (R Z7611 u37 37) u61 61) u83 83),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1761 u66 66),Z3710,(R (R (R Z7762 u54 54) u61 61) u118 118)⟩,⟨(R (R Z616 u80 80) u108 108),Z2204,Z4254,(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1036 u83 83),(R (R Z2834 u115 115) u117 117),(R (R Z6726 u54 54) u118 118),(R Z1036 u83 83)⟩,⟨(R u32 Z1426 32),Z3319,(R Z7374 u37 37),(R u32 Z1426 32)⟩⟩,⟨⟨Z261,Z1834,Z3848,(R (R Z7804 u37 37) u55 55)⟩,⟨(R (R Z694 u10 10) u46 46),(R u110 Z2327 110),Z4362,(R (R Z694 u10 10) u46 46)⟩,⟨(R (R Z1144 u85 85) u118 118),(R u113 Z2933 113),(R (R (R Z6858 u37 37) u54 54) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1508,Z3434,(R (R Z7500 u61 61) u83 83),Z1508⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1973 u104 104) u118 118),Z3880,(R (R Z347 u67 67) u69 69)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u110 Z2399 110),Z4526,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1235 96),(R Z3046 u115 115),(R (R Z6954 u54 54) u118 118),(R u96 Z1235 96)⟩,⟨(R u96 Z1556 96),Z3506,(R Z7561 u55 55),(R u96 Z1556 96)⟩⟩,⟨⟨Z512,Z2083,Z4146,Z512⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u113 Z2557 113),Z4674,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u74 Z1350 74),Z3158,(R Z7098 u83 83),(R u74 Z1350 74)⟩,⟨(R u96 Z1644 96),Z3632,(R (R Z7627 u55 55) u83 83),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨Z185,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3760,(R (R Z7772 u37 37) u55 55)⟩,⟨Z628,(R (R Z2236 u108 108) u111 111),Z4294,Z628⟩,⟨(R u53 (R u21 Z1046 21) 53),Z2840,(R Z6798 u37 37),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u96 Z1450 96),Z3325,(R Z7462 u37 37),(R u96 Z1450 96)⟩⟩,⟨⟨Z267,(R (R Z1865 u104 104) u108 108),Z3856,(R (R (R Z7809 u37 37) u54 54) u118 118)⟩,⟨(R u110 (R u74 Z704 74) 110),(R u110 Z2331 110),Z4414,(R u110 (R u74 Z704 74) 110)⟩,⟨(R u21 Z1159 21),Z2959,(R (R Z6869 u54 54) u118 118),(R u21 Z1159 21)⟩,⟨(R (R Z1518 u85 85) u89 89),Z3446,Z7536,(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨Z377,(R (R Z2001 u37 37) u55 55),Z3990,Z377⟩,⟨Z894,(R u48 Z2409 48),Z4546,Z894⟩,⟨(R u96 Z1242 96),Z3052,(R Z6993 u37 37),(R u96 Z1242 96)⟩,⟨Z1572,Z3553,(R (R Z7601 u55 55) u83 83),Z1572⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z2109 u9 9) u33 33) u57 57),Z4162,(R (R Z538 u3 3) u9 9)⟩,⟨Z990,(R (R Z2650 u50 50) u51 51),(R Z6307 u89 89),Z990⟩,⟨Z1360,(R u110 Z3190 110),(R Z7105 u83 83),Z1360⟩,⟨(R u96 Z1652 96),Z3644,(R (R Z7705 u37 37) u89 89),(R u96 Z1652 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R u113 (R u65 Z1705 65) 113),Z3688,(R Z7741 u37 37)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z2159 u10 10) u46 46),Z4182,(R (R Z560 u67 67) u73 73)⟩,⟨Z1015,Z2674,(R Z6539 u37 37),Z1015⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z3261 u111 111) u128 128),(R (R (R Z7163 u54 54) u55 55) u118 118),(R (R Z1407 u83 83) u89 89)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1815 u67 67) u115 115),Z3799,(R (R Z7789 u54 54) u118 118)⟩,⟨(R Z639 u9 9),(R u48 Z2247 48),Z4330,(R Z639 u9 9)⟩,⟨(R u53 (R u21 Z1062 21) 53),(R Z2866 u54 54),(R Z6816 u83 83),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z1466,Z3335,(R Z7492 u83 83),Z1466⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1922 u69 69) u117 117),Z3868,(R Z7815 u37 37)⟩,⟨Z767,(R u112 (R u110 Z2378 110) 112),Z4462,Z767⟩,⟨(R u32 Z1206 32),Z2994,(R (R Z6927 u54 54) u118 118),(R u32 Z1206 32)⟩,⟨(R u32 Z1531 32),Z3493,(R Z7543 u37 37),(R u32 Z1531 32)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z2025 u104 104) u111 111),Z4062,(R (R Z405 u80 80) u104 104)⟩,⟨Z920,(R u113 Z2510 113),Z4590,Z920⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z3103 u108 108) u128 128),(R (R Z7022 u54 54) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1600 96),Z3564,(R (R (R (R Z7607 u37 37) u54 54) u83 83) u118 118),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1735 u33 33) u50 50),Z3703,(R Z7746 u37 37)⟩,⟨(R Z591 u10 10),(R u110 (R u74 Z2181 74) 110),Z4212,(R Z591 u10 10)⟩,⟨Z1030,(R Z2678 u115 115),(R Z6607 u37 37),Z1030⟩,⟨Z1413,(R u48 (R u32 Z3283 32) 48),(R Z7370 u37 37),Z1413⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z1821,Z3830,(R (R Z7799 u37 37) u55 55)⟩,⟨(R (R Z669 u69 69) u73 73),(R u48 Z2261 48),Z4350,(R (R Z669 u69 69) u73 73)⟩,⟨Z1138,(R u113 Z2921 113),(R Z6855 u61 61),Z1138⟩,⟨(R u21 Z1480 21),Z3397,(R (R Z7497 u55 55) u83 83),(R u21 Z1480 21)⟩⟩,⟨⟨(R Z323 u3 3),(R (R (R Z1948 u37 37) u46 46) u54 54),Z3877,(R (R Z7835 u54 54) u118 118)⟩,⟨(R (R Z775 u80 80) u111 111),(R u112 (R u110 Z2388 110) 112),Z4492,(R (R Z775 u80 80) u111 111)⟩,⟨(R u32 Z1221 32),(R (R Z3025 u51 51) u57 57),(R Z6946 u83 83),(R u32 Z1221 32)⟩,⟨(R u32 Z1535 32),Z3501,(R (R (R Z7557 u54 54) u55 55) u118 118),(R u32 Z1535 32)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u48 Z2044 48),Z4134,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z933 u66 66),(R u113 Z2551 113),Z4642,(R Z933 u66 66)⟩,⟨Z1316,(R Z3153 u117 117),(R Z7087 u37 37),Z1316⟩,⟨(R u96 Z1608 96),Z3618,(R (R Z7617 u61 61) u83 83),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨Z141,(R Z1762 u66 66),Z3735,(R Z7769 u37 37)⟩,⟨Z618,Z2205,Z4262,Z618⟩,⟨(R Z1037 u83 83),(R (R Z2835 u115 115) u117 117),Z6734,(R Z1037 u83 83)⟩,⟨(R u32 Z1432 32),Z3320,(R (R Z7406 u54 54) u118 118),(R u32 Z1432 32)⟩⟩,⟨⟨Z262,Z1848,Z3852,(R Z7805 u37 37)⟩,⟨(R Z695 u46 46),(R u110 Z2328 110),Z4366,(R Z695 u46 46)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u113 Z2936 113),(R Z6861 u37 37),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3437,(R (R (R Z7517 u54 54) u89 89) u118 118),(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1977,Z3881,(R (R Z348 u67 67) u69 69)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2402 48),Z4530,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1236 96),(R Z3047 u115 115),(R Z6955 u55 55),(R u96 Z1236 96)⟩,⟨(R u96 Z1557 96),Z3509,(R Z7562 u55 55),(R u96 Z1557 96)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z2084,Z4150,(R (R Z533 u3 3) u9 9)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2628,Z4686,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u74 Z1352 74),(R (R Z3181 u46 46) u61 61),(R (R (R Z7102 u54 54) u83 83) u118 118),(R u74 Z1352 74)⟩,⟨(R u96 Z1645 96),Z3633,(R (R Z7628 u55 55) u83 83),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨Z187,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3761,(R (R Z7777 u54 54) u118 118)⟩,⟨Z632,(R (R Z2237 u108 108) u111 111),Z4306,Z632⟩,⟨(R u53 (R u21 Z1051 21) 53),(R (R Z2861 u54 54) u55 55),(R (R Z6801 u54 54) u118 118),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u96 Z1451 96),Z3326,(R (R (R Z7463 u37 37) u54 54) u118 118),(R u96 Z1451 96)⟩⟩,⟨⟨Z287,(R (R Z1866 u104 104) u108 108),Z3857,(R (R (R Z7810 u37 37) u54 54) u118 118)⟩,⟨(R u110 (R u74 Z715 74) 110),Z2341,Z4426,(R u110 (R u74 Z715 74) 110)⟩,⟨(R u21 Z1160 21),(R (R Z2970 u50 50) u57 57),(R Z6879 u55 55),(R u21 Z1160 21)⟩,⟨Z1519,Z3452,(R Z7538 u61 61),Z1519⟩⟩,⟨⟨Z380,Z2015,Z4006,Z380⟩,⟨Z897,(R u48 Z2411 48),Z4554,Z897⟩,⟨(R u96 Z1244 96),Z3054,(R (R Z6996 u54 54) u118 118),(R u96 Z1244 96)⟩,⟨(R u32 Z1573 32),Z3555,(R Z7602 u83 83),(R u32 Z1573 32)⟩⟩,⟨⟨Z544,(R Z2133 u73 73),Z4166,Z544⟩,⟨Z991,(R (R Z2652 u50 50) u51 51),(R Z6345 u61 61),Z991⟩,⟨Z1374,Z3191,(R (R Z7106 u61 61) u83 83),Z1374⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3647,(R (R (R (R Z7707 u37 37) u54 54) u89 89) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z1712,Z3697,(R Z7742 u37 37)⟩,⟨(R (R Z562 u67 67) u73 73),(R u110 (R u74 Z2169 74) 110),Z4194,(R (R Z562 u67 67) u73 73)⟩,⟨Z1027,(R Z2675 u115 115),(R Z6601 u37 37),Z1027⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z3262 u111 111) u128 128),(R (R Z7315 u54 54) u118 118),(R (R Z1408 u83 83) u89 89)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1817 u67 67) u115 115),Z3823,(R (R (R Z7790 u54 54) u61 61) u118 118)⟩,⟨(R Z644 u9 9),(R u48 Z2253 48),Z4334,(R Z644 u9 9)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z2873,(R (R Z6817 u61 61) u83 83),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1472,Z3337,(R (R Z7493 u37 37) u83 83),Z1472⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1923 u69 69) u117 117),Z3873,(R (R Z7817 u37 37) u61 61)⟩,⟨(R (R Z772 u80 80) u111 111),(R u112 (R u110 Z2385 110) 112),Z4470,(R (R Z772 u80 80) u111 111)⟩,⟨(R u32 Z1210 32),Z2996,Z6936,(R u32 Z1210 32)⟩,⟨(R u32 Z1532 32),Z3495,(R Z7544 u37 37),(R u32 Z1532 32)⟩⟩,⟨⟨(R u74 Z497 74),(R u48 Z2032 48),Z4122,(R u74 Z497 74)⟩,⟨Z922,(R u113 Z2519 113),Z4598,Z922⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z3104 u108 108) u128 128),(R (R Z7028 u54 54) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1601 96),Z3613,(R (R Z7609 u37 37) u83 83),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1736 u33 33) u50 50),Z3704,(R (R Z7749 u54 54) u118 118)⟩,⟨(R u74 Z593 74),Z2189,Z4218,(R u74 Z593 74)⟩,⟨Z1031,Z2821,(R (R (R Z6609 u37 37) u54 54) u118 118),Z1031⟩,⟨(R u32 Z1418 32),(R u48 (R u32 Z3284 32) 48),(R Z7371 u37 37),(R u32 Z1418 32)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z1822,Z3831,(R (R Z7802 u37 37) u61 61)⟩,⟨Z671,Z2295,Z4354,Z671⟩,⟨(R Z1142 u85 85),(R u113 Z2924 113),(R Z6856 u37 37),(R Z1142 u85 85)⟩,⟨(R u21 Z1483 21),Z3424,(R Z7498 u83 83),(R u21 Z1483 21)⟩⟩,⟨⟨Z334,(R u110 Z1959 110),Z3878,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 (R u110 Z2389 110) 112),Z4494,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1229 96),Z3031,Z6950,(R u96 Z1229 96)⟩,⟨(R u96 Z1546 96),Z3503,(R (R Z7559 u54 54) u118 118),(R u96 Z1546 96)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u48 Z2045 48),Z4138,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z934 u66 66),(R u113 Z2552 113),Z4654,(R Z934 u66 66)⟩,⟨(R Z1333 u10 10),(R Z3156 u117 117),(R (R Z7090 u54 54) u118 118),(R Z1333 u10 10)⟩,⟨(R u32 Z1642 32),Z3619,(R (R (R Z7625 u54 54) u83 83) u118 118),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨Z160,(R Z1763 u66 66),Z3756,(R Z7770 u37 37)⟩,⟨Z621,Z2231,Z4270,Z621⟩,⟨(R Z1038 u83 83),(R (R Z2836 u115 115) u117 117),(R Z6793 u83 83),(R Z1038 u83 83)⟩,⟨(R u96 Z1445 96),Z3321,(R (R Z7436 u37 37) u89 89),(R u96 Z1445 96)⟩⟩,⟨⟨Z263,Z1854,Z3854,(R Z7806 u37 37)⟩,⟨(R (R Z697 u10 10) u46 46),(R u110 Z2329 110),Z4370,(R (R Z697 u10 10) u46 46)⟩,⟨(R (R Z1146 u85 85) u118 118),Z2946,(R (R Z6862 u37 37) u61 61),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3439,(R (R Z7534 u54 54) u118 118),(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1984,Z3886,(R (R Z349 u67 67) u69 69)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u48 Z2403 48),Z4534,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1238 96),(R Z3049 u115 115),(R (R (R Z6966 u54 54) u83 83) u118 118),(R u96 Z1238 96)⟩,⟨(R u96 Z1558 96),Z3514,(R (R Z7597 u37 37) u83 83),(R u96 Z1558 96)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z2107 u9 9) u33 33) u57 57),Z4154,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2647,Z4702,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u74 Z1353 74),(R (R (R Z3182 u46 46) u54 54) u61 61),(R (R Z7103 u55 55) u83 83),(R u74 Z1353 74)⟩,⟨(R u96 Z1648 96),Z3639,(R Z7630 u83 83),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3763,(R (R Z7782 u54 54) u118 118)⟩,⟨Z633,(R (R Z2238 u108 108) u111 111),Z4314,Z633⟩,⟨(R u53 (R u21 Z1052 21) 53),(R (R Z2862 u54 54) u55 55),Z6803,(R u53 (R u21 Z1052 21) 53)⟩,⟨(R u96 Z1452 96),Z3327,(R (R Z7469 u54 54) u118 118),(R u96 Z1452 96)⟩⟩,⟨⟨Z289,(R Z1867 u104 104),Z3859,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118)⟩,⟨Z724,(R u112 (R u110 Z2375 110) 112),Z4434,Z724⟩,⟨Z1194,(R (R Z2971 u50 50) u57 57),(R Z6882 u61 61),Z1194⟩,⟨(R u32 Z1520 32),Z3456,(R Z7540 u37 37),(R u32 Z1520 32)⟩⟩,⟨⟨Z382,Z2016,Z4014,Z382⟩,⟨(R (R Z906 u17 17) u50 50),(R u48 (R Z2471 u46 46) 48),Z4556,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1245 96),Z3078,(R Z7010 u37 37),(R u96 Z1245 96)⟩,⟨(R u32 Z1575 32),Z3559,(R Z7603 u83 83),(R u32 Z1575 32)⟩⟩,⟨⟨Z545,(R Z2134 u73 73),Z4170,Z545⟩,⟨Z992,Z2671,(R Z6347 u61 61),Z992⟩,⟨Z1375,Z3211,(R Z7129 u37 37),Z1375⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3649,(R (R (R (R Z7726 u54 54) u61 61) u89 89) u118 118),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1723,Z3699,(R (R (R Z7743 u37 37) u54 54) u118 118)⟩,⟨Z565,(R u74 Z2171 74),Z4206,Z565⟩,⟨Z1028,(R Z2676 u115 115),(R Z6603 u37 37),Z1028⟩,⟨(R (R Z1410 u83 83) u89 89),(R u48 (R u32 Z3274 32) 48),(R Z7354 u37 37),(R (R Z1410 u83 83) u89 89)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z1818,Z3827,(R Z7791 u55 55)⟩,⟨(R (R Z665 u69 69) u73 73),(R u48 Z2255 48),Z4338,(R (R Z665 u69 69) u73 73)⟩,⟨(R u21 Z1101 21),(R (R (R Z2890 u104 104) u118 118) u128 128),(R Z6840 u37 37),(R u21 Z1101 21)⟩,⟨(R u21 Z1477 21),Z3339,(R Z7495 u83 83),(R u21 Z1477 21)⟩⟩,⟨⟨Z308,Z1924,Z3874,(R (R Z7818 u54 54) u118 118)⟩,⟨(R (R Z773 u80 80) u111 111),(R u112 (R u110 Z2386 110) 112),Z4474,(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 Z1212 32),Z2997,Z6939,(R u32 Z1212 32)⟩,⟨(R u32 Z1533 32),Z3498,(R (R Z7545 u37 37) u61 61),(R u32 Z1533 32)⟩⟩,⟨⟨(R u74 Z501 74),(R u48 Z2035 48),Z4126,(R u74 Z501 74)⟩,⟨(R Z930 u66 66),(R (R (R u113 Z2521 113) u115 115) u117 117),Z4614,(R Z930 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3147,(R (R (R Z7030 u54 54) u61 61) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1602 96),Z3615,(R (R Z7610 u37 37) u83 83),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1737 u33 33) u50 50),Z3706,(R (R Z7761 u54 54) u118 118)⟩,⟨Z599,Z2203,Z4234,Z599⟩,⟨Z1035,Z2822,(R (R (R Z6611 u37 37) u54 54) u118 118),Z1035⟩,⟨(R u32 Z1424 32),Z3317,(R (R (R Z7372 u37 37) u54 54) u118 118),(R u32 Z1424 32)⟩⟩,⟨⟨Z247,Z1828,Z3847,(R (R (R Z7803 u37 37) u54 54) u118 118)⟩,⟨(R Z692 u10 10),(R (R (R Z2319 u37 37) u46 46) u61 61),Z4358,(R Z692 u10 10)⟩,⟨(R (R Z1143 u85 85) u118 118),(R u113 Z2930 113),(R Z6857 u37 37),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1502,Z3427,(R Z7499 u83 83),Z1502⟩⟩,⟨⟨Z335,(R u110 Z1968 110),Z3879,(R (R (R Z7847 u54 54) u61 61) u118 118)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 (R u110 Z2390 110) 112),Z4518,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1232 96),Z3035,(R Z6951 u37 37),(R u96 Z1232 96)⟩,⟨(R u96 Z1547 96),Z3505,(R (R (R Z7560 u54 54) u61 61) u118 118),(R u96 Z1547 96)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u48 Z2050 48),Z4142,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z941,(R u113 Z2556 113),Z4666,Z941⟩,⟨(R u74 Z1347 74),(R Z3157 u117 117),(R Z7091 u55 55),(R u74 Z1347 74)⟩,⟨(R u96 Z1643 96),Z3620,(R (R (R (R Z7626 u54 54) u61 61) u83 83) u118 118),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨Z184,Z1765,Z3759,(R (R (R Z7771 u37 37) u54 54) u118 118)⟩,⟨Z622,Z2235,Z4276,Z622⟩,⟨(R Z1039 u83 83),(R (R Z2839 u115 115) u117 117),Z6797,(R Z1039 u83 83)⟩,⟨(R u96 Z1446 96),Z3323,(R (R Z7443 u61 61) u89 89),(R u96 Z1446 96)⟩⟩,⟨⟨Z265,Z1860,Z3855,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118)⟩,⟨(R u74 Z702 74),(R u110 Z2330 110),Z4378,(R u74 Z702 74)⟩,⟨Z1148,Z2958,(R Z6868 u61 61),Z1148⟩,⟨(R (R Z1517 u85 85) u89 89),Z3445,(R Z7535 u55 55),(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨Z353,Z1995,Z3978,Z353⟩,⟨Z883,(R u48 Z2406 48),Z4542,Z883⟩,⟨(R u96 Z1241 96),(R Z3051 u115 115),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u96 Z1241 96)⟩,⟨(R u96 Z1559 96),Z3524,(R (R (R Z7600 u54 54) u83 83) u118 118),(R u96 Z1559 96)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z2108 u9 9) u33 33) u57 57),Z4158,(R (R Z536 u3 3) u9 9)⟩,⟨Z989,Z2648,Z4714,Z989⟩,⟨(R Z1355 u89 89),(R (R Z3184 u46 46) u54 54),(R Z7104 u83 83),(R Z1355 u89 89)⟩,⟨(R u96 Z1649 96),Z3641,(R (R Z7631 u61 61) u83 83),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1796,Z3764,(R (R (R Z7787 u54 54) u55 55) u118 118)⟩,⟨Z634,(R Z2241 u111 111),Z4318,Z634⟩,⟨(R u53 (R u21 Z1057 21) 53),(R (R Z2864 u54 54) u55 55),(R (R Z6810 u37 37) u83 83),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R u96 Z1456 96),Z3328,(R (R (R Z7482 u54 54) u61 61) u118 118),(R u96 Z1456 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1899,Z3861,(R (R Z7812 u37 37) u55 55)⟩,⟨Z735,(R u112 (R u110 Z2376 110) 112),Z4450,Z735⟩,⟨(R (R Z1195 u83 83) u85 85),Z2983,Z6887,(R (R Z1195 u83 83) u85 85)⟩,⟨(R u32 Z1522 32),Z3458,(R (R (R Z7541 u37 37) u54 54) u118 118),(R u32 Z1522 32)⟩⟩,⟨⟨Z391,Z2019,Z4030,Z391⟩,⟨(R (R Z907 u17 17) u50 50),(R u113 Z2508 113),Z4570,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1247 96),Z3080,(R (R (R Z7011 u37 37) u54 54) u118 118),(R u96 Z1247 96)⟩,⟨(R u32 Z1582 32),Z3560,(R (R Z7604 u61 61) u83 83),(R u32 Z1582 32)⟩⟩,⟨⟨Z548,Z2136,Z4174,Z548⟩,⟨Z993,Z2672,(R (R Z6529 u61 61) u89 89),Z993⟩,⟨Z1376,(R (R Z3235 u55 55) u61 61),(R (R Z7140 u54 54) u118 118),Z1376⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3651,(R Z7733 u37 37),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11515 ok11515)
