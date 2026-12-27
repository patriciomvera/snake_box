import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27690 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 59926403915789) (lf 9372063014101892137072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504253957957607494) (lf 7748524300655548481548) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 2056435) (lf 9076897053841562697766) (lf 2056435) (lf 2056435))) (node (node (lf 95118293082253) (lf 963880284506996808) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308936851) (lf 1107974028549603342) (lf 16308936851) (lf 16308936851)) (node (lf 1098999269854716114) (lf 9076545759876487626766) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827243630651)) (node (node (lf 10256777044239291973655) (lf 7896161310237346398232) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12416524441) (lf 891803996489564198) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 108858631045140) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 10773132750418941878306) (lf 9371909855430677545006) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1515681) (lf 82472499068936) (lf 1515681) (lf 1515681)) (node (lf 2023655) (lf 129753513033766) (lf 2023655) (lf 2023655)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 918813493921341456) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 1157533965012746248) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 9076897039547911536652) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513108) (lf 115462277759058) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43432789811215) (lf 1135023662652096547) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136852) (lf 134151224066068) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441649815) (lf 8707809036785230168078) (lf 119311441649815) (lf 119311441649815)) (lf 68727732084845)) (node (node (lf 7896026205551422750854) (lf 7895963155152276619294) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 1157560357452955718) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 135247849914388) (lf 6376087631) (lf 6376087631)) (lf 3440925)) (node (node (lf 1026915284316102788) (lf 9371909859828724056118) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 47834058006599) (lf 7748380183268449107976) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722712141) (lf 16778870906) (lf 62129722712141) (lf 62129722712141)) (lf 3162451))) (node (node (node (lf 92918464454791) (lf 927828389891694622) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745419407) (lf 1157515273583230988) (lf 11745419407) (lf 11745419407)) (node (lf 16174948553) (lf 909809597630562318) (lf 16174948553) (lf 16174948553)) (lf 136905775308983)) (node (node (lf 1187857) (lf 7379400270195359711248) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 17248321572) (lf 12416639143) (lf 12416639143)) (node (lf 5973401673) (lf 891795194289242132) (lf 5973401673) (lf 5973401673)) (lf 1056895)) (node (node (lf 10478164998020239958028) (lf 8855274917277769089064) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341815) (lf 141304022384744) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 7748371183765775745046) (lf 17114587295) (lf 17114587295)) (lf 3375401)) (node (node (lf 1384489) (lf 9150512912042392404040) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 945832893064839180) (lf 4899528713) (lf 4899528713)) (node (lf 1135039063399366860) (lf 9076545771971115532324) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3228003))) (node (node (node (lf 7379454317793297612932) (lf 918829986595848227) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703081) (lf 17248141326) (lf 7583703081) (lf 7583703081)) (node (lf 8929206034056095482002) (lf 137448483930126) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775554745)) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655849) (lf 16778535034) (lf 3825655849) (lf 3825655849)) (node (lf 16711884953) (lf 747687700647411732) (lf 16711884953) (lf 16711884953)) (lf 3326211)) (node (node (lf 999887088878010510) (lf 9150548923247225389096) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819226783) (lf 639585915219591176) (lf 12819226783) (lf 12819226783)) (node (lf 2105553) (lf 1098960780235964438) (lf 2105553) (lf 2105553)) (lf 3408183)) (node (node (lf 97318121808009) (lf 9372081008709192351820) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593516738) (lf 13557137420) (lf 119860593516738) (lf 119860593516738)) (node (lf 139654084542638) (lf 9076689888258703278118) (lf 139654084542638) (lf 139654084542638)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3244411) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856010252) (lf 725156514947497992) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027448523) (lf 9076689873965052117004) (lf 14027448523) (lf 14027448523)) (node (lf 68727597867061) (lf 1098989373041311814) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552966797) (lf 954875276826345507) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308986003) (lf 1318932) (lf 16308986003) (lf 16308986003)) (node (lf 1761367) (lf 891790798524825614) (lf 1761367) (lf 1761367)) (lf 13946306040904549089338)) (node (node (lf 118207768879251) (lf 9372080980121890029592) (lf 118207768879251) (lf 118207768879251)) (node (lf 172627486801979) (lf 91270270484518) (lf 172627486801979) (lf 172627486801979)) (node (lf 8389369885) (lf 1126008766681628692) (lf 8389369885) (lf 8389369885)) (lf 3293461)) (node (node (lf 1315079681447600162) (lf 9371765743541136310324) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 2105505) (lf 91268592222216) (lf 2105505) (lf 2105505)) (node (lf 16577781927) (lf 13557612614) (lf 16577781927) (lf 16577781927)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 981863889644052496) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 141296371826696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 891790796242714638) (lf 5436448841) (lf 5436448841)) (node (lf 9298262528114529304756) (lf 134153975529576) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43433863536651) (lf 1080983764853276707) (lf 43433863536651) (lf 43433863536651)) (node (lf 16443187381) (lf 17248206870) (lf 16443187381) (lf 16443187381)) (node (lf 118211661586583) (lf 1062927584633618446) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245805)) (node (node (lf 84628054252200188107210772) (lf 9150485867354883948574) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 17248632936) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 90170020102166) (lf 8523604047) (lf 8523604047)) (lf 3490079)) (node (node (lf 30239724216359) (lf 9372080996614564446262) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 909835985507368968) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727060930637) (lf 137453047332946) (lf 68727060930637) (lf 68727060930637)) (lf 3342675))) (node (node (node (lf 110512261111943) (lf 918826688060915747) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433743) (lf 945832896219463692) (lf 1433743) (lf 1433743)) (node (lf 50033618231379) (lf 9002686725987477143566) (lf 50033618231379) (lf 50033618231379)) (lf 9372063017957968363702)) (node (node (lf 26939175854089) (lf 9150341744470226436112) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 17248600134) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 1098960780235292692) (lf 8120901705) (lf 8120901705)) (lf 2105599)) (node (node (lf 990895282853224588) (lf 9150485872852442087464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309023) (lf 1157562559697469558) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 7748380190965030502422) (lf 1827037) (lf 1827037)) (lf 3375405)) (node (node (lf 57727112241189) (lf 8855401035659521736776) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1107962482066096140) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1135037413527748780) (lf 945866983428735012) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3178857))) (node (node (node (lf 146235986116619) (lf 918833285130780707) (lf 146235986116619) (lf 146235986116619)) (node (lf 11879702673) (lf 891801246435426318) (lf 11879702673) (lf 11879702673)) (node (lf 7852433491) (lf 7748371179367729233934) (lf 7852433491) (lf 7852433491)) (lf 1153058410315284664)) (node (node (lf 29139004497941) (lf 9372080975723843518480) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 891802896977936420) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139091) (lf 90166933094420) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 1318945) (lf 9372062974519473537064) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 7305550239107557474312) (lf 466993) (lf 466993)) (node (lf 23757406242) (lf 108862657576996) (lf 23757406242) (lf 23757406242)) (lf 3391803)) (node (node (lf 792726454291169416) (lf 8855401042256591503444) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12249124504285802504204) (lf 134149814779916) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13577380161131920359472) (lf 1107996570148585510) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3277173)))) (node (node (node (node (lf 106662426886276) (lf 3383707) (lf 106662426886276) (lf 106662426886276)) (node (lf 15906250925) (lf 88519813005320) (lf 15906250925) (lf 15906250925)) (node (lf 113813078204559) (lf 1107996568403755020) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407239156768820) (lf 9002956972751445442630) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 918828892453732493) (lf 1135019264605519907) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133053390684306) (lf 141298384551956) (lf 133053390684306) (lf 133053390684306)) (node (lf 65426781003799) (lf 9224263827654508593166) (lf 65426781003799) (lf 65426781003799)) (lf 140204578857147)) (node (node (lf 118209782161559) (lf 7379472334386467536924) (lf 118209782161559) (lf 118209782161559)) (node (lf 16845873339) (lf 1157559255793827878) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 134153975529492) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 99517145063557) (lf 9372080995515052818484) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 9127657480) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 134153707094086) (lf 62129453998121) (lf 62129453998121)) (lf 3424585))) (node (node (node (lf 1122313) (lf 981868287690563608) (lf 1122313) (lf 1122313)) (node (lf 1360113478899384334) (lf 1157560353292206088) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 7583965201) (lf 1062927584632930318) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 1098993765584797778) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113810124972175) (lf 1117024657037197347) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025317) (lf 141300801388566) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 9076861011850404134926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513899808129212)) (node (node (lf 119307280507017) (lf 7379481348182792060968) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107357) (lf 141304023040122) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 115458787917846) (lf 14967070927) (lf 14967070927)) (lf 3260709)) (node (node (lf 100617059377319) (lf 9298140900131284402234) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093634) (lf 1062924286098735112) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408012) (lf 16778215528) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408225))) (node (node (node (lf 110512261111941) (lf 810742494416699427) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719405) (lf 1157554856002420748) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 91268994875406) (lf 185823505596499) (lf 185823505596499)) (lf 66528440393833)) (node (node (lf 82209907429036952849072136) (lf 7822230214356251344912) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282290327) (lf 17248698450) (lf 12282290327) (lf 12282290327)) (node (lf 14564384969) (lf 13288128532) (lf 14564384969) (lf 14564384969)) (lf 3162371)) (node (node (lf 52228882882575) (lf 9371864816135868874792) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 6124949611188743929864) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 909835986446893078) (lf 1826977) (lf 1826977)) (lf 3440943)) (node (node (lf 89462576903014139050622984) (lf 9298239987019668127816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 972891882211819656) (lf 7748308127873434304524) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16174932143) (lf 945846088681275428) (lf 16174932143) (lf 16174932143)) (lf 3178861))) (node (node (node (lf 42333143932939) (lf 954870335600754742) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686381) (lf 945833995731091470) (lf 16174686381) (lf 16174686381)) (node (lf 7852499029) (lf 9076536752677232869390) (lf 7852499029) (lf 7852499029)) (lf 2056315)) (node (node (lf 1243039680132481045) (lf 7379472332187444281368) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639513) (lf 945846092506480676) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 945847186716147732) (lf 138003407855819) (lf 138003407855819)) (lf 3211529)) (node (node (lf 270353) (lf 9371864818334892130348) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 9002650693891923230728) (lf 1564849) (lf 1564849)) (node (lf 1990887) (lf 129753378816036) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 12550791341) (lf 9372081013107238862932) (lf 12550791341) (lf 12550791341)) (node (lf 121509793849485) (lf 7305658327697637818380) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 9076743931454231822374) (lf 16577896691) (lf 16577896691)) (lf 3211639)))) (node (node (node (node (lf 90169349832837) (lf 684626310546522128) (lf 90169349832837) (lf 90169349832837)) (node (lf 12684992653) (lf 738678858701897736) (lf 12684992653) (lf 12684992653)) (node (lf 14966972615) (lf 9076743917160580661260) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028021) (lf 1098987168515031110) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17043571204107) (lf 981897974504865827) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325524299813) (lf 10805379092) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441748167) (lf 1098989369283215374) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663316666)) (node (node (lf 7895918115861830975622) (lf 9371864809538799108124) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124085) (lf 141300532576326) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 1098993765584617492) (lf 16980353229) (lf 16980353229)) (lf 3473689)) (node (node (lf 125906229502117) (lf 9371846809433940754486) (lf 125906229502117) (lf 125906229502117)) (node (lf 21743894600) (lf 137448081276936) (lf 21743894600) (lf 21743894600)) (node (lf 1621361843598065704) (lf 1654888) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 1080949679992365084) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 1157507577001721868) (lf 11879702671) (lf 11879702671)) (node (lf 14027448465) (lf 82472901722126) (lf 14027448465) (lf 14027448465)) (node (lf 1684412239320891446) (lf 1108019656671527016) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927828394321764486) (lf 1144050653250650147) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 65424633159703) (lf 141297311350806) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 9224480000436622770190) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093889002893308837950)) (node (node (lf 7969822190145161576584) (lf 8855256902879259574312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 1157562557281550418) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 135249997512726) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 1035927981531660455) (lf 9372080998813587701818) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 675616911396077580) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 137455463252086) (lf 132507057823917) (lf 132507057823917)) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 981879282806915107) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 88520215658510) (lf 3288703017) (lf 3288703017)) (node (lf 120410953375891) (lf 9530310670) (lf 120410953375891) (lf 120410953375891)) (lf 66528440295481)) (node (node (lf 114908697043081) (lf 7822320286348798918672) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 17248911468) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 15838576660) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 10551960982613844549646) (lf 9298086847040151207976) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325179) (lf 630578721601978376) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 1098989369820086294) (lf 1810593) (lf 1810593)) (lf 3391797)) (node (node (lf 101716168335525) (lf 9372081006510169096264) (lf 101716168335525) (lf 101716168335525)) (node (lf 118761216090248) (lf 9076473701182937939980) (lf 118761216090248) (lf 118761216090248)) (node (lf 17114456239) (lf 7748524314949199642662) (lf 17114456239) (lf 17114456239)) (lf 3408241))) (node (node (node (lf 42334217707533) (lf 1144021519950659638) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550856885) (lf 1062938032275816462) (lf 12550856885) (lf 12550856885)) (node (lf 134704738771155) (lf 7748380186566983991310) (lf 134704738771155) (lf 134704738771155)) (lf 68727732002907)) (node (node (lf 47830836387863) (lf 7822320290746845429784) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 1062939682818326564) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967399051466) (lf 1107976775717404692) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490059)) (node (node (lf 1319057) (lf 9150404811357684154414) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 891787497707831304) (lf 1548465) (lf 1548465)) (node (lf 16443613413) (lf 108862791794726) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 1523884) (lf 9372026973210245202010) (lf 1523884) (lf 1523884)) (node (lf 1062963875027697804) (lf 8707610877302113878028) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16846348531) (lf 1107976775717945382) (lf 16846348531) (lf 16846348531)) (lf 3342711))))) (node (node (node (node (node (lf 17314365450) (lf 3506553) (lf 17314365450) (lf 17314365450)) (node (lf 11068316686594672459788) (lf 9372081028500401651824) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1504253957957607438) (lf 891789699013197836) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1990867) (lf 9224480013630762303526) (lf 1990867) (lf 1990867))) (node (node (lf 112710479126669) (lf 981894675969933347) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856851) (lf 1125988427059118094) (lf 12550856851) (lf 12550856851)) (node (lf 134154915848402) (lf 9224119712466432475150) (lf 134154915848402) (lf 134154915848402)) (lf 67627146502203)) (node (node (lf 1252047979033116695) (lf 9371909843336049639448) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622825) (lf 1157533967026012198) (lf 16711622825) (lf 16711622825)) (node (lf 6241820749) (lf 1062958370958917652) (lf 6241820749) (lf 6241820749)) (lf 3490065)) (node (node (lf 10773132750418941878306) (lf 9150666020136072118318) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105529) (lf 909809597227909128) (lf 2105529) (lf 2105529)) (node (lf 1892551) (lf 134151559610406) (lf 1892551) (lf 1892551)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 927820693310300176) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 111061480046600) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 675618010907705358) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513076) (lf 1062964974337228882) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 43433863553039) (lf 1144030862041055267) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716797751741415444) (lf 141303619682324) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122609976631495) (lf 9002956941965119864846) (lf 122609976631495) (lf 122609976631495)) (lf 68727732084797)) (node (node (lf 1253401) (lf 9150341752166807830558) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1157562556476244038) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 137447141605396) (lf 6376087583) (lf 6376087583)) (lf 3473693)) (node (node (lf 1026919682362613892) (lf 9150666024534118629430) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762757857351) (lf 8707610875103090622472) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68726792478797) (lf 14093713490) (lf 68726792478797) (lf 68726792478797)) (lf 3195219))) (node (node (node (lf 110510650499207) (lf 954849988058570782) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433767) (lf 891801246301208588) (lf 1433767) (lf 1433767)) (node (lf 14027399313) (lf 7748308128972945932302) (lf 14027399313) (lf 14027399313)) (lf 135805995245751)) (node (node (lf 9346855575561) (lf 7600770206279531741200) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639127) (lf 11141390374) (lf 12416639127) (lf 12416639127)) (node (lf 8120901719) (lf 111060740915220) (lf 8120901719) (lf 8120901719)) (lf 1056893)) (node (node (lf 85837127663781805736230924) (lf 9150422822457658785832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 1157560360003092588) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 738672809240461334) (lf 778329) (lf 778329)) (lf 3424553)) (node (node (lf 26940786663461) (lf 7896161336625625464904) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 76972793430028) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399366828) (lf 909835987386417188) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3260771))) (node (node (node (lf 7379454317793767399558) (lf 927837185984806947) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703057) (lf 738678859104550926) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 6125057700878335901710) (lf 1744981) (lf 1744981)) (lf 136905775325369)) (node (node (lf 1237139) (lf 7896161305839299887120) (lf 1237139) (lf 1237139)) (node (lf 3825655833) (lf 17249026170) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 891802890870751252) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 999903581619609750) (lf 9298239969427482083368) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325167) (lf 78074452492296) (lf 17114325167) (lf 17114325167)) (node (lf 1712289) (lf 1107967979624923158) (lf 1712289) (lf 1712289)) (lf 3424567)) (node (node (lf 101716168319113) (lf 9150666037728258162766) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 115458116829196) (lf 1679437) (lf 1679437)) (node (lf 139653413453998) (lf 9224263840848648126502) (lf 139653413453998) (lf 139653413453998)) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3277179) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 1157502079175065608) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 111060070498316) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 1107996572296069190) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907479523460) (lf 981896874993221667) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102266796671122) (lf 2105364) (lf 102266796671122) (lf 102266796671122)) (node (lf 65426915254343) (lf 8707754993589701623822) (lf 65426915254343) (lf 65426915254343)) (lf 140204713140411)) (node (node (lf 100615985504407) (lf 7379454319987958022172) (lf 100615985504407) (lf 100615985504407)) (node (lf 1414197357364871227) (lf 141298385092646) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832853205) (lf 115462277578772) (lf 14832853205) (lf 14832853205)) (lf 3326229)) (node (node (lf 99517413531813) (lf 9371864822732938641460) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 108860778528776) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 115462009143366) (lf 15503777959) (lf 15503777959)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 1080943082922598416) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1062938031873163272) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 111060204027918) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040562678857908) (lf 135253487173736) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 43433863667727) (lf 1117012562409111587) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 1157515274254319638) (lf 12685058213) (lf 12685058213)) (node (lf 135804116164759) (lf 1098956382189453326) (lf 135804116164759) (lf 135804116164759)) (lf 9445872513900345131228)) (node (node (lf 84628054252200188107210760) (lf 7896161313535881281566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 141303083516012) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 91269531746326) (lf 6375989279) (lf 6375989279)) (lf 3178789)) (node (node (lf 1324083581899038754) (lf 7896107285733515526202) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 118211393167559) (lf 945866981549686792) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 15838576744) (lf 68727060930605) (lf 68727060930605)) (lf 3473751))) (node (node (node (lf 84122371432581) (lf 954855485616750627) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819226791) (lf 1157540562351046668) (lf 12819226791) (lf 12819226791)) (node (lf 1522266157846528083) (lf 9076473702282449567758) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9150697582724241866934)) (node (node (lf 44531361882121) (lf 9297915697060171284496) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292327) (lf 1654945) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 1107967979624251412) (lf 5973286937) (lf 5973286937)) (lf 2105597)) (node (node (lf 990895282853224588) (lf 9298059825442386935848) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 630578715964833800) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 747680008495218710) (lf 1827033) (lf 1827033)) (lf 3391789)) (node (node (lf 57727649128487) (lf 9150548940839411433544) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 82472767504396) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175128783) (lf 111061681111076) (lf 16175128783) (lf 16175128783)) (lf 3211625))) (node (node (node (lf 1155085) (lf 954862082686615587) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 111060204134414) (lf 16174686383) (lf 16174686383)) (node (lf 5704933397) (lf 738668411193950222) (lf 5704933397) (lf 5704933397)) (lf 9445854497302812229816)) (node (node (lf 46731190542357) (lf 5829873772398985314328) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 1157533966891794468) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066955) (lf 1098968476816801812) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 270367) (lf 9372080988917983051816) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 909805199181332488) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1892581) (lf 13557334052) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 828755251310133384) (lf 9150548947436481200212) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323595) (lf 135249326424076) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279994892218925104) (lf 945847188192903206) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309941)))) (node (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 141296371138568) (lf 12684992677) (lf 12684992677)) (node (lf 14966972619) (lf 945832894541742092) (lf 14966972619) (lf 14966972619)) (node (lf 1675405039931916340) (lf 9076743949046417866822) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 918828892453707908) (lf 1144026463994478627) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 133053390700690) (lf 141300532297748) (lf 133053390700690) (lf 133053390700690)) (node (lf 65427317907527) (lf 945866981952339982) (lf 65427317907527) (lf 65427317907527)) (lf 140204578660539)) (node (node (lf 118209782210711) (lf 9371765730346996776988) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564859) (lf 1157560355305472038) (lf 1564859) (lf 1564859)) (node (lf 14832804045) (lf 135253487173652) (lf 14832804045) (lf 14832804045)) (lf 3326231)) (node (node (lf 125906229469349) (lf 7822320307239519846454) (lf 125906229469349) (lf 125906229469349)) (node (lf 5704884297) (lf 129751499767816) (lf 5704884297) (lf 5704884297)) (node (lf 66527500509225) (lf 135253218738246) (lf 66527500509225) (lf 66527500509225)) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 918820090991108124) (lf 22541666230281) (lf 22541666230281)) (node (lf 1360121175547961358) (lf 1157562552315494408) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448525) (lf 1098956382188765198) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 9003074072938827055186) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113811198713999) (lf 1135039055815114787) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 945838393777602582) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 9224434964440348983310) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872510601273245884)) (node (node (lf 119309428007049) (lf 8855220874082240544808) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091067) (lf 141301337882706) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 10067181590) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 96218610196615) (lf 9371927876426256826426) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 1098953083654569992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314407980) (lf 134156257230956) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 900814488306286627) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719401) (lf 1098955282677243916) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 108861181181966) (lf 120410953392339) (lf 120410953392339)) (lf 66528440393817)) (node (node (lf 82209907429036952849055752) (lf 7379517363785671557136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 1319016) (lf 16577388711) (lf 16577388711)) (node (lf 16711885015) (lf 1654804) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 52231030431767) (lf 7896134297435675148328) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325111) (lf 7305541231908302716936) (lf 12819325111) (lf 12819325111)) (node (lf 1810649) (lf 8707754997987748134934) (lf 1810649) (lf 1810649)) (lf 3457327)) (node (node (lf 89464347826477860678582308) (lf 9372026963314640552008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114362699792520) (lf 675616916899020812) (lf 114362699792520) (lf 114362699792520)) (node (lf 17114652879) (lf 9002956954059747770404) (lf 17114652879) (lf 17114652879)) (lf 3244397))) (node (node (node (lf 42334217674763) (lf 981884780365135907) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879653521) (lf 88520216346638) (lf 11879653521) (lf 11879653521)) (node (lf 6241820693) (lf 9224110705267177717774) (lf 6241820693) (lf 6241820693)) (lf 69827377979499)) (node (node (lf 1243039680132513813) (lf 7379517368183718068248) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639157) (lf 1157540563961659428) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 91266444738580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260681)) (node (node (lf 1319071) (lf 9372026947921477763116) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 9126969352) (lf 1564833) (lf 1564833)) (node (lf 1892547) (lf 134151425392676) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 12483674284) (lf 9150666042126304673878) (lf 12483674284) (lf 12483674284)) (node (lf 130305886871693) (lf 909818393589497868) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 9224317884044176670758) (lf 16846332147) (lf 16846332147)) (lf 3252619)))) (node (node (node (node (lf 9597689991) (lf 711647908310794256) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 747686057956655112) (lf 15906349229) (lf 15906349229)) (node (lf 13893165199) (lf 1107962482066784268) (lf 13893165199) (lf 13893165199)) (node (lf 136905641074869) (lf 1107994367903989830) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 25839664226315) (lf 963886874261880867) (lf 25839664226315) (lf 25839664226315)) (node (lf 64324987297813) (lf 17247830036) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 1107996568537972750) (lf 135804250415315) (lf 135804250415315)) (lf 1135045111048782010)) (node (node (lf 7896026205551489900690) (lf 9372026939125384740892) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094124077) (lf 1157554859894734918) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1108000964973576212) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 125906229436549) (lf 9371864823832450269238) (lf 125906229436549) (lf 125906229436549)) (node (lf 21743960136) (lf 909817293809418248) (lf 21743960136) (lf 21743960136)) (node (lf 8255283307) (lf 15839346796) (lf 8255283307) (lf 8255283307)) (lf 3490125))) (node (node (node (lf 1188989886728896521) (lf 1134992876326117404) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1450159) (lf 10805673996) (lf 1450159) (lf 1450159)) (node (lf 14027432137) (lf 6051207674188580175886) (lf 14027432137) (lf 14027432137)) (lf 1684415537855774774)) (node (node (lf 927837190414786694) (lf 1144052856904466556) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437260579666835849238) (lf 1157554856673509398) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9076798001593970114710) (lf 10066509844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816759)) (node (node (lf 972878685320454280) (lf 9150404808059149271080) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 141303082745960) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 137449020801046) (lf 14967038111) (lf 14967038111)) (lf 3260711)) (node (node (lf 1035923583082487942) (lf 9371864833728054919240) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 9395404812) (lf 5436416071) (lf 5436416071)) (node (lf 132507057627309) (lf 7305658340891777351716) (lf 132507057627309) (lf 132507057627309)) (lf 3539297))) (node (node (node (lf 6198790635083801870468) (lf 1080958476085461027) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288702993) (lf 141296773791758) (lf 3288702993) (lf 3288702993)) (node (lf 8043744303020015894674) (lf 129751902421006) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 113643749955258445950812216)) (node (node (lf 6493974569610265067656) (lf 7896107262643771342864) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653869361651826838) (lf 16375881844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 16375513108) (lf 14564368537) (lf 14564368537)) (lf 3260675)) (node (node (lf 86441664369572614550765582) (lf 7896161319033439420456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 8707493781512778776584) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 1126010967584358422) (lf 1777873) (lf 1777873)) (lf 3424565)) (node (node (lf 92919941079177) (lf 9371900864724097204300) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 90169349013516) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654084739278) (lf 891803992664358950) (lf 139654084739278) (lf 139654084739278)) (lf 3441009))) (node (node (node (lf 42334217805837) (lf 954865381221548067) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405011) (lf 1062927586042937358) (lf 12282405011) (lf 12282405011)) (node (lf 134705007206611) (lf 747675610448707598) (lf 134705007206611) (lf 134705007206611)) (lf 68727732002875)) (node (node (lf 47832447000599) (lf 8855337958876459368472) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622761) (lf 1157559255659610148) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 1125991174495322132) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244301)) (node (node (lf 303139) (lf 8855337970971087274030) (lf 303139) (lf 303139)) (node (lf 1548449) (lf 111059801374728) (lf 1548449) (lf 1548449)) (node (lf 15906676901) (lf 13557350438) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 1523886) (lf 9298276025712291807322) (lf 1523886) (lf 1523886)) (node (lf 1062970472097464460) (lf 9002758782482003574796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 1125991174495862822) (lf 16577880275) (lf 16577880275)) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 11068532865974057410596) (lf 9372081032898448162936) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12322848423588720590862) (lf 8707754992490189996044) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2007157) (lf 945866985710436422) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 1080973869248479267) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308986039) (lf 88520752545812) (lf 16308986039) (lf 16308986039)) (node (lf 134155184283858) (lf 909835985910022158) (lf 134155184283858) (lf 134155184283858)) (lf 13946306041455445885018)) (node (node (lf 87421443301523) (lf 9372026936926361485336) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622809) (lf 141300801519654) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 1098987168514752532) (lf 6241820701) (lf 6241820701)) (lf 3522833)) (node (node (lf 1315075283132653602) (lf 9372062977818008420398) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1450145) (lf 675614717875765256) (lf 1450145) (lf 1450145)) (node (lf 1892519) (lf 135251071254566) (lf 1892519) (lf 1892519)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 954842291477176336) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 945844441561317384) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 738668406630416398) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618382004) (lf 1098993771356258386) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 25840603750411) (lf 981902372551442467) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 141303753916436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631447) (lf 9076743918260092289038) (lf 122609976631447) (lf 122609976631447)) (lf 114852675792889672658288700)) (node (node (lf 13745439023113) (lf 7822230222052832739358) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 115462278226002) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1099008059235991572) (lf 6376054863) (lf 6376054863)) (lf 3359007)) (node (node (lf 1026919682631049348) (lf 9372026953419035902006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179225630408775) (lf 9002758780282980319240) (lf 179225630408775) (lf 179225630408775)) (node (lf 68726792478765) (lf 129756465823826) (lf 68726792478765) (lf 68726792478765)) (lf 3277139))) (node (node (node (lf 92919001325703) (lf 963857187447529502) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226767) (lf 945832893064945676) (lf 12819226767) (lf 12819226767)) (node (lf 16174948497) (lf 675618016410648590) (lf 16174948497) (lf 16174948497)) (lf 140204310192311)) (node (node (lf 26939175854093) (lf 7895918111459421437968) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577405111) (lf 17248337958) (lf 16577405111) (lf 16577405111)) (node (lf 5973385289) (lf 945838390622994452) (lf 5973385289) (lf 5973385289)) (lf 1056889)) (node (node (lf 103364831715468) (lf 7600959370658021179432) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341883) (lf 1157560360539963508) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 7305658333195195957270) (lf 761937) (lf 761937)) (lf 3506473)) (node (node (lf 31338833174565) (lf 9150539933640156676168) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047094345) (lf 1062926485121302540) (lf 7047094345) (lf 7047094345)) (node (lf 1080994217999302828) (lf 7748524313849688014884) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3309923))) (node (node (node (lf 7379454317793767399556) (lf 963865983540641827) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702701) (lf 747686058359308302) (lf 11879702701) (lf 11879702701)) (node (lf 5973385299) (lf 7305649321597894688782) (lf 5973385299) (lf 5973385299)) (lf 136905641107641)) (node (node (lf 14161207443) (lf 9372026932528314974224) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 747687708901818404) (lf 8120639543) (lf 8120639543)) (node (lf 1558312547588472923) (lf 111061680554004) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3416479)) (node (node (lf 999903581619609742) (lf 9372026945722454507560) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325151) (lf 6051171642093026263048) (lf 17114325151) (lf 17114325151)) (node (lf 9445732885817342951584) (lf 1125982378402840598) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473719)) (node (node (lf 6789194545579406164104) (lf 9372026966613175435342) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7315628109) (lf 9396092940) (lf 7315628109) (lf 7315628109)) (node (lf 1974385) (lf 111061815328806) (lf 1974385) (lf 1974385)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 11879686309) (lf 725157614459142152) (lf 11879686309) (lf 11879686309)) (node (lf 14027448519) (lf 1062960572129968140) (lf 14027448519) (lf 14027448519)) (node (lf 68727329169461) (lf 945864780378947654) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918820095555379332) (lf 1080976068271767587) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133053390700724) (lf 90170758299668) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426781003847) (lf 9002902898769591320590) (lf 65426781003847) (lf 65426781003847)) (lf 139105067229371)) (node (node (lf 118208171548823) (lf 8043537106642709839900) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548475) (lf 1062940782329954342) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 13556842516) (lf 14832853197) (lf 14832853197)) (lf 3211543)) (node (node (lf 95119098552453) (lf 8855392017465150701620) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 13557104648) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 13288407110) (lf 66528037642313) (lf 66528037642313)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 1134986279256350736) (lf 13356032135) (lf 13356032135)) (node (lf 11142112670088899641358) (lf 1157554855733985288) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965257) (lf 945833992576466958) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 1108019662308687988) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387271) (lf 1135026961187029027) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443220149) (lf 1157516373765963798) (lf 16443220149) (lf 16443220149)) (node (lf 135804653068487) (lf 1107963581578412046) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513900345131196)) (node (node (lf 84628054252200188107194376) (lf 9372026940224896368670) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 141303620386932) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 108861718052886) (lf 8523603999) (lf 8523603999)) (lf 3195173)) (node (node (lf 1324087979945549858) (lf 8855337977568157040698) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 113812943986823) (lf 111059802062856) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722466349) (lf 16375513192) (lf 62129722466349) (lf 62129722466349)) (lf 3359067))) (node (node (node (lf 92919001325701) (lf 981877083783626787) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745419407) (lf 88520082128908) (lf 11745419407) (lf 11745419407)) (node (lf 185823237144659) (lf 9224047654872394416142) (lf 185823237144659) (lf 185823237144659)) (lf 9372058511608756486326)) (node (node (lf 82208726765350394861289480) (lf 7379472327789397770256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292311) (lf 2105546) (lf 12819292311) (lf 12819292311)) (node (lf 8120901657) (lf 11006148628) (lf 8120901657) (lf 8120901657)) (lf 2105593)) (node (node (lf 1302559) (lf 9371846801737359360040) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 5534653800828964536328) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 9076545764274534137878) (lf 1827025) (lf 1827025)) (lf 3359023)) (node (node (lf 57727112241161) (lf 9298122893429356281928) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 6124994649384040972300) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175128751) (lf 1107996570014367780) (lf 16175128751) (lf 16175128751)) (lf 3309929))) (node (node (node (lf 15944059559947) (lf 981883680853491747) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686313) (lf 111060204920846) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 8707601871202370748430) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315055288)) (node (node (lf 46732801155093) (lf 7379400274593406222360) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 111061681578020) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356819) (lf 1107975676205760532) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 270365) (lf 9371765739143089799212) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 639585920856735752) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 115459727441956) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 828759099802173576) (lf 9298122900026426048596) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912724082829) (lf 137448349712396) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 8707809049979369701414) (lf 16174948529) (lf 16174948529)) (lf 3342709)))) (node (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 1157507576733286408) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 8707809035685718540300) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407238955171892) (lf 9224317901636362715206) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7527046286980976582788) (lf 1144026468625399884) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 13557309460) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 111060204716046) (lf 65426780905495) (lf 65426780905495)) (lf 1144052860663513306)) (node (node (lf 118209782145159) (lf 7527172387765978988572) (lf 118209782145159) (lf 118209782145159)) (node (lf 16845889723) (lf 1157562554328760358) (lf 16845889723) (lf 16845889723)) (node (lf 16980353237) (lf 115455700910100) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 125905424130181) (lf 8855337975369133785142) (lf 125905424130181) (lf 125905424130181)) (node (lf 178126521466952) (lf 134149546344456) (lf 178126521466952) (lf 178126521466952)) (node (lf 1621361844068098120) (lf 137452242026566) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 954848888546943004) (lf 40133852274697) (lf 40133852274697)) (node (lf 1360121175480778766) (lf 88520081440780) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14027448521) (lf 1107963581577723918) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 9076861049233799479378) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198828687) (lf 1144046259834699888) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 1157540563022135318) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9076897040647423164430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 828750302635278472) (lf 9150368779262130241576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058221) (lf 1157559258746617938) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 129752439291926) (lf 14967070879) (lf 14967070879)) (lf 3326245)) (node (node (lf 127004935774343) (lf 9150666026733141884986) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 78074720927756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429734148749316948012) (lf 135255768875116) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 918828887084204067) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 1098966829160628236) (lf 3288719377) (lf 3288719377)) (node (lf 118211795902611) (lf 13557153806) (lf 118211795902611) (lf 118211795902611)) (lf 66528440393785)) (node (node (lf 79724190736521) (lf 9371765723749927010320) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388695) (lf 2105448) (lf 16577388695) (lf 16577388695)) (node (lf 14564384921) (lf 14093533204) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 10551816850933027094542) (lf 8855364989270316662824) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819325103) (lf 909804099669688328) (lf 12819325103) (lf 12819325103)) (node (lf 1810641) (lf 9076689879462610255894) (lf 1810641) (lf 1810641)) (lf 3506479)) (node (node (lf 89464347826477860678582280) (lf 9298276015816687157320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118760746303624) (lf 8707538819708075819020) (lf 118760746303624) (lf 118760746303624)) (node (lf 17114652847) (lf 9076743930354720194596) (lf 17114652847) (lf 17114652847)) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 1116992771199516707) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 141296774479886) (lf 16174686377) (lf 16174686377)) (node (lf 64327672045589) (lf 7305658328797149446158) (lf 64327672045589) (lf 64327672045589)) (lf 69827377979483)) (node (node (lf 1237015) (lf 9371765728147973521432) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 90170758856740) (lf 12416639145) (lf 12416639145)) (node (lf 999920078253867210) (lf 1062940778772611092) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293449)) (node (node (lf 1319069) (lf 9372080991117006307372) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 738665108095533064) (lf 2105535) (lf 2105535)) (node (lf 1990851) (lf 135250937036836) (lf 1990851) (lf 1990851)) (lf 3506497)) (node (node (lf 12483674284) (lf 9372026971011221946454) (lf 12483674284) (lf 12483674284)) (node (lf 1062970472298815690) (lf 7748380185467472363532) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16443662547) (lf 1062940778773151782) (lf 16443662547) (lf 16443662547)) (lf 3277175)))) (node (node (node (node (lf 10134560903) (lf 774698303698001936) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 1157516372826439688) (lf 15906218125) (lf 15906218125)) (node (lf 8191291231262545068174) (lf 9003074034455920082956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 9076861042636729712710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43431850270731) (lf 981901273039798307) (lf 43431850270731) (lf 43431850270731)) (node (lf 11363464596172608667668) (lf 129753177489428) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119311441748119) (lf 1126010967047487502) (lf 119311441748119) (lf 119311441748119)) (lf 1144052310303523002)) (node (node (lf 7896026202252887867526) (lf 9372080982320913285148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094124061) (lf 1098987171535028294) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 129749620686868) (lf 16980353181) (lf 16980353181)) (lf 3375389)) (node (node (lf 810742502202318980) (lf 7896161326730020814902) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 21743960140) (lf 7748371176069194350600) (lf 21743960140) (lf 21743960140)) (node (lf 1941613) (lf 16376217716) (lf 1941613) (lf 1941613)) (lf 3457359))) (node (node (node (lf 1188989886728962057) (lf 783713199668355102) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702695) (lf 17248124940) (lf 11879702695) (lf 11879702695)) (node (lf 16174948557) (lf 6124994650483552600078) (lf 16174948557) (lf 16174948557)) (lf 140204444672215)) (node (node (lf 927837191354318991) (lf 5756068777307456864272) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11437512784544570728486) (lf 1157560354231730198) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1777753) (lf 738672804676943892) (lf 1777753) (lf 1777753)) (lf 9445881521099733975230)) (node (node (lf 1286173) (lf 9371765736944066543656) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 141303619682408) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 6125057705276382412822) (lf 17114587343) (lf 17114587343)) (lf 3309863)) (node (node (lf 1035927981128999046) (lf 7896134315027861192776) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286983) (lf 747674506507747340) (lf 5973286983) (lf 5973286983)) (node (lf 130307497500845) (lf 909818395200110628) (lf 130307497500845) (lf 130307497500845)) (lf 3162467))) (node (node (node (lf 7379382255801213173892) (lf 1116987273641295907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703085) (lf 725162012908371982) (lf 7583703085) (lf 7583703085)) (node (lf 8929188018558074372242) (lf 134149948997646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113643749955258445145505848)) (node (node (lf 7674638256168252850316) (lf 9150485859658302554128) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 16510099574) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 16509747220) (lf 16711885001) (lf 16711885001)) (lf 3293443)) (node (node (lf 122606218043535) (lf 9150539916047970631720) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 9002641686692668473352) (lf 12819292319) (lf 12819292319)) (node (lf 2105561) (lf 8707809041183276679190) (lf 2105561) (lf 2105561)) (lf 3506485)) (node (node (lf 97318121824393) (lf 9372026965513663807564) (lf 97318121824393) (lf 97318121824393)) (node (lf 113263389532354) (lf 91268860657676) (lf 113263389532354) (lf 113263389532354)) (node (lf 139654084739246) (lf 8707755006783841157158) (lf 139654084739246) (lf 139654084739246)) (lf 3457393))) (node (node (node (lf 9887797121270329483274) (lf 981886979388424227) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550840467) (lf 1098966829294845966) (lf 12550840467) (lf 12550840467)) (node (lf 1098999269854716114) (lf 8707610878401625505806) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727731871803)) (node (node (lf 47832447049751) (lf 9371846792941266337816) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 1157560355171254308) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868874) (lf 111063962533908) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408145)) (node (node (lf 319523) (lf 9150485876150976970798) (lf 319523) (lf 319523)) (node (lf 2105533) (lf 74773770174472) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 115459861659686) (lf 16443547813) (lf 16443547813)) (lf 3195205)) (node (node (lf 1417261) (lf 9372081016405773746266) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815628) (lf 9076545758776975998988) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2023667) (lf 9003074048749571244070) (lf 2023667) (lf 2023667)) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 11068532865974057410572) (lf 1319041) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858300615) (lf 9002902897670079692812) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 111063962812486) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552835717) (lf 1117002666804314147) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953235) (lf 141297310679060) (lf 16308953235) (lf 16308953235)) (node (lf 134155184308437) (lf 7748524301755060109326) (lf 134155184308437) (lf 134155184308437)) (lf 13946297033705294348346)) (node (node (lf 100615582834835) (lf 9372062965723380514840) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 1157540564095877158) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 1107994367903711252) (lf 8389369933) (lf 8389369933)) (lf 3277077)) (node (node (lf 1315079681179164706) (lf 7822239241346715402292) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105521) (lf 90169080578056) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 137450094542886) (lf 16577781959) (lf 16577781959)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 963849490866135056) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 88519813693448) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465169) (lf 747675606019375118) (lf 5436465169) (lf 5436465169)) (node (lf 9150688575524852891828) (lf 1108000970611015762) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 43432789794827) (lf 1117010363385823267) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622757) (lf 10805755926) (lf 12416622757) (lf 12416622757)) (node (lf 135804116164807) (lf 9224317870850037137422) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792886373586534460)) (node (node (lf 31337759301641) (lf 9371765731446508404766) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 13557309544) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1108019656671526932) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 1368103) (lf 9372062982216054931510) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 9224119709167897591816) (lf 179226167279687) (lf 179226167279687)) (node (lf 59930564993069) (lf 134154512400466) (lf 59930564993069) (lf 59930564993069)) (lf 3293523))) (node (node (node (lf 110511187370119) (lf 981871586225446942) (lf 110511187370119) (lf 110511187370119)) (node (lf 1564847) (lf 945844441829752844) (lf 1564847) (lf 1564847)) (node (lf 1728595) (lf 8707538820807587446798) (lf 1728595) (lf 1728595)) (lf 9372063017957968363734)) (node (node (lf 44531361898509) (lf 7895963147455695224848) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107859607) (lf 13288874054) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 82470351585300) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 120958896832669) (lf 7896107275837910876200) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228309039) (lf 1157562559563251828) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 909818394260586518) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857)) (node (node (lf 22542605918217) (lf 8043744296414825070664) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028745) (lf 1098955282677137420) (lf 7047028745) (lf 7047028745)) (node (lf 1135039063399170220) (lf 9076689887159191650340) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3342691))) (node (node (node (lf 1006739467) (lf 981880382318559267) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 747675612126429198) (lf 11879702697) (lf 11879702697)) (node (lf 6241820755) (lf 909817294212071438) (lf 6241820755) (lf 6241820755)) (lf 1153058410315284696)) (node (node (lf 1728659) (lf 9372062961325334003728) (lf 1728659) (lf 1728659)) (node (lf 3825639465) (lf 1157516374705487908) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439179) (lf 945846087204503572) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 8191210140627843072142) (lf 9298275998224501112872) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516145) (lf 6124958618387998687240) (lf 516145) (lf 516145)) (node (lf 876579) (lf 91270471270436) (lf 876579) (lf 876579)) (lf 3359035)) (node (node (lf 828759099802173604) (lf 9372081009808703979598) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7315496973) (lf 129751768203276) (lf 7315496973) (lf 7315496973)) (node (lf 13577380161132188794928) (lf 1062960573874798630) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3228021)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 11879686285) (lf 1157503178686709768) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 1098989369148997644) (lf 13893198023) (lf 13893198023)) (node (lf 1675407239156768852) (lf 8707809067571555745862) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 918828891648401540) (lf 1117004865827602467) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133053122248850) (lf 91270269943828) (lf 133053122248850) (lf 133053122248850)) (node (lf 47834326425623) (lf 9076689875064563744782) (lf 47834326425623) (lf 47834326425623)) (lf 139105067032763)) (node (node (lf 118207768879239) (lf 9150341751067296202780) (lf 118207768879239) (lf 118207768879239)) (node (lf 16845873339) (lf 1157554857747251238) (lf 16845873339) (lf 16845873339)) (node (lf 16980353243) (lf 129755928952852) (lf 16980353243) (lf 16980353243)) (lf 3277079)) (node (node (lf 125905692598437) (lf 9372026952319524274228) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 115457848393736) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 129755660517446) (lf 66528037642281) (lf 66528037642281)) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 954846689523687448) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1360121175547961382) (lf 1157559253780561928) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 5436416017) (lf 78072305057806) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 1062964968028962898) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113809185431687) (lf 1144034160575987747) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 1157533965952270358) (lf 16443154597) (lf 16443154597)) (node (lf 135804116066455) (lf 9003074035555431710734) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345000124)) (node (node (lf 101715094462601) (lf 9372080983420424912926) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 141303754604662) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 13557219350) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 1324087980348203042) (lf 9150485882748046737466) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486173319) (lf 945830695518486536) (lf 127007486173319) (lf 127007486173319)) (node (lf 68726792233005) (lf 16509747304) (lf 68726792233005) (lf 68726792233005)) (lf 3318163))) (node (node (node (lf 110511187370117) (lf 1116985074618007587) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 141296640262156) (lf 1450033) (lf 1450033)) (node (lf 185823505580115) (lf 90169483231246) (lf 185823505580115) (lf 185823505580115)) (lf 2039929)) (node (node (lf 82209907429036952849072140) (lf 7379508356586416799760) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 14094180434) (lf 16577454263) (lf 16577454263)) (node (lf 14564384981) (lf 11140382740) (lf 14564384981) (lf 14564384981)) (lf 2105585)) (node (node (lf 34636696838159) (lf 9150503887250951602216) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 76974940848136) (lf 8523341871) (lf 8523341871)) (node (lf 2105567) (lf 9224119716864478986262) (lf 2105567) (lf 2105567)) (lf 3408175)) (node (node (lf 57727112224777) (lf 9371909869724328706120) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761216090310) (lf 7305586270103599759372) (lf 118761216090310) (lf 118761216090310)) (node (lf 17114734767) (lf 1126010968523882532) (lf 17114734767) (lf 17114734767)) (lf 3342697))) (node (node (node (lf 42332338626571) (lf 954863182198259747) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686289) (lf 945844441963970574) (lf 11879686289) (lf 11879686289)) (node (lf 7852466261) (lf 9002749776382260445198) (lf 7852466261) (lf 7852466261)) (lf 1153058410180837560)) (node (node (lf 46732801187861) (lf 7379409281792660979736) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 141300801503268) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356811) (lf 891803990382395412) (lf 138003676356811) (lf 138003676356811)) (lf 3178761)) (node (node (lf 270361) (lf 7527172396562072010796) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 8707502788712033533960) (lf 1564857) (lf 1564857)) (node (lf 1876163) (lf 11006705700) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 828759099802157192) (lf 9372026969911710318676) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 130306960629963) (lf 8707601870102859120652) (lf 130306960629963) (lf 130306960629963)) (node (lf 1153054011597390000) (lf 9002956955159259398182) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3162487)))) (node (node (node (node (lf 11074117765) (lf 119859854393379) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 10805641224) (lf 15906218149) (lf 15906218149)) (node (lf 13893197967) (lf 9002956940865608237068) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028069) (lf 1062958370959196230) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 954876376337989667) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 141301337702420) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 1062960572264185870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1144052860663513274)) (node (node (lf 6715326495144419672198) (lf 7822320292945868685340) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056379) (lf 1157540566243360838) (lf 2056379) (lf 2056379)) (node (lf 14832803997) (lf 1062964968028782612) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 99517413499013) (lf 9150485880549023481910) (lf 99517413499013) (lf 99517413499013)) (node (lf 178126521466952) (lf 135249057988616) (lf 178126521466952) (lf 178126521466952)) (node (lf 1621357445551554600) (lf 14094516306) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 981870486713819164) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702695) (lf 141296639574028) (lf 11879702695) (lf 11879702695)) (node (lf 16174948559) (lf 1125977980355641358) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537923153974) (lf 1108015258624950376) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 783713206245908614) (lf 1135043453861691427) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65425170161703) (lf 88520753217558) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 9224470993237368012814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093889002893577273406)) (node (node (lf 972878685320454294) (lf 7379517376979811090472) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 1157560358258262098) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 134150485868566) (lf 14967038159) (lf 14967038159)) (lf 3162407)) (node (node (lf 819750800968704134) (lf 9372026955618059157562) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466157489704943750) (lf 7305550241306580729868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845393964) (lf 135256305746036) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 954857684640038947) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 1157559254048997388) (lf 7583703087) (lf 7583703087)) (node (lf 120410819158163) (lf 115458251046926) (lf 120410819158163) (lf 120410819158163)) (lf 66528440295513)) (node (node (lf 97316510998665) (lf 7527172381168909221904) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642742935) (lf 15839010924) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 851988) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 10551960966121102950414) (lf 9150512894450206359592) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12819325087) (lf 7748263089678137262088) (lf 12819325087) (lf 12819325087)) (node (lf 2105565) (lf 945866982489210902) (lf 2105565) (lf 2105565)) (lf 3375413)) (node (node (lf 97318121824421) (lf 9372062992111659581512) (lf 97318121824421) (lf 97318121824421)) (node (lf 972891882211819656) (lf 9002686724887965515788) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503843503) (lf 909835987520634918) (lf 15503843503) (lf 15503843503)) (lf 3375473))) (node (node (node (lf 42333143965709) (lf 1144014369366392867) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 1062927584633036814) (lf 16174686353) (lf 16174686353)) (node (lf 7852433429) (lf 909818393723715598) (lf 7852433429) (lf 7852433429)) (lf 69827377979451)) (node (node (lf 30238650343447) (lf 7379535382582227583000) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 141298250874916) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967399051474) (lf 1098969576328445972) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326217)) (node (node (lf 1319065) (lf 7896026214343152943150) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 747672307484491784) (lf 1548473) (lf 1548473)) (node (lf 133056343867586) (lf 137449960325156) (lf 133056343867586) (lf 133056343867586)) (lf 3522881)) (node (node (lf 1425580) (lf 9372081014206750490710) (lf 1425580) (lf 1425580)) (node (lf 990906280989769868) (lf 747674510937079820) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007283) (lf 1098969576328986662) (lf 2007283) (lf 2007283)) (lf 3309943)))) (node (node (node (node (lf 11208302727) (lf 783705503086960656) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 891801246032773128) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 9076861010750892507148) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 9224480031222948347974) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 25840603766799) (lf 1117009263874179107) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363716799950966136868) (lf 141303082745876) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 945833994053369870) (lf 135804250415303) (lf 135804250415303)) (lf 2072701)) (node (node (lf 7896026205551489900678) (lf 7822176178857304195102) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107771) (lf 1157559257941311558) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 134148204068884) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 1026919682631073957) (lf 9371900852629469298742) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 16510435446) (lf 68727060930667) (lf 68727060930667)) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 918821190502735902) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819226791) (lf 738678858970333196) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 7305586271203111387150) (lf 14027432081) (lf 14027432081)) (lf 136905775440055)) (node (node (lf 927837191354310790) (lf 7379382255796850196496) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11437512784544503480342) (lf 11007172644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401685) (lf 747680004065902612) (lf 5973401685) (lf 5973401685)) (lf 2105473)) (node (node (lf 10478164998020239958036) (lf 7379535391378320605224) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16980091037) (lf 141303753916520) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 909817294748942358) (lf 14966972575) (lf 14966972575)) (lf 3326247)) (node (node (lf 1035927981531652230) (lf 8855365006862502707272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028807) (lf 891789696731086860) (lf 7047028807) (lf 7047028807)) (node (lf 139104127393965) (lf 7748380198661611896868) (lf 139104127393965) (lf 139104127393965)) (lf 3195235))) (node (node (node (lf 7379454313395251101828) (lf 1135001672419213347) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288670225) (lf 10805690382) (lf 3288670225) (lf 3288670225)) (node (lf 8929206032956583854226) (lf 135249460641806) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 113643749955257345633878072)) (node (node (lf 7674638256168252850312) (lf 9298059812248247402512) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 17248993398) (lf 3825655861) (lf 3825655861)) (node (lf 14564270233) (lf 16778215444) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 855771900802154638) (lf 8855401018067335692328) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325175) (lf 9076428662987640897544) (lf 17114325175) (lf 17114325175)) (node (lf 1777825) (lf 1062931982680129558) (lf 1777825) (lf 1777825)) (lf 3359031)) (node (node (lf 101716168335497) (lf 9372062994310682837068) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860459299010) (lf 108861046964236) (lf 119860459299010) (lf 119860459299010)) (node (lf 131956832059566) (lf 9002902911963730853926) (lf 131956832059566) (lf 131956832059566)) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 918844280247222307) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308986037) (lf 1157559254183215118) (lf 16308986037) (lf 16308986037)) (node (lf 120960776315090) (lf 9002758783581515202574) (lf 120960776315090) (lf 120960776315090)) (lf 69827243630683)) (node (node (lf 1252047979033067543) (lf 9371864807339775852568) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 1125990077601628196) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 945864778902454292) (lf 1810525) (lf 1810525)) (lf 3440913)) (node (node (lf 1351717) (lf 9150548926545760272430) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 1098953083653881864) (lf 1515697) (lf 1515697)) (node (lf 134156258156708) (lf 11140923430) (lf 134156258156708) (lf 134156258156708)) (lf 3227973)) (node (node (lf 26941055082509) (lf 9298276037806919712880) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9224119711366920847372) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 9224434977634488516646) (lf 16846315731) (lf 16846315731)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a42d4814914a201dc3b941538d921b3c4d286cd134e06042c7893d00ae235402c88f510f21f640a485610aae054c1fe47739df6244a0a9c6c90d9e269421886cd134e13340b786cb135201ac06986fd0dfe1c0437286e70dd21d2c38b87730f6a04ac0a98913011225b42d58329040d054e07a86cb0d9226a435f854f07120dd4284832b0a8e0dac0a98163124d06060a486c90d9e269436589a90ac2155c59a85ab0b5225b44cd83fd00d6021404488d5122605c413185090656060437e86e50e3e05020c0c06b010a23540b88180966b052459d49a1874e267e1cd89899cb21e1a43cc2ef05e224f402c88f48fb30984131893d00ae23522a2c55d07120e0c09d41818862034a0a4c6c90d9a269c36589a90aba155c59a81490af22cf43038487133d052636486cd134e15742ab81810292131c23f899e86d30c94353414983021b3c36585c10b861b242ab838906fa21e41b4814912250da659a859d0d921b344d386cf134a1b2c4d486bf0aba0e241c1850906561a9c2a2880d06d20bbc17886e5127a23d43ec813b0bd60164216899890f31b2436689a70d9626a42ae85570c0a181c73c45458656142432f86a708ab1fec407880c83031b3c36585c10b862cd42ce86c90d9a269c4d289a90d7e155c1c4837d030224f417782611312115432f87fb0ffa1b94373880d0fb617ac2a284310d4e235419580851df1115636486cd134e21e42ae83890706130c26384c9099a26844cf899911ea115409d8efd009e00424c4c6cb0d921b344d389a907060df43028609131239b415947358e6a0e72746c3950e6b1e1473b818883031b3c36585c107c6170c0fe8b350d9221dc36681c11d1a17d4310862308c60a540c58af70e6a0602785c7331e131ebc3c14e8d8d921b3c36585c307060df47848f0d13111cd639a8e8d07393c2636486cd134e1b2c59a89a90c122cf259ac6c90d9a269c36789a510f21b2c2b0855d0b1e163449e8999166a3c242bc85f50b863c2c1e74f09966a1b2436789a50d9a269c2c689990b1e24f443c838306fa180c073828f1e1215ec1594f098d9e1b2c1c383830b86062c0f780491e113c360c582b2966b3c3436486cd134e1b2c4d4855d0aae11f44cf8607166a11ac5514f0d8d921b3c4d286cd134e16344cc858f127a21e436585610aba15e42e183cf0bee3c2e36686cb070e0e0c2bb86230b16062c0f34f0980a20042783caa50ca22a6a782c3991e0715a43bd8f01900a1ef277fc57b0b853bf62ae8389070604dc00e813a9df7155c1c4837d02953be60a589129def07244b24ef58afa396e2fb8e5a9de716042ed4ef18d9e1b2c36485db0ae21a5a777c583076d3bb62b0855d00260f62775c7370ddf20143774e878e7e3a1c1d34ee988c6117a773c4a9076d3b9614d81889dc71b3c36585c0876f0e341db4ee18d92177276fc3750a9e059276ec3371d9f05d40a345ef86b606c476744418d9e11042f74edb8a9e15441c54ed98d9e17ba76bc3db08393b563b7836a9da70a4430185f70901116e22d845d0bfe13e2768c38d075a0042767c2db0bfa0a42766c6ed0f753b2e37387fc9d93203c3a5429d86820a72761c1750a36052604481488f6f1bac3db85468f371ee43cd470d900e1c3214ec31905be0dac761829c9d8f203c3ac4ec583da00b41eb4ec38eb2203c3b74a4189ba19b251fca41147e0e2a760c143054a1c843adc7ff0eb52a4619a826d071504d60bb813482bf05cc0af4a8f951e2a441c54ebf8a321aca75ec5850aed3aee300857689bf05dc26f81389d7305dc09c4eb782e60d5c0af4eb58b0215da759c38f07c13ac635d85810c991d9e40887669d5f0c5c0fd43b1871a0ec235cc6c10a521ae2756c6c10d713aae36385e91d530dac3ee87df0ee53a9e40787d89d4b1fcc4044ea3842a022a750c57d0aed3a7e2fe85768fa320143e84e9d9cd606aa74dc7bf0ad13a662c0864a9d2f1cec387c7d50e1d3a562ab854f01ce13da749c5610aae0074008801307f926ce2b08389070e021406e49418d961b244d9867b0d021a0c4fe493f8d9e1b344a1893f0b1a25024d9c6cb0d9226c64d889b3137319e44dc49b18cfe19cc4d84e758d961b2473a4e918f5e1e32371c73f08a21b8c3d44e8f9cc21cda4f9c6cf0d9a27ca746c6e30f093a2e371873e9d131cfc1d48e878dc61e3a36bc6d70f120ea2742c1c1039a07245188afd002a068236dc6db0005268e36786cd0b22164c4d149f38b22164c4f94e8381ca0042740c3a91cff114473ec789100e1e8a73dc39d0da71dec36986d18da2000a73cc481133d39de37187349ceb1804739c3170d2d39c672c87a09cdb1b3c3658e6c9c9f000c72781889cdf007400847a78f5e1e9a3e1c569089e1f0c3d2c7d50f4939b610b85c29cd715a439c88070f7d39a60e481ac9ccf03b45514e658aba155c2434e638f8615a2730c8050e55397e02180de9cbb035400d80ba930b18d44c24e5b8d9a1b2c157862295df2bbc0e48b288db31b640014e59900a1dea72bc6cd0d92129c3234e5581ce0a4a36fc5690f8a1b7636f86dd0005394e01180109ca3000c727c72b100a1b42726c01b00211b5636a80029c971efc724c8070f11391e3e085689c8b191c16a84b29c87201c39c4e418d9e1b2412185dc9c7f05f40d74e3d885a09842c885e89c770e1c1c181b103cd) (q (ReplayFast.packedGroup 6 0x1bf455180e91e211bf677c80ad0d921b3c4828041116a079400882810d9a1b2c2ae85570c4a039c23f42818d9e1b242a7838906ea09ec0a4816301ee24b20f2cef9070e0e0c00b801303ca082677689a8836b121c15989ef12e2263a056c0ad0d9e1b242c185db081e2ac2066c281034902b636486cd0d9e280477c890505e213340b780ad006204ac38a86e50e961c7c556838707062ae406681e71dee2aaa066c6c90d9e3be4482816f00d61b2c501817f042a25cc19482030412096c4c588e5012a020c48d8509028102b677c8f0c80831b2436780cd015a1b2436686cf140215841c4838701be010c02081b3920e2b52066c6c90d9e239406681b30092274c217801f00620e1c1c181e702fe1b243678ef9120a05bc03586cb140608544b9832904b6080c069874b101e1bf20d9c0cd0d9e0e1c1c181ed036606d477046e78aba15841e840cd8d921b3c472800b000a3be4482816f00d62594019825f1e2a26a438b86e70dfe034c0668427012e27947688efa8e2f00cc36486cd0d9e280417884cd02de15842ae8717025603d41eb800b000a1b3c364854f07120dd4768802713ca283c0b380a112593c5677c800500420194789c5610aba0f3a788c14712353c3e0b7812d01a61c5c3ff86fe9e1b15842ae8387070607b41eb89a89df71b243678561070e0e2406f88e50aba10bc1e889d29df33bf475380e31d823b1e36786c9116a00423afc8110ebd3b062ae83890706004c09d4ea787120e0c2ae81369d1b1ee438d41438656050a1b4c60906d1392e175865e920f1b3c36489070b1a392a483c6cf0d92241c4e948958b1e22524edc547019e1ed4374c6e90e011c9640887248fe3201c3f849bb8afa188a49ec93d078e26ea4c5c6cf0d961b244c589db1405399e07088e49c97164c4b24b358afa068a4cdc96b0b1a266a483c58f1299240e483863312052aee36586c90d9a28143678a030ac215741ec89d90b1a2a7e01a8a2893bf18cc4fa49dd8d961b242a783750712059c49786cd140a1afc2b0855d079e29d458c8ab913b205441de85470cbe3b2c3d949db8b5a25d2057c6c90d9e15841c4838701be02b605680af0bc1262e36786c9131526ee1e08b1893531b3c36686c9140224144b289d30b26266e01c8a28931716a42d7897292e3182473349518eb2203c3fd4919873a3c2c0c348ff88fe2386073801084171b244d486cf13ba1b2c4f0837d070e082c11489710b562b6244ac0331451025636686c913be1b3c4ee809512a2163c56a4095841602541c386c90d9a277c36789dd070607bc44a8773137522564d4837d070e082c11480130aae0e2402b81470119025610589a90d921b344ef86cb13c21b3c4ee8387070625c42d58b3b0b1a163c4dd895103de015c02888e1012a24640478efa841726a436486cd13be1b2c4f086cf13ba082c4a8858f112a25c42d58b3a912b085459a46eb9c9615a2105cb3500d605fc36486cd13be1b2c4f086cf13ba1afc37589bb099210b42c6820b12e2062c4c58609064a0bac32f87fb053f1b943ac829e841709742d58329041617ac753874a8dd71b2444a80570dd6238244acb35002e26a436488950d9a277c36589e10d9e27742b0855d0aae0e241c383831336181430486071316276c0c589710b5628b409d8481153e23fc0738125011e004455d802301bd266e59a801700d605fc36686c913be1b2c4f0855d07120e0c73c891901261424195818b13160bac74680e913353a360b68ec09cf30e242ab837d028d1bae0608b35002e1baa59ac17f0d9a1b244ef86cb13c21b3c4ee85610aba155c1c4838707060df459a858d0b1e26ec4a88e8d11c23be40b88e790316262c192814b12323b1c1eb81ed0b163902763c2eb0062016447f84cd01d204b41528ec70e293b162b0855d070e0e0c0248ec49cf31b2436689df0d9e277459a858d1376163c4a88e8d11c226a436589e10aae0e241be89710b56294403a8e789df31b2436689df0d9e277459a858d1376163c4a88e8d11c226a436589e10aae0e241be86091316062c0c88971012a39e2746c56107120e1c02b80e09cf3052c48c4b3593521b2436589e116763bd459e86a11cea2d0257dc7bd0ad12886261865e9353269c51082950d961b3c2e381fd0d92224c36689df13c227742b0855d0aae26a430389db15f63b8c2b5856d08fa1cd4328858d13760f3c72b8e8d15f91cd639a8af695f71b2c36782170b8d26a651086cb0d9e171c36488930d9a277c4ee89a903321702510c6cb0d9e171c36488930d9a277c4f089dd1316269c304821713531b2c36785c703fa2bec59e858d0b1e0e647858184934f1b3c36585790b81269638f880f0e29266e09d88fe93331814159496d870e0df40088197002608a204ac13d03fa16ac03a809514a124f651083bf145118ae2fb86228c4b18ac2b68624924f15c41474913802e004247ac3870706079c0f688d5802a39323a3c5610aae0ff2376c6ed0e8d21e62ae8389070604dc77e87d981c600420a4c6c90d9e269436689a7029226643b9c58d15a91bae10a808e830317d42bb4149829200c42b0855d07b1054e12181be829315842ae83d90d921b3c4d286cd134e06042c7893d0d9626a435f87d900b2015c47a88d502de10c40a9899b0b52052403580d30e061bac3f085e682931b2436789a50d96) (ReplayFast.packedGroup 6 0xe3436686cb07c6043c2b5858b0c4618845628ad5052a118c0e48918821f15842ab810d0197032c1fe410d821215da085c40f1d6504261c3837d020f15f42bc8228820b0e3420783dc81971b3c36585790b85030675485ea815b0e1c1be89a70451013e2c185da808706a458540418d9e1b242ab838906fa0104021814b123501362e3898b14a1010e02180f500821b3c36586c90a9e0e241ba8163125a01344fc8523147a02b448280f70292013c074898f01822b8c13c869881831b2c36486cf140619f413c89b6809f1b2436686cf14020bc426686cb14060cac284816d00821afc2b08389070e04fc38f86e50e2a1ec409685470062032c733404d808603d436486cf0aba0e241c1804f0d921b3c1ba854f008603d41c48163125a1b2c2ae855701f203dc4fa8149009a03044f7845309ee12d43218696809b1b24367804d13de03060758a8a815b010c07a8ea6809f04dc482404d8d921b3c1ba854f008603d41c48163125a1b2c50186cd14021afc2ae8557099a0bc407c80f713ea052422984b509ee18b4338804d0c1209e44c7404d8656142435284550cb5010e36586c90d9e280c19585090d9a280435f838306fa0134372880d0086013c2ce83690d4e26644c7404f809e01043a3404f8086010436786c9070e0df404a804f045225cc4c5807b14a1013e021804d0dca203436586c90d9e280c28486cd14021afc1c1837d0b3a269c1b482b3131d010e36786c90d96280c3668a0106560134372880d0a121afc021859d0d4e181c4f786051cc9010e02085610aae0ff4056804f002a0134372855d0aae02540608105008611fc0728aa8820b0134372804f0182005436486cf008222d42ae855714720074063ce8308fd010e36786c9116a01dc47280430021030604a8015101a1b2c36486cf14060cac28486cd14021afc4f786070d4e030438f850902da0f9c0a140c18d9e1b2445a80eb020902b602686e5101a1b2c36486cf14060cac28480410d9a280435f85610aae274c05689ef0c0e1a9c2ce83fd07260252056c04f002a1b2436788b5015a031c060898f01d2041643c8904818f1b3c36486cd03662802060c04f02fe0134372874b0d921b3c0c581db12e6030477a86cf0d9222d42ae85570902039c47a40c18d961b243678a03065601042b08389070e0374472807504b6080a056c04f0ac20e1c1c480410d921b3c3658a030a1205b402686e50e3e050c3668a0106561d640bf80c7131e02b447280dd0d921b3c027801b002a22d400880e3150d02b636786c9018201d40568972818f182417582a4815b00540c5805f1dfa0192027c6cf0d92013437280ad009e27ba056c6c90d9e15841c3838900820384472880d0e3e1b2c501832b0a1205b43668a010d7e155c30386a70b3a02b40a1807707fa082a056c6cf0d9215741c4838301d604ec482404f8aba155c77a8486809b1b24367816d00821b3450085610aba0e241c38715009a241426682f1025600c407088e5006a0f644e9404d8aba0e241c181370ff6010436486cd0d9e280435f856107120e1c08389f50986013447280e10216014c4b282ef149e031c32e404d8d921b343678a01020e27d402782ef009a2592027c6c90d9e02b44c7810713ea1b2436786bf0ff61b3450084c30aba0e241c1837d0276041400a804f0566181432f41058d921b3c45a8878809b0e241c1855d02763bf436486cd0d9e280426187b10d96280c284816d116a1afc02c804d13a610bc2a38527125a041400841078d921b3c3b786cb14060cac0b686cd14021afc08681090222043c496814905ca0d241b586c90d9e1c9c0b680410ac215741c48387070604ec08388e501ba025c0aa41078d9e1b2445a825f12ca03260268010815b1dbc39387150d961b243678a03065605b402086cd14021afc2b08389070e0bac0568905020e150c26184c913ea274c753810d022224b40a4834906d6056c04b80dd11ca032436786c90aba0e0c1b3825f018a25940ad8059125a043475c40c98d921b3c3668a01020e13244e984c313ea150c38a80ad120a0bac3b787270d96280c195816d00821afc51c810d022224b40a4834906d6056c12f80c912ca0164505410b80a6015448340c78f621c9c36586c90d9e280c284816d00821b3450086bf0ac20e241c386330292042c49685270a8e055c04b80c701ba2392083c6c90d9a1b3c50082eb0d96280c30486bf0ff6196c32f8715015a24142ae8389070604ec09b804f036a042408389f50c660522027c04f009a241a0dacefd1d8d02b6175816d099a03a409440418d961b243678a030d9a28040358ef9120a05bc26682f10502263c0208e7903c9010636786c91df224140da892d01f227d407a8209015a010445a855d0a9e1bfc47084b485031b243678209008222d477c8905015a1bfc00880e301ce09ec14086fd02911c5e7838aa28dff1b34364858905a617f432446fd8d921b343678a010aba153c55e84b513bd082600b8208836b010436486cf116a1bfc00880171df224143658a030d9a28042ae855707060df437e81b48dff153c1c4837501c6058a37ecef504130e1c1c1801303de004c77c820883cb246c28480e90286269409440ad80821b3c36488b503ca1f6436486cf1df224140568041116a079400886cb14061b34500855707120df4140898f0c12))) (q (q (ReplayFast.packedGroup 6 0x27c4551846901ce2a5a02bce870359014612081fa809b27c4075891c809300e436586c9071215742ab838306fa0acc09d8045090e26444848051154500fe026803f00721b2c36486cd140a01042ae8557070e0e0c1be82b3009226442c7896b03de079c02c80af090e2424028c0ed13e101360268050809300e459e8af70d961b241c1837d0091014602086cb0d92276421686cd140a1324028839f0b1a0f243c987b9100600fc01c86bf07060df415980451c962642026c6cb0d9227641c48561070e00c406f815711d1011e2bd8e6c807f014401c86cb0d921b345028041071215841c3803f11d2037c02689d90b1a011c59e404d80721b2c36486cd140a010402b804712d6163c59e403f80a200e436586c90d9a281402083890aba155c1be80ad002a00fc0a5891d090e011c4f88b3d1546295c077858f00ea26444b5818b12e900fe01880410862098c0b88051073e1b2c36486cd140a01ac06987050e021de43ef87bb0f2a1c6401f89d90b1a13241e4403f8062014401f80390d961b243668a0500821afc1c4855d0aae153c1ba848713e2131c07c804714fe2cf42c7847312d6151c02c8909009a0bc4063812a808f1b2c36486cd140a00e42ae8557090e27c402380f995461c5c234858704122a5a056c03f00721b2c36488bb0aba155c07c8017015a2a8c24389f108d2238454b42098bf6395a056c6cb0d920e241c1855d0276242401c85571cf202b20abc6c90d960e241c1855d0276242401c8035145e011c50940f98d921b2c1c483830aba04ec48480390aae0df40a580f9015b02b448e40f9946e284c0618a5a80a31b2c36486cd140a014402040af80721b2c36486cd140a1bfc38b40ad81d602ba024ca9b05660a6c4c8404780721b2c364855d0aae11dc057404580721b2c36486cd140a15742ab838306fa0acc24389910c1627c201fc0390d961b243668a0500821afc1c4855d0a9e0dd402389d9085a163426480490062008400e8167125e2cf453a8b191572054407c8909007e0114474896b04c60bbc2f487dd0fbe2004056865c81f305ac36586c90d9a281426480410b1a10b401c86bf0aba155c2a782f101f227dc25c862d0cba1ff440187ff0f721ecc38d8547025a11d4057c48713e102b631684950159012602086cb0d921b34502804713b216341c485610aba0e1c1c180df11d201240158139153e2422024c6c90d96011c49e89d8808f08241d686e704120eb402086c90d96055c474843104c605c43668a050d7e0e242ae854f06ea00c400e8049008e059c4b58909125e163c17784cd0bd21f743ef88010e321974095862d015d082636486cb0ac215744f38209041600ac1eb420b8d961b244f3820902ae23a41c4855d0a9e0e0c1ba813902ce242449780a1141e00cc762896a8413010421286c90d96055c474826302e21b3450286bf0712153c1ba8031003a01240b3896b125e163c05085e901a207963f081918f721c0a0abc3890ac20e1c72f410984c610c406740c782ce054449740af81f202b625c89f680ab21e4484404d8d921b2c48488bb071215742ab837d028e247407580c713e100e61c4855706fa051c02686cb0d921b34502803900820084028cf130ee62762026c6c90d9600e477e89090d961b241c485610aba0e1c1ec8abb13b223a449e802701bd00e636486cb009a26443668a05117601041c485610aba0e1c1c1805102760f6448489d90b1a2a6c0578a29007204944b58ab903de03940c8801080a31b24365891d0d9a281445d80410ac215742ab803100aa0bc42668ad50b1a163c4ec896b079e014402b80ad11d201ac13184311e1e03ac47f89f08193004c008405580621b2c364891d02da18143668a0500821afc1c485610aba0e0c484813701920f3c02a8059015a23a44b5806b04c610c42c782ef01a602bc38184a90f7227dc4018a2081930e241c1855d0d921b2c4848137009a264430286cd140a22ec02086bf13b210b42c684c9015e0394064896b04c20bbc32f87fd0ffe1f6c2f5859d12da262c74989e081931b24365890911760322057c6cb0d9215742ab847f036627c2026c04d0d9a1b2c14a862a809b1b2c36488bb0afa07940268157015e187c4c88e79123a238436586c90d9a281402085610aba3bf448480e9153616342c789d912d601241ec40af8afa01340ab86cb0d9227c40578208819707f4049404d8d961b241c4855706fa0424065814b12ea2784026807b1239055e36586c90d9a2814020838707063bb4760801313b224240f7899a815f15f436586c9041600840ab80af11d1082e36586c90d9a281477e890905e205bc30280410ac215741e789d9127a10b42c6801d00362a6c23989dc8413079436580e70d9222ec00841e58d961b243668a05008215842ae855708fe27c40d9858d0b1e27644b583cf07b2016402b8031121223a4131804108621b2c36486cd140a0bc426383890aae0df4056806b1e1e03ac0dac147123906ce54d846b1665055e36586c90d9a281402083890aba0e1c1c1802d005600840f3813912d62254484409589520462026c6cf0d96013404a40cb8ac2155c06541558d9a1b2431980fb12d2239c0198a14827f1b343648902821f17c42bb410d8d9e1b2c086810f0b8e055404a40ad9dea04fc04a80ad134e05564c58ad8827f3bd4560817b0bee) (ReplayFast.packedGroup 6 0x2b47718b3b08ea166c35086a68a471f5440544c78d7e2d0458c817d01f2039c1ff856b0d9e1b2c1d487870f121e2c40288070faa1dec3df87f508ea18e42e084c707c6182c1ce44f396321afc5a080f901ce0ffc2b883890aba0a3c14a84c708ea1efc40387890752122424a804d1571131e30380970a9e03e42b985710ad61b3c36585c10cfa02b477444758cea2cea025c3890c0e025c0fd8edf01f2039c0fb85730ae215ac36686cb0aba155c025848908ba11d413c8623090d11d67898041027318d41b4404b8c0e05f407c80e7012e153c31685730ae215ac36686cb0aba11d425c836700960ad40888279022a188c008807f00c624f409c8651163e28bc0e6805680ff0e242b0838700fe0372025c04101f2039c30380970d9a0e242b0838706d206a43188923013e232406f801d009511d61b3814881f3160c2c280f887ab028c05588c484131b34104420b8d9e1b3410543d38d9a11d449f41b3964606cc5a443ad8356166c73543458ae60e1c1c181e703da005473740f98b0203e2104c3d307aa24d42c6893081f303e456f41498d9a052437e413f8aba155c24086cd070e0e0c1be837516162c1c5888523151d03e607c85d70d7e155c2a7813e81f303e40238607012e15cc36786c90ac2155c2a781f71d5e178410a841d09ee0ff41ef415585722aa207cc54f0aae03e42eb815503f20c5c09fc4f7027d05561c383830c0e025c07c81e70bae08ac2ae854f096215cc36686cb0aae07c47788155056a0d9c09f84e309e60f744d98209068a0eb45818b1916462bac02081c90c5e24fc212c67712cd0eb61c3838303ce1b341d0848d16722ccc5838af302ae07242c68956868b0e1c1c181e702922c2c599817d075908261c3838303ce1b341048425091a2c0c58c834515d510961c3838303ce1b345998b0715e60d1602081c90bd1082636786cd0d961b244de89cf139227344e589471356236c212858f05de09841a2831f02e23aaa0d9c48d167105562b882931d2a04fe7598acc81f307dc0fd8eaf01f209e42b886cb0ad61b3431183830712181c04b8edf0a9e155c27b855d096215cc36786c90ac20e1c0f385e106ce10741ef83e313662b5409f83bf16062c5c5498b1f15d605f423681c9053624620a4c6cd029227cc104413f8d9a04e402086510c5e190c5a34139925225f404f88dc81f33abc0fb81550aba153c25880f90712181c04b8edf0aae13dc2b986cf0d9a1b242b083870706079c2f0841d07be26cc78981b3000a04842638139127a04fc4ca88d3132e24dc44a88f2898f0e242ae8383026e01920d9c5731e260e1c1c181e70022010c1b48ad48087010c49e801d0dc61b3402086310c6a131a021c6cd0d921bfc0208043129905562a785571d5e07ec27b81f70ae615c42b586cd0d961574003800b01c609f443c8623090215742a784b10c0e025c2b986cf0d9215841c3838303ce178420e83df13660f3c02f862b027e0da40d98992827f1b3436486ff139e055409f46ff8c6218d44e546fd8292272c2c789468dcf06242b48f010e551b960bd89188dc72c2c15c8ab88d7f1b242b886cb1ce5181e3038a608cfb15ac36786cb0b820f8c33e46a78d0e3a943e046a58ed6166c0da467d83fa011c39a46758b3615a232ece891c7d190e36586c9139e271c33a89cc8c570ee402e893c8c0f1b3c36482490bc2105c56645eb9c861df22f4c62f129115161ff8eb287a71b3c36683d2898707240c244758b1e26ba22ac45509862c8222ac47508a9150e1df83a68a4711b432889ea899315742ab848107120e0c09b854f09622c8459b8aa5157a2d14236848f1256267407b8900898f27cc4b044c3962e12445574475891a125455a41498d9e05220abc0410d9e1b340ab8677127e26d42c989ac82af1b3c36686cb02ad115659b848f157905264af89f31391010636686c90082241c0a4859113ad10b658f8ef515d50f562c7859112f90f4e4c189330b2625ea01cc67b0d0200e21b4c6cf0d9a0da44d189950b1e265a1d6c6e3035d0e4e57e801514610da636786cd127224ec2c6893686cf160c78942a59cd606b2140c015007d012e2b98011071215741c18117009604ea105c95512ae16344a241498d9a1b24483896881f31b3436480f9029218c4317897682931b2436680f9029218cc4c042098b1a25820dac7c70ad1055e4ff89630b2627420a5c17d1d390196032800500c504ae13780dc81f325e44c2897e81a7111413b80de818f0f4c2ad83d4815f0cfc35840ad88663b5a02cc43b0a1a159202ac17502950136090811b003a0bf409d4049804602da022c4d5026d00fe00e87d880730df41c185570aba0e2436486cb117600e402a80451212121c024803f13e2052c48e80ef13220acc00a8878808b013401fc03f00aa006c01c86cb0d9222ec02c8aa300220054022404d80721b2c36483890aba155c1be84870092013202ac6cb0d92151402a8908809b052c02640558d921b2c2b08387071201240708abb11d10126024803f0d961b2445d83890aae0df4056801b002201540da40ad8d961b2401c855d0aae121c4f88049007e22ec1c48561070604ec4848e79123a015407580111426009c1e88a9307822762024c013002e012202ac0390d961b2445d855d0aae121c4f8805901d6015202cc6cb0d9200e42ae8557090e)) (q (ReplayFast.packedGroup 6 0x2c0c58583a9077e1e1c72c8394822b118c0be8115051e0ad40d7873d0f5e1e0c1ce41158aba155c07cc61f090d018e02185610d921b3c2ed854f0bba092420e838f0082180c2bb80e71c820e0c1ba82db00c60a3a03fc4950751018e789804b00c62b7a025c3870706064c0f3404180861b34364855d0a9e01042fe8e450c9101060218e410d921b3c2ed83ff0bba0e241248edf1cea15842a7841d071e01fc56f822b022a15742a784b100962b1415a854f0aae13dc1158043070e0e0c0be81af15aa1cf439f87af0ed61e343e380f9036604e42bb80411c7607b40ca803e82730a144a0856880831b343658f130ad20104339867f0c5e27ea025c5610aba0e1c1c18121003a07b41eb8ad50096010208acadf08aa2b2456281550cb901fe0718455008639041c1837505b61b2436785db07fe177411582490aba153c25983891dbe0e1c03f81c103ce3bd4264813f02fa06ac39e87af0f1a03e61d48ac880ff038c22a80431c8215742a784b31e26018c0a48b3e80c704e456a404381f2039c02185730ae215ac2ae85570a9e0e1c1c185850b02160c1a281e70972396c243845c808f0e242b0838701be004c06e40438b0a181c04b8043008e2c2c2c08b130b06175c2b986cd0d960e2435f8367162a010409c81a9160a0f7476f807f06d204540fc8157136606242c8858d00c506260ab80410d9a1b2c0c441158d7e2c541b380f901ce2c2c2c08b130b062c0c2b985710ad61b3c36686cb03e209e42e18623161e3a4c58886a1143a19441e189d480ff0e2430380970ae603e402185d7008e160c585836703522c1476f83dd0b022c4c09c80e70ae215ac36786cb056a0a4c0f885c31d261002023c0f91cea181c04b80430b02011c5a48b3f02fa175c11585730ae21b34365838901ce0d9c02081a9165e0f7476f807f03fa07c44d982930522055c15a8295035e1cfc39c876b100e1f1c3968115031308241e9858f0cee252a08ac591098d01fe73a8b4902fa15ac36786cb0b863a141d68b4280c710944a1404781f239d40be80430bae08ac2b880e700c62d0403f81f905260a440fe82b5052a06bc39f87390ed6201c3e3872d08ea011c0c48af680ff03e473a8b4101ce05f411585730ad61b3c365830703e2170c59d84750b361efc3e088070fe61ce440481af03560ae455c8b2907ba0f8474984e314521a1c0e386a115ee396c59e406381f2039c303817d012e010c2c18581045615cc2b883670272082c24483a103f20a4c14882b5022a04440d780110e7a1ce403f87af100e018c3c6872d0ae600440cb81fd02fa160c49e83a709862baa1d0c20b0912181c04b80430bae03e473a8367035216042c1813907123b7c073817d045615cc2b8856b0d9e1b3436581f10b860e841ee83e11d26114c3108401056a06bc39e873f0f5e1dac3c687c70ff2108c58f84978ca218e2211c3a7078628b433a8a3288031b342b08607012e0e241c380df0082160c1b48631127a08221d0ce7502fa0e8415a81af0e7e1dac3e38b310cea2caa1d0c0f901ce15cc2b885571cea153c27c845f08c601041478369052a18c473a817d0ad62cc4595859b0ad21efc3de8807100a1ce43f281ab0c262bbc72d8b2c8417181c04b80430bae03e473a8367008206a429485810b0604e407a83891dbe039c0be822b088e15cc2b886cd0aae153c0a4846108ba18d431784f908c60da40d783dd0e7e1dac3f6820b03f226cc10483a10846130420084970f3a1f7c3d5420b81f2039c30380970ae615c42b586cf0d9a1b2c1c48561070e07c413c85c30c463a4c06f820907422c8c58f8b1b0d42183a104c929014223720d4c6cf041606a42c9858f137d06a636786cd13c616444e04139808215742a7838306ea12e416d804b82720522021c5830352010c2c0804b167d06a602181a90b022c4a0d4c1a9056a03e4073860702fa010c0fb80970ae61b3c364838306ea16042f08b3f16420b6c1ff82091e2612240888115075200443c6807f0f5e019439e8a31039a06b20d4c0430ae203e4073828f052a39d40be81f703fa1b3c36485810bc22cfc5908b4907fe082424483a91e261e1c3c48369100a201c0d4872b0f7e131e0c1856915fa166c0238b4284132c841ff80f91cea2d24073860702fa025c2b985710ad6153c23080ad1dc60efc5a183a50b361baa021c583098e010c2b0855d16160f3c10444c781f2039c73a860702fa010c0fd81f7012e15cc2b8856b0d9e1b3436586c90a9e178427982b504f206bc1b386230e7e082459e876b1682131c3e3848908ea118405685c089e71b3c36485e10712181c04b8edf02fa07dc279804b86ce0822021c5830d9e1b242f083ff03f607dc07c8607012e15cc2b8856b0d9a1b2c1c4854f0d7e039c76f804b16062c2c58a8043056a09e41b3862316221944321848908c202b47718b0f0d420efc4ea4643875218e43c5862b8faa1fd2021cb0b160603e407383ff03fa18ac2448495155a0d9c090804306d118ae2b880f901ce0a3c14a86bf162a2c0c36786cd07521e1c3c48805100e1cac3df836700820da4318862b161e166c2b488b1109e1644443462b808e2b9c2f4c17b0311012e1c48607012e07ec76f80f901ce1afc36786c90bc20c1c0fb85730ae215ac36686cb0a9e05f40258b4109e60ad413c8623167a131c244846109c6) (ReplayFast.packedGroup 6 0xfda3eec3a50c861e3a3edc1db0fa51f661df87428fab0fcc1e947d3803e06ea3e4c3bf0f911f2e4c483a48f930e943e3c7270f0d1f161df8f048f830be41be47bf8a1613e23dec02d037d1eee1b081648f73135c26783b08f6f135409d47b5892211323d9c2b903591ec624487af88c60ed23d6c2b51c7d1eae29f81648f3f0ffc1d4479d866a09941c547998b060e823a6c69d0d2e143c3a647979496291c1c5479595a22b3c1c547938ca216623c8c4690c29184632886108f1b10f476c478988d233da187c60105560c3a39dc62b0e751e0e315863a8ef70ad40d6477987822e4238cc4910e311dde24683a68eeb10dc1d04773855e0a3a158c2b116691dc6271844e8edf1224226476d889a1dae1dc848907591da614d8bbc8ec7118c1ca44ed8bfe0e541da849909d91d6634e869506660e1a3a9c01300c11d3619c83868e970be41ba474781ce0a423a1c3990e7f3c2c0c2448b877e0e621dec3bd09160e9a39cc489074d1bd615c8e3f0c7608ac37a4735839a06b230fc61f0afd13b627484ed0ac91cae3e88afa8e5317fc1c947279cb20e6238fc6d307311c6e236844c8e330ae40814717838e061238ac2b91c7d0dae335836a8ac3158421146eb8dd60e9a389c4e308a11c4615a82928e170f0c1d34709878e2e2a383c6510c251c1635584248e070e9c380ce7d08990c3e18782908dff0ac40ec8b348dfb10fc06f46fb8b0a08f40eb81ba80fb030c03e46f9852a189a37bc3c1074d1bd635a85e28de3073c0c246e783820612371c7a70e651b8612681ba8db30cf41c346cd84561b2e2f285de8d7f33a435ec46b0d4d1ade06186d908c201f2359c7f10c711ac6234844c8d5f1edc40a46ad8bca176a355c7a708991a9e22686a59ce20e7233ec5f31d4117be17a85ee88b70e4422d414382da050a33ac2fb1521197e362865e828305b40a0466f8d821ada32dc6c50cb506160bd8184830f05ec0c3418382f6060a067c171019d04b60b7812c825305bc09445e78d8e179a034c7b900d119b63dc879e8cd71ee439440038ed6000a334c76b0e25199e3b5870a8c871dac37b46078f5e1c422c6c7af0e1115a63d786f48ac31f7c3ce455d8fbe1e622abc7df0ea5153e3ff87908a8f1ffc3b144f3901e1e5a264c80f0ed1131e40887ac89871f543f444c18faa1c1a23ac7f30fa511863f986fa88bf201c3e5445d900e1bc222ac8050fc910b640287c8884b1f142b444238f6a151a20ec7b10a8d0dae3ba836a80d31be403440038dc2000a0acc16b02b103460b880d0835b05f40d641ab82fa06aa0adc16b02b502b629880ac88031b3452040af8d9602ba095c179025501160bb8044821305c408443e182f63b921efc02b1dcd0f7600b8ea287af1b2c75f40e182f2038206dc17901b5037e0bc80de81bb05e406e414582ea05121e9c38f07b9059e0b9816682c705cc0b143b5872211721d9c6c71c790eb61c683b487430e341d943958722117a1c9c39108c104ee0bb813a826f05dc09b4389871e0f7a1c3c6cb0d650e0e366866e86fb1b3433643758d9a19aa1b4c6cd0cd10d9e366866682c305cc0b0416582e605921a2c6c90d79082e36586b084131b2c35741b38d961ab20d7c6cb0d55034e0bc80d28353144476e419b86763b0a0cbc36b0ee206563ff874283271a7c34d418986d6151c766877682af1db41b541558b06106c01383b6829305f4734414790221d3209fce490e5904e60be8056822b0c1c0fe81f881f308740fc4063848200940df404b871e15da023c2b5051d01061c8857680731b2402186cf0bb6177411583ff1c821b3402086030072192432382b509122b1432e8ac88073018c02185610d921b3c2ed854f0bba092420e838f04560ffc720803916262c8459f817d077e0e943c687af0e7a06ac0e481cd072600fc51840398086158436486cf0bb6153c2ee8249083a0e3c02086030aee039c73a822b07fe39042ae8115008e2c0c5858b15079e0efc1d28789100e1efc07c81fd03e20a4414a804b0332055c1e98ae7007204360bd86e681f31b3c36585c7161e166c2b4885310fe16b444240478ac21b2402186cf0bb6153c2ee8249083a0e3c02086030aee15742ab804701f2010c36486cf0bba09242b085db0a9e10741c78e41045601043018577022a0f7c27180e71cea0a4409c8b19021a2c8a09cc17d00861b2436785dd049208ac020860301ce0a3c15a81af0e7e1dac3e3873d0f5e1e343658e410bb615842a7841d071e15dc08a829103e2171c73a83ff074a2b8c1df8474808f010c36486cf0bba09240be85610bb6153c20e838f1c8208ac02086030aee018c08a83df09c6039c73a83ff0aba117424483cf02720a54025804716322c8c08681f903fa066457581c90dce00e449f410d82fa08ac36786cb060e07c42e38b1b0b3615a43df87c1100e1fcc39c880903561a1c0e486a10859011e0be822b0d9e1b2c1c4855706fa19741d482b50f121e3414988070f5e07c43df873d0b8e06ac09f857f028e04340488047012504360be80430d9a1b2c571810d08ea18c42b483bf0ce6275209fc17d033600fc57184750ad207342cd8a2c8273010c36486cf0bba05f42ed8e7504560ffc3658291051e07c415a85c7035e197439f8b230d4a2c6a08ac0e70c0615842a7841d071e0ffc1f180ad08c2117c2448463022a)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c75b835702ca129455441678c06039c1ae816702ca2aa629a8392954b06fc0de828f05260d5413382fb055a0e2a111c4d7099e0eb2066c56d0199087e10f822307152a8e2268a9f9ce20e6a54dcf090f991dd620883d2888311043ba8ed8952f162c016897b076e13441ec4a9384ca0e2a548c41707a52a3e269836685af00a416b81be9517123c2264a8788ee0e6c07886670f0929fe28e8ece90c708540fc484187b20eb2411c3650a82059240fc50f0415206e40f8841107a206a40fc863103e02ac4114863813e20f44314a75847e0e2a458c215116110de21b85d103ee083410b8ed894c30be41c5410f8afa043a458c8b103ed296e13480b301b9295e2f88eb494a311a44c948b78d42194445b4a4f842a085c1fe4a4b8a661a4c1a24a4786c60d640fd49a386b6268a34cc6990d3a17cc1c34a418bb628f62f18a3984d63b6251bc3d314673acc1d083b7139f14bc4e74a3185ea067a517c2170af61722505c53b0f7520f605180a1107922c612381f9105b005c10a88b1105a282c0d24a2d8bb21a62514c005141f07e40fb81a1034a28041968a0e944317440fb4a0b865a282a50ec93f071528562c185de942707e40fb8a0f86aa282e133838a940b146c02a4a038a2e0152500c1a505f606824ffc01503c606824fdc01503c6068a416c215002e22c417d81a49057133c25c481d903a20b42d5882a92f700b44bd49f9818600ea4f9c01503b627ca126c0250b0a09340df49f78d4227d642f883b00ea20b24f9c1a1066a068a4f8c4af023927be01683b693d7084c0fc48b384862782446c32d03f10fee43f81db0ad606f21fcc3fb0aaa0fe242dc85b111a21542d5889090b7216c2d685a910bd216e42d85af116522e6324864d09a60e0a453c6430f0921d61e083988c6b21d4453863511711ef62c587bc93cf049401e49e5877e0e6a4dec241004a16144de805093c713c439449e183f60cbc0fb49df846e09c40fb49dd848607da4ecc33b03f125d64ba80fe93af09dc4eac0dd10023b620cbc17b02fa00cc176819703a1274e2c285e293a3139c2b249cf89a201624e6c2430375272620c83b686230c440fc49c7843a03e404889c186623b3a4d9c58b005a26ca4dec1bb136f07dc1a989b585ea26a24d9c1bb05ea07ec1a989ab935607ea0b3c35d022614ec0b342c7848616144d9897906ae059c0fb8029037e06ec16389a8936714fc2a085e2935f08fc0f949ad847e07ea4d5c9a903ed1d260a38748935309b4197838a934f16140dd49a588ee0e6a41cc83900ea216a4d1c35303f5266e10681f6933300944c8481982fa266400580e315862a9c0bd8819157d265e0bc8177003e265a4ccc17902ea26641ee899b134605f45618903154d268e0be8ac3103305d40bc83dd02ee265440c8997802a265a4cdc17d15860094014801f154e20660bc81771512285c52f8a3b024a030c40c499982f62afa481c17302ee240a4cbc1db00b526560bc81731321264e4c5839c9323090405b482180ea20824c7c3e30739262e738844e930b0ee40324983891e3a024c0c603076925fe2e185c506721464104497d9d221f324bdc58b074125e612181fa92ef040c1d489758cd21e3a4b9c4cf12e314dc2b246478b021aec323496d8c020a424b5c3570a6a058a4b4ce431c920e9c31981ac92cb0abc1464963811a0cec767496181c2257e13481f68e9719043a5495789a60df24aac4cf08a612d24a9c335065e1d1c25a494d81ca12ac2fd83b492230c0c1c146458a720d7c3228344919b07ec0fb832f04de08a203bc91100ee01ec4664911922201e4460480f839a166440781ac929717dc156828c928f138409b411f89c20e0a08dc11b0016047a4a2c4f10711250e2fc8eb49283090c400493f83ee0d540fc493d8a1a144c1ca493b8126023413780de8f3b0fc41e9403980721e72276c03909d9016601c80588ceb00e433a4565807215921c5c039071524e610881f6926b1b4c1cd454589c6151246dc3e30b670ffc1e945b18b6616c40fe88da9267019c36e49319e121faa497c615089e24b63d387ea92571b8c227492987363c2c0c3492383b606f2490c1fd03ed246648c839c923b0a242bb491b81aa017248cc17b1e050a960be82a4921307340d5490782fa125415c8056918f24844a980a1118d2416728871692070b4408b48ff88d20e6a47ac02d037923ce784839a91d30e741f1809291cf113c3d087a51cb2398c472c5a7073923862c881848e7f1cfc1cd48db87c607e41c4830709c61a1a469c22b03ed053671f814d045602fa45dc3a911761e1a464ce610bd1231600f8010917739641ce4459802211641db48b589120e8a458c215002e0682337c3510cdd22562fc84b490ff005443f48878bfe15da395c48908a116de39585b6910b07240d5487f83b6068243cc29b030d214e3d2844e909f0ffc32e48118392061474781aa901f3a2c3e7480d8af215da405c2b50ff70a5414747138042032201cc0391599010e0bd87fa8073010c01c46cf8e020ea2364c7131d65010e02186cf0d92103c2ed480983fa0612403c5230d111dae3b5839a900b11a4225480380420eb2400c21d03ed1ffe07383928ffb006400847fb9e060e6a3fcc57b0aed1fd601080108fe71dac2cc407d80ce01f235bc0670d6d1fa60c287e58e5a390c0d647df843a) (ReplayFast.packedGroup 6 0x39240e081c7074a261450b4ae78b0223ea571c5fb094e0e4a56fc4171d652b6e13185e695af0fcc1c447d98ac615641c783f48d33157c2b186e907a30f4404c430b95960e241f181f903fa07ec759838f15ae20642ec85d7081e090c34c8ac715862b8456f857706162b6c2be8abf15a607243ec430b8b360c2a56fc59b103217dc1858ada8d330dec2ac86988cdf14b4337436b81ee0b8c1b5815a95b30bcc16d4ad5891a1c6a568c90b0f1e0e92562c0ef07392b061cb8a998efa1e0472487a5074a15142274a558a223b3a51ac00b07420edc1dc848915450dbe071853f02c60db41b7835d06ae0acc1464a2b861a07e2420c4351081273e29784b28dd70efc37549c785fa136c09d49b58a2201524c8c11312e714ec0b1495981ba1d4c06f461b85fe186c1c140e184de038249aceef139e1e62485c17d000510d61d68435076d23f60bd83e1053610942d2c5a50c2923ee2f8880c91f317e434e48f7933e0e8a478c389086710cc75948ef88be1cb2476c46b07361e043d287968a8315041a248e788d21c1a46fc2af0bee18a2467c24504720e2a465c57b1451214e1a981a5136a2cd2394c4330bfe24f42ff872912e60e523cbc46b089d1d9e26087308e4b004c72641058be61aa42bc86970baa15da000c0010ab21544082844709e91b5e429878a8cbf1b5c3d140018f2e1c941cf800107b6157c0bc81750ac622fc046801307a2197c3b348c7875239f42254797882e0002395c17902e62662392c001081e2b1a000c72500010bc635d8ef282830abc59a400187a60f8c082800102820e742358a9880030f4c1f1810509c60004395806707a60f8c08284e305e2294452a42f182f205d43ea83dd05e11cae5288a7c800300042be857905e30f4c2ac856307fa0f8c082814107320e741dc83c708d6232c50841418f021e9408284e3013b113c2358a8880030f4c1f18105088e138c000809d00ce0bc41cc87810f4a113c0a08a3485e30e040bc838502ee0ee41df83c7148628244bd802101d7019402e801503cd02761e983e3088e0274178839c813b111c3c087a505e2113a000c3d307c604140bc817502ee138c3ea83dd013a29e453180010e561e5c3a181c1039e2834075805a8f2f0ee41e388cb14191cae2b1855f00d6004c1ec8a0d078e0262000c4470002239c178c2f114b102763cb87d502f205d41ee8563070a3b641e983e3013a2be439583990efa390c44288dd16191cae1dc83c7119628aa04ec7d502f205d41ee8563070a3b641e983e3020a138c46e872b15860e041c285631db223740f38105118e0272395c00115f6398c72c87a50e56233a463c38f088e157c2a8817902e617cc2bb894315ba2afc2c184b103922b1c24688c6813b166c3cb817906f615641058aff110a072439b809d1cc216940c248dd8b0a090c2ef48cf87320ee44658abd0b060ec2465c17902ee004c075805c8ecf1d9c04c480588d22a7c40248c3822e046c01584b09183008c05c48bf9476019c52f479782f205cc05280a90136230a082c105159628ec033872514bd1d9e0bc81751582235c03689148e5f157c0bc856302ee0f3c032472582f205cc124841701791c860bc8173004e104405c410595960e3c0bc817507ba04140098acf01ce1ab600880eb8042157c0bc856302ee0f3c0758064820b041456744598d4211dc14d8614813b256404e88ca820b2b2c278872102b22b5c082840f158605e40ba83dd15c2166c50b8abf0abe158c1e983e30b0611640fe808b000a0f641d044598b0615441b9871d0e2e0ee439783b108ea129c2da83450d5904165658721020a27742c5802d071e0f6c04384588e4305e40ba83dd0abe05e40ba856307a201ac55f86e9142e0264046808b07c607f43a181cf15a51c760e387428dd32b1c32fc3c1142d187612480b6812b05cc0bb80e5012914161c08179070a05dc00981e700b5133612481fa865716042fd857686171a842db42f188d629ba0a0c38106f60e141b9846b0f2d03ae1c0838503de007c0f340998abe05e40ba855902ee28ec00b80130132230445f8a8901d603a446c88cf090e186c30e860511ba237c17884cd065614240a08a17157e1c845628ecb039e197a0acc1790ab20fcc4e34099951228ec00b8abf1476004c50b817702e6242c4778a3b126a0264002817914be0564185839b0efa117401e81c713222b0a185c00502f205cc0bb890b11de05d44768a3b126a026452f80b7017214141858141064e07c4478430b82ee1c8c37481090ba223ea0acc17702e623bc0ba88ed000e23dc1a1831d11f2118c282847708d6050456d8acf0e3a17d44c087250ece0a4c0ac830b0a5a19c432288fc91f3157c2ac817711f20e6c3c2866701e20a547694935802e05dc0ba88ed157e206456880ef12692b4640c86d11cc205e40ba871f0bd20f8c0fe8090921728ec00b8013121600cc50b490b957e0e040ba8385158a07bc4854acd8bee0a3a564ce591cc20e6c0768186958b03ac0748928958305e40ba806f00e2230255ec3c7077e287a55dc3f30b8e1a3c1c44a5b8872296a55cc2fb05e606f255ac47715630f1c328839b15361662557c3bf074912ee2ba856f0c42189c19c82fb071512de25d854b096d2ab604f834d02b52aae17a8267036207b2554ce9b0fe218ea252c01d0241059e073860302ce)) (q (ReplayFast.packedGroup 6 0x100c61986710ada29b453583e51882038c18b829087cb123415c844d0f461e84724870d0fe239641de877707521c6431d839d077614ac33783e50d5d100e246817b1cc6109448c87a51d22112c1de8777075214041dd8521080629b45358560962739ac5894545873a1df43c08e490f4a0ea42a2844a918f0e241e984e307fe231a589ccb1162639d4784839d0b4639e614d8c349ceb1ccc3f588fd186939c60e387170356234e0fe88d29903320463f8c7b077e0e6c3c084c31ce21c1a739ce77098623f2738c29b184d39ae2468b0e962705ec54141cb82b2318c63781cb168231940be8b131636319a589cc6718da319420783d31d660f8c589839d18d23c2427884250b3631ca0e5ce6b168231c4635865118c6072c63344f3877e2c2a0e5cc6b077e167455787871cb210b422a83970b32165430781cb0856179c28384f29cd7318c6388c6d1cd631a45a08c6702fa1a1445d4e6d89e225143948eb2966f0ae40be856b084a06d45548e911d161ad41d48b370e291a162b68489092a30ec07289e3072631cc271859b0d42398c26185230c1e18bc34248bb960e10942cd8c7309e2251475983e307fe22ea583ce911e122c1a735c469091a2c3c6334b3f967e31fa5b5c50b0ac9200e2b5839b160a0ee44018b6a9cd306d473b8e6790f230a2530c9d3062229843234e659932397e23b8c2a890b00ac1d64483890a154c2414e5b845620020acc15918a9395e0c3860b0b3139561df88851c9717ac1cd4e3d89121baa2d2ce450b460e743c287811cee130c2d285e88b47169c2d185e91c7a1852722c17b1cc606d448c84c31cee18542d785e89c83169c2d185e90f2238f626187309c7708ac4424c33993a166c64b4b499922166c64547e79922322c35087e6968f07241df8928955f1f5463583ff155d2d1661b859b18612d0e653859b19412d0623b8c24967f11dc6134b3d8d762c7a3f3c6150fd61f9c3f68f0908ea3a9473b839d0b6216b42f44b3b89c63c244c7c98f07112ce61e081c712512a6654c839a862308641884b3787fe08ac2f14b3587e21592599c1f904320e2c76d855909ee0c2a496c92d0c252cc623b8c2c965b0de41978331015b15bc1c483d3015a024258fc4f1128a2b5c1f887589637103c3ea499387a63acc1f184e313252c4e6328af918dd2a0e3e189190ec7138c59641598ada2c5c589817d0db22c7c5418b1b14c629bc073815914f2166c2b686df166200043b14b318dbe24640008b2d87c60e2258dc56d162e1b645418b1906260c341c582c5051e001c0738c2d194631a4065859b165a3282065c4770536398c0da8919098239dc1f180f307c204f40654a83994e2a0c58d4b2987c60ee438f4b1f8db2111c58f8b2918a52cae0e48c8896532cbc36c817d0fc22cac5944b2f88d211ac6194b2b94be1b643f08b19061a2cac2cd8c5b165b0fcc3ea880115ae08742e887490b8d2cae382848f18712ca66268cb71647123c590c469161d2c7e2078eb30f3a2c7c2a884f6963f103c58b856d0ad62c6451b8313061a002c1c582c5051d2c6658b856d03f607e4146824704322c6236cc56d0d760c5c34b81f901f21b62589c7e10ada30f45328b1318f22c6e0738747051e0c4c1868b19858a0e2a58bc20f162b08ec0fb4b1398fe11a457c8c751623123c587c44d0f461e847248e59160f0e7446d83a88db31a7428786d895f3103c528ceb307a6138c1f18a50840f0944103436b82de0daa570c02915c103060b880c0832f05c40cb4a4b8af62c1a4f7c51315f1214e2be8852905b0d5441649d782f61b720f2c26303c925860708960936726cc3de49bd846e266a48dc44513ad237e009891a8dc3009437047ff8afa237a0f5c6030ffd07a60f5837f03d1033600380cc9197085c465424d937a09324aac52f12a90fee00f83fa9207038c48142c782e60b1a4e9c5f91d61191e2fc864692cb17dc4b245098486274a0a1c5090285261601489848fc3038c3f042278af6089a4c8c35d1321186e26c861a812b00ac04a45418b1627ba1b2c3650a81244626e8910823f0c1408f474b89a61d2a4c0c0e71301251e182894686b30d645254b0d8c0639523a3c6030e8d02be28e80ae961711a4380c777091a1c02583c217033e0694003801503ee2aac1474b05878e0e6a53ac1bd037e07640eb8a7496070c34155828c95ff0c0409b4afd8872037257cc47f0ab60ff257bc39d07c60e246334af3867a2bbe28a820a95d70e342c5857695c30b445708ab914592b8616880e3145a0a4c19682b295b70c344674a2d81c60a3a27ec50307d1079621880cf03ca2b6a27dc4fd0a9213ea4fec46d0f8526e611e81be936312541d349858b120b640df47e18bfa0b54147479b8bee189a3a4c50f04111a36199868d04110ba60b782e91da9081e1198749040d089e00b8227034102b621c80df01ba004c0088093004202b2279c7e10f360fa2060c2630862030220ec41d09e60fa247cc17302ee0014003811886172b2c18583888cf70f3c02e430b861619ec75981fb03f216fc51646838d7623e233dc979158619ec5654681842e07e233dcaeb15c215441b9834506163acc0fd81f907120ffc11582170b7e103c55f8ac7130a1a0c4d8867b0d0227f2341c6830cfe26e2575c58115960c2c1c781f9071216f474f4985903205e40bb8e9b0296) (ReplayFast.packedGroup 6 0x2c5c0df81fb06a60e2a1f6c3ed1669112e1f683d30872112a3dec3530f7929ee2b6856b14f51ef61aa87bc94db1a3c5364a818b8e024c1998a7e94f7126411183b494db0ccc1044a6b839e2ac24b8ceb311e225c24fec5490a96121a4f6c5550ab6121a4f1c2f7026d27462cd8e44931f0ed44c78392936702b4243498f8a16121a4c5c3c116d919c6073867080af1a9402b4985848626ca4b1c5d10b8d25061ff8506926b262c1cd48e79516239c64a48fd9cc2396422a81870736164c30948e7877e2a7a464cb49118f090c75748059e121e9c401c39d0f5b1d8c227479d83fa27723acc6bb0c911ca62b6856b0c96192426a853909651bd61f1838909c6113c49787a10b5e2322364cc8b091e311a352c9410afd19c6169828e8b47103c759893507a5081e2128f09040d153e121898489970b445164207840e27f20a5c17b036a39dc0a544bd968231ba0a5c1c70e2e234c0a5445781ce0a3a225c963011d10a6399818688071eb414643c99002390c71d4233884a3c243e1820789c6263a0e5c4250f863c242718af6815b142c289838880af02b464c80ad1cbe015a0acc1c9035d015e0568c9902b2072c0568057190a081c64d8c7707923104254823287930ae464a81c9035e06b4244873d1e12200a103c207193631dc64c8c9309121244119c56b188200ac1d68c2b07720a6c49481c91929081e64d8c99192611343d08455192a30ac14d88e6835f0ae40d6873b092d02b602b80ad035e0402096c12d165e328a096c469166104066468477185102b602b81cb02f605642b685a30202122409681af191a081c1198c3f01ca100c1c983b516d202b40e38e688467122415c8233085207ac056c457015908ce0bd81b51d162cac0d6420782f615b46438491187e2a0c103844f09c60e247598ad707e22d243648758840f1e8c3d08e431cc239641ce80e3083a2da40e38717035a06ac0c383210b4e081a096c1af191d04062d183c9020204b4646840f16363acc1e98caf09e20f8c65b859b123104b6223856b0466112c2078b1b07be3acc1e983e3073a1df472187f1097a311c2cd812c897b15ac37a444b94d2039c05683891d662b5c3948b48885315b40738395015b139c2788b4907e62c5c07c821d165a3b3c0564233924205ec7318425036a24643158f091cee0f8c1cd838907a610a427384eb081e29a42b284bd046630fc2018b69038e399a119ce8b02f60ae438a8aa9035a125c1a781c7038608ca080c9210ad62a0465a8c8f081e2c6c3ce8eb3196213ac2788565020232e21e4c671079206bc64343c98792112c64643c98792132c2a7841d0d4a2da40e38ab119111b262ec8eae8d4b15ac207802b1d660e8427183b9100919ce35e829b1c81153e57c8c3e899711343d08e59073a0f8c1e9840f01c630fa1e4c2b9089a1e8c3d0870d1c861fc472c871901fe1c540d68497073a0e6c1a684cb038e070c214823384660f242a787508ce3323c652844b881e3acc1e984e307c61a9422545a398ea06be58d857e820306bc24c87b90d4227b202bc1cb02b2040459f8e65165e118c2b686710b46328c02b8489092a0ed40728c4880af328c0bd856d195607241df890700ae312415a80e5051d168e597867108c611dc2d18489092a15b436445a388ee19c433987d507fe0ea43c3842d0b4630ba339c463165e19c423b867314b224842b68c2d118e1e1c3c5878f1cc218ac74588fd184603941da83950a5e12744e8492188120fb41e948fd857218e438a860b045624842f448c787520ffc75984f116891f2e3c383a68ce705ec2b684251d2219cc24484950d9330b41da80e518451abe091803c8ce729642b68b3707520ffc3ce8eb307a60fb461684eb0aca308c072849d076919c665a8477186919762718e808cab0ea4290c3ff0d91040664081010a42158415bcc951cb63952103c2b7040d15863ea83ff07ca0f041df8b6d195a327c2018c450572125472d865c8a4314842b08c950ca70efc38045a383920efc3c94561996a32b473c8b468a430fcc3ea88c707fe12346568507877e0f963e5839a820305ec0808cb5195e32641f28ca30a0e10942cd83bd196d141e7848b07073612541e08c4916e2100e072841c87cb39ac64c410199020f9403f81011866324c1dec3170e8d040664b8e45053630aa03fc403077a01fc6508101092a311c072841d16de0f040e3839b0e7e1df40fe8e4303ee08ac0d54101960e1cf43f587f70202311c072841d16de0f044d0449393120e9a20ec56f0533004c737410194ee29ec2b682b90e2a18e431d81ad069e195435a81c3163e32cc33982330c2a051c14c815680ff01fc2448495083a3c241ce81010536168a20ec59b0e661fac47e8c23185a03944f18c3680ff166c58387330e7a1fac3fb88fd00fe04043be8e4907520ffc7598c2d09e230da096cc4309e23132080c59b0ade0e741cd83e3078214846218945189901fe2b582b90e2a18e431d81ad04560d3c32986550d6a071c0e182330bc61d542ab83ff1d1a204c03f812d0cde1e2c3878100877b05ec73184251232130c7488f09160e0ef41cd849509260f041dd85611c8a185453d8a770a0e10722b0c56f053614ae611852196c21406009803e880732c465284030b3632e44a283e3073a1e143c08f091ce630d2201ce791c890f965898c9b192e))) (q (q (ReplayFast.packedGroup 6 0xcfe0bd80e315062c44623859b118e313209ecc2f065e3112041c05701060aa413e82ad01ce038c19f852b03f6022e123838a8107039c07180570ac205ec2bc856d0ad6020c63c8a6f190e310c64f81c9077e022c4838ca50ce619841628b431c7a192a041c5af01ce038c02b856102f615e4003808b027a07f40fc808f062e020c04983e3077630a45a4846b15050eee2bc83bb0d7a30c46178c370b361baa09ec17b0af204f46448c7518520724235818515061cb45a48e431c763aba09ec0e3027a0eec587846b185e07241df81c3030914162718787071239641f1848a877715b42b58489091a123c6258661058a192a09ecc27065e30f202bc06b00ad036663e859b1905022e2d780070af2022c06c813d011e257c50e413d81b2083c2b6844b07160eec14640d98016001c282813c8117022c07180070ada0364146833f0a52023c4af856d08960a32294c20f08970c4c1c5433f94de29a452e8a59065f11ac58840d981c60a0c06c40839d9e020c288838881b314ac2b689a316660b6c32386bb0c2e1a5a045c0e30016001c2bc84b7008a16c4294837903ce112c342808b0c4a134c32084b312961534197833115ed022e1bc8007067a0cfc045809301b20d2a342c4cf08fd16be10c8a2a88970de42d885af0896134c26784d10c4a256419e833f011514a62bc856d0d121a14294828c81b303641fa452981c616c40038aa90626083c294468981c616c425b85790ada15ac2d784d3099e18941058685051a1a2c324468581c612dc14182cf0a5614a2339c317163116c62a485530965023e045808f0a363b3a2d7c4b3139e14dc759456198d230942358b1e8a57083c0fc452987163b6c2af84b2897b14c43df447185aa0472237c56f0e2510764988612827b156409e43c98ada0c4c14983bb86b607ea1c1ceb307a614bc28684f68697022c37e809280af1a9402b433785fe0e0a188c3c7039e24a215bc17502f2022a0e2c3bf131504f62b181751275045612181b882030e541c984cf090d032e1e9853109ed024616981b880ff0cd4446405780ae04f403f8101022a326459f811508c6032c1888090838704fc1d340918ada039c1da83950a5e087407c832d0e9213e449e85110b8e024c048801301a5032e07384bd062211c4237847702fa15b4231839509c60ed4244829518662bec73181b5084a39842918e8b1d2217a40c383a703fa070c0e283bb075230cc065427b8d421a1a08ac0e70ada118c1ca84e3052a13c425e827b18ea323408a8c890392061c1e4872c822b32440bd8c8b16921a8457d8e631cc2148c2f481150d0d09ee073856d08c60ed424484bd052a15fc3ea83ff056e11dc61383a90f0e39840c381c9185d032e0fc81f7060e08ac71f8c370d121a1c35086c10a520d2c3518a77031101fe02b813d01ce01fc6328c8d190a29a463a82951cda032c64481c9030e1cc426187070c26323c327821d0ce5032e5a487e680ff04f402b807f18ce09ec14a8c9918ee2ce42d28b6f019630cc188c31105660c5c1798b0c819716940bd8013019630c203fc057027a111c14a841d00fe1f541ff82b70a562d1c59c8a7316da004c19b85608a57141c63d407f80ae0a5420e817b01ce14ac03f8a7d195e39b465b859b12322bec7318e610fa2148c2f485ad0b5e16c203fc057052a2ce422385a514f22dbc009807f066f0a542b6856b066e19cc0fe83350bd20acc39982c5160e122432546738ada15ac0fb81f904f2192c3248539093617641f683d28a57299463f8c7d1cda2744641441d883a31b43ea894118d51076631817d18de15b445d868518e2107457d859b167a31ca20ece5908aa0e7430a83e30d422514639413d825a04f215bcc7f195607241df8187027e0e920e5c56d0ad61d6209ec057027a072c64281cb18ce09ee15b8c7683970a5456b84e3039609ec63c8c9f168e321a13dc29504f631d464481c91256061a13dc56f162224d41df83c1188a14045b641cb95ae138c6348c650dae2aba0d4c35b007104f602b813d18ce324c64c8c85052a325c72281a91856326c246867283530a542b689d1193a0c5c35d874c827b015c14a813d0352072c63f8ca3191a2ce45888b71083a31220e5c05703520a540e58c791942321c4e88ca70db201fa0e5c29503521b24589829503521b2409e81cb0a5609ea364cc8b0dea30a2295c56f16222ce436486f50a551b26364841d16dd1bd637a839d0f0a1e047848e7284f731f44e886d91905072e0d4829516560c5c0e58ca113a2329a0e5c17b15062c3c5a441a998c631a46328c6d02fa072c587859b091a31cc36c8c70827b038c58f81a90f4204f46518c8d1516312209ecb2d01c62c7c13d827d0016001c2b6856b066e192c09e8c2d162630a209ec29503f207f419a820f0bd20acc39982fb05fa163478480f3073a0e6c490813d07c60ee44ac808c866f0a5432782ff0c260acc3f58337066a3c244744b2d81c62c7c0d487a104fa122425b844d1656328a0d4c007052a398472c85e9073a07f41f183890352024a595c29503f207f42f487330e621e9c261844d0c2a1b6465086a1194d2c7e6348c65162230ea58dc78f074d2be61e0871e87470e241e984e307fe114473e83a292770fd449d4aa983f22aa44e08af787ea024a554c1f91382024c21f808a953f002c2b588b30486) (ReplayFast.packedGroup 6 0x3a443ee477198aa23a46bd40b381ce02ca198c0e31a8102ce4e8877113b215ec52c80b313ae335423b8da306620efc1f283ff1d660f4c28688d893a327642bd8a590ee202cc4e88cd508ee36941f38e7b02fa0ecc6be49d993b21dc46b64a5993b21dc46b6857d1b4d28f60718d3091db23b43ee49ef8a7e058a4f2cdad0af236aa4ecc17b0ee2275c4ec88ed126a000c03380e718ae1f744748d7c93b3039c3b88da293af1dc405989d181ce2f8a48bc46915151dc64e786bf08d61dc448c48d993de0ff421d843f122e01b446c49cf865e26de1d18cd68ee30efc3b84331828a0cc44ec43b38ad6002c1d949238ad6002c49149a388d611a469249958afa15e45f7494b84e23b623f1c46b08d22f1a3b8c6890cc11bb673d800307c61ea43b883888767090c0fb818f037507561d981d50dda1f8a4a2c3e70915139623489e4898f131c2724923848622cc0fb81bb04da08a2476c3bf1d223c2449140b381ce02ca2a2c73d1c7d0d2e3ea8ad7043a03e440085310ba223b455d84f681672c5c00380b3042a218c15b81f7127e23b4124830d04fa27041c5819d03c60d2a059c0b30a8a35b2059c00701660fcc3ea821d01f220042e88a80816702cc2a28da5128a252c4c5c477053616924a5c5451b4d25162a28cd4928311dc49dc29b13a102ce2be80e70a8a02cc6b64809901207da059c17b0afa0e7c05980e70a8a24842da8941077e24d47458003127635f24a0c0e71b451f960e3867b8fca061a2dacb170afa15ac0058007067e090c0bb81790abe19ec2da493b8fba221474880a9074916ce1f185b3074924d61df878f0f0a248e1d288db091523b600383f107121444049419389c6064c30a48e980160142469c1c9030d1f760e487330e7a1eb60c288d311091c4e00584170e263aca32ec31710c5151632e846b0cc20ffc28380e311da23a432e866107fe11ac2a2857b0ad6002c6af8b0f0f5a122424683c11ac62e143ee820702fa352c16989228fbb166c3ee48ed8cba19841ff846b0a0e23a42a2857d01c63582474c32f0cbb19742a2857d01c6331c66483bf08d22a623d6c3a50f162b043d287ac8cbb0e8c2a2857d1646347a2a2c5450712138c32e88e911da0efc48cc0e31a65241e35d85dc91d3197435fc0e3197519762a283d307fe19741c4454587c60e7c02b80e30a8a1afc6a18cbd11cf0efc3e3c46b15311afe1f180e3073e015c2a2848f0d7e0efc3e380828a8b05ec2a283990e3e1df47248e4301060e9c1d28d33154e123405488851a72239c6954545877e34cc1df848f0a8a11ac66b48e78ad6002c54f8243059206fa3f3c295030d1f766b18ab71aca2c5c4e989a314c11d9e3c787a90ca91cfe2478e7f01051b86333812301e101464ca856b0482018c37089b700a11c9e1ff89928e27133412486e392d602fa2dac1bb037e0bd40f744ef839e395a23ac4251c8e2bec78484751cc216d41cc4429867a082a05ac4690e7d015e02b80b301690eee4eb8428816b039c07184ef016a0eea364c6e310f119ce092829b08da073c078876710f10eee7028dc319fa2ea46a886d91c0d02d607180b50ce502ce02b84ef01c6039c05986730e261f742bc87271a162eac6ab8e211c46073c1e186c908ba15a4396877d0f9a1bc41dd83988fbb039c07187e68e27038c02b84ef016619cc3ee857911ce34bc47487131a1a343c47bc1cf078614a43c3808291d32dec2d68bac91cf339469f871317351f763ee8d6a91c339dc43c47dd81c61f745c18d5919860a6c236856b07822ce44948d4703821b823eec7dd16f6344446fc3c1111b11a429547dd971a1c4e1e0846b0a5519ce339854d0a960f3c06a800b000e1c4a059c4ef01c6039c1ff80b3016a1c9c5d58d0b0fba355a3f3c727111a1f9a464c3c107491f463e883e0917711dc719488d9c4a342c6ab829b024a22323eece2107861f74364488d87822a1a3f3c0e717551f460fe8759862e07e2393c0e71b9102ce059872707fe13bc07180b50eb21f443f38d0f1a1a073c35285290f0d1f9e24783c108d623da3accb7b175a0efc3ac47d18782330c3acc46b07c91c9e1ff84ef01c602d45cd86fd0c3b11ac67240b58c3a14fc0b18357016a07ea389c8df15fe017a059c007043a03e4400830d0166023a30ec00b01aa187237ec3c107c913be073800b082e3acc1e984ef07e213dc29a8249017d1bd6134838a89df0f4c2778eb28db311ac36bc1cf0da704941e38b05114e00f2339c00b0ce516d647085b485e315ac35d8a3d05e11b261e181cf13cd1a9624783a88d1711a42358d048cbb123c32e44ef89de1a2a351c24903ed197e247865f15151a2e071800b062e3abc12281f902c6021405c468987fe0f92342c6d3160919ce06a8e5d01720d840b143a3891e0efc04183a30f0e0f8c393466188d6264a30bc4171325015e02b80e71926015c0718c41190a239c2358c2a8b5b11ac2b0c3bf0a570e6c4c480828a530efc7308e59085a061424583bb8b5a165a09ec3bf03923954469873e8107123c1d3405780ae15e407380e3010604f42b0433f801615ac1218a9f058206fa09ec0e7027a321c64f83bf02f60eec24583e307a60ffc1d28e49067e3a6a1ddcf09084a0cfe4638b42827b04f4614846b02f62324541413d81c604f41df833f08d6308c24783a3074e0f8c3c38e590915)) (q (ReplayFast.packedGroup 6 0x16846a583bf1a891686248898311361c144f485a11bb9201640289831bc1127e2238583093d19be35e8d85092234aa0d7c491035d127e02b800f0016038c33789f3141e003c02b8577051217dc24f81f903fa39dc6ce83e11ad5288e0be817b1acd283e007805701c6002c3378057141e003c10b80cd0aed283e0348d9a93e7015c00780e3001619bc66942cf859e25924f3c4770e0d275e10e83f30b891d5e3548628898f131c3ab49d188d22ac24e4c12501fd265e10b89dc8183161c060493b98b2019c5f2476d88d21db2492c007042e283a3e1c4690f850dbe7458e7706dd08ce235823285e311ac40140698b062494034844714b901a66cb858305e211ac0348057001e15dc75d85f71b4224ec6ce42f18b0601a40bd82f119a52496034817b05e124460718d4680d3160c034489581c634e2402c0e31a991c5638c8715014a000a37cc64f0df101a60348805112a01a44888aa900d122562078894893f11ac24f406980d220144928d7b13a2015c235800700161f6c4e48997160a1e043d2844d091221042af898493a32a544c249c9964e26124cbca2313091f6e4cb87da924b01a457689851b7922562358a34902b038c69d4069924a2aa4034466f881e168c1db8577070615442af889480d301a440289250d7e11ac0be8057000e28d420d8c55153223445f0406980d220121d9c125052a03c2034ccd300ae003c1d985770b3605f423585fd1b3e0ae424886bd089a0f9c3d187a90e1a390c3f880030e3238fc31d866f014a01a440a43b38766334a453c3c7039a2c1445389e68d571244355498d80ae261e0078eba876705f41d94973842a0692492c9251ad50ece235800b07661092492c17d05e3002c20782f107422ca41e9487f8c4e2bcc31147db93e61f6c0ed887f037a068c132835b15720e2a488c00b150120162ce80e7100a2972474c51907f923464588215056d204617f8956900b002c2d18a8d15e11eb60058287019a084c53a405781661eb402b87d181c634b23d6c7d100ae038c66187d100ae038c3d647d180ae038c3e8468588d61a123e8cd2f00ae28f4235856b081e28d23d6ca85146512be2b6856b095e192a23ac3e7040211d23b8c17d0dbd1dae19b864a8d170eb4488864a8cbb0f1c38f44ad982e15e460a4057895a015c52e80e7159e28ca256c0e700ae02cc6c54411824a03c219fc3c713cd0bc600585a3081e000475942078a1e13d2096c17b0dbd030625689c880af015c10380c10af6366a060c0c105e215f42bd82071345030610380b30af6363a02bc057018204b46b58057018204b4103833f146e3a2c73b8d9906de1dc21d9c7051e121daa1b7c1c90f5904b6178820708d610440968579186103060608d6b0182015c1b7817b040e15ac0058a371cee000c66989d71b363664033897310f21f745f081c11af603e414181bc86df0304103833f88d211ac4e840c180ae0304178c40f13250306234846b018215e466d40c188d6015c103800b153a168a02bc0b3067e362407a80b30cba111c10383b30af2120c059868b00ae15b43e882f114a20a6c402836f0e661fac43c83e10c2a184c0fe83290d860bbc0fc81f7050609f42e88a5b130e24944c688d10692163c06042f181660bc23e8c0b3040e1a2c6148d0111d216d4677468b88d61a2c2bc8d028cbb1c4c63245b5900a1f7219fc0b3067e36221a5c29b11f90cfe103844701662a7c1d9834b1ad211ac10380b302f60bc46c6833f17bd0ece0598d8e867f0a6c03388fd0da10bc66c785791b21081e103833f01ea16d4178846b040e0ecc2b3859b0fa22a645f0865d1b4116d62da8c548fa320441d9859b040e1f446bd4811840e167452c44038dba393c39e829508051f466b58da11b321dd63ac8eaf03fa08ac40843b3840e1f443ba817d076635ea3e8c2070eea05ec6b547758eea0cfe10380b31b11081e178846b01ea264c103840f01661c4c629420785e211ac10389930b36159c54c840f067d1166160838a867f02cc19f8bdf0cba365219fc46b0b3a201422c80b31ad20cfc6bc87dd1b19081e103800b0fa220642d147758eea0bc254cc3e700ce39ea3e8c2f1040e1dd64b98424840f0bc43ba87d108d6081c0be8a988fa30bc43ba845988d602cc6b4880508b21ccc3e88d948eeb02cc3ba857d1b211dd6178859d01660cfc3ba8a8382fa05ec6dd477588d602cc5418d6888b311ac40287eb08b110462b5800b082104b6223856b001611a40968aa10ee92aa62ce8a8c85e3111c07a8a9f0b3a0bc46694a9f8166334254cc0b3076635e2543c7a70fed28de2b5849f80162a1a1e6c49f079a0eb2208c4110e4228da546c00b081e168c1e985590ac605d40bc83dd07f92a1e3d487850ed925ce235856b0016248e78487a70edb1db41cd45b58016106c2668155049202fc1ab8972867f02cc19f89230ac616d458e4a81951a168a178c56b0016103c2d182f1076e15442af862d09690bc62b5800b081e168c1db856315ba0bc41c14a338016168a3bac775082228ca532c3c3024a073401e433181ce0cc2059ca65016629740598a7d99a629e62d68d9894ef11b42274a6f86ae058a51ec0e7147929960598a6181c634ba52ec0e71b2d108e2ae842294b32b2c19fc33f124527666b7857d1b59020e1df808293af366c2bc8d9c93a334442bc8d0e91b3) (ReplayFast.packedGroup 6 0x814423809f045a1d3c264814702e201e4757881910fa044441b8273057e22b4361831f02ae0b74117838a84e70cec0fa422f90ce080c102884702fa033c414809f045a1d3c264887d022220dc3a88547028e05c4757836d04e621cc117887d057e22b4361831f02ae0b9417182ed9156251c41842bf815e147407c805484e7219c10180cf10520814423809f02fa0b2c628420590ce080c0678829040a07ea117c87302fa03d407182bb057e0a4c17282e30c5a17dc455883109c20dd2102c20300f220640be830d06263adc1c5816501ea0b74161853f10e6226415d80a30eca155c1164203869e0d344578823108d033e433817d019e08ba084c0791305033e75781470fae01e40fb80cf01ba200404280810432222c41b891b1152051c3eb874f09922064363842b0bce16a445681b30212112c43e8111863a0c22084c16d05ba0aa40ab832310d9033e2aa841f087e111444588a90bce16742d48429115901e61278379047601e4414827704de09cc42680cf108e20f4411853f0bc1033e42c886702f605f40b5834d045e1d3c0678ec900d62004101875906520c9c45680af106d033e45486c710b205ec3a781471d92033c41b832702ae080c10282e705de01ec2ce85ab10da22ac44588ad0c320f5a067c85902f6015428d851d115a216c194820480f308ec4338379049e05f4088884d04da09d442c88a9019e211c04f834d045a1d540c8810900d601d403c8837140a222a088c3710222057c1bf8111006e070411d8867049e05ec0be8847013e0d3411687550ea206440ca82ed18c62d9406881d10fa610bc1778589110610044554037806600dc41842ed8476219c0be824f108e027c1a6822d028e05c41bc820d10b226f453382ed10e60b84213815685db216411d886702fa093c423809f069a08b40a3817114ce0bb413c886d06420b9c0ab42ed847607ca088c1c10476219c1bc824f02f605f40ad82ed18c6083442c80cf108e299c08842ed8476219c04f80cf108d056e01482d1036d04462138110819f08ec433837102ce208c0b288af0a3e14fc29d8405113222940678836822303d40b8817d013e0d3411682ed0eaa051c418866b02ae056c170852710e604444524037806200dc26f8882884f0ca4193831b915a29fc41b42ed82f605f401982ed032e0744190831b0e8221b443e875f04f20aec43944058a920de476740cf884e093c0bd817d01460d3c11787550aae06443368813019e101435c8075091a21641068c68933b26746df483d86e20592163c8a5107a0b1c0be8d84858f05f412182c710ce211c12a834d013e149c118855712f2204c75688af0a7a25c241ec8a503d605f475988990a4a37a412182c70a82219c41e884704aa323c6528231091e1d543358aac933b12345414983888a275222cc313061a20644ef845902a525c618983170689214e429829092871bbc0e38ac9007913762fa839486cf13741b349258ae20e241ca83930a26133e267897092330bcc17c8622922314c42b2436b9852019c5df434986920daa3d6c5710f591a160be8684832f097c0cb47db803e1f6a443c57b12491cae1c88886879b161c1e641538b0a054a338c5fb0ce10936395824c920700a448148d1871e004244dc243134d22562098eb2902b10dc2ee480584760e2a103c2070d2d200e39a87d18bd62c123c6c40f0f311e0e10a89dc8e2b07243f446bf8ad6092420b81f70bbe0f4c138878c8d1b005c4684051804a0142330c8db0731127e10b81f90b8a170c1f7868c8513020c35f846b093e1f441448057001e24641df839b0f021e944a185cb1129159e24685670cc11c1674885b28d9f0a54727469f8f521e1417845c99bee194c700456787fe1b3a119c69f04650cbe3d4878508d2200a119c1fd0b91020e119856708d62a2c3d18e4901063664119832f0acf334c4db8233893e3624144849f00ae003c668846b0466159c33087051d76364c248844d0f52105c2c28c530cd235e2119c49f19a20a2402b800f04661c540be8d788e2b180475e470580ae003c4a146ed877e072409c46bd899e192a337c3e717f519a63348e8b0e29172e246844c8b831e143d4880284f7166c13d428980ae003c14485a18bfa3ad2144c289050f015c143450788d61bb2143c00f001616140a982870aed0a26144850719ba1afc0be849f0572124466f8cd119ae0efc37587770e7e1e2c33f87828a0f333c144c2890a0e367c530846b0016001c15c8491089a1e8c3d0870d1c86396407f81ad0736048c09281c1077201845c645078512244424f8dd70b5a3792144c66107fe0a244c18894851316840be8057001e141c2bb828903f60a1c330846b088e127c07184b70466105c20985d10d7a205461c870513ae1bb40338bca8b4319841ff80e3093e19bc1f1838909c62014071866f07c60e243308531088e13dc2878057001e141c2bb828909c607ec2fb848307fe11ac24f84b70ba20f8c2e085a11a55141e33083ff08d6111c24f80e3096e175c20985cb1136260c6aa85071ac5260e235849f0cbe364a44dc1fb050619841ff846b093e1af40718d330a0e1f42382c59b01c634d235ec46b088e0ae424886bd133a0f8c05684f70711172e33085cb08260ffc2358447093e038c25b80570cde0f8c1c484e309ee1e5c40280ad0a1e1e842e08e590736))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293c0cf40cf86260c3440c89bd07160b04189830d103226f41c581d9054e033c2b58571051e001c0d140cf86260c3440c8a75000a033c2b6827f1452068c0f881d91355033e40c830d14ea002c189828f054e033a0afc033144614c40abc5330a1104d65868ad90e8d034601c8758810725e401981fb01a213340418a22818b0cf451540839032020c11f8237015e03bc1c540af854e0b040624083815e038c073817d1a56020c6be40af826a20640be81570e8e0a2c14889eb06b615b42fb886303f21d2410680af071617bc17b89fb01b6120c0aa886b1086212c43d88a1104a20bc18c83430d86065a0abc819054e07e4123803882ab05543c48cf082ab11dc2358dee826b2064300814712da0a4c153835b0269051e3008819110e27ac3ac820d028e0a9c157874d06c60e2a0a3c0070c022064146835b07160bd402b81a281a313340684113896e12d426883a080ab1d1c4b68055022313dc28683d281a307ec01985350f7502be40c89eb07160a9c161828a80ab1d1c4b684fa80a73b642f0403786ba0a4a019c033099a00dc02a8033015e014a067c9bd071502be189830d10320b1405740cd816e27bc05d405386260c3401b80331032014c057c8cf13360e2a029c317019a219c029834f069a033a029c05505ea2134066886704a60bdc418816f05f222ac36282dd04f221b418b830d0066025c0be822d0102051c4568157015e0c8c41b40378066092402a805304f221b4189830d0066025c40c811105aa0b141c581f7049e20640bd817d135209bc138884d105222a417380370862074406881910e890446433805500a609e44368313061a04440198097103205ec0be8dc103ee057c1c582db04de012408981eb114a05544ce415f82f605f416e82c305f20bdc17a8d3d115620c4426825304621d440ca875b03a2074c0928651054504d601c81f88223093401940558066093402a8a2281fb180c22b40cd849200ca03cc31303f5009601281b680ab21cc0198097103205ec0be805505560a9c15788cf10ce3abc1a38079045a1d440ca8547019a213417081d105760af401880f50c5a04d41b48831115603dc0af40cf8222211a066c03310320aac15388cf031607da03cc25304a221340c5885880ab21cc03c80550ea2033a02ac055106221cc0298079062e21b416f817d0a8e0af431680cd060a03f4455815f908e18c4088c365115d0336439805300f205f443682df0a8e0aec07a805510620c4c06688190716083408481e102690156439805300f20c4c43682df019a00cc04b881902fa05bc02a88cf0716219c127820d045a21640848147064209d40ab86c711510156439805300f221b416f80550eca155c067c033012e05f4124823510cd01e601983470492219a02ac31302fa03f415d884701ea03ec0b1853b1149014e266803380aa00cc02982ab0199014e019887300aa014c0678079103205f40af887d12ca0d040b082a707160d841b18847115e05ac360820310620b8c07b81110575080e360816b10e621f41a0817d040622ac1728631057a04463b0875f0992055c088831f0635080e4a384e101c60dd40c6c5fd05250586019887302be21f41a0805512ca014c40c817b10da0a3414582df0c02221c07188630366051445688370d8605b414e808101d20bb20afc03300aa033c03c8819062607c41c582a702120764180883100f22064189838b00aa00cc06781f1054e04240f1886d10b205f40af882d01b620a40a2883700ea03a45de415f8ada015c1474109833e06742b6808b800e0a3a019c055019e01e440c817d06b603bc1c582c1054e0be417b82f510da22ac418884d011621f418b81f1050a067c0ce8a4b0afa005c00a81b301b622b4414860900662e92045c079019e0d6c40c805501de0e2c17c88ab0d8a0b0c0458847054e0bdc418886d00a60c641a182e909920c22077c30d13d5033618682131606033414540c590320a343d6828a81170d6c0af408182f60c94304829f1da901565118243019d014e067824700a620a412f884d04b6216402a808100f220641c5821902f6313c0628bda810305ec1bb830105f620c44368ccd01d203b441b889d0a2e3b3a02ac0cf00a620a412d885903e2098c454825f109a01e440b818b031e085c3a3805505ea0c0c439828b11563b642e785a101c615342ad88af096a18c4163405580a620a412d88590426033c03c88190115014e0678079102e20640be8109115209741308859109a0204109818b031a085443680dd01b615542a68053007e078c0ed883102c20e2c02a884706b620dc43980e901ee32fa040c0cf03e201e440c817b144606c411f8b0d0cea21b414685f7199a020402981df10620e2c074833b106d020606d80df010215542ad8837090203bc44e4109819e01e40bd817d088a037408482430ba2218c7598dbc8213034c40b8079088a0374009803f019e20640bd817d061a0c4c0f88eb7071621644238259109a014c17a81df03c620c443980f71a79033e43380cf04ae095445481091051033e433820300f220640bd817d019e20a41028847013e08b43a881950a8e08bc186831307160b7407e887305ea0bdc42688310066074207ec2dd02fa0aec15e80fd01ee18b44528831060a22ac31888af0a7225c2057c0af0a3a200402a422f90ce05f410180cf1052) (ReplayFast.packedGroup 6 0x90c2ee81f70b763b62080c23713be177206dc02509c62252067c0cf001602041418152819f25e404040af862626b2045c3450b12090c0dc867503ed0206511804d81b60a9c0b6804d0bee26ec18182f901160ac2026c16d01b602bc153802509c6013404080cf02d60bd40ce819f000e15b40fc89c1020205120b5c0cf01b602bc040804d02da0a9c07e81f913820516241816e819f036c0578081004a138c0be818b042e0854527843307f102be06780ae810306440b680db054e0b741bb802509c605f4026816b042a065430180e707261d1c07e893d0e9619140a281f105ea26441c480811bce0f9c5f94195809a05ac0b680db054e0094271817d1af60e24056819b02df05f40aa88a1106a21ac304889f060a20bc0748cce82d706440b6802509c605f40b78eb3071207dc1f8851b14b605ac6c3419182da036c153817d042e15ec517819f07de07646bd416d81b60a9c1bb816d0366082410b857b032207640cf416d81b60a9c1bb85f702da082c0c886ff0582022a0b6c5f7054e292a06dc81901b605b41868313071626f40c8820b041217dc1578a4a83230094271817d0a32062e1c48d7a82db036c0c589eb0d0206ca06dc0db1032062c186831302d9062e0fd857d055e17dc40c818b03220a444f58007071608340d241918316206418681f10716099c0b0418b86260d6c4b240db9032036c10682130716091c03c40db81de20640c580db1dfe07dc1358a1c831720644de838b062626ba06dc17d009a036c6bd416f82fa35ea06dc02509c620640be838911e207e40fb8313071609a4135819107fa146c056808301b605ac6ff8bff103a27d423488390b56215a0b5c17d1b0227dc5ee40db82fa37b46f989f717e9020e30180e7072901360be8d82806702b42674025903205f40198083061a0c4c18b804d004a036c0b781d1136a065c0ca816b071608340e98a2f04062fec6fe83e710b609dc0c54203804a020c189830d103205ac0b6c38b041a05b20e9c02501060c4c186881902d60e2c106831700661d240b6ca1302c105ae012804d01060c5c1868033054e05ac2878749103e13dc2be8217146203f20b5c025054e00cc0418317009a036c0cb8195061a07444da816f02fa28bc101816b01fa07c417a816103a637f20b5c2a705ba05f4101860302d603f41ac82f505f20b0c4b58081137619bc6fe4081912220cc434886111262124447883f0d8605b41a882530101080e0be84f70a161ffc5fd8dfd07ce05544444197804a033c041419581060c34101819500660c5c02680db02de18143a4819707ce2242101c1d102fa2f720e9c03301060c5c02680db02de288442d41d18066020c18b804d01b605bc012830d042a005c52a8092832b020c186803302fa009418b804d01b605bc3028749145e36020c5c855104220ca0b7c50d07b613e206dc025009a020c18b8313061a00cc40c817d00c605bc1c582a701fa0b0417a80db03e2067c2bd8d81004a020c189830d103205bc1c58033062e013403182a701fa0bd406d81f1033a005c0b0874905f20b040c5817d032a2ff45ff8bf7116e2fea0cac083061a00cc0128313103205bc1c58317009a018c15380fd05ea036c0f88161058205f46c18083061a00cc0128313103205bc1c58317009a018c15380fd05ea036c0f8819d002e26d400a81610e920be41608195032e20ec4fa807b12c210fc448419782fa1a846c3419590a22174304885e81b7020c189830d103205bc1c58033062e01340318025054e03f417a818b06b2036c0d1856b0bc5036e041830d00660c5c0128313103205bc1c582a7009a018c07e81f7042a0b0c4b582c102fa001400a80bf01b6206c628416f82de00920c8c017011d062e012808306260c3440c8033062e0134031816b071605be1068b1482d70a9c16280fc82c30abc2be819e8223039c088415f85aa1932088c94d09560b543f084a50213271c08d40a182f605f46de409f8b02177a031c11109f50096511804d01060c4c0198819013e25ac0b282d104820094031857103ee19d4265409f8142093404f40a181060c4c019881906b2090c2c285fd05a606e40df800b13560bec147409f84860134041831706260c34019881902f616142ee891b08b2277c005802d00520e2c16081b905f60c0c07e828f09ee17f42d88c4f02f6027c6ba86350c5e18cc43b409f908a219404f8826809b00cc29885330a12020c01985310a6614bc0268a2301ce180c2a580a1055e263a050c0e70c06152c189830d103203f4050810905ea0e2c13382750bc104260cf857d131d02862a681f1041a0422026c0330a6614c42a6808302be01341bf80a103e2042610b80528143057c02680330a62020c18b84fb07a60a9c0b780a1051e001c02b8a008143152c0af85491032020c18b803309f611fc026853107a60a9c0b0830303c60b7406785350a661534186817d0ada17dc458874912c2055442b8843114221ac4518825113e05ac361835104b60202026c083062e00cc27d853107a6057c0b780cf0a5e14d42a5851f0a920c4c186881902fa0e2c127820d03ee284c23f826902120abc13e8ecf009a05543a4813710ae210c41a88a1105e20944378897064e1b0c050834882df0c4c186881904f2058417a89a9142505862a6854902c215ec52783fd002e06720b0c54d0a92)) (q (ReplayFast.packedGroup 6 0x7ec114896d020a0aca0c1c5510ab20c5c27b809904a20f8c1c48b2481332a2403ac46b154501260b9817701c600ac08c809502f2158c2ac826d00920eac04c872105ca07c41fb807482df038c01582e8807f038c0bc8175011a0adc10e87d9002200fc0158a1e8187118c4c040b792060e7c071817302ee2b0c05b8a17003a05bc08c82b5091204e40e0872e816f0b7c567817302ee02dc244811b13020ad423180c30e7a3a4478483a507fe2b2c1e983e3072d030e48180c3158502de05b890315860e9c3c78e8b01871cd456940b792062b0c05b8a5f074e1e1c73086ef05be2b3c071817302ee0ad407e8117052a00140c18a3b018600ec0e68ad2816f038c0b98177004602dc15a811685bf0b7c1cf80e31206157c2a8817902e605d40bb84470962230c08c82b5004600745618a1714be2b74246877702721e3c0e38e8b157e38fc1ee83d5117e2b4216fc0e302e605dc16a816f05be285a18ec1c7030d0b7e071831d063e1e1c7308e4905be008c00287e1052a060c45f826e830705e40ba83dd056e2afc0fe8182863f240c561431d82e60b540bb873902350c6e1ff88b4863305e40ba801301190c263c5862b092d060e0e381828173092c2a240b7804605e40b98049016e02e203bce49010d01d60bc817500ee245446b807512dd0c16183827a81d70e040bc838502ee007407542ef838e06aa176c0030f510ba61c6801085cf000c58d42e58aa2156427a830a85bf05cc0bb82de85c717e43fc42e18b0a1fe216fc2d5022d0b5e328880e858f125c12bc62b04b502de115884e80fb0e94001878e80ab015414480e7159d015612b838f0ac6156452781fd07c6015403e830b03e205e40b986ad000a004c05b88bf057a2afa15fc47704810af60bc817704a2098c1dc8e610dce0192012c02512650aee012850685470094334429f804a197214ec0250f850a360128474851700943e24283804a393a13fc0250dd509f601285b684e7009436f426f804a1b52131c0250da1097601286da836b00940da425b804a398a11fc02515f507be0128e4683cf00942124087804a3a6a001c025000501f62b18559149e015403e83e302f205dc0438065004a0ee411f408787020e140f3407d8ac61564527837b070a015412b838f118a004c11485bb0b7a007c46e83db061607c475e8571050a06fa02ac257071e158c2ac8a4f03fa0f8c0bc817306f60e140f783db00aa08a42de85bf04c6096c4cc825d00fa1544043860300c501f60bc817313322bac37487430732073c3bf846100f90976012838106f60e141b9825d147d096e012800104b6197457a425b83fa096c000826f1611096e1e3825b0e8509be01281fd120901f6526807d14e5098e2b18559149e095c0f7800107b601541bd8385045216f42df838f0aa2021c031860304c509b60bc81731181098e2b18559149e28241318025143207f40bc8173143609b450680bd045607c4201426d804a24cc3ee8a2684c700941f18563144e2a5c55e871e84bb1adc5314087862e3abc75d86010baa1a5a02ac25703de0f6c00085630ab2293c0fe83e3010e015450b8025071e00440168abf1ca21c5c5614055843a098c012800103fa015412e80251209097657c8ae880ab009400081fd14321b3c2a8805503e20972131c26304da286a131c00104c609b6121825c84c72c0412fc3c104a109762b1838503f6014c1ac85811db2177a12bc5630ab21f7c1fa41ef861607c42b18559149e07f41f18eb307fe095c10e81ef081e098a0f7c3e31d66103c18583810ac60e1476c81ef04ba16142ee83170aa20dcc048834484af3acc18581f10ac6156452781fd06f60e1411485bd0b76105c12b425d8dd2097412d8743157d097657a871d1611096e0e781cd15c9095e12b8eb307fe0f8c12d83af04ba098c12f8a730f9229a2131ca270f92287a12fc0250d6d097652687c91485096e1858259071e15dc12d86910bb9096e2a88373068a177212cc38f0b41095e00c88d084a7174c34a4251804a1c7a127c38f1c99092e01286dc8483009473d423f80021c7a11bc02b13e108d658289310e0d08c62fe828e83db09b40f6422f8bee1dca0bec1d9054e05f40d1856b0ada06f4005828e845b14dc25a4209878616644be83a6840b0abc2be879a84070efc4d040378c06039c1ab803683a7062c09b41d194b60192048c5890121056e30180e7131e121c0ad81b38a5e020a0adc15b037206ec169802d097106a61be895709b20ed20cdc02d047a06ec13a8a14832f06cc40f80db041506562ee84190689064617e80fc8317135426d83b482fb00140038927037905ee011811c82df007408b416d8af606820b5c35b0de9051e10681e1034105162fb82af10a504062c587da81b711ec26e40d18bee15cc007800d1549033e179875903523aba062c24b05ad028616c80290379022e39a81cd1dd60cfa040c5f7052101361238804804b022c026802509c60c5c300869d10320204050828d06be07e454981fa814301347578081009a009427183170c021a7440c836301a10206040804d004a138c18b86010d3a3abc2ec8eb30142051c153896c8103090c040408b809a180401284e3062e031434d40819d5e01360bd804d1ad602042c280cf01b6040404080af10320d142fe82d301160a3a080c081004a138c47883890202) (ReplayFast.packedGroup 6 0x2ca0efc17503bd051e00a8146883700543ed433b85ea0cea013c41b004d110e1998442869303941a4444b8a1e29b2070c0e301c103162c280c4879b00841e644298c9614e43244109803a008c4c0816702110d8e071802905a204721abc48f04fd0d5629b85390bc50cd629b85390bb502c6058895886170c2c19a8de1091e37c219ac491092a37620b2c53506ae059218fc01b017d0c661aa8038862b0c64225831e842310a43ac85f30af21aa431082ff066a084409583150d2e07ec1b1803888ff161c25383b0883319c41698589083111d607e86031302186c74c43bd8a5e12e42a984f88093012406783bc88e70aa4156812a88033c243d3876c84671004119828b92560f820f0c3bf05161c140f34179825605e40f0819c82d315ec07c8169100107562c881d488c309240fb80850175009e0138798888b153422240cd8036035406644598f0a39dc3be8e43035a061c1eec2b507b9049624a8125078625d44d84457805a162c0dd432b87220caa225c1c7039e33ca222c41314810c665be831916e9110e347881e84ef111413b8ed8886b0394014860305a210ce20c828e8863122c4c48542885f0a6c38381c911c21fb2215c3bf134901d61df8074885317cc2bc8756884f072433d442589b2186c3e0828e883f00142988535017d10660df8b0c880b13ac1a34403845e1f0410241298ada04a20dfc9b9037e2ae4193440188da0a6c49743298b060ec419483d287f3267c2a143f78ad615c431343f580ae15b41f8c3bf06be150a116c3ad045a0e82098c0e5093a04c408e42e988320ba21f6c3b90ede12121eec29515990f5e08f872885c7162417142c98b12076416481b881bf0efc3bb40d381a6037c21f85c487ab039c000417d858205f21bdc60106f50ede1db84350a62142c111814e87a30834523812a879f0d4c0d281a305ea05b21d7c4d90d790e2e176844c870b074c26d89e303210e062c0890684f7166c12d852304f50dee18b82bd85220af414943759002275c2e887d486e717ec1ca83b509ce126c0a7437187ce21d215ec2f303f60af40fc40a3814606aa1b2c58b11e9025e10b809703f207dc0d28a0104ce0c9a1b0c4630d12176a19ec33d077e1de219ec7091b190186030805b08860f3a027c5df067a013a1afc4890f5e0e6a1aece911e1219841d243518e6a203c39e860b11e50d262548348825304a41c9434f877e124c4a2434d878e073c29487ca8147028c01d43498ada0e4c0158128868f07ac01980828687059c088427584ea0d0617a812a81bb09a406e433d86c60d1219dc35302d90006000822e8653144c21d814e810b10fc0424327865a0d54095432580ee1dda191c80704b50c7e67081cd19d10c660e48b76861735146a6848d1a910ba6206814e85cb17a4785839a85bf0b7c4d188ba85bf268c68b42bd86b600e215bc58b0a8210d4298814e816702cc2bb429f8a6a14ec0f542979c7e3a5c08141df836223420eec1dd03be04aa136c3b5097a0e4a128c3bf072d00260048576843f0a4c14787bd065a04aa0a2c1cd15610006000814481a30004068416b800205aa026c001009900ce000803283ff000449240cf8002033a0e5c001130906c60008886831f0004736418d80020fb20c4c0010b45060e0008ada82f3000410f4177800212ea0bac001119505ce00089aa82df0004509416d800226a20b4c001105900e6000803882b700042764059800201620a8c0010ce9053e0008564825700041c54129800215ac1db8531086a0ed453d8b6a820f0ad4244849681c30b540c64085810a0382076c39d01d7396411f40b78002161c285847f094e10d448883b680d70374095895e80bb000c3b3405580ee1a9201fc56b0d76072c0d885dc80032b2c01f80b707e628ec07580550e42297c503800107c605e40b9816902ea05dc001824b0f0a1ccc0838a17004201ac032805d0382005455f8a8907320e740c382bd098a11cc190829701da2b140ff88eb117a05440a7842f0311041e01f83e30002041a05bc001007e0f8c2b1855907fa02dc50b8107853e2b4a035c001007e0f8c0944055800200fc1f18ac715a60efc12840019596000402a8adf117d01560008acb007e015403580b7056e042c34c409d8b36079a01fc03f15960e24271800109e2000c3d4837306f60e041c2809d0f29023673b87e6807f00fc5658a3b011a02dc1e9840f0d3100fe5658a9107a6103c2a88559071213dc30180e700d600fc2af838106f605b42c28243009607dc083815b131e063c25c82b30ce105b656383d307fe01ac45f8ac315a20efc569410786f60e1408340b7802602dc18c41298772094208cce7703690416746812881d700fc553409980ce0f9c1284097842e05b204ac601062e0a4a024c317161900fe01f83b9120603ac01f86e9007e0ee4015878d159500fe04a8a5f02de00ac1c6803f01c60124008409582e605dc071816f005604642448095007e240c04b88bf15862b3c544890b0f5211ac226403f807e00c404c808d00d6157c2b183d0811b05e40ba808d016f015415b409981c600ac0bb81730232122404a8099159d00fe05b8105007e23e40098489143e284404a807514490416082816f816e2b1a082c0e30aa20e040b9837b0ab20e140bb838d012a00ac08c848902de012445f8a17002a060c18581f909ee))) (q (q (ReplayFast.packedGroup 6 0x11dc216862b0b32125c15a816a87eb015c2b68297051e007c14a848516a50b9615a829681bb029c0bf857e80a3019402880dc8413073c10442db803e1062156cbd306222d32048c091047b0ab411e8be517f215e45fd82db17ea0b945f8439787d60f4a172c3bf17f6015c2b68bbd08ee10ac14d877d0f0a0c4449482e51c92199c5a881c103fa150c24480f11302263c09189ed09ae01940fb824900d50b6e5f883bf00ae11a4272852b0f0a1e045e686670f4a0b6c00e8bbd05362b5438d80f117fa1224091847085b72fc41df84690a562f340bf8b5103d2031c0e78ab1126e0b545fe42ad97ca08f41568c0505b605221bbc30d127204aa16dc579180e072439b8e6110f22efa156c23d17ca052439b842d1cc21cf47848e8b0392029c1df81870736165c2cc86c70c16294c0de423d97ca2f7415a80570ada07245ef823d0e5a138211ece43035608ac22f8e490ad60efc1d2859707fe1b2a11bc41709f50776095804d1271074e3588a87092d06f63c2878f077e0e941d3848b0736149421084fd0a0612fc21141bb8af22ff45e680b717e105ae2b581c1039e06f400f8b4a823f005446240e980ae141a05bc057046e047c25740a78ad618142bc89950afa279405b827501d22fe40b58c0d03762424115840f014e177a0ddc3c70e6e250c5e2416b8af230142bc80e917f218144f280b704ea0f1c4ca87dd06ba3032074c5790a6218144f280b704ea26540e7857901d2118c3698bc481d3181405b82750a3a0a544f289950af2070c60a86d9178902de2bc81bb180a00840b58bf9016e118c0748537182902de2bc899503763014010816b17f202dc0748c150c0a27942da8c0c81d318144f28579180a265402b851b0252070c25382950a4e307a05bc60513ca15e40b58bf9132a07240dd8c05004215f402b856d0c3e0a3c14882b506a62f1405b8c1f03a60d2428d812905b606b4293848908a60ddc17a873d1406181c78480ff073a147c074890c83a715e45e280570ada15f430f828f056a05ac5fc8c150c0a27944ca81c90af2074c0d640b78af22f1402b856d0afa187c14782b5037630142b58021044618144f2816b17f226540e480b715c606b460a81d38e7a3c243d3839d0a3e1e5a0b5c57905f22f540dd8c0509be307c0108bc503a6077411e816b055a1ccc3558c1483bb15e430281bb180a074c010846308d60ab4256416b8af218144f289950376301417c8bd503a6137c60f8021052e0b0416582b500ae15b42b5823d055a305424887b515461e8c1dc87f1075a18e402289570b26061c14a82910c4a0ccc0c081dd02d60192156c29705820b2c26f805702b6070c1568172847b15e45ea8c1f03763014010860500ae15ac111839707720e6c3c087a50f6a12b411e8128872f088c1d6822d047b128c23d814e83a70f2c206897a837718142bc856b07ea12b40dd839717f2007c21a841917aa125460f41bb8c0a27941df81bb08c60fe20ddc60507ea12b40dd82950387015c2b683950af20a4422181a8837715e430283f5095a0e5c5fc801f0ada015c1da83950a5e070c4f283bf073e26542b58187038206f40dd82b505f2150c218878b0c5610641608c1f0972074c31c855b09a2163c51c8065047a296c4df41c38c0a27941df81c287eb15e41fa8bf90a6a14de2358bc48a6b18144f2899503920efc02b845988b20e6a1fac5790c0a27941fa853185f22f521fac3bf091e1cfc28f8430872f265430289e50392015c1cb84590f1e0fd2293c1c9057219ea28ec9950c0a15e428e8bc48a3f0f8c2718389181914764f284850e5a117472481cf00ae15b4188833f08c611ac25683b509121c2c28d857917ae0d24603451b97aa0d24602427596b615e45ae423d87c60ffc1e98c0f0af230320cdc2d3012216840cac00d02a505ce2b5812b033608f40dd82750329024612180570ada0b4c048823105260bec189817287171234236838a8a3312343b34507894e04a227dc56b049207dc2dc85de89eb0be45e944ed856a13863fd818686370f8c23183d306360ed2137c26304de39847218e70890f1ccc39e8e708753004c46843979d1639dc02b856d030e202c0d642f980520b4414b41a981ce180c1da80fd0c4a0be432081a886a33a4478485b3072d0a5e02b856d0ad60976243828e820f015c2b5802d043e041c0944229804602fa09dc2fd0275027e04f8358817b0bd417d80fc808f015c2b68295008e0d42042cadf1522105c266824912d607dc04280bc830307743e940b980ae15b417b82fd051d02ae2be818081530f1c4fc40a783ee27842dc82711296248411440a5814a0a5c08189770e1e02a412e40a5814a1e3c1d480ab014e02e2052ce8b1216029471f44df8ad60b4c10f42578ca2095c31b421f805a26e402b856d043e2ae41474415882a053a0c9c3170ada064c22744cf864e07e2264c06704b913163648a76897b15ec35f420780160622060c3170ada030435d82070d0512ee273814e8963188c31484d90f81129632887f3092d121e0df829284d314444e0426584ca09a404742b78a16088c15b4251877e09443d883a6890b073c0c34109821203f2194c40f065112062fd8e9887a3084c1e843858c060e12145c46d0515057e2fe815e856f00b415b419b8b0a066a098c01d0261025e2bd80968203005408040b3801e) (ReplayFast.packedGroup 6 0xe611c82450072133a05cc56b0bba177c29e834481630084074409188d224b4358402797ce15bc2b5856d0ff2009a028c02d056d009e0138bda808f0ae424a80458612150a013c0dd05e601445f280dd0af2009c04884df073e05ac022811317a203a4253802113022d342318046808b01445f280dd004e05ac2bc81350392050c0c9802101d20db401080e9079a04d40de81c901ea05fc02b856d0ad61cb43998e430b1a052415a8293051e0cb414a83370c962f0424182b308ee2694078837f01720bec1dc80f7008a0e8403280b1123d050e0a187cf037a07241e38b050b2e13bc3968e6108ba390c01d888504c6026c0f2419382d604d40e4857900ae15b42b58b57094e26040c9872d1c86052415a828f075e1daa0c9c8791695050e73b8e8b028504d626f8bf501d2129c010898108c604d20b5c16b08d2137c0c9844f09c606ec0de8b05073a0f8c1c48b54837b1df43c28e431cee050a0ddc46909be064c22784e302162fca0c9c7a30f42390c7308e5902862c145a8416b89be15ac01084010e661cf43f581e702861da423488fd0f221e84227867903262ffa0a1c0570ada07242768148822718b45e682d50375009e06e857917ca01442b58113004e07240a18c2117f60be410f8bd7056a12443f187b515461e8c2c986b282872f9401381c9039e044c028856b02862d7c5a88651005a0be410f8b4d056a124420087f70c71050e0108beb0ad611a4200865100ae15b43f587f70c260a5414d828f177a0ad417c849709222ee2013c11317ca01442b5802700420d7c0a18bc910f210043994143804215ac20080570ada15ac39987cd0fee061c40584a4820b3c243d383ed0735009e013835e811b0f1c39a87e90cf61cf439b83210ad2250c150803d020a1d72015c0570ada203c2cc82b50f9e023414740278226009c06e857917ca01440bf856b08d205ac17c802b03d206f432882e5085e074454784a112ba11f427f85550a26145c28a83d9129e243c4b3894902860f14391855d07d107461d6884106ce088c4ae41bd855a2ff20b5c11317ca05ac5ec8b5f0ce62f220b5c46917ca01442b58ab1169a124422682750f460b9422f87f1005a087c15a84a48227009c5f28051095a306411e8c190ad60084089816b075a12240de8bd102b22fd41b6821f0e5a0ad43f88496837b0be40de8bf482d7306432883b90b321f3c73b836c8227008460c86510ad607245fa821f056a044c3f7849709120eb41dc8bc108ee0a6c20e89a4822707040e48bf508ae15ac17c80211cb2044c1d683b902d5044e2168021183219442b58113096a08b41dc85950bca0cd2089c54b09aa13440e8811286db21e45e04361885a39841e381cf09de2ac211ecb57039e2ad45e041bd839206f40c387310986279c5e041bd85362f020b5c9a51781009e02880dd02d6009c02b856d072a128c24c81bd047a053a0dec4a3037a13c45f040458ad600841e583a10872019405c8044837b15540de84f8847b139c5f04107847e06d473080b79d16061c0d68295056a03f2013c05102d60d244aa8027068e3042013c051047a05ac06e8be506be194401084630ad6041c01383a107720e6c3be878108be130c2cc870703921da2013c4890692041c231857902fe015c1d58385016e009c2bc817f00ae15b41b082b5051e0cb4159837f05f62bf4032436186c2125a083c463020e0d863f788fd05362eea1afc0dd05e715e45f4423d88c605ac2448051069203742bc8be5047a0724156827517ae2d743e887b284eb2f940ac8145169908f6231805106922f9411e8bd916be1b5c5e4423d80a20d2423180dd0af22f9413a8be500a20b9408387f70fde3c2422a870705362c145a5416b80a203742bc8be500ae04a44c0802d0042118c0b5823c85cb29ac5a842ad98422d7c023c3c7008e0c4213acbd716ba1b5c5e3423d981e2d545f98145182105ae02b856d0726260428584eb02d6053c0dec407072d05ae4c0856b081e1ee209acbbd0dae2d4205bc0570ada0a44149813505e60db4159409185aa02da028c23d00a202446098c0313ca11a427a865f07fe264c605413f890a029e09f870a812305ac028823d014e024460b82f917ae1f8c2b0409182d60244028823d00ae15b413a8a49148a30641698297051e007c14a8b57090a39dc0de4275877e11a444680570ada0be45ec82d3052e0a3c00f8295055905ae0488051047a015c2b68c05181230042bc82d3180e0a5c1478469003e0a541888b528123014411e8091180a30042bc82f9180e2f3c328846909221ed43d187a10fe2398431c82b507e90246028823d014e0efc0488b0b05f22f4432883bf111a12544d882090f162d5c315801f05ca18e2048c3bf182e0be42468bd708621cfc1f184e30712303a028c23d00ae15b42b58091014e05ac4f28c1d180e30841df82f917ae12541af843113421ccc3e683e308c60ed41ca852f0972156c0c584d106c207040e7827500a21f4a1b0c0570ada061c0c28597052a07f42f282910896171a0b5c09117d608f40b5836109e90d7e02b856d1d223c241af83a686c30be45e783bf06c23a4478483a707f30e6c061c48901850d861df82f90ca215ac3e687f70b3216540e785e5169a007c14b82b5092e18dc24486b506c226020b5cbe5047a19445ef8495077e150c4d087870f16)) (q (ReplayFast.packedGroup 6 0x18400a83d5022101066cf80411b12042c69784951b2e366402282ad1301042e03480611b2e0e4414040619b2e01140208d89171a01840858475033634bc15a8d7b1b321cd439e856914ca334a030c0451b2e07ac4c0860314ba01a46cf8d99084a03a46ce865100c235ec2c280411b122e346cc83c31b2e011421a8d2f092a031c4e54061808236245c683c300c20b5a074c6030afa0abc11787470962292c221406981d2365c0228069022329744c081eb0a1627f44f687bf02c6191a034cd9701d229740228981033635ec23180691ad5042e0f5898105aa04444e9823c81d303a46cf810b1b3a365c022898108c6180c0208d891b320efc1cd877d0f02392426189b10e0e34bc14a84ca8217365c022898108c601046c48479021604941688d2f092a26841df8d98824b007c52e8d970b0a0ba2085cd97008a26042318603008236245c683c11342125469783630276132a074cd6b1af603a40228d9703d626044fe80490f7d03a66cb80451302118c52e8069808236246cc81c9077e1162030c0451b2e0ad415c8d2f14ba04244c080fd138e0472022c0411b12365c244806902e6042c02284ab093634bc6cc80e9171a00540ed801f00c2048c4ba854281d336640208d891b2e01142558d2f02e6122438581bd0f1501160748d9d1b3e05cc24480411b1201146cc40e9821615f403480e90b0a106a074cb8d1b3e05cc03480411b1203a41688d2f19a604946cc410b821601046c48d97029e17ec6cc8d6b00d212241df85430f0e39641cd8463027e0b6c5c6413f869a04fc2bc8d9a827f082437c813e829f367c6cc8173091201046c4814f008a36720a7c069091235ac6cc8d9f029e2e3400f80411b120efc6cb80e905a2150c4d081870f0e118c041852f077a12e410884d51b360d3c2948be103821d4a0a7c0411b12365c10486511b3a17d40a7418789120ee40e889a10972118c0d94173856a03a20adc79311de061a0a7c3bf04120d3409f89a10c9e366c14a84630af2189a074cd9701ce03a4117810b9b3a334c0858d988273076c00f83fb063206da085c0411b1212241df8493085503a66b58d97161a03f414a860301ce01a424480411b12366409f8b8d003e16140df406980d236646bd848901d235ac6cb80411b12042c1ea8d9d077e150c3c38e59134a334a074c4891af6366403480e8821700545c683c7039a04e2074c0410dda3622034cd99008236246bd84891b2e0ad452e80fd052a150c3c38e611cb2234c6b5822f1b3a10ac66940518dee0f043c3894319a501066cb806900a201a40208d97094e367c244802d0b1636641c8860301ce05f417482b5059603a46ce82c70ff2366c2cd86fb1b420c3c09540e98b1602aa034cd971af601a42c18d99130207ac0748463076e34bc010810a80d3160c0344129842e1d62085cb8d114e334a034cd97008212a41c886030156367403487f91b3502ae1c880aa81b72c142f589088083160c02040b1885e334a020cd9701ce180c6b58d9901d202c4028802d0216122424c84a305d2367c15a82cb058201046ce84970fde2bac1b08b8d029e036c0b989531455036e2aa80e702b6118c1a58cd280833664073802d05d20144251849901d234bc6b580410af2366c0948b8d051a166c06d8da0851b0a342378be082530ad424481290de606f638782e48083180c0204129839e0cfc66940b19b2e03a469780e70c0636641c88d7b0aee06f40588d9d056e0ed4094846300422c145c642b78912129c0ac8d9e8163365c30183911b3235ec0748d2f0aee0bcc6cf84a701620ada074c0e70c0603a2179c1c90c060e4429382b90f660a5408387150e7a3c242bb85790386366c23188e485d3180c21942b7856e2e32172c9c919a50ade6698d7b1b2e0adc26082e50117022c6cc42e5856a260407e846307650ade6bd81c70de60cfc6cc42b381fa0f3c3a340699af634bc6698d9908ee229c5c68015071a01a43fa4237846e1afa04cc3bf01310ab6231820281b7053c27480da829f00840a782e907961e6210fc3ff043d06fe0df828e853f0e2447888e8852f06b41df8e4a82cb05940fc42938572029213ac94b0bb9091614b8e9e847b0a7c3df42398bf60dcc2758394845b0ccc577422988161052028c60301ce01420e8c4d703a1088e1e98389081207a20e8c4d1130106462b883f7032218820b1c14f09a6136422d4037806e058a05ec603017905960b28eb28327180c07382bc83230ce4105416d861a013205ec0e7017a0af2056c14f015a0dca05ec0bd061a0c4c0b6816e831304ac02685ed0bbd04de4f18191026d01462c583b500a20e4a085c58915c6129c02883b4809f103c759810b081e0f4c286804f0326160c27b85330889042e2c1840f07a6062401083eb03a2042a10fc9090d9a04d2103c02704b107462a5852f07b20ec2085c40f07a61434027819309ed013e027840f0b061ee475984eb08a60ca2027c193081e160c085854d03a211fc02783d283a3103c21d83d28217074408541e989d612ea0e8c4eb09ce07420ddc3ef037507460a78499130106ee1f5814e809f10f40274193840e0dea0b5c2b90f661cec31d415d80ce2eea0a1c47701d904d60e6859682270c4c09540f795222b7c20b850d0452057427b40f181ce063a074c34909520f7c395804b04d9037605684d7029d) (ReplayFast.packedGroup 6 0x87c1d240c3818604ea0c8c22903760f4a0c3c26305ce39641fc418380ce01c20bbc24b0e661bc2092c2af0e8e039c1178353024905ce154828e82d7244c02b868c82c7005c4b9415988ee01120a7c01507a904960be8124829b013c0004149802a025a09fc1a303da069209dc0eb0735049e16582c1024b26f409582ab061a1d1a08fc22b023b085c0fb40e981ce03a208cc56b032104461bc8264821f09840ea410b8ada127a015c0570055041602b83c8820305fc080410388da08ca080c085000103fe24a815881eb1a5c287838681af0b34095408f81ae023a076c1c90ef5033e02681f4810b03c40168d6d01e200b43ba8da28047021401180ce81a3019c15d40cf882e118454840c591b601f2054c1cd015103060f380b98f4e3a44246865481630f041ae40a7800624d2052c46b0acd028e0e388c90782028a050c003065d027e1ac81f70b76178204dc2ed089d025604f85e080ef00741d4407585860a3a030c58100c101c612587dc80c316146c240518b0a160c6bc4021802200843a3404180ee232201fc9df017100a601482d102a500e605386f0805b0a241bd402b962e16bc1e4812a801b08041414009812a261c3008317019e0a42000c0010b0a000401f800d00120b646978041005629f46c4402b807200040068009071a00b417189bd048611041c0400d807200ac0008da10b36265c6cd40099b3e00246ce803f0002010415a80748013367c01c80010082111c2be85f30cfa106c5758009001a362419e80c70dfe123402888811342075c25b895708c603140bb403f807e362401c800100c201c42fc8d9900820efc04d8d9d111a34bc05081d90d7622e204dc039000201840ca810e807f00e4000806100e217e41c6802d06ca2bac08782e3137207643458441117218f401f406180c201c601c802b000236842cd8d9b02ea054a030c0411b3e36640308d9900720004020838d06ca19f40e081db1b3a27445c6406d8bee203201cc04101363674234803900da36240008d990ac201c4697409b807200041698d6b007201b46c480010b1201046cc809b001a007c01488fb171a34bc47b8d9a813700e4000858901a2091203acd9903a612441688d2e8073367c01c8d8900ea0102030cd89091a0182045c1171416047203ac48d1b32018603a8cd2805700040458589005601040308d9d08d2096c11f81e70f4a396404d8d89122e34bc05081db171a2c146cc409b800200b42c4840100810186015808b00c236246cc80010b1215f420d8b8d07820104144835704fe06d469784890c86028401482d9023a070435740618002022c2c48041005a079c0308922811701046cf808b1b3a11a412d87a50136172c6c4409b8082022c6ce823f1cb211a4144802b00020e346cc8b05023e2e32045c0411b3e022c6c4848d04fe3662046c7a50b95022e015857d008200040808b8d1b320f1c11f8e5900c20e6a038c5fd0b122b82036c0010b120104144802d0bfa0b4c12e402b9ad600ac08c80010f3a0612015c001038200ac0e78d9880a32734000403983960002015cb8d003e226a010c03903f500460c1831306ed00066bd802b00a20104669846b00da005414484470002367424180211b1201c40458d2f003a0b54438801080e301040108d89051200540008d9d08d60ad411882951b3216b421582031a5e1e14244801d0dc20472010c041051200540008d9d0bfa111c1c68587004210040f387f91d3e366c2cd80c11b4101b66b5806d00e23622045c04108d2245c24780a50cbe1e8c62a83ff0e1a390c00d814d020501c60208cd300e20b5453c8d2e80e30104669846b051208c414a8b471b3101b6010838d00820a2403882b519a611ac6cc81490e2a1cf4784824b073a01cc036407180420e34020828904620a54669846b1b32072446986e50e66163407983bb00e201b6008801317c101466cf802b008201446ce806d1b32022c2798d888117010400a8289071a1fd2036c0511b3a367c0208d6b1b3235ec23480b080d323fc54d879280a300ac020828900a235ac00a800080a302346cf8d7b1b32072403482971b120e342fb81ad054a1fa439e8f09073a160c406805080d3010414482b505722b34697829511a62d1c3998d890b060412028c5a71b3500ae0158b8d1af601040348d9d08d201445c6804108d20a24118829519a636641e381cd160a036c342877d0f0a1e04784845d08be199c26181e70076165c07987910136167c03681e480a30ad4028406980562e3402082891af601a4157822f0fc20ad4697808b19a501a6302862d171a35ec0208d6b00d20ad416a8d2f1b320f1c40187150db2109c407846506420bac32d895105410236030804080d32e346b58041051208c414a8cd308d60c446cc402b971a35ec0158d9e80c311ac669402b808200ac6ce8469028a3662015c02b1ad60104144822f056a334c235805190063662022c3e701d900ae0e38041005634bc24882b90f6605ac3f287e90e7a390c19086070f4e021c38c89c901fe1ed435884510a5a049c23382a10cfe131a015c1c7008203d40158d9d08d22ac46cc402b838e010414486050bee01140288d89071a36641e38583101a15dc6cd802b0b36196432b8da1011a0c5c3884051808212340284045838e021c11f8e431cc206b41ee831c808301046cb804500d2)))) (q (q (q (ReplayFast.packedGroup 6 0xfc30080ef062e01e4004805705220a9c0cc80ce801318042bb800f001101e618b860101de03d42ea8eae807f069c01f85f70afa0abc000804b01de292c15785f700fe01e4003822f0102022c31f8205045a26ea03cc2af0afa17dc0a080790349022e1578081045e15f42fb84b1045a082c2a9840280ff0abc2fb8a4b0afa00540a38097034a084c43f812b01320c4c167837c80f304fc181887e807f01fc01f8217036205d40b4857b029200041c781f703f203bc1158023009a067c0e0816f06020bd4525808b0216013c2e881ab1d661cf474584e31d223c243d380790f2e0cbc12581bf06d501e6081824a809b15ec15381cd12fd00fe03f804d002e000425e80a9015602e4235869f000606e462d8c61007e2ed2026c04d00fe005c0008079015202ac04e80b999be166c66c409d809e11ac2e0800304b202740338c5f014a314a04ec09d17d502ae11f81e71cb21e9c1788cdb19b206cc5dd40a997c633546d28da7033a056203cc0230001013604b807901de013203cc0ef00f207da04ecbdf17ce02e45f64017802e0854077868d00ae04140fb81630222047203cc20d00f204aa04cc55309b2082c3ff4097854e27ea03fc0e706f6053404c8cd100fe2f7c6ca809d171600540a78d9108ee00fc04b8d8e813b02640a68d9501ce180c0008193068e02f418384e31b1a02746c8822f0afa0abc0b080ab01d2292c31f887e813b334423b827b01b6047c6c74099809201fc073839102fe02a400a8e4d029e00040c9834703be03bc183831309c6065404e89d918ba2fa404c8db2813b06f41df835d03ae061c1f3809d19be0764630418798b6019c0c341bd9b6209ec6d54195802a051c159811d854e04aa054c001023a0d1c03f80e70c060e4401180a90afa295c07440a9972a2fa46d680a918b90476000807f029a0cf41ae87cd0e7a0d1c2718193060e039c3018023023a15ac2bd81bd03ae076c1b8809d0efa36c4724819483b7316c0548daa83af009c04e8bec837b2e6413d8b92823b00040a6833d06ba1fac3e680ef068e18143a484e303260c1c301804b04b2075c08e8cd7037a337208ec605068e139c03f8477134a1bf43be83ff1c920f4c37b8489130227b4527811d07f9075e5cc8b73172e2e4413d84770e0e075c5c9411d823a173477f41d7852a292a0e6c26b064d06fe5e38b7f19920dc41e089b11a4a349c2bd85a08153075432180a880ff005c0738163042a07dc03f82a7009906f60e687928373019c013859b17d9014e1e98053087a17820d0cd950b36363a0cecda90b3636920bcc20d0342099c0f9416382c608542d7856d033a24fc0fb828f05ea05e4555419b9c3e166c70e41818f3e0e0a07ac0f50d39040e0818c5682ef013413a81f682e7008c3898e4c82e301342f041578be205ca0a8cdbf022b093400f40b582e2276a057c24704360772041c59b04b6148c02ac3470326138c182403f8b36011201cc01f005b053404a40298336015200fc19b00aa007c6b6819b0002007c01680291a5100b60de802d118e16141438243007202bc0fb81b902a22b3400f81d6805b007c0278d68803f066c016803f003d0156463803f807e231c2c284350c06039c0a6824301060ef402a8980810705340f5835501050156136850b02ae13e201fc585017a00e408a402d8092007e000801f005a231c0cd8585015e090c4ee88b3030207f401c81b9038206143998e77016224d45d74039848607ec45980af05820a14095803f037d00b60278d8a803f02d4016802902a6066c4ee801f03fa34e42468b81007234ca016c0b5091e2c8405a802d02ee0e8c0cd8daf13ba07f412181fb0746161402a85190b3639dc4f28185037e070414281b882ef0e8c6d840b5816a013c62940b5809e161414480af0486054c4ee88b3003e07f45c5817703222c5c09582c1037200dc0e08d91067a02d20bbc1771b19076603382be83af2e1c46f8d7283ab1e143c783f0839f194c6e641cb9db2237202ec48f00b90036033800c837f0e3c75e400b8016063a0dec01f02a500ce2fa803309b9054e12189dd02a6226c19d81fa83770dd42bc80f88323019c5ef410380ce2f8a062c4e30205030e1e080c504bd00861a384eb09ce0644061802081cb0e440728e52836f079c2348b3b053906ce23480448347000c28c40b98172027205fc3bf017d057e1e080bf810e39241d387b10275020e041882b03d500ce0198392806f11cc5664005800a107c01b80be812b02546b440c38c06030a04ac001012a359a061c57908f20aa43328626812b025406140f9836603e204ac095199a35b44738d6e81c3194c67640dd80ce0e2a04ac09501ba166c0c9834706260c342758d710af2077404f82a90cca11e43cd4095812a03760428d76812b03846b780951999027e0dd8222812b0efc6b9834709d602f40c980e70c0611dc1ae820307ca12241ff8981131e0f4c3ea809513da037426d8b8700ca01ac11b824904b2027a070c59b1ae1030e6b481a31b96030c6e483bf064a37342c0827f06ae122469f80e105aa057c18389d30d6a373c19184490275030e0618dca832b0f0c0ca41b38faa0fcc4008ad7043a112c4b1405583ce1e9c247852100a905ce1628172834707846b740c3877e030c13f413583ce3a447848250812b1cf43e68909026a08ac2f28094832b) (ReplayFast.packedGroup 6 0xa4a055c0ab000e006c024803911da348a055c04f0092342200dc0010023008c000838f018a093c3928005803601841248adf082e101400280bb119a004406b809e80b713341898249003602ac00980c901aa0334161812f0aea016c17d8a2c81af0b0c09840c581ce015c00784cd0012247203fc38f001605ac03f4053902a014a04ec00701090126024837b00122632048c603013902360278cee80eb001c6e1405180ce018463e400980ea368c04680510b02160c03a8009018a024470240c58b02160c004805100ea023406288ed0fba01840128c86818b04040628e1518020dbc0da859b1c0a06ec70740c591da02461df81c9027a0dbc23187cf0b32024471389690e59030601c80611b9101d603a8051000e1604060803900c23732060c051018201d42c080c51c5604f42358d12818b014406080750b0223b46d740c180ea014400385830b02371c70d81011c1601841b787dd191e06d40cd81bb004a302203ac58300ea36242c1805100ea0184054cd8d000e00e41b787a90f0a02561788cd080eb0144004848d00ea0efc06f87030f0e118c730842d011a024646981c9052a166432783f6811b014400385830b0a025203ac28906f601d46d8407b861a0c4c0ee407580ea166c0008dab00c206ec49d81a280eb03040004069882e0c7a028c05100d2000403d8585014a33cc03a850501bd01ee2c085851bf2239c67c4075891a39fc06f401180221332034c5851af9018612484cd01de008c20b8adf01ee006c371404797520a646a840098b0616042c285730ae20024030804700d201d46908d151a0212345908d0c80eb001c03a800708d201ec0708ce280f711a40e4807b1a0e05140d78b790a02330203dc1c908d20a245a3880b052d01a600380ec808f001c2c18581008e01a403d8e111ba60dbc49a8e2480f7160c2c0807b01fe382203dc46b000e264c2e084170bae39dc01c81c9101101a671c811d1c61011e23b804700d20a6c2d2807b1c5e06ec710407b88ee0a6c2d285830ad6023470b807b1c0d023623b829b0b4a16042b58001014a38dc03dc3f3018a2b5a034c007007237440548dca808f11dc00385830b0215cc034803900f637546e28145008e2e74198872480f7001c09f406988ee047c14d81c9085e2d1c079406182aa01846ec8df11bd633c46f78651077e10ac09d877d0f02117c26187930b2a1c1c30781c10b3e0a6c6f6822702a101862b985710ad60a240308ddb1bc2377c048830b0d1a0a646dd8a6b173d018603085c900f60efc21587810f4a172c1f287271bd1018607a8cf28013160c2c0858500d2001c0aa800919ee33c46778cf319f213940468780801316142c0858300d2001c0aa80091bee38046f786531bbd00262b585710b0a16042c18069000e05540308dd91be237ac32883bf085604ec3be87811c92117c26189b10b2a1664383860f1a92167c0e082951bda067c11282210012035c51640618ae216142c0858300d2001c0aa848300c2376c6f080910616001c6ed8de10ca215cc2b8800906d20a046ed80c7173e0f1c4e240918ca20a240e9880b0121018600385810b0a018403dcdf9014a3792030c00709ca1e043d285cb00c101a60858069022604a40a08147053611dc2c1858100f6072421780f3898a1b943b18e0a80f70a6c23b85831806381c0548c890992019c2608241050601ec079414782820a6c23b8581168e00040528dae828300e40548dcb027f00e405484770b0616040e78dc28253044c2c18585012a160c2c08da3023f0a6c23b842f168e384a089cda70b0616040898e39023b38640528e288227160c2c08d9101ff11ac1df87c70e0238b2034c5830b0201a4076cd1f1a0a349c68c8ceb11b2037a034c5830b0215c40348d1500eb339c68d8cff039219441df80ff0b32056c66287cf052a3a2c0768a2c80d3160c2c0846900d2338c0708ce880d301a42c18d011a1a160403a8d2080d311a42c185810ae207240348d07168e158414b829519960ad451640698392160c03483bf19a1044633c86148217160c2c28d790b0a05542c18581021633dc6788cf309e633e2085cd7f077e0e6c3c087a50986042c70085cb1bdd042e085829b0129042e4f38d8481eb194c67c405383ee1784138805281df008c548841715be0924351801b0d26178405d85bb04ed01fe0c7805700fd032e065838881d32fd40128c7881cb31440338bdc819f001c05b800104b2015c0678259046e079c0da87711e121e9c1b782f102ba30ba06dcbdf004a314a055cb17015502de003800104b2015c05b80cf8056055c07c857e816f02dc12c823704e6064462940b784b2015c2fe81010b02021c72480b7124200ac162828f05fe192c2148489015a060205bc259036a17f402b82bd061a04140808581046e09cc1b78103080a02dc06d8157019d02de05b806718b102de05b8bba815b126c05640db847211e405640cf8812062205bc02717d225045f640ab8d46133410c8112815311a430b409d81ce07240ea8e77016d02660128c58812f078c158407f89e217fc03f872a8117051c00a81f703f227fc19381a481030c040cf407f9d660a7c12940798046005401fc38f01ca05ca003c03f0252001a03ac48d1641002607182a700e9001e01f831701de00242be82af01022594757800706b605e41a081408013)) (q (ReplayFast.packedGroup 6 0x7e00181e68037000c0a540138026180c073830d0626065c00d820f011d006e0958919006d002e0288031003e05f40298c5d0016006c07e8b0d02720714001860301ce057c09d847716c1006e0288031024e007a005c00300a200c40298c5d003e180c073800b029a0e446488c8900b20ad41698c8f047e0b1c22a848900360e4c17084e304f6322a02cc05318ba007c0be814d01fa2c3409c829516d230a41e38477134a08d43c28c8f0cce153c2088c3e80a7049400f40518006001c01c810703923162026c003021900d6301804a8063000c63b814d18ea078463d401b80060c1c3a38b0d052a0ad4308867704ad002e00d814d0016321200dc01b0016325200dc01b0bfe161405980288017006c00581528037039c00d818f18ed00a600180be8037001c0808038801b09cc001c001006a0454014801b001a00c402780230376000c07380e50512030c6ec40038002000c027800d006200d408a8023005e234402c801a806b0004014800300360034018857b0362085c4cb81f903ee013c0118259004a014411d82a7009a08bc06980fd02aa120c25b830b018e238c4e18035120100a6000800d0052121c058800d0062008c014805f009e014c00d81bb06d5014e00381a7005a0004029800d090e017c78487a705e2006c0068031004606ec08140538002039c0a68391000e069c001801b001a00c401181bb005e1ff2001c0010006006c1618024800700340188023003606ec0298039009e000c24380b101b5000e00d80e300ba000c202809f00c7127408440038036003401880230376002400e80e504c63964001838f00da055458285c11bd5017e137800c80bb2344029801b001a00c402cc1bb0031014e00680310046006c0d8857b02ea085c0fb81f9048e014402987ab02c9014e08b8121009a1eda028c01b042e15ec006803104f22aac0cf404d85fa020200dc049009a007400d404d801a00040148487016205340038001010a0682014c0070002003401880230071009603d81f9015e07ea006c00d0001007608a801593ba00540be83d0802b04541218585102a1422006c00d002a1e0c08a40158092009400a801b9b0e166c6c0401583760036006804d0052009400a8bf51742016400d804f18f237646f58067014d00560268025002a2ddc00a800d009a009400e800d00b20134012801b00a2019c6134051809a00945de401d871e000c197808d034624d46fc8ae71bed005600a804d005200945a8806101a22d9a00ac00d00b2006c012804d01ca0aea006c04d005200940068bf91bda014415d8cf4801b0124012804d0052018406c859b17fe019c6f9804f00e2005401c800d00ba068c14a8d4f0fc2380a00ac049004a0134014805300c6102400a8009003a15f404b805f011500760128029009a0124029804f00e2018c1ff807900c210240358413003a1024004805f03ee05b40fc405f84260f440bb401d8772005416e81e300be019400e813305fa0bdc25989b302aa27ec21b83d70616256c08789e880f3018403c406387a63acc28683fd0a9a018a03cc0e500f901c66f1859b1bb901360248115137a265c026854d0826072a02cc01503bd014e0248ba30b362e9a026c1150b0a27741218053148e0f4416483448057067c0b0804c80530094014802b004e2e22015c07900350096003801b015600ac0128027880a064c1a380bd061a009c2ad84090446016421f843d00ca04dc1a1812f12e205c2013c34700d603240f44025814201240ce8007003600e404880a10b3600ac04480270fba00945f34027800e006c01c804f012202842cd802b01120024038838f0092024c05685a1004e27940dc8025053611b404d87eb022102b66d98db51b1e03745f340938c0a17dc4f2804a80e3166c0ae80711a3900ae0448007124200ac2028193061a2c5c189812b014a02ac1c785010036013c048859b014200e40548d5311da024a044c0070036013c048859b014200e402480888153363c05d8db4814b0d1c0f480e7015a198c16284808127357c05d8e368057001c00d804f0122166c0508039009200ac044cb4911da32a2015c0070142002400d804f0122166c01c802b0c0a17dc02589e511da02a4707402b871e02ac2808007009e028401580910b3602241c483e305be02e43538d35091e363a044c04901261444065808904d207e2049c4e3000e02ac0098049014200ac1c785010036013c048859b007203341ed809303fa02e40528db2819b02442cd80a100920b7c4c9819c8173357470780bb1c69029614580b880570e3c2d080570056055c2bf40a1800e006c01c80a111da335c003801b0156033401c80a111da02946d180d118b1028600380ab014a006c066804f000e00e41c7800901aa019c0388e0d00da028470c40d58012013c0038039071e3224643806d06de0cbc64640cd83760332052c007003606ec05580a5019b101404f855b00d6032630180bd01ce07440c58064814b001c00d81bb009e02945db8c0103220aec5df40a5800e006c0dd803911da304c003801b007206ec47680910192306c0528bc28193166c0dd8206818b1274161811a815702442cd8b93000e006c5b18007003606ec01c8b4f03062e42048c0ab0122001c00d8039009211ac2e0836f1b610246003801b0072013c0248da91b2a02446d840bb892a) (ReplayFast.packedGroup 5 0x2e6200ac001001a001c00a8005172100560c98313037624840148b17002a11e423981c2804300340038011034e05340028020805f007c04c8be4805b00ac0a6800d00b20dbc6c6402b801a001c0a68039001a001c0088dc2804f04040a68d95004e0404015800f1ab500ae080804d1a75009e01380bb029a04040448db8804f00d4080800b194d008600c802f009100760338ea5001a040402a8cde802f00c4730820107ce01142f4860d00d9004e00d800d8002015c009800d00b600740788d8700420d1c0c98005020a138c1838443162e00a40348d8308f211cc0d44013801a016c00e805701e2361c01083470326138c1838005002601ca002c027000a005a00ac033005607a2006c01d00b60054346838f007e0032015c32b0aa603c42fa8479005a012c01588110231016e00e805b1b0601ac291801d00ae03c46c3802100aa360202dc01d00ae05342fa8d7900b62e22039cd8300d309ec6c04029880a06341114009801200a2023c009008d017e004817a80670024019405b801201ea026c00900ed012600488d0807f002446a40358012016a015c0090769008601f801d0042007c03081bb01d1008600e802b0af20dd4010800c805b00242fa84790c4e134c1da402b806a00746c1802b005a013414a80591cee0f840c2804901f210143018193004a03f402582c300be0c5453781f100d2009a01ac1fd009200d402fc00903f207dc0ff844b0b9a170a024c01d01f208dc006402b8092015c10b81f903ee15ec05e802a80af00fc00e8d7c807f00740188e59003e1e9c1788cce802f00fc030400f80be002600082890012039c1438d7d000e35b466a8da70536003c6d280f917c6021402980730099003e07382871afa001c6b681011b52250466a40098bee039c02b800f0011005600a8007009e01f403f8dd9000e15f46c1857b1bba020400b8bf080ff01fc03e80070afa0efc00f815506a101fe03e80070afa360c0438dea80fb001c2be8d830af601fc03e80831be901f603f857b009e001c2be8d8300fa020c6ee407d80ae15b41df801f00fa3a4418d835080ff15ec03f804f000e15f46c18de31bf6007c784842b19f5002600485768007000c0674089800602da043c003036d021600181428103000c0d9407d800604d203dc00302bd01e6001813a808b000c02240438006010a038c003064901b6001827c80d7000c12d4067800607ba032c0030d0d017e02882988047064c1868313068e180c071838f0532248458b802303d204ac0b3818b01890106001804080bb000c0754059800606d2029c003025901461c78000806f000c043400d81ca0032018c003047d))) (q (q (ReplayFast.packedGroup 3 0xa8c0018e0a8033004401a80151752005e0068015002601d200ac01f1e121e9c04a40118002002406d801e80170004004c061000b00340038001000a004401c4005800210140068007001206ec012809f000a006401080490586018a004c0010026016400680070012008c002836f002a2d645d88017176500260008405004224840c9830d06262c5c09580a50002064c183834709c6009c035852300ca004c301802d001200540058cdb003a3362005c027001a001c0008011001600a469b898b1a6900a6016800d029a02a405d86a11b6d009e0068001013a111c0148013004e2e62014c00d000e000404e80050036) (ReplayFast.packedGroup 2 0x5c02e83990a0610840e38e4908ba390c1d380a3007a00ec17781ad091212fc292812301f6095415a8019016a01bc0294019800a29c402f8ab2802f0f040218005002a003400380c0802b0f0403c800d0036001400680070072018430e4011800a362c008800d002a01d400c801700a2003402c8047190a)) (q (ReplayFast.packedGroup 1 0xba002c0051b45000e0028b8f029a000c5cb8011067a01c2001c00d0016001c00180388027004c0158005001a001c00a80c1008200dc1e0800d002a) (ReplayFast.packedGroup 0 0x98001001a001c00180090072013c00888ed000a273c6998009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27690 : (runProg 6 (evenMask 217) (s27690,get4 s27690 0) p27690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h34 h37 h50 h51 h57 h69 h74 h77 h85 h89 h98 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s27690 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,Z5870,Z1114,Z1114⟩,⟨(R (R Z1998 u37 37) u55 55),Z7002,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7630,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z287,Z4568,Z287,Z287⟩,⟨(R u89 Z1290 89),Z6162,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2185 u74 74),Z7105,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3120⟩,⟨⟨(R Z537 u3 3),Z5036,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1456 96),Z6414,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R (R Z7259 u74 74) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3395⟩,⟨⟨(R Z904 u2 2),Z5576,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1653 96),(R (R Z6764 u13 13) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7418 u13 13) u77 77),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z5996,Z1134,Z1134⟩,⟨(R u48 Z2032 48),Z7034,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2993,(R (R Z7797 u37 37) u116 116),Z2993,Z2993⟩⟩,⟨⟨Z309,Z4665,Z309,Z309⟩,⟨(R Z1330 u25 25),(R Z6222 u74 74),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2224,Z7153,Z2224,Z2224⟩,Z3163⟩,⟨⟨Z564,Z5202,Z564,Z564⟩,⟨(R u32 Z1530 32),Z6596,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R (R Z7281 u74 74) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3454⟩,⟨⟨(R Z932 u81 81),Z5697,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1770,Z6811,Z1770,Z1770⟩,⟨Z2737,(R (R (R Z7467 u13 13) u37 37) u77 77),Z2737,Z2737⟩,Z3697⟩⟩,⟨⟨⟨Z173,Z4221,Z173,Z173⟩,⟨(R u85 Z1186 85),Z6048,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2073 112),(R Z7060 u37 37),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3035⟩,⟨⟨Z353,Z4758,Z353,Z353⟩,⟨(R u89 Z1388 89),(R (R Z6296 u13 13) u77 77),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2247 48),(R Z7179 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z695 u13 13),Z5369,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1573 32),(R Z6672 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),Z7313,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3508⟩,⟨⟨Z989,Z5765,Z989,Z989⟩,⟨(R u34 Z1822 34),(R Z6910 u74 74),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2781 u117 117),Z7499,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3769⟩⟩,⟨⟨⟨Z191,Z4385,Z191,Z191⟩,⟨(R u32 Z1219 32),(R (R Z6112 u13 13) u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2135,(R (R Z7081 u13 13) u77 77),Z2135,Z2135⟩,Z3082⟩,⟨⟨Z405,Z4875,Z405,Z405⟩,⟨(R u32 Z1418 32),(R (R Z6346 u13 13) u77 77),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2287 112),(R Z7202 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3327⟩,⟨⟨(R Z772 u77 77),Z5405,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1606 96),(R Z6731 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2484 112),(R Z7385 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3574⟩,⟨⟨Z1027,Z5816,Z1027,Z1027⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R (R Z6938 u13 13) u37 37) u77 77),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7603,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1120 u21 21),Z5954,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u119 Z2006 119),Z7007,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2959,(R Z7773 u37 37),Z2959,Z2959⟩⟩,⟨⟨Z293,Z4593,Z293,Z293⟩,⟨(R u89 Z1299 89),(R (R (R Z6174 u13 13) u74 74) u77 77),(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2189,(R Z7139 u116 116),Z2189,Z2189⟩,(R Z3131 u57 57)⟩,⟨⟨Z542,Z5056,Z542,Z542⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),(R Z6426 u116 116),(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨(R u48 Z2364 48),(R Z7264 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3418⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5597,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),(R (R Z6780 u13 13) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2616 113),(R (R (R Z7453 u13 13) u37 37) u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1147,(R Z6008 u116 116),Z1147,Z1147⟩,⟨(R u48 Z2041 48),(R Z7044 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2997,(R (R Z7805 u37 37) u116 116),Z2997,Z2997⟩⟩,⟨⟨Z316,Z4693,Z316,Z316⟩,⟨(R u89 Z1337 89),(R (R Z6236 u13 13) u77 77),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2230,(R Z7158 u116 116),Z2230,Z2230⟩,Z3189⟩,⟨⟨Z588,Z5274,Z588,Z588⟩,⟨(R u32 Z1534 32),(R (R Z6608 u37 37) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),(R (R Z7293 u13 13) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3465⟩,⟨⟨Z941,Z5707,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6848 u37 37),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2748,(R (R Z7473 u13 13) u77 77),Z2748,Z2748⟩,Z3706⟩⟩,⟨⟨⟨Z177,Z4277,Z177,Z177⟩,⟨(R u119 (R u85 Z1190 85) 119),Z6075,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2084,Z7065,Z2084,Z2084⟩,Z3047⟩,⟨⟨Z359,Z4796,Z359,Z359⟩,⟨Z1395,(R (R Z6316 u13 13) u77 77),Z1395,Z1395⟩,⟨(R u48 Z2259 48),(R Z7185 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z721 u77 77),Z5379,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1578 32),Z6712,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),Z7325,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3527⟩,⟨⟨Z993,Z5775,Z993,Z993⟩,⟨Z1843,(R Z6915 u74 74),Z1843,Z1843⟩,⟨(R Z2785 u117 117),(R Z7539 u37 37),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3793⟩⟩,⟨⟨⟨(R (R (R Z218 u13 13) u21 21) u37 37),Z4433,(R (R (R Z218 u13 13) u21 21) u37 37),(R (R (R Z218 u13 13) u21 21) u37 37)⟩,⟨(R u96 Z1235 96),Z6134,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u34 Z2144 34),Z7088,(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R Z3100 u116 116)⟩,⟨⟨Z471,Z4903,Z471,Z471⟩,⟨(R u32 Z1425 32),Z6366,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2327,(R (R Z7209 u74 74) u116 116),Z2327,Z2327⟩,Z3335⟩,⟨⟨Z777,Z5416,Z777,Z777⟩,⟨(R u32 Z1636 32),Z6739,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7402 u13 13) u77 77),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3591⟩,⟨⟨(R Z1038 u116 116),Z5839,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1948 u37 37),(R (R Z6943 u13 13) u77 77),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2865 u55 55),(R Z7610 u37 37),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3881,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1125 85),(R Z5962 u74 74),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2016,(R Z7014 u37 37),Z2016,Z2016⟩,⟨(R (R Z2968 u50 50) u57 57),Z7779,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4613,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z6184 u74 74),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2205,Z7144,Z2205,Z2205⟩,Z3144⟩,⟨⟨Z548,Z5092,Z548,Z548⟩,⟨(R u85 Z1501 85),Z6440,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2378 112),(R (R Z7269 u37 37) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3428⟩,⟨⟨Z923,Z5652,Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6787 u13 13) u77 77) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z7458 u13 13) u77 77),Z2647,Z2647⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,⟨(R (R Z1171 u21 21) u55 55),Z6024,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u48 Z2050 48),(R Z7048 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R Z7820 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z335,Z4709,Z335,Z335⟩,⟨Z1348,(R Z6264 u37 37),Z1348,Z1348⟩,⟨Z2236,Z7165,Z2236,Z2236⟩,Z3208⟩,⟨⟨Z600,Z5330,Z600,Z600⟩,⟨(R u96 Z1548 96),(R Z6628 u37 37),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),(R (R Z7300 u13 13) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3493⟩,⟨⟨Z967,Z5745,Z967,Z967⟩,⟨Z1812,(R Z6869 u116 116),Z1812,Z1812⟩,⟨(R Z2755 u50 50),(R (R (R Z7478 u13 13) u77 77) u116 116),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3759⟩⟩,⟨⟨⟨Z183,Z4317,Z183,Z183⟩,⟨(R u32 Z1203 32),Z6084,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7069 u13 13) u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3054⟩,⟨⟨Z378,Z4831,Z378,Z378⟩,⟨(R u89 Z1400 89),(R (R Z6324 u13 13) u77 77),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z7193 u13 13) u74 74) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3317⟩,⟨⟨Z742,Z5389,Z742,Z742⟩,⟨(R u32 Z1582 32),Z6718,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2476 112),(R Z7362 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3539⟩,⟨⟨Z1010,Z5784,Z1010,Z1010⟩,⟨(R Z1866 u98 98),Z6925,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u119 Z2823 119),(R Z7546 u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3810⟩⟩,⟨⟨⟨Z256,Z4488,Z256,Z256⟩,⟨(R u96 Z1242 96),Z6143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u34 Z2153 34),Z7093,(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3105⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4956,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z6374,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2338,(R Z7220 u74 74),Z2338,Z2338⟩,Z3352⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5480,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z6745,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2512 113),(R (R Z7406 u13 13) u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩,⟨⟨(R u85 Z1070 85),Z5852,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1959,Z6962,Z1959,Z1959⟩,⟨(R u113 Z2921 113),Z7616,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3973,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 Z1129 85),Z5974,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u119 Z2020 119),Z7020,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2985,(R Z7784 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z302,Z4629,Z302,Z302⟩,⟨Z1325,(R (R Z6210 u74 74) u116 116),Z1325,Z1325⟩,⟨Z2217,(R Z7149 u37 37),Z2217,Z2217⟩,(R Z3155 u117 117)⟩,⟨⟨Z560,Z5164,Z560,Z560⟩,⟨(R u32 Z1520 32),(R Z6580 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),(R Z7275 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3436⟩,⟨⟨Z927,Z5671,Z927,Z927⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R Z6792 u13 13) u77 77),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R (R Z7462 u13 13) u37 37) u77 77) u116 116),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3675⟩⟩,⟨⟨⟨Z161,Z4173,Z161,Z161⟩,⟨(R u85 Z1177 85),Z6040,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2065 112),(R (R Z7053 u13 13) u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7840 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z348 u69 69),Z4725,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1380,(R Z6272 u116 116),Z1380,Z1380⟩,⟨Z2240,Z7172,Z2240,Z2240⟩,(R Z3236 u55 55)⟩,⟨⟨Z616,Z5359,Z616,Z616⟩,⟨(R u96 Z1558 96),Z6652,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),(R (R Z7305 u13 13) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500⟩,⟨⟨(R Z984 u81 81),Z5752,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,(R Z6901 u74 74),Z1818,Z1818⟩,⟨Z2773,(R (R Z7488 u13 13) u77 77),Z2773,Z2773⟩,Z3763⟩⟩,⟨⟨⟨Z187,Z4349,Z187,Z187⟩,⟨(R u32 Z1212 32),(R Z6102 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2122,(R (R (R Z7076 u13 13) u77 77) u116 116),Z2122,Z2122⟩,Z3061⟩,⟨⟨Z392,Z4861,Z392,Z392⟩,⟨Z1406,(R (R Z6332 u13 13) u77 77),Z1406,Z1406⟩,⟨(R u112 Z2280 112),(R (R (R Z7197 u13 13) u74 74) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨(R Z748 u13 13),Z5395,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1602 96),(R Z6725 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2480 112),(R Z7374 u37 37),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3564⟩,⟨⟨Z1017,Z5788,Z1017,Z1017⟩,⟨(R (R Z1870 u98 98) u116 116),Z6930,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u119 Z2833 119),Z7598,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3827⟩⟩,⟨⟨⟨Z263,Z4512,Z263,Z263⟩,⟨(R u89 Z1281 89),Z6150,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2165,Z7100,Z2165,Z2165⟩,Z3113⟩,⟨⟨Z519,Z5014,Z519,Z519⟩,⟨(R u96 Z1446 96),Z6382,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2345 u77 77),(R Z7225 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3368⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5529,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),(R Z6755 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2553 113),(R (R Z7414 u13 13) u77 77),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5865,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1973 u98 98),Z6966,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2930 113),(R Z7621 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3863,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z1116 u21 21),Z5871,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z7003 u116 116),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7632,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z288,Z4569,Z288,Z288⟩,⟨(R u89 Z1292 89),Z6166,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z7106,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3125⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5046,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z6416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2359 48),(R Z7260 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3397⟩,⟨⟨(R Z905 u50 50),Z5581,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1654 96),(R Z6771 u37 37),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7420 u13 13) u77 77),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4017,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,(R Z5998 u37 37),Z1138,Z1138⟩,⟨(R u48 Z2035 48),(R Z7037 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2994,(R Z7798 u37 37),Z2994,Z2994⟩⟩,⟨⟨Z310,Z4669,Z310,Z310⟩,⟨(R Z1331 u25 25),(R Z6224 u74 74),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2226,Z7155,Z2226,Z2226⟩,Z3165⟩,⟨⟨Z565,Z5205,Z565,Z565⟩,⟨(R u32 Z1531 32),Z6600,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),(R (R Z7282 u74 74) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3455⟩,⟨⟨(R Z933 u81 81),Z5702,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6813,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2742,(R (R (R Z7468 u13 13) u77 77) u116 116),Z2742,Z2742⟩,Z3699⟩⟩,⟨⟨⟨Z174,Z4225,Z174,Z174⟩,⟨(R u119 (R u85 Z1187 85) 119),Z6066,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2074 112),Z7061,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3041⟩,⟨⟨Z354,Z4776,Z354,Z354⟩,⟨(R u89 Z1389 89),(R (R Z6298 u13 13) u77 77),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2248 48),(R (R Z7180 u37 37) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z697,Z5370,Z697,Z697⟩,⟨(R u32 Z1575 32),Z6684,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R Z7314 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3510⟩,⟨⟨Z990,Z5768,Z990,Z990⟩,⟨Z1828,(R (R Z6911 u74 74) u116 116),Z1828,Z1828⟩,⟨(R Z2782 u117 117),(R Z7531 u37 37),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3771⟩⟩,⟨⟨⟨Z192,Z4389,Z192,Z192⟩,⟨(R u32 Z1221 32),Z6114,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,Z7082,Z2136,Z2136⟩,Z3088⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4883,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1419 32),(R (R Z6348 u13 13) u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R Z7206 u74 74),Z2295,Z2295⟩,Z3328⟩,⟨⟨(R Z773 u77 77),Z5413,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1607 96),(R (R Z6733 u13 13) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2485 112),(R Z7386 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3575⟩,⟨⟨Z1029,Z5832,Z1029,Z1029⟩,⟨Z1924,(R (R Z6939 u13 13) u77 77),Z1924,Z1924⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7604,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3870,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,Z5956,Z1121,Z1121⟩,⟨Z2007,(R (R Z7010 u37 37) u116 116),Z2007,Z2007⟩,⟨Z2962,(R Z7774 u37 37),Z2962,Z2962⟩⟩,⟨⟨(R Z294 u69 69),Z4601,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R (R (R Z6176 u13 13) u74 74) u77 77),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2197,Z7140,Z2197,Z2197⟩,Z3135⟩,⟨⟨Z544,Z5078,Z544,Z544⟩,⟨(R (R Z1489 u13 13) u25 25),(R Z6428 u116 116),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2375 112),(R (R Z7265 u37 37) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3420⟩,⟨⟨Z920,Z5624,Z920,Z920⟩,⟨(R u96 Z1658 96),(R (R Z6784 u13 13) u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),(R (R Z7454 u13 13) u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4033,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z6010,Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R (R Z7045 u37 37) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2998,(R (R Z7806 u37 37) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z320,Z4697,Z320,Z320⟩,⟨(R u89 Z1338 89),Z6240,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2231,(R Z7160 u116 116),Z2231,Z2231⟩,Z3205⟩,⟨⟨Z590,Z5292,Z590,Z590⟩,⟨(R u32 Z1535 32),(R Z6612 u37 37),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R (R Z7294 u13 13) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3488⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5711,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1796,(R Z6856 u37 37),Z1796,Z1796⟩,⟨Z2749,(R (R (R Z7474 u13 13) u77 77) u116 116),Z2749,Z2749⟩,Z3721⟩⟩,⟨⟨⟨Z178,Z4285,Z178,Z178⟩,⟨(R u119 Z1192 119),Z6076,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7066,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3049⟩,⟨⟨Z366,Z4797,Z366,Z366⟩,⟨(R u89 Z1397 89),(R (R (R Z6318 u13 13) u37 37) u77 77),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2260 48),(R Z7186 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z723 u74 74),Z5380,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1579 32),(R Z6714 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),(R Z7326 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3528⟩,⟨⟨Z996,Z5776,Z996,Z996⟩,⟨Z1851,(R (R Z6917 u13 13) u77 77),Z1851,Z1851⟩,⟨(R u119 Z2819 119),(R (R Z7540 u37 37) u116 116),(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3794⟩⟩,⟨⟨⟨Z247,Z4441,Z247,Z247⟩,⟨(R u96 Z1236 96),(R Z6137 u37 37),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u34 Z2145 34),(R Z7089 u116 116),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3101⟩,⟨⟨Z472,Z4904,Z472,Z472⟩,⟨(R u32 Z1426 32),Z6368,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2332,(R Z7212 u74 74),Z2332,Z2332⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5417,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6740 u37 37),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2506 113),(R (R (R Z7403 u13 13) u37 37) u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨(R Z1039 u116 116),Z5840,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1953,(R (R Z6944 u13 13) u77 77),Z1953,Z1953⟩,⟨Z2866,(R Z7612 u116 116),Z2866,Z2866⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1126 85),(R Z5964 u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u119 Z2017 119),(R Z7016 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7780,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4617,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R Z6200 u74 74),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2206,(R Z7145 u37 37),Z2206,Z2206⟩,Z3147⟩,⟨⟨Z557,Z5137,Z557,Z557⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6444,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2385 112),(R (R Z7270 u37 37) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3430⟩,⟨⟨Z924,Z5665,Z924,Z924⟩,⟨(R u34 Z1723 34),(R (R Z6788 u13 13) u77 77),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2648,(R (R Z7459 u13 13) u77 77),Z2648,Z2648⟩,Z3658⟩⟩,⟨⟨⟨Z158,Z4153,Z158,Z158⟩,⟨(R (R Z1172 u21 21) u55 55),Z6028,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2058 112),(R Z7050 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,Z7824,Z3009,Z3009⟩⟩,⟨⟨Z336,Z4713,Z336,Z336⟩,⟨(R Z1359 u74 74),Z6267,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2237,Z7166,Z2237,Z2237⟩,Z3210⟩,⟨⟨Z611,Z5336,Z611,Z611⟩,⟨(R u96 Z1549 96),(R Z6632 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7301 u13 13) u77 77) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3495⟩,⟨⟨Z968,Z5746,Z968,Z968⟩,⟨Z1814,(R Z6871 u116 116),Z1814,Z1814⟩,⟨(R Z2756 u50 50),(R (R Z7480 u13 13) u77 77),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3760⟩⟩,⟨⟨⟨Z184,Z4329,Z184,Z184⟩,⟨(R u32 Z1206 32),Z6089,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R (R Z7073 u13 13) u77 77),Z2110,Z2110⟩,Z3055⟩,⟨⟨Z379,Z4839,Z379,Z379⟩,⟨(R u89 Z1401 89),(R (R (R Z6326 u13 13) u77 77) u116 116),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z7194 u13 13) u37 37) u74 74) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3318⟩,⟨⟨Z743,Z5391,Z743,Z743⟩,⟨(R u96 Z1599 96),Z6722,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2477 112),Z7365,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3540⟩,⟨⟨Z1011,Z5785,Z1011,Z1011⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6926 u116 116),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u119 Z2830 119),Z7549,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3813⟩⟩,⟨⟨⟨Z257,Z4493,Z257,Z257⟩,⟨(R u96 Z1244 96),(R Z6146 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u34 Z2154 34),Z7094,(R u34 Z2154 34),(R u34 Z2154 34)⟩,Z3107⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4992,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z6376,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R (R Z7221 u74 74) u116 116),Z2342,Z2342⟩,Z3355⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5505,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),(R (R (R Z6749 u13 13) u74 74) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2513 113),(R (R Z7408 u13 13) u77 77),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5857,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1960,(R Z6963 u37 37),Z1960,Z1960⟩,⟨(R u113 Z2924 113),Z7617,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1130 85),Z5978,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u119 Z2022 119),(R Z7025 u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2988,(R Z7785 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z303,Z4649,Z303,Z303⟩,⟨Z1327,(R (R Z6212 u74 74) u116 116),Z1327,Z1327⟩,⟨Z2218,(R Z7150 u37 37),Z2218,Z2218⟩,(R Z3156 u117 117)⟩,⟨⟨Z561,Z5189,Z561,Z561⟩,⟨(R u32 Z1521 32),Z6584,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R Z7276 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3437⟩,⟨⟨Z929,Z5679,Z929,Z929⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z6798 u37 37),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2686 49),(R (R (R Z7463 u13 13) u37 37) u77 77),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4181,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R (R Z6042 u13 13) u77 77),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2067 112),Z7054,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z349 u69 69),Z4732,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1381 u25 25),Z6276,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2241,(R (R (R Z7173 u13 13) u74 74) u77 77),Z2241,Z2241⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z617 u74 74),Z5360,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),(R Z6656 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),(R (R Z7306 u13 13) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3503⟩,⟨⟨(R Z985 u81 81),Z5760,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u34 Z1819 34),(R (R (R Z6902 u13 13) u74 74) u77 77),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2776,Z7492,Z2776,Z2776⟩,Z3764⟩⟩,⟨⟨⟨Z188,Z4353,Z188,Z188⟩,⟨(R u32 Z1215 32),(R Z6104 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2131,(R (R Z7077 u13 13) u77 77),Z2131,Z2131⟩,Z3075⟩,⟨⟨Z400,Z4862,Z400,Z400⟩,⟨Z1411,(R (R Z6338 u13 13) u77 77),Z1411,Z1411⟩,⟨(R u112 Z2281 112),(R (R (R Z7199 u13 13) u74 74) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3323⟩,⟨⟨Z749,Z5397,Z749,Z749⟩,⟨(R u96 Z1603 96),Z6726,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2481 112),(R Z7376 u37 37),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3566⟩,⟨⟨Z1018,Z5801,Z1018,Z1018⟩,⟨Z1899,(R (R Z6932 u13 13) u77 77),Z1899,Z1899⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7599 u116 116),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3828⟩⟩,⟨⟨⟨Z267,Z4525,Z267,Z267⟩,⟨(R u89 Z1283 89),Z6151,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2168,(R Z7101 u116 116),Z2168,Z2168⟩,Z3114⟩,⟨⟨Z522,Z5017,Z522,Z522⟩,⟨(R u96 Z1450 96),Z6392,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2346 u77 77),(R Z7226 u74 74),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5547,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1650 96),(R (R Z6756 u37 37) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2555 113),(R (R (R Z7415 u13 13) u37 37) u77 77),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5866,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1975 u98 98),Z6968,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2933 113),(R Z7622 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u21 21),Z5872,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z2002 u55 55),Z7004,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2946,(R Z7769 u37 37),Z2946,Z2946⟩⟩,⟨⟨Z289,Z4573,Z289,Z289⟩,⟨(R u89 Z1293 89),(R Z6170 u74 74),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7137 u37 37),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,(R Z3126 u57 57)⟩,⟨⟨Z539,Z5053,Z539,Z539⟩,⟨(R u96 Z1458 96),(R Z6420 u37 37),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2361 48),(R Z7262 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3399⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5585,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),(R Z6773 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7421 u13 13) u77 77),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z6002,Z1139,Z1139⟩,⟨(R u48 Z2038 48),(R Z7039 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2995,(R Z7800 u37 37),Z2995,Z2995⟩⟩,⟨⟨Z314,Z4673,Z314,Z314⟩,⟨Z1333,(R Z6228 u74 74),Z1333,Z1333⟩,⟨Z2228,Z7156,Z2228,Z2228⟩,Z3181⟩,⟨⟨Z567,Z5240,Z567,Z567⟩,⟨(R u32 Z1532 32),(R Z6602 u37 37),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),(R Z7284 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3460⟩,⟨⟨(R Z934 u81 81),Z5704,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6815,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2743,(R (R Z7469 u13 13) u77 77),Z2743,Z2743⟩,Z3703⟩⟩,⟨⟨⟨Z175,Z4229,Z175,Z175⟩,⟨(R u85 Z1188 85),Z6073,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2076 112),(R Z7062 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3044⟩,⟨⟨Z356,Z4778,Z356,Z356⟩,⟨(R u89 Z1390 89),(R (R Z6300 u13 13) u77 77),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2253 48),(R Z7181 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5374,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1576 32),Z6704,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),Z7323,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514⟩,⟨⟨Z991,Z5771,Z991,Z991⟩,⟨(R u34 Z1830 34),(R Z6912 u74 74),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R Z2783 u117 117),Z7532,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3773⟩⟩,⟨⟨⟨Z193,Z4397,Z193,Z193⟩,⟨(R u96 Z1229 96),Z6118,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u34 Z2138 34),Z7086,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3094⟩,⟨⟨(R u65 Z447 65),Z4900,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1420 32),Z6350,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R Z7207 u37 37) u74 74),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3331⟩,⟨⟨(R Z774 u77 77),Z5414,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1608 96),Z6734,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2487 112),(R Z7387 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3577⟩,⟨⟨Z1036,Z5834,Z1036,Z1036⟩,⟨(R u34 Z1941 34),(R (R (R Z6940 u13 13) u77 77) u116 116),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2840,(R (R Z7606 u37 37) u116 116),Z2840,Z2840⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1122 85),Z5958,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u119 Z2009 119),(R Z7011 u37 37),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2965,(R Z7776 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z295 u69 69),Z4605,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z6178 u74 74),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2203,Z7142,Z2203,Z2203⟩,Z3138⟩,⟨⟨Z545,Z5083,Z545,Z545⟩,⟨(R u89 (R u85 Z1497 85) 89),Z6430,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2376 112),(R (R (R Z7266 u37 37) u74 74) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3424⟩,⟨⟨Z921,Z5634,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6785 u13 13) u37 37) u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R (R (R Z7455 u13 13) u77 77) u116 116),Z2645,Z2645⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u21 21),Z6012,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2047 48),(R Z7046 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R Z7815 u37 37),Z2999,Z2999⟩⟩,⟨⟨Z332,Z4701,Z332,Z332⟩,⟨(R u89 Z1340 89),Z6244,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2232,(R Z7161 u116 116),Z2232,Z2232⟩,Z3206⟩,⟨⟨Z591,Z5309,Z591,Z591⟩,⟨(R u96 Z1546 96),(R Z6620 u37 37),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),(R (R Z7298 u13 13) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3489⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5713,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1798,(R (R Z6857 u37 37) u116 116),Z1798,Z1798⟩,⟨Z2750,(R (R (R Z7476 u13 13) u77 77) u116 116),Z2750,Z2750⟩,Z3733⟩⟩,⟨⟨⟨Z181,Z4293,Z181,Z181⟩,⟨(R u119 Z1193 119),(R Z6078 u116 116),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7067,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3051⟩,⟨⟨Z374,Z4803,Z374,Z374⟩,⟨(R u89 Z1398 89),(R (R (R Z6320 u13 13) u37 37) u77 77),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z7188 u13 13) u74 74) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z724,Z5381,Z724,Z724⟩,⟨(R u32 Z1580 32),Z6715,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),Z7330,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3536⟩,⟨⟨Z999,Z5777,Z999,Z999⟩,⟨Z1853,Z6919,Z1853,Z1853⟩,⟨(R u119 Z2820 119),(R Z7544 u37 37),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3799⟩⟩,⟨⟨⟨Z249,Z4449,Z249,Z249⟩,⟨(R u96 Z1238 96),(R Z6139 u37 37),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,Z7090,Z2146,Z2146⟩,(R Z3103 u116 116)⟩,⟨⟨Z475,Z4911,Z475,Z475⟩,⟨(R u32 Z1430 32),(R Z6370 u37 37),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2333,(R Z7213 u74 74),Z2333,Z2333⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5453,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),(R Z6742 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2508 113),(R (R Z7404 u13 13) u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨(R Z1040 u116 116),Z5841,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1954,(R (R Z6945 u13 13) u77 77),Z1954,Z1954⟩,⟨(R u119 Z2876 119),Z7613,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1127 85),Z5968,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2018,Z7017,Z2018,Z2018⟩,⟨(R (R Z2971 u50 50) u57 57),Z7781,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z299,Z4620,Z299,Z299⟩,⟨Z1307,(R (R Z6202 u37 37) u74 74),Z1307,Z1307⟩,⟨Z2209,(R (R Z7146 u37 37) u116 116),Z2209,Z2209⟩,(R Z3152 u117 117)⟩,⟨⟨Z558,Z5148,Z558,Z558⟩,⟨(R u85 Z1507 85),Z6448,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2386 112),(R (R Z7272 u74 74) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3433⟩,⟨⟨Z925,Z5668,Z925,Z925⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R Z6790 u13 13) u77 77),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7460 u13 13) u77 77),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3660⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z6034 u74 74),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u112 Z2061 112),(R Z7051 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,Z7825,Z3018,Z3018⟩⟩,⟨⟨Z346,Z4720,Z346,Z346⟩,⟨Z1360,Z6268,Z1360,Z1360⟩,⟨Z2238,Z7170,Z2238,Z2238⟩,Z3211⟩,⟨⟨(R Z612 u74 74),Z5337,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1556 96),Z6644,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R (R Z7302 u13 13) u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3496⟩,⟨⟨Z972,Z5747,Z972,Z972⟩,⟨Z1815,(R (R Z6886 u13 13) u77 77),Z1815,Z1815⟩,⟨(R Z2757 u50 50),(R (R Z7481 u13 13) u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3761⟩⟩,⟨⟨⟨Z185,Z4333,Z185,Z185⟩,⟨(R u32 Z1209 32),Z6090,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2113,(R (R (R Z7074 u13 13) u37 37) u77 77),Z2113,Z2113⟩,Z3056⟩,⟨⟨Z380,Z4848,Z380,Z380⟩,⟨(R u89 Z1402 89),(R (R (R Z6328 u13 13) u77 77) u116 116),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7195 u13 13) u74 74) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3319⟩,⟨⟨(R Z745 u13 13),Z5393,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1600 96),(R Z6723 u37 37),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2478 112),Z7368,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3542⟩,⟨⟨Z1014,Z5786,Z1014,Z1014⟩,⟨(R (R Z1868 u98 98) u116 116),Z6927,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u119 Z2831 119),Z7550,(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3823⟩⟩,⟨⟨⟨Z261,Z4501,Z261,Z261⟩,⟨(R u96 Z1245 96),(R Z6148 u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2155,Z7098,Z2155,Z2155⟩,Z3108⟩,⟨⟨Z512,Z5001,Z512,Z512⟩,⟨(R u96 Z1444 96),(R Z6378 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2343 u77 77),(R Z7222 u74 74),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3357⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5508,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6750 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2518 113),(R (R Z7409 u13 13) u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5859,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1971 u98 98),Z6964,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2927 113),(R Z7618 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3989,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1131 85),Z5980,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2025,Z7028,Z2025,Z2025⟩,⟨Z2991,Z7789,Z2991,Z2991⟩⟩,⟨⟨Z304,Z4653,Z304,Z304⟩,⟨(R Z1328 u25 25),(R Z6214 u74 74),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2219,(R Z7151 u37 37),Z2219,Z2219⟩,(R Z3157 u117 117)⟩,⟨⟨Z562,Z5192,Z562,Z562⟩,⟨(R u32 Z1522 32),Z6590,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),(R (R Z7278 u74 74) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3451⟩,⟨⟨(R Z930 u81 81),Z5687,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6799,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2734,(R (R (R Z7465 u13 13) u37 37) u77 77),Z2734,Z2734⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4197,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u119 Z1181 119),(R (R Z6044 u13 13) u77 77),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2070 112),Z7055,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3031⟩,⟨⟨(R Z350 u69 69),Z4733,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1382 u25 25),Z6288,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2242,(R Z7174 u74 74),Z2242,Z2242⟩,Z3260⟩,⟨⟨Z671,Z5362,Z671,Z671⟩,⟨(R u96 Z1560 96),(R Z6664 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2435 112),Z7307,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3505⟩,⟨⟨(R Z986 u81 81),Z5762,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u34 Z1820 34),(R Z6904 u74 74),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2779,(R Z7493 u37 37),Z2779,Z2779⟩,Z3765⟩⟩,⟨⟨⟨Z189,Z4357,Z189,Z189⟩,⟨(R u32 Z1216 32),Z6106,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2133,(R (R Z7079 u13 13) u77 77),Z2133,Z2133⟩,Z3077⟩,⟨⟨Z403,Z4865,Z403,Z403⟩,⟨Z1413,(R (R Z6342 u13 13) u77 77),Z1413,Z1413⟩,⟨(R u112 Z2285 112),(R (R (R Z7200 u13 13) u74 74) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3325⟩,⟨⟨Z768,Z5400,Z768,Z768⟩,⟨(R u96 Z1604 96),Z6728,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2482 112),Z7378,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3569⟩,⟨⟨Z1021,Z5813,Z1021,Z1021⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6933 u13 13) u77 77),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7600,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3829⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4533,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u89 Z1286 89),Z6158,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2183 u98 98),Z7102,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3115⟩,⟨⟨Z531,Z5020,Z531,Z531⟩,⟨(R u96 Z1451 96),Z6396,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2347 u77 77),(R (R Z7257 u37 37) u74 74),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5548,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1651 96),(R (R Z6758 u74 74) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),(R (R Z7416 u13 13) u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩,⟨⟨Z1095,Z5868,Z1095,Z1095⟩,⟨(R Z1976 u98 98),Z6969,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7624,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1119 u21 21),(R (R Z5895 u13 13) u77 77),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2004,Z7006,Z2004,Z2004⟩,⟨Z2958,(R (R Z7770 u37 37) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z292,Z4577,Z292,Z292⟩,⟨(R u89 Z1296 89),(R Z6172 u74 74),(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z7138,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,(R Z3130 u57 57)⟩,⟨⟨Z541,Z5055,Z541,Z541⟩,⟨Z1466,Z6424,Z1466,Z1466⟩,⟨(R u48 Z2362 48),(R Z7263 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3417⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5591,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),(R (R Z6779 u13 13) u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),(R (R Z7422 u13 13) u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R Z6006 u116 116),Z1140,Z1140⟩,⟨(R u48 Z2039 48),(R Z7040 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2996,(R Z7801 u37 37),Z2996,Z2996⟩⟩,⟨⟨Z315,Z4681,Z315,Z315⟩,⟨(R u89 Z1335 89),(R (R Z6234 u13 13) u77 77),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2229,Z7157,Z2229,Z2229⟩,Z3184⟩,⟨⟨Z573,Z5257,Z573,Z573⟩,⟨(R u32 Z1533 32),(R (R Z6606 u37 37) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2408 48),(R Z7290 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3462⟩,⟨⟨Z936,Z5706,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6817,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2744,(R (R Z7471 u13 13) u77 77),Z2744,Z2744⟩,Z3704⟩⟩,⟨⟨⟨Z176,Z4233,Z176,Z176⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6074,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2083,Z7063,Z2083,Z2083⟩,Z3046⟩,⟨⟨Z357,Z4793,Z357,Z357⟩,⟨Z1394,(R (R Z6314 u13 13) u77 77),Z1394,Z1394⟩,⟨(R u48 Z2254 48),(R (R Z7182 u74 74) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5376,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1577 32),Z6708,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7324 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩,⟨⟨Z992,Z5774,Z992,Z992⟩,⟨(R u34 Z1834 34),(R Z6914 u74 74),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2784 u117 117),Z7537,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4401,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1232 96),Z6119,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u34 Z2141 34),(R Z7087 u37 37),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R Z3099 u116 116)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4902,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1424 32),Z6352,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2326,(R Z7208 u74 74),Z2326,Z2326⟩,Z3333⟩,⟨⟨Z775,Z5415,Z775,Z775⟩,⟨(R u32 Z1629 32),Z6735,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2501 49),(R (R Z7398 u13 13) u77 77),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3589⟩,⟨⟨(R Z1037 u116 116),Z5837,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u34 Z1943 34),(R (R Z6941 u13 13) u77 77),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2864 u55 55),(R Z7607 u37 37),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1124 85),Z5960,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u119 Z2015 119),(R Z7013 u37 37),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7777,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4609,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z6182 u74 74),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2204,Z7143,Z2204,Z2204⟩,Z3141⟩,⟨⟨Z547,Z5085,Z547,Z547⟩,⟨(R u89 Z1499 89),Z6432,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2377 112),(R (R Z7267 u37 37) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3427⟩,⟨⟨Z922,Z5649,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6786 u13 13) u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2646,(R (R Z7456 u13 13) u77 77),Z2646,Z2646⟩,Z3651⟩⟩,⟨⟨⟨Z139,Z4093,Z139,Z139⟩,⟨(R (R Z1170 u21 21) u55 55),Z6020,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u48 Z2048 48),(R (R Z7047 u74 74) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R Z7818 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z333,Z4705,Z333,Z333⟩,⟨(R u89 Z1342 89),Z6260,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2235,Z7164,Z2235,Z2235⟩,Z3207⟩,⟨⟨Z599,Z5312,Z599,Z599⟩,⟨(R u96 Z1547 96),(R Z6624 u37 37),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7299 u13 13) u37 37) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3491⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5714,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1810,(R Z6863 u116 116),Z1810,Z1810⟩,⟨Z2754,(R (R (R Z7477 u13 13) u77 77) u116 116),Z2754,Z2754⟩,Z3756⟩⟩,⟨⟨⟨Z182,Z4301,Z182,Z182⟩,⟨Z1201,(R Z6080 u116 116),Z1201,Z1201⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7068 u13 13) u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3052⟩,⟨⟨Z377,Z4828,Z377,Z377⟩,⟨(R u89 Z1399 89),(R (R Z6322 u13 13) u77 77),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2269 112),(R (R (R Z7189 u13 13) u74 74) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z741,Z5387,Z741,Z741⟩,⟨(R u32 Z1581 32),(R (R Z6716 u13 13) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2475 112),Z7331,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3538⟩,⟨⟨Z1005,Z5778,Z1005,Z1005⟩,⟨(R (R Z1865 u98 98) u116 116),Z6923,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u119 Z2822 119),(R Z7545 u37 37),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3800⟩⟩,⟨⟨⟨Z251,Z4485,Z251,Z251⟩,⟨(R u96 Z1241 96),Z6142,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u34 Z2150 34),Z7092,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R Z3104 u116 116)⟩,⟨⟨Z478,Z4927,Z478,Z478⟩,⟨(R u32 Z1431 32),(R Z6372 u37 37),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2335,(R Z7218 u74 74),Z2335,Z2335⟩,Z3351⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5464,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z6743,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2509 113),(R (R (R Z7405 u13 13) u77 77) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨(R Z1041 u116 116),Z5849,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1958,Z6954,Z1958,Z1958⟩,⟨(R Z2892 u116 116),Z7615,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1128 85),(R (R Z5970 u13 13) u77 77),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u119 Z2019 119),Z7019,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2983,(R Z7782 u116 116),Z2983,Z2983⟩⟩,⟨⟨Z300,Z4621,Z300,Z300⟩,⟨Z1321,(R Z6208 u74 74),Z1321,Z1321⟩,⟨Z2211,(R Z7147 u37 37),Z2211,Z2211⟩,(R Z3153 u117 117)⟩,⟨⟨Z559,Z5150,Z559,Z559⟩,⟨(R u89 (R u85 Z1510 85) 89),Z6576,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2387 112),(R Z7273 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3434⟩,⟨⟨Z926,Z5669,Z926,Z926⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z6791 u13 13) u77 77),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7461 u13 13) u37 37) u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3672⟩⟩,⟨⟨⟨Z160,Z4169,Z160,Z160⟩,⟨(R u85 Z1175 85),(R Z6036 u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2064 112),(R Z7052 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7835 u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4721,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1378,(R Z6270 u116 116),Z1378,Z1378⟩,⟨Z2239,Z7171,Z2239,Z2239⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z614 u74 74),Z5353,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1557 96),Z6648,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),(R (R Z7304 u13 13) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3498⟩,⟨⟨(R Z983 u81 81),Z5749,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1817,Z6892,Z1817,Z1817⟩,⟨(R Z2759 u50 50),(R (R Z7486 u13 13) u77 77),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3762⟩⟩,⟨⟨⟨Z186,Z4341,Z186,Z186⟩,⟨(R u32 Z1210 32),Z6092,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2116,(R (R Z7075 u13 13) u77 77),Z2116,Z2116⟩,Z3060⟩,⟨⟨Z391,Z4859,Z391,Z391⟩,⟨Z1403,(R (R Z6330 u13 13) u77 77),Z1403,Z1403⟩,⟨(R u112 Z2279 112),(R (R (R (R Z7196 u13 13) u74 74) u77 77) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨(R Z746 u13 13),Z5394,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1601 96),Z6724,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2479 112),(R Z7370 u37 37),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3563⟩,⟨⟨Z1016,Z5787,Z1016,Z1016⟩,⟨(R Z1869 u116 116),Z6929,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2832 119),(R Z7597 u37 37),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3826⟩⟩,⟨⟨⟨Z262,Z4509,Z262,Z262⟩,⟨(R u96 Z1247 96),Z6149,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u34 Z2156 34),(R Z7099 u37 37),(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z3109⟩,⟨⟨Z518,Z5002,Z518,Z518⟩,⟨(R u96 Z1445 96),(R Z6380 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2344 u77 77),(R Z7224 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3359⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5526,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),(R Z6751 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7410 u13 13) u77 77),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3619⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5862,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1972 u98 98),(R Z6965 u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7620 u116 116),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,Z5994,Z1133,Z1133⟩,⟨Z2030,Z7029,Z2030,Z2030⟩,⟨Z2992,Z7796,Z2992,Z2992⟩⟩,⟨⟨Z308,Z4661,Z308,Z308⟩,⟨(R Z1329 u25 25),(R Z6216 u74 74),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2223,(R Z7152 u116 116),Z2223,Z2223⟩,Z3158⟩,⟨⟨Z563,Z5201,Z563,Z563⟩,⟨(R u32 Z1523 32),Z6592,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2401,(R (R Z7280 u74 74) u116 116),Z2401,Z2401⟩,Z3452⟩,⟨⟨(R Z931 u81 81),Z5692,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1765,Z6809,Z1765,Z1765⟩,⟨Z2736,(R (R (R Z7466 u13 13) u37 37) u77 77),Z2736,Z2736⟩,Z3686⟩⟩,⟨⟨⟨Z172,Z4217,Z172,Z172⟩,⟨(R u85 Z1185 85),Z6046,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2071 112),Z7059,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3034⟩,⟨⟨(R Z352 u69 69),Z4741,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1386 u25 25),(R (R Z6294 u13 13) u77 77),(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u48 Z2243 48),(R Z7175 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3264⟩,⟨⟨(R Z694 u13 13),Z5363,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1561 96),(R Z6668 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),(R Z7312 u37 37),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3506⟩,⟨⟨(R Z988 u81 81),Z5764,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u34 Z1821 34),(R Z6908 u74 74),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2780,Z7494,Z2780,Z2780⟩,Z3767⟩⟩,⟨⟨⟨Z190,Z4361,Z190,Z190⟩,⟨(R u32 Z1218 32),(R (R Z6110 u13 13) u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2134,(R (R Z7080 u13 13) u77 77),Z2134,Z2134⟩,Z3078⟩,⟨⟨Z404,Z4866,Z404,Z404⟩,⟨(R u32 Z1414 32),(R (R Z6344 u13 13) u77 77),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7201 u13 13) u74 74) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3326⟩,⟨⟨(R Z771 u77 77),Z5404,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1605 96),Z6729,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2483 112),(R Z7383 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3572⟩,⟨⟨Z1023,Z5815,Z1023,Z1023⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6937 u13 13) u77 77),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7602,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3830⟩⟩,⟨⟨⟨Z285,Z4553,Z285,Z285⟩,⟨(R u89 Z1287 89),Z6160,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z7104,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3119⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5028,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z6398,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2348,(R Z7258 u74 74),Z2348,Z2348⟩,Z3394⟩,⟨⟨Z883,Z5574,Z883,Z883⟩,⟨(R u96 Z1652 96),(R Z6761 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2574 u98 98) u116 116),(R (R (R Z7417 u13 13) u77 77) u116 116),(R (R Z2574 u98 98) u116 116),(R (R Z2574 u98 98) u116 116)⟩,Z3635⟩,⟨⟨Z1107,Z5869,Z1107,Z1107⟩,⟨Z1977,Z6970,Z1977,Z1977⟩,⟨(R u113 Z2936 113),Z7626,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27690 ok27690)
