import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29720 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9297915697060171284496) (lf 1204363) (lf 1204363)) (node (lf 855780697969049742) (lf 9371846805035894243374) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849541) (lf 1157554858552557618) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091597) (lf 9224317870850037137422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013756563) (lf 6862900449926877265948) (lf 12013756563) (lf 12013756563)) (node (lf 4228309043) (lf 9371927876426256826426) (lf 4228309043) (lf 4228309043)) (node (lf 981902380739747986) (lf 6124994647185017716744) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8523538487) (lf 7748380193164053757978) (lf 8523538487) (lf 8523538487))) (node (node (lf 8043618172539944263818) (lf 9150566931048665137180) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 1071945231127920648) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711884953) (lf 84672461881366) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118423230) (lf 8707664934791293583398) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 26940786663461) (lf 9297942731852075089960) (lf 26940786663461) (lf 26940786663461)) (node (lf 1515681) (lf 747680010172940310) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 130855977467986) (lf 17114587351) (lf 17114587351)) (node (lf 3424597) (lf 9224444009022999085138) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92919001391241) (lf 8855391997673941401616) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702697) (lf 9150666020136072118318) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 1157540566511796298) (lf 52232104534031) (lf 52232104534031)) (node (lf 61580100878382) (lf 6567779563046216957974) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 30238650343447) (lf 7895963154052764991516) (lf 30238650343447) (lf 30238650343447)) (node (lf 855785096552530086) (lf 9372062992111659581512) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 134704470319301) (lf 7453223270889304653832) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854496202495295672) (lf 8560235090792355086362) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550798358) (lf 6862963501421172195358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 17248337958) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 115459056353306) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 8560172053591711318066) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824393) (lf 8855364989270316662824) (lf 97318121824393) (lf 97318121824393)) (node (lf 14228750533) (lf 1157532866709061658) (lf 14228750533) (lf 14228750533)) (node (lf 106390194915959185433296928) (lf 7453160223793056235534) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393))) (node (node (node (lf 43433863553039) (lf 7895918115857467949080) (lf 43433863553039) (lf 43433863553039)) (node (lf 102266796671155) (lf 9371846809433940754486) (lf 102266796671155) (lf 102266796671155)) (node (lf 1071978770998050958) (lf 1157562558757945448) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695729) (lf 7748434234160559046678) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870386419851410) (lf 7822239228152575868956) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639145) (lf 9298239993616737894484) (lf 12416639145) (lf 12416639145)) (node (lf 712787) (lf 7748515291257270468616) (lf 712787) (lf 712787)) (node (lf 138555311210682) (lf 9002758795676143108132) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1318945) (lf 7527109338470707314718) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 16778535034) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 97867675353126) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 8707908135768241799218) (lf 3359007) (lf 3359007))) (node (node (lf 3892690988) (lf 8043564137036567134252) (lf 3892690988) (lf 3892690988)) (node (lf 114912455598217) (lf 1044925282161328164) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908903) (lf 7748371179367729233934) (lf 1908903) (lf 1908903)) (lf 3539325))) (node (node (node (lf 82209907429036952849072136) (lf 7896107267041817853976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058227) (lf 9372080996614564446262) (lf 12685058227) (lf 12685058227)) (node (lf 14027432137) (lf 111059801817096) (lf 14027432137) (lf 14027432137)) (node (lf 68177774944340) (lf 8707809041183276679190) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 31887850700827) (lf 7896107269240841109532) (lf 31887850700827) (lf 31887850700827)) (node (lf 3959840795) (lf 141303082745889) (lf 3959840795) (lf 3959840795)) (node (lf 8120901719) (lf 9003056017858387312648) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180221) (lf 8707773020082839044132) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 98967590600869) (lf 7896161313535881281566) (lf 98967590600869) (lf 98967590600869)) (node (lf 499761) (lf 1157536164438687758) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 137450899849266) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 8781695121958818873412) (lf 3440955) (lf 3440955))) (node (node (lf 1433647) (lf 7896026214343152943150) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 1157552658723962918) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016041) (lf 8707664921597154050062) (lf 16712016041) (lf 16712016041)) (lf 6198808649475800924176)))) (node (node (node (node (lf 565285) (lf 8855220860888101011472) (lf 565285) (lf 565285)) (node (lf 1450033) (lf 9150512897748741242926) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 1157562555134066738) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554573168844) (lf 9224434964440348983310) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 14295441555) (lf 7822131141761518780444) (lf 14295441555) (lf 14295441555)) (node (lf 4228309031) (lf 9372062984415078187066) (lf 4228309031) (lf 4228309031)) (node (lf 1744981) (lf 8707538817509052563464) (lf 1744981) (lf 1744981)) (node (lf 8053768246) (lf 9002758790178584969242) (lf 8053768246) (lf 8053768246))) (node (node (lf 1279072875734892573) (lf 9372026939125384740892) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4094124061) (lf 10805690382) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 107762206408726) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056895) (lf 8560172046994641551398) (lf 1056895) (lf 1056895))) (node (node (lf 57727649128487) (lf 7896026211044618059816) (lf 57727649128487) (lf 57727649128487)) (node (lf 2105505) (lf 882787998994300950) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 130857453863016) (lf 17114587295) (lf 17114587295)) (lf 3359067))) (node (node (node (lf 92369178460297) (lf 9372026932528314974224) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686289) (lf 9371765743541136310324) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330831) (lf 1071967772794011722) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175194287) (lf 8707601875600417259542) (lf 16175194287) (lf 16175194287))) (node (node (lf 47281013456919) (lf 6862963500321660567580) (lf 47281013456919) (lf 47281013456919)) (node (lf 855784546461073558) (lf 9372081008709192351820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368581) (lf 7231871349203642138632) (lf 14564368581) (lf 14564368581)) (node (lf 68727731871803) (lf 9224317877447106904090) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 105014032031895) (lf 7600842271570151194654) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091053) (lf 17248632906) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 134150754304026) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 9224254840246463135794) (lf 3490065) (lf 3490065))) (node (node (lf 128104984289445) (lf 8855392010868080934952) (lf 128104984289445) (lf 128104984289445)) (node (lf 639048) (lf 1157554856941944858) (lf 639048) (lf 639048)) (node (lf 2105567) (lf 8781325797102559870990) (lf 2105567) (lf 2105567)) (lf 3408249))) (node (node (node (lf 87420906365067) (lf 6715371531134182948888) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 9298086854736732602422) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1157562559026380908) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 9224173760060007530518) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028833030774792) (lf 9371765730346996776988) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416622745) (lf 9371927891819419615318) (lf 12416622745) (lf 12416622745)) (node (lf 712727) (lf 9002893888271801679880) (lf 712727) (lf 712727)) (node (lf 68727731888189) (lf 8560090981101837107236) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 270353) (lf 9150422816960100646942) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 1157509776159227918) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 127554489745446) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 9003083062545895768114) (lf 3424553) (lf 3424553))) (node (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1157559255659610148) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 9002749776382260445198) (lf 66528037642313) (lf 66528037642313)) (lf 3441023))) (node (node (node (lf 792721505079378056) (lf 8855364980474223640600) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12416622757) (lf 8043699252721969889338) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 130851011411976) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 9224434968838395494422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102814874558611) (lf 8043699236229295472668) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124558541550665754) (lf 17248092168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 84671925010446) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513899808129212) (lf 8560235096289913225252) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 9298122870339612098590) (lf 1368103) (lf 1368103)) (node (lf 1056817) (lf 1157540562485264398) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 129755526299716) (lf 6376087583) (lf 6376087583)) (node (lf 3440961) (lf 9224471022924181962820) (lf 3440961) (lf 3440961))) (node (node (lf 4228243495) (lf 7600896323561772761134) (lf 4228243495) (lf 4228243495)) (node (lf 119860593524939) (lf 1098969576328445985) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789159081) (lf 7748515294555805351950) (lf 132506789159081) (lf 132506789159081)) (lf 8043483056850111528976)))) (node (node (node (node (lf 4899086345) (lf 8043618164838932889616) (lf 4899086345) (lf 4899086345)) (node (lf 7583703087) (lf 8855392014166615818286) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 945863682545041476) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 7231817313704694988822) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295670937) (lf 9150296715071022415900) (lf 14295670937) (lf 14295670937)) (node (lf 101717107957927) (lf 9298086864632337252424) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045651) (lf 6567734519353361776648) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131097) (lf 8707664928194223816730) (lf 8121131097) (lf 8121131097))) (node (node (lf 1302559) (lf 7379454321087469649950) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 10805788698) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 129752439291926) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105599) (lf 8560235097389424853030) (lf 2105599) (lf 2105599))) (node (node (lf 57727112224777) (lf 8043618178033072422952) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704851525) (lf 1157552657650221078) (lf 5704851525) (lf 5704851525)) (node (lf 778321) (lf 134156257230956) (lf 778321) (lf 778321)) (lf 3440993))) (node (node (node (lf 900812294652559497) (lf 6862891440528599253016) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 7379535399074901999670) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491851) (lf 1157555960211685458) (lf 131406606491851) (lf 131406606491851)) (node (lf 17114718415) (lf 7453232285785140805654) (lf 17114718415) (lf 17114718415))) (node (node (lf 100615985504407) (lf 7822203199355556839452) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639543) (lf 9371909873022863589454) (lf 8120639543) (lf 8120639543)) (node (lf 16443482325) (lf 7231925392399170682888) (lf 16443482325) (lf 16443482325)) (node (lf 68177976049722) (lf 9224443978236673507354) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 105014031999119) (lf 8043591150937750011934) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341815) (lf 17248698450) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 107763145932836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 8781560004074392862770) (lf 3424537) (lf 3424537))) (node (node (lf 128104984289417) (lf 9298122875837170237480) (lf 128104984289417) (lf 128104984289417)) (node (lf 5973286981) (lf 1157559254988521498) (lf 5973286981) (lf 5973286981)) (node (lf 1810593) (lf 7748326143371455447054) (lf 1810593) (lf 1810593)) (lf 3506553))) (node (node (node (lf 783713206245908618) (lf 7379517368183718068248) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864357) (lf 8855401025763917086774) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 1157562559160598638) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107209818288) (lf 8781532967083465801750) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416393353) (lf 7822257242551085383708) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 9372026973210245202010) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176150) (lf 8707773004689676255240) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 114852675792889672658419772) (lf 7453367401470543560740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 7822320294045380313118) (lf 1319057) (lf 1319057)) (node (lf 12819226783) (lf 747675606019481614) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 137450094542886) (lf 16980353243) (lf 16980353243)) (node (lf 3359023) (lf 8707773037675025088580) (lf 3359023) (lf 3359023))) (node (node (lf 130304007577765) (lf 9371864818334892130348) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874296242312) (lf 882796790993436705) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 65978214719560) (lf 8560036925811680657422) (lf 65978214719560) (lf 65978214719560)) (lf 5756068777307456864272))) (node (node (node (lf 936845490254913672) (lf 8855401009271242670104) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16443220149) (lf 9298086856935755857978) (lf 16443220149) (lf 16443220149)) (node (lf 50033618231379) (lf 6567680476157833232392) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105300) (lf 7453223280784909303834) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 120407194820755) (lf 7896161312436369653788) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 725164211529007112) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 107761669537806) (lf 14564384969) (lf 14564384969)) (node (lf 8523833439) (lf 9224317882944665042980) (lf 8523833439) (lf 8523833439))) (node (node (lf 3624206375) (lf 9371927861033094037534) (lf 3624206375) (lf 3624206375)) (node (lf 1564849) (lf 1157554856136638478) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 115462277578826) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 9224317903835385970762) (lf 3547567) (lf 3547567))) (node (node (lf 7449468943) (lf 9150422825756193669166) (lf 7449468943) (lf 7449468943)) (node (lf 1679437) (lf 882803388063301665) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 9224254820455253835790) (lf 68727060930637) (lf 68727060930637)) (lf 6862900443329807499280)))) (node (node (node (node (lf 22541666230281) (lf 8043681215233716191248) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 9298122879135705120814) (lf 3288670225) (lf 3288670225)) (node (lf 6375989323) (lf 1071964470836232225) (lf 6375989323) (lf 6375989323)) (node (lf 62129856700463) (lf 8707556839604143472662) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116560313385106) (lf 6862945485923151052828) (lf 116560313385106) (lf 116560313385106)) (node (lf 105015642841239) (lf 9298113886230101524552) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 8781343808202534502408) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 7748515301152875118618) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 8043537107742221467678) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 11006910500) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961242) (lf 91269800181786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3416479) (lf 9003056034351061729318) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824421) (lf 8855337967672552390696) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391109) (lf 747682203089248282) (lf 116561924391109) (lf 116561924391109)) (node (lf 729169) (lf 137455329034356) (lf 729169) (lf 729169)) (lf 3539297))) (node (node (node (lf 111061010333835) (lf 6862900447727854010392) (lf 111061010333835) (lf 111061010333835)) (node (lf 3892740147) (lf 8855274924974350483510) (lf 3892740147) (lf 3892740147)) (node (lf 999913480378728590) (lf 1071984265468428392) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144046262788145326) (lf 8781397859094644441110) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 819742003801809042) (lf 9371729701549977747484) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3825541145) (lf 9372081009808703979598) (lf 3825541145) (lf 3825541145)) (node (lf 5973401683) (lf 8707664918298619166728) (lf 5973401683) (lf 5973401683)) (node (lf 140204578660539) (lf 7748380198661611896868) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7010483411371519295630) (lf 7896026205547059920926) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228309039) (lf 15973228654) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 129753378816036) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 8707809056576439468082) (lf 3391773) (lf 3391773))) (node (node (lf 8560118005452542083208) (lf 9372080988917983051816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047159881) (lf 1157516374705487908) (lf 7047159881) (lf 7047159881)) (node (lf 2105553) (lf 6125057700878335901710) (lf 2105553) (lf 2105553)) (lf 3416479))) (node (node (node (lf 927837191354310794) (lf 9371765728147973521432) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11363716799950966136868) (lf 9371927874227233570870) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 90169080578056) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 8560199059796312801302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 8254890043) (lf 1319041) (lf 8254890043) (lf 8254890043)) (node (lf 122060220809366) (lf 8707809033486695284744) (lf 122060220809366) (lf 122060220809366)) (node (lf 139105067245805) (lf 9002893903664964468772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3557138469) (lf 8043699237328807100446) (lf 3557138469) (lf 3557138469)) (node (lf 516153) (lf 801729253887852558) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 127555295051826) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 8560235113882099269700) (lf 3391797) (lf 3391797))) (node (node (lf 129754184655012) (lf 9372026947921477763116) (lf 129754184655012) (lf 129754184655012)) (node (lf 50033081294923) (lf 945847192018108454) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081641) (lf 7231925395697705566222) (lf 16712081641) (lf 16712081641)) (lf 7822104113566684741648))) (node (node (node (lf 1728659) (lf 6198817663272125448220) (lf 1728659) (lf 1728659)) (node (lf 31339772796951) (lf 9371909862027747311674) (lf 31339772796951) (lf 31339772796951)) (node (lf 6040502355) (lf 8707502788712033533960) (lf 6040502355) (lf 6040502355)) (node (lf 1135043461982617780) (lf 8781388854094412939290) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120409073868939) (lf 8043744272225569259548) (lf 120409073868939) (lf 120409073868939)) (node (lf 855787295844221082) (lf 882780302412906504) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885013) (lf 129751902421006) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824415) (lf 9003083054849314373668) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12282306727) (lf 7379481348182792060968) (lf 12282306727) (lf 12282306727)) (node (lf 1548465) (lf 1157562552718147598) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 134153975529546) (lf 14967070927) (lf 14967070927)) (node (lf 3457357) (lf 9003083075740035301450) (lf 3457357) (lf 3457357))) (node (node (lf 131403519221903) (lf 7822320302841473335342) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124504285802504266) (lf 945853783786012705) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68177238007884) (lf 8560235084195285319694) (lf 68177238007884) (lf 68177238007884)) (lf 7379454313390888255504))))) (node (node (node (node (node (lf 1196170) (lf 7600833256674315042832) (lf 1196170) (lf 1196170)) (node (lf 1071961176731410598) (lf 7896134300734210031662) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130305886871749) (lf 1071954575231434785) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 8781695092272004923406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 7379409283991684235292) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 9150666026733141884986) (lf 30239992635415) (lf 30239992635415)) (node (lf 117661972979858) (lf 6567716504954852261896) (lf 117661972979858) (lf 117661972979858)) (node (lf 8456699990) (lf 8560036932408750424090) (lf 8456699990) (lf 8456699990))) (node (node (lf 8043618171440365453450) (lf 9298140883638609985564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 1098966828892192776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794139) (lf 90170020102166) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 9002812839971183280166) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338833174565) (lf 6863008542915004121128) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105529) (lf 1157516373765963798) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 134154512400466) (lf 14967038111) (lf 14967038111)) (node (lf 3473749) (lf 9003083092232709718120) (lf 3473749) (lf 3473749)))) (node (node (node (lf 110511187435657) (lf 9298113855443775946768) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 9298239972726016966702) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556239) (lf 1044946175029739594) (lf 61028197556239) (lf 61028197556239)) (node (lf 69276682272814) (lf 7231862349700968775702) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 47830836387863) (lf 8043537106642709839900) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096552530070) (lf 9372081006510169096264) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14295916741) (lf 7748371176069194350600) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 8707809043382299934746) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798350) (lf 8043555122140730982430) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 11946696754) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 127553684439066) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408145) (lf 8707746006181656166450) (lf 3408145) (lf 3408145))) (node (node (lf 101716168335497) (lf 9298086847040151207976) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839118409) (lf 1157536165243994138) (lf 5839118409) (lf 5839118409)) (node (lf 1827037) (lf 7748308128972945932302) (lf 1827037) (lf 1827037)) (lf 3482023))) (node (node (node (lf 43433863667727) (lf 8043492068447412797464) (lf 43433863667727) (lf 43433863667727)) (node (lf 100067639189650) (lf 9371864823832450269238) (lf 100067639189650) (lf 100067639189650)) (node (lf 1712209) (lf 1157555961956515948) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991998988336) (lf 8560090973405255712790) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 8043600157037493141532) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9372026969911710318676) (lf 12416639129) (lf 12416639129)) (node (lf 5839151127) (lf 8560172030501967134728) (lf 5839151127) (lf 5839151127)) (node (lf 139654822838458) (lf 7231925407792333471780) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 270367) (lf 7600896314765679738910) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 17249026170) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 107763280150566) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 8781695112063214223410) (lf 3408159) (lf 3408159))) (node (node (lf 376876) (lf 8855220876281263800364) (lf 376876) (lf 376876)) (node (lf 128107668906181) (lf 1062939680670842916) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958055) (lf 8560027918612425900046) (lf 1958055) (lf 1958055)) (lf 3359103))) (node (node (node (lf 10035389090458612408328) (lf 8855337958876459368472) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12148170917) (lf 7600959380553625829434) (lf 12148170917) (lf 12148170917)) (node (lf 16174948557) (lf 115457848393736) (lf 16174948557) (lf 16174948557)) (node (lf 68177774944308) (lf 8781596017478249103382) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 49481915809819) (lf 8043681221830785957916) (lf 49481915809819) (lf 49481915809819)) (node (lf 8254873651) (lf 134151224172660) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 9224416946743304585224) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527069) (lf 8781559996377811468324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11544101029) (lf 8043735266125826129950) (lf 11544101029) (lf 11544101029)) (node (lf 466993) (lf 945833992576573454) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 111063828348996) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 9224416979728653418564) (lf 3522875) (lf 3522875))) (node (node (lf 3288719399) (lf 9150404811357684154414) (lf 3288719399) (lf 3288719399)) (node (lf 113813212455051) (lf 1062940778772611105) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638012073) (lf 8781451897892126474254) (lf 15638012073) (lf 15638012073)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1122313) (lf 7379517363785671557136) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 9298086850338686091310) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989769924) (lf 909834881834975265) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 138554573168812) (lf 6051225692985136201750) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 14295670931) (lf 7895918118056491204636) (lf 14295670931) (lf 14295670931)) (node (lf 4228309015) (lf 7822347338732888768584) (lf 4228309015) (lf 4228309015)) (node (lf 48933972369477) (lf 8781325793804024987656) (lf 48933972369477) (lf 48933972369477)) (node (lf 8456421430) (lf 7231925402294775332890) (lf 8456421430) (lf 8456421430))) (node (node (lf 12684861595) (lf 9372080982320913285148) (lf 12684861595) (lf 12684861595)) (node (lf 8389107771) (lf 17248141326) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 111060741341206) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 8707745999584586399782) (lf 1056893) (lf 1056893))) (node (node (lf 57728185999399) (lf 8855256902879259574312) (lf 57728185999399) (lf 57728185999399)) (node (lf 9445588753034933305504) (lf 1157536164975558678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9371950412022486253726) (lf 134155988795496) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3539291))) (node (node (node (lf 109961364504713) (lf 9372080975723843518480) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465358) (lf 1157555959674814538) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 9224110709665224228886) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47282624069655) (lf 8043555121041219354652) (lf 47282624069655) (lf 47282624069655)) (node (lf 3825655861) (lf 8855392031758801862734) (lf 3825655861) (lf 3825655861)) (node (lf 16443449557) (lf 7748380183268449107976) (lf 16443449557) (lf 16443449557)) (node (lf 69827243499579) (lf 8781695098869074690074) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 105014032031887) (lf 8043564129339985739806) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091037) (lf 14093533217) (lf 16980091037) (lf 16980091037)) (node (lf 120410684874907) (lf 137449289236506) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522833) (lf 7748542335944778924082) (lf 3522833) (lf 3522833))) (node (node (lf 101716168319113) (lf 9298113868637915480104) (lf 101716168319113) (lf 101716168319113)) (node (lf 704584) (lf 1071941381091762202) (lf 704584) (lf 704584)) (node (lf 1826977) (lf 9224047654872394416142) (lf 1826977) (lf 1826977)) (lf 3424633))) (node (node (node (lf 96217938927759) (lf 7379454317788934766616) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864371) (lf 8855392018564662329398) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 1099009158747635745) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107217) (lf 7453367393773962166294) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893321) (lf 7379535384781250838556) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 9298239994716249522262) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 9224254817156718952456) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 8707664933691781955620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319071) (lf 9297996769550045495326) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 738668406630522894) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 129753513033766) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 9224443991430813040690) (lf 3457321) (lf 3457321))) (node (node (lf 7315267629) (lf 7896044227642150830124) (lf 7315267629) (lf 7315267629)) (node (lf 1044953874766045380) (lf 801731996492808225) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642281) (lf 9224110705267177717774) (lf 66528037642281) (lf 66528037642281)) (lf 3473791))) (node (node (node (lf 936836693155233928) (lf 7896161310237346398232) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702591025317) (lf 9298077849736501100602) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 134149546344456) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 6125057707475405668378) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102814874558603) (lf 7822347314543632957468) (lf 102814874558603) (lf 102814874558603)) (node (lf 103916399648923) (lf 639585916092006408) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 90169483231246) (lf 5973286937) (lf 5973286937)) (node (lf 9445872510601273245884) (lf 8707809048879858073636) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 30239724216359) (lf 8855419026968287068190) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 1044913185855119374) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 130855037943876) (lf 6376054863) (lf 6376054863)) (node (lf 3473729) (lf 8707809069770579001418) (lf 3473729) (lf 3473729))) (node (node (lf 3154436111) (lf 7896044228741662457902) (lf 3154436111) (lf 3154436111)) (node (lf 113263389532298) (lf 1157559255793827878) (lf 113263389532298) (lf 113263389532298)) (node (lf 136904835670185) (lf 8560172033800502018062) (lf 136904835670185) (lf 136904835670185)) (lf 8855139796094808195088)))) (node (node (node (node (lf 2751668233) (lf 7600959357463881646096) (lf 2751668233) (lf 2751668233)) (node (lf 3288703017) (lf 9298113871936450363438) (lf 3288703017) (lf 3288703017)) (node (lf 5436465227) (lf 1044942876494856260) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 7453178242589612261398) (lf 1957999) (lf 1957999))) (node (node (lf 14295670941) (lf 9297870667660967264284) (lf 14295670941) (lf 14295670941)) (node (lf 101717107957911) (lf 9371873840927309676616) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 7231817306008113594376) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121032793) (lf 8781451904489196240922) (lf 8121032793) (lf 8121032793))) (node (node (lf 17044242358287) (lf 7600815249972386922526) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094009373) (lf 17248239642) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 130851950936086) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 8781596026274342125606) (lf 2105597) (lf 2105597))) (node (node (lf 57727649128457) (lf 9371783751342576058408) (lf 57727649128457) (lf 57727649128457)) (node (lf 5704884293) (lf 1157555956185153558) (lf 5704884293) (lf 5704884293)) (node (lf 778273) (lf 137454792163436) (lf 778273) (lf 778273)) (lf 3473761))) (node (node (node (lf 10403045515) (lf 7822122132363240767512) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 7600896327959819272246) (lf 1466419) (lf 1466419)) (node (lf 122609439694991) (lf 1157559258746617938) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 7748380190965030502422) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171548823) (lf 8043564128240474112028) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 9298239990318203011150) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 7453286321284087955464) (lf 16443416773) (lf 16443416773)) (node (lf 69277487677498) (lf 6567788577942053109796) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 122606218043535) (lf 6863008537417445982238) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 15570108449) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 111061680865316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473689) (lf 9002920932959310135346) (lf 3473689) (lf 3473689))) (node (node (lf 6789194545579406164104) (lf 9371909852132142661672) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7047028805) (lf 1157562553523453978) (lf 7047028805) (lf 7047028805)) (node (lf 1777873) (lf 8559982882616152113166) (lf 1777873) (lf 1777873)) (lf 3539321))) (node (node (node (lf 927828394321764490) (lf 7600878297068635340824) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325524299813) (lf 9150548930943806783542) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965257) (lf 78074452492296) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 9002893895968383074326) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877001) (lf 8043618171436002656284) (lf 14563877001) (lf 14563877001)) (node (lf 1531963) (lf 9372063014101892137072) (lf 1531963) (lf 1531963)) (node (lf 999917878962176150) (lf 8781559980984648679432) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 114852675792889672658288700) (lf 7748515306650433257508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 7896107270340352737310) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 747686058359308302) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 107764085456946) (lf 14832853149) (lf 14832853149)) (node (lf 3457327) (lf 8781560013969997512772) (lf 3457327) (lf 3457327))) (node (node (lf 130304812884133) (lf 8855364991469339918380) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874766045320) (lf 882796795087323174) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 65978214719528) (lf 8707610878401625505806) (lf 65978214719528) (lf 65978214719528)) (lf 6715299469142098378768))) (node (node (node (lf 1237139) (lf 9298239960631389061144) (lf 1237139) (lf 1237139)) (node (lf 16443154597) (lf 9371873833230728282170) (lf 16443154597) (lf 16443154597)) (node (lf 49483795300435) (lf 7231763262812585050120) (lf 49483795300435) (lf 49483795300435)) (node (lf 138555110105268) (lf 7748371185964799000602) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 102815008776331) (lf 8043735265026314502172) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001528610995) (lf 801729253485199368) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885015) (lf 111060204470286) (lf 16711885015) (lf 16711885015)) (node (lf 8523735135) (lf 8781695104366632828964) (lf 8523735135) (lf 8523735135))) (node (node (lf 3624255527) (lf 9298239963929923944478) (lf 3624255527) (lf 3624255527)) (node (lf 1564833) (lf 1071945231530573838) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 127556905664586) (lf 6375989279) (lf 6375989279)) (node (lf 3457353) (lf 8781695125257353756746) (lf 3457353) (lf 3457353))) (node (node (lf 61026049777679) (lf 9297996778346138517550) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162635) (lf 882803392157089842) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 7748542316153569624078) (lf 68727060930605) (lf 68727060930605)) (lf 7379409277394614468624)))) (node (node (node (node (lf 40133852274697) (lf 8855337954478412857360) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 9371909855430677545006) (lf 7583703081) (lf 7583703081)) (node (lf 7449731147) (lf 1157559257807093828) (lf 7449731147) (lf 7449731147)) (node (lf 69826438094895) (lf 8781343815899115896854) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313417874) (lf 7379454319987958022172) (lf 116560313417874) (lf 116560313417874)) (node (lf 100617327796375) (lf 8855401035659521736776) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368595) (lf 6125057697579801018376) (lf 14564368595) (lf 14564368595)) (node (lf 1153058410180968664) (lf 8560172040397571784730) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 52228882915343) (lf 8855193846986918133790) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107373) (lf 11140382753) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 97866870046746) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 9003074048749571244070) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335525) (lf 9298059825442386935848) (lf 101716168335525) (lf 101716168335525)) (node (lf 116561924391109) (lf 747686059164614682) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056857) (lf 6051207674188580175886) (lf 1056857) (lf 1056857)) (lf 3375473))) (node (node (node (lf 1171471) (lf 7379409281792660979736) (lf 1171471) (lf 1171471)) (node (lf 3892756531) (lf 9150422830154240180278) (lf 3892756531) (lf 3892756531)) (node (lf 1071971074416656526) (lf 1157555961688080488) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1974385) (lf 9224119716864478986262) (lf 1974385) (lf 1974385))) (node (node (lf 963857191877664914) (lf 6862999529118679597084) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8120639529) (lf 8855401042256591503444) (lf 8120639529) (lf 8120639529)) (node (lf 5973401683) (lf 8781451894593591590920) (lf 5973401683) (lf 5973401683)) (node (lf 139654890217690) (lf 8560036937906308562980) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 8191210140627843104918) (lf 8043600158137004769310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 17248927854) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 130852890460196) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 8781596032871411892274) (lf 3440925) (lf 3440925))) (node (node (lf 8560118009301034123400) (lf 6862972516317008347180) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047028745) (lf 801730896981164065) (lf 7047028745) (lf 7047028745)) (node (lf 1712289) (lf 6567779558648170446862) (lf 1712289) (lf 1712289)) (lf 3441021))) (node (node (node (lf 26939175854089) (lf 8043618169236979400728) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740197) (lf 9298239977124063477814) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 91268592222216) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 8707773012386257649686) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 9371783744745506291740) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624059232283) (lf 88520216551438) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 8781596009781667708936) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 9224254832549881741348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 28590255439909) (lf 8043708244528061857822) (lf 28590255439909) (lf 28590255439909)) (node (lf 516145) (lf 1157522970298957838) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 129754318340146) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 8781596042767016542276) (lf 3424565) (lf 3424565))) (node (node (lf 129754989985965) (lf 9372080991117006307372) (lf 129754989985965) (lf 129754989985965)) (node (lf 5235114059) (lf 1157540564095877158) (lf 5235114059) (lf 5235114059)) (node (lf 16175145161) (lf 7453286324582622838798) (lf 16175145161) (lf 16175145161)) (lf 7895891089861657165840))) (node (node (node (lf 10403111059) (lf 6346391615862070296604) (lf 10403111059) (lf 10403111059)) (node (lf 3825655859) (lf 8855419042361449857082) (lf 3825655859) (lf 3825655859)) (node (lf 120410953392339) (lf 8781289765007005958152) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523817047) (lf 9224110711864247484442) (lf 8523817047) (lf 8523817047))) (node (node (lf 6862900449933387776138) (lf 8855401011470265925660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 1044923633363648520) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368537) (lf 130851414065166) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 7231925408891845099558) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12282355879) (lf 7822203205952626606120) (lf 12282355879) (lf 12282355879)) (node (lf 1548449) (lf 738678859641421846) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 137452510462026) (lf 17114587355) (lf 17114587355)) (node (lf 3359055) (lf 9224444004624952574026) (lf 3359055) (lf 3359055))) (node (node (lf 105015105872015) (lf 8855337970971087274030) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285802504260) (lf 1157540564901183538) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68177238007852) (lf 8707809036785230168078) (lf 68177238007852) (lf 68177238007852)) (lf 7600815242275805528080))))) (node (node (node (node (node (lf 303113) (lf 8043555114444149587984) (lf 303113) (lf 303113)) (node (lf 1071961176731410574) (lf 8043708253324154880046) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306960629963) (lf 1071954578654478386) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 9003056021156922195982) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161436819) (lf 7526983236581629083676) (lf 14161436819) (lf 14161436819)) (node (lf 3691405351) (lf 9298239979323086733370) (lf 3691405351) (lf 3691405351)) (node (lf 119860996235410) (lf 7231799291609604079624) (lf 119860996235410) (lf 119860996235410)) (node (lf 8456699958) (lf 8707610884998695272474) (lf 8456699958) (lf 8456699958))) (node (node (lf 8043618172539877081226) (lf 9371927859933582409756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124085) (lf 1157559253780561928) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278219) (lf 91269531746326) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153061708313116862) (lf 7453367402570055188518) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 22542605918217) (lf 7379517376979811090472) (lf 22542605918217) (lf 22542605918217)) (node (lf 1450145) (lf 1157522970835828758) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 137453047332946) (lf 17114587343) (lf 17114587343)) (lf 3490133))) (node (node (node (lf 110512261177481) (lf 9298122862643030704144) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686383) (lf 9372062977818008420398) (lf 16174686383) (lf 16174686383)) (node (lf 6375989263) (lf 1157552661139882058) (lf 6375989263) (lf 6375989263)) (node (lf 17114734831) (lf 7453223278585886048278) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832447000599) (lf 9297915703657241051164) (lf 47832447000599) (lf 47832447000599)) (node (lf 828762948696850582) (lf 9372026965513663807564) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16443416787) (lf 8560027915313891016712) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 8781596019677272358938) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550765582) (lf 6862972508620426952734) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091061) (lf 13153894433) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 129752707727386) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440913) (lf 8781532982476628590642) (lf 3440913) (lf 3440913))) (node (node (lf 128104447402121) (lf 9371873823335123632168) (lf 128104447402121) (lf 128104447402121)) (node (lf 5772001352) (lf 945840589646340122) (lf 5772001352) (lf 5772001352)) (node (lf 1827033) (lf 8559964868217642598414) (lf 1827033) (lf 1827033)) (lf 3506545))) (node (node (node (lf 42884040622095) (lf 9297870665461944008728) (lf 42884040622095) (lf 42884040622095)) (node (lf 102266662445202) (lf 7896134305132256542774) (lf 102266662445202) (lf 102266662445202)) (node (lf 5436465229) (lf 1157559260491448428) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 8707664925995200561174) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10330573028833030774806) (lf 8855256896282189807644) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622839) (lf 9372081013107238862932) (lf 16711622839) (lf 16711622839)) (node (lf 5839151127) (lf 8707745983091911983112) (lf 5839151127) (lf 5839151127)) (node (lf 2072701) (lf 7453286336677250744356) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 8043618172535514284062) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 725162012908371982) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 111061815083046) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 8781713126461723738162) (lf 3490079) (lf 3490079))) (node (node (lf 475180) (lf 9297942734051098345516) (lf 475180) (lf 475180)) (node (lf 119310502109321) (lf 1157554857613033508) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973810342) (lf 8707601871202370748430) (lf 15973810342) (lf 15973810342)) (lf 3383707))) (node (node (node (lf 97316511015049) (lf 9298059816646293913624) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573477) (lf 8043681238323460374586) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 127552476479496) (lf 14027432081) (lf 14027432081)) (node (lf 65978550091828) (lf 9224317875248083648534) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 87421711769739) (lf 8855337961075482624028) (lf 87421711769739) (lf 87421711769739)) (node (lf 67623924949019) (lf 137449759055994) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 9224470989938833129480) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345131196) (lf 9002920925262728740900) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12080971941) (lf 8855392005370522796062) (lf 12080971941) (lf 12080971941)) (node (lf 1056825) (lf 945844441963970574) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 115461874925636) (lf 6376087631) (lf 6376087631)) (node (lf 3375425) (lf 9224434994127162933316) (lf 3375425) (lf 3375425))) (node (node (lf 7449485359) (lf 9371765740242601426990) (lf 7449485359) (lf 7449485359)) (node (lf 120410282221707) (lf 1157554857747251238) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803273) (lf 9224173755661961019406) (lf 136905372803273) (lf 136905372803273)) (lf 7379400270195359711248)))) (node (node (node (node (lf 1677860873) (lf 7896026197850478526480) (lf 1677860873) (lf 1677860873)) (node (lf 3288719401) (lf 9371873826633658515502) (lf 3288719401) (lf 3288719401)) (node (lf 1062970472298815690) (lf 909834885526011972) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131957301805228) (lf 6125012669280108625942) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 12147990681) (lf 8043492070646436053020) (lf 12147990681) (lf 12147990681)) (node (lf 3691307031) (lf 7896134315027861192776) (lf 3691307031) (lf 3691307031)) (node (lf 64327403610195) (lf 9224047651573859532808) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 7748434236359582302234) (lf 2039929) (lf 2039929))) (node (node (lf 14832345243) (lf 6420223629252828135454) (lf 14832345243) (lf 14832345243)) (node (lf 4094074925) (lf 10805755926) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 115458787917846) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 8781532975879558823974) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241161) (lf 9297978760649094119464) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 1157540563022135318) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 137454523727976) (lf 778333) (lf 778333)) (lf 3375457))) (node (node (node (lf 109962438246537) (lf 5829873772398985314328) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879653521) (lf 9371864822732938641460) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967755) (lf 1157562556744679498) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735727) (lf 6567788570245471715350) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47282624118807) (lf 9297933718055750565916) (lf 47282624118807) (lf 47282624118807)) (node (lf 3825655849) (lf 8855401038958056620110) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206597) (lf 8560036922513145774088) (lf 134705007206597) (lf 134705007206597)) (node (lf 69277555056730) (lf 9224434971037418749978) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 122606218076303) (lf 8855220868584682405918) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 14094180434) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407855771) (lf 91270471270436) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375385) (lf 8560199075189475590194) (lf 3375385) (lf 3375385))) (node (node (lf 128105521160357) (lf 9371900844932887904296) (lf 128105521160357) (lf 128105521160357)) (node (lf 704590) (lf 1071941382367461402) (lf 704590) (lf 704590)) (node (lf 1810649) (lf 6051225688587089690638) (lf 1810649) (lf 1810649)) (lf 3449251))) (node (node (node (lf 96217938911371) (lf 8855193843688383250456) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325524299827) (lf 9298113876334496874550) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448841) (lf 1157559260625666158) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107185) (lf 7748515298953851863062) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416393367) (lf 7527109337371195686940) (lf 12416393367) (lf 12416393367)) (node (lf 12416524441) (lf 9372026971011221946454) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 7748542312855034740744) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366077) (lf 8781451909986754379812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 9371783745845017919518) (lf 1319069) (lf 1319069)) (node (lf 12819292319) (lf 738668412871671822) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 130853024677926) (lf 14832853205) (lf 14832853205)) (node (lf 3506473) (lf 7748542345840383574084) (lf 3506473) (lf 3506473))) (node (node (lf 7315234853) (lf 8043618180232095678508) (lf 7315234853) (lf 7315234853)) (node (lf 972891882211803272) (lf 801732003941990438) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129453998121) (lf 6567788565847425204238) (lf 62129453998121) (lf 62129453998121)) (lf 3506559))) (node (node (node (lf 936845490254913678) (lf 8855392002071987912728) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685058213) (lf 8043708259921224646714) (lf 12685058213) (lf 12685058213)) (node (lf 8855378520966094717072) (lf 137448081276936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641074869) (lf 6567779565245240213530) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407060603019) (lf 8043708243428550230044) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001394393267) (lf 725157614459142152) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 91268994875406) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 8781596025174830497828) (lf 2089087) (lf 2089087))) (node (node (lf 29689901285415) (lf 9150566932148176764958) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564861) (lf 1044923633766301710) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 134153572876356) (lf 8523604055) (lf 8523604055)) (node (lf 3506497) (lf 8781596046065551425610) (lf 3506497) (lf 3506497))) (node (node (lf 7449468967) (lf 8043618181331607306286) (lf 7449468967) (lf 7449468967)) (node (lf 119860459298954) (lf 1125991177113255974) (lf 119860459298954) (lf 119860459298954)) (node (lf 1117024664621220008) (lf 8707745986390446866446) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 9297861653864642740240)))) (node (node (node (node (lf 4899151881) (lf 7822320286348798918672) (lf 4899151881) (lf 4899151881)) (node (lf 3288702993) (lf 8855401021365870575662) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806795) (lf 1157552660737228868) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574799) (lf 7748326147769501958166) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 98966516727954) (lf 9371657643955939688476) (lf 98966516727954) (lf 98966516727954)) (node (lf 101717107859607) (lf 7896161336625625464904) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230546) (lf 7748326140072920563720) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8121032761) (lf 9224173762259030786074) (lf 8121032761) (lf 8121032761))) (node (node (lf 34636696870935) (lf 7822176178857304195102) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107757) (lf 11006148641) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 137449020801046) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 9002956955159259398182) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678582280) (lf 7600959370658021179432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 46184589230149) (lf 1157559254720086038) (lf 46184589230149) (lf 46184589230149)) (node (lf 761945) (lf 134156391448686) (lf 761945) (lf 761945)) (lf 3490145))) (node (node (node (lf 13624270987) (lf 8043483061248158040088) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 7896044233139708969014) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 1126015366369067090) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 8560036930209727168534) (lf 16040714415) (lf 16040714415))) (node (node (lf 118209782161559) (lf 8855220867485170778140) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 9372026966613175435342) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 7748434226463977652232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204713140443) (lf 7231871364596804927524) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 122608365592727) (lf 7379517371482252951582) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341791) (lf 17248878696) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 115459727441956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 9224281861844227407922) (lf 3490073) (lf 3490073))) (node (node (lf 8560118009301034123428) (lf 9298239969427482083368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899512329) (lf 747687700647411745) (lf 4899512329) (lf 4899512329)) (node (lf 2105561) (lf 8781343811501069385742) (lf 2105561) (lf 2105561)) (lf 3375485))) (node (node (node (lf 927837190414786698) (lf 7896026202248525037592) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 93091568025198314593337380) (lf 9298122883533751631926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 82472499068936) (lf 5436416017) (lf 5436416017)) (node (lf 9445818463007429755056) (lf 9224254824853300346902) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7969822190145161576584) (lf 8855274910680699322396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124083) (lf 9372081028500401651824) (lf 4094124083) (lf 4094124083)) (node (lf 118761685926038) (lf 9002920909869565952008) (lf 118761685926038) (lf 118761685926038)) (node (lf 114852675792889672121417788) (lf 8560172045895129923620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3020234789) (lf 8043681222930297585694) (lf 3020234789) (lf 3020234789)) (node (lf 17114325151) (lf 747675612126429198) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 111062620389426) (lf 14832804045) (lf 14832804045)) (node (lf 3506479) (lf 9002920942854914785348) (lf 3506479) (lf 3506479))) (node (node (lf 103365905588388) (lf 7896161321232462676012) (lf 103365905588388) (lf 103365905588388)) (node (lf 8560262142083443753096) (lf 909818394999078950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 61579698176040) (lf 8781397854696597929998) (lf 61579698176040) (lf 61579698176040)) (lf 7379382255796850196496))) (node (node (node (lf 1269907) (lf 9372026936926361485336) (lf 1269907) (lf 1269907)) (node (lf 9002857885867424759972) (lf 8043735281518988918842) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5772050515) (lf 7453124191697502322696) (lf 5772050515) (lf 5772050515)) (node (lf 136355885252788) (lf 8560027925209495666714) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 120409073901723) (lf 8855392004271011168284) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 882780298318979080) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 115458251046926) (lf 14564384921) (lf 14564384921)) (node (lf 8523735103) (lf 9224416962136467374116) (lf 8523735103) (lf 8523735103))) (node (node (lf 100617059377319) (lf 9372026940224896368670) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 1157555955648282638) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 129755928952906) (lf 8523603999) (lf 8523603999)) (node (lf 3539273) (lf 9224416983027188301898) (lf 3539273) (lf 3539273))) (node (node (lf 91277957943850287122137102) (lf 9371783754641110941742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 909824992068845618) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 8560199055398266290190) (lf 62129722466349) (lf 62129722466349)) (lf 8043492064049366286352)))) (node (node (node (node (lf 40134926016521) (lf 9298059812248247402512) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 8855419035764380090414) (lf 7583703057) (lf 7583703057)) (node (lf 5302214671) (lf 1126007667169984545) (lf 5302214671) (lf 5302214671)) (node (lf 69276749652046) (lf 9224065673668950442006) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 116560313417880) (lf 7600815248872875294748) (lf 116560313417880) (lf 116560313417880)) (node (lf 105015642742935) (lf 9298239987019668127816) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 6567779555349635563528) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410180837560) (lf 8781532969282489057306) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52231030431771) (lf 9297915704756752678942) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107357) (lf 11141390374) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 107762474844186) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 7453367409167124955186) (lf 3482023) (lf 3482023))) (node (node (lf 92919941079177) (lf 7822347321140702724136) (lf 92919941079177) (lf 92919941079177)) (node (lf 13691846853) (lf 1157516374034399258) (lf 13691846853) (lf 13691846853)) (node (lf 1056849) (lf 6567716508253387145230) (lf 1056849) (lf 1056849)) (lf 3408241))) (node (node (node (lf 25840603766799) (lf 7600770210677578252312) (lf 25840603766799) (lf 25840603766799)) (node (lf 102816619602099) (lf 9297996782744185028662) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 1157559260223012968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 7231925400095752077334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386017198226) (lf 8043591149838238384156) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639513) (lf 9298122900026426048596) (lf 8120639513) (lf 8120639513)) (node (lf 729175) (lf 9224173752363426136072) (lf 729175) (lf 729175)) (node (lf 139654890217658) (lf 8707610890496253411364) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 8191210140627843104910) (lf 9297978755151535980574) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 16375881844) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 134151425392676) (lf 8389369947) (lf 8389369947)) (node (lf 3473693) (lf 9002956961756329164850) (lf 3473693) (lf 3473693))) (node (node (lf 8560118009301034107016) (lf 7527055302971760164908) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 801730902282879012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 7231862345302922264590) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473789))) (node (node (node (lf 44531361898505) (lf 7600959361861928157208) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622771) (lf 9372026953419035902006) (lf 12416622771) (lf 12416622771)) (node (lf 16174948559) (lf 97865662087176) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 8781559988681230073878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738724379) (lf 7600959364060951412764) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341811) (lf 141300398063649) (lf 4228341811) (lf 4228341811)) (node (lf 5973401685) (lf 9224317867551502254088) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 7748542328248197529636) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99517413531813) (lf 8855364983772758523934) (lf 99517413531813) (lf 99517413531813)) (node (lf 516129) (lf 882794047180668942) (lf 516129) (lf 516129)) (node (lf 14832738461) (lf 130853829984306) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 9224317900536851087428) (lf 3359031) (lf 3359031))) (node (node (lf 129754989961380) (lf 6863008546213539004462) (lf 129754989961380) (lf 129754989961380)) (node (lf 6040420427) (lf 1044926379994693665) (lf 6040420427) (lf 6040420427)) (node (lf 16175145129) (lf 7748434229762512535566) (lf 16175145129) (lf 16175145129)) (lf 9297843639466133225488))) (node (node (node (lf 12013723795) (lf 6420178592157042720796) (lf 12013723795) (lf 12013723795)) (node (lf 3825655847) (lf 9150566947541339553850) (lf 3825655847) (lf 3825655847)) (node (lf 120410953375891) (lf 9002650693891923230728) (lf 120410953375891) (lf 120410953375891)) (node (lf 8523817015) (lf 6567788572444494970906) (lf 8523817015) (lf 8523817015))) (node (node (lf 8043492070650799079562) (lf 9298122869240100470812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 1157552656710696968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 134149948997646) (lf 16711885001) (lf 16711885001)) (node (lf 140204578693311) (lf 7748434242956652068902) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 100067236446375) (lf 8855220874082240544808) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105533) (lf 747680004065992726) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 127557442535506) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 8781695129655400267858) (lf 3375445) (lf 3375445))) (node (node (lf 131403384938639) (lf 9150485876150976970798) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1044932980890206258) (lf 114912724082885) (lf 114912724082885)) (node (lf 61579966644268) (lf 8781596013080202592270) (lf 61579966644268) (lf 61579966644268)) (lf 7895963147455695224848))))) (node (node (node (node (node (lf 565257) (lf 7379481334988652527632) (lf 565257) (lf 565257)) (node (lf 8781505959783715618958) (lf 8855364992568851546158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 1157555958064201778) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 9224416950041839468558) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147957907) (lf 7600770212876601507868) (lf 12147957907) (lf 12147957907)) (node (lf 3691405335) (lf 9372026955618059157562) (lf 3691405335) (lf 3691405335)) (node (lf 119861130453138) (lf 7748308125674411048968) (lf 119861130453138) (lf 119861130453138)) (node (lf 69277286318134) (lf 8781397861293667696666) (lf 69277286318134) (lf 69277286318134))) (node (node (lf 10478164998020239958042) (lf 9298239962830412316700) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094124077) (lf 1125988426656464904) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278171) (lf 97866601611286) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 7748515307749944885286) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 7822239234749645635624) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105521) (lf 882787994900373526) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 129757942218856) (lf 14966972575) (lf 14966972575)) (lf 3539285))) (node (node (node (lf 110512261243017) (lf 9298239956233342550032) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 7449731087) (lf 1157554860163170378) (lf 7449731087) (lf 7449731087)) (node (lf 16175194319) (lf 7748371183765775745046) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447049751) (lf 9371702679952213475356) (lf 47832447049751) (lf 47832447049751)) (node (lf 855785096552431766) (lf 9372062994310682837068) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134704738771141) (lf 6567788562548890320904) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979451) (lf 9002956948562189631514) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421577519247) (lf 7379481342685233922078) (lf 87421577519247) (lf 87421577519247)) (node (lf 12684992669) (lf 13154656324) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356763) (lf 130852219371546) (lf 138003676356763) (lf 138003676356763)) (node (lf 3457297) (lf 9002893911361545863218) (lf 3457297) (lf 3457297))) (node (node (lf 97318121808009) (lf 7896161319033439420456) (lf 97318121808009) (lf 97318121808009)) (node (lf 5772001352) (lf 1157552657918656538) (lf 5772001352) (lf 5772001352)) (node (lf 1827025) (lf 8707538820807587446798) (lf 1827025) (lf 1827025)) (lf 3539313))) (node (node (node (lf 42884040736783) (lf 9371657641756916432920) (lf 42884040736783) (lf 42884040736783)) (node (lf 102266796662930) (lf 9150512902146787754038) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436465225) (lf 1126029660020228204) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 8781451902290172985366) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84628054252200188107210760) (lf 9297978754052024352796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 9298140915524447191126) (lf 12416622761) (lf 12416622761)) (node (lf 778327) (lf 8781532959386884407304) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 7748434241857140441124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 8855274911780210950174) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 1157507577135939598) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 115459861659686) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 9224434984231558283314) (lf 3522847) (lf 3522847))) (node (node (lf 475182) (lf 7896026213243641315372) (lf 475182) (lf 475182)) (node (lf 128106595131529) (lf 1071946878649925665) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8781388847497343172622) (lf 1908841) (lf 1908841)) (lf 3408255))) (node (node (node (lf 114908697059465) (lf 7822347312344609701912) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443154611) (lf 9371846811632964010042) (lf 16443154611) (lf 16443154611)) (node (lf 16174948553) (lf 129751499767816) (lf 16174948553) (lf 16174948553)) (node (lf 68177573347380) (lf 8781695096670051434518) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 102815008792731) (lf 9298059818845317169180) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 10805641224) (lf 8254873627) (lf 8254873627)) (node (lf 5973385241) (lf 82472901722126) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 9224281854147646013476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12081004709) (lf 9150548917749667250206) (lf 12081004709) (lf 12081004709)) (node (lf 401441) (lf 945833995731091470) (lf 401441) (lf 401441)) (node (lf 8523604059) (lf 127556503011396) (lf 8523604059) (lf 8523604059)) (node (lf 3408193) (lf 9003083072441500418116) (lf 3408193) (lf 3408193))) (node (node (lf 61026184060967) (lf 7527109347266800336942) (lf 61026184060967) (lf 61026184060967)) (node (lf 120410416439435) (lf 1157555957258895398) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 7453367389375915655182) (lf 136905372803241) (lf 136905372803241)) (lf 7822122127965194256400)))) (node (node (node (node (lf 2751602697) (lf 9371765723749927010320) (lf 2751602697) (lf 2751602697)) (node (lf 3288719377) (lf 7896161322331974303790) (lf 3288719377) (lf 3288719377)) (node (lf 1062970472298815684) (lf 945863679390810145) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 138554371571884) (lf 6567734527049943171094) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14295474329) (lf 8855148809891132719132) (lf 14295474329) (lf 14295474329)) (node (lf 93694038668630720082395158) (lf 8855365006862502707272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995625029) (lf 6125012661583527231496) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131113) (lf 8560090975604278968346) (lf 8121131113) (lf 8121131113))) (node (node (lf 990895282853224602) (lf 6862945487022662680606) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4094074909) (lf 17248206870) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 127553416003606) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056881) (lf 9002893904764476096550) (lf 1056881) (lf 1056881))) (node (node (lf 57727649128485) (lf 9371765736944066543656) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 1044923634303172630) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 130857722298476) (lf 778329) (lf 778329)) (lf 3408225))) (node (node (node (lf 109962438312073) (lf 6715317487938654404632) (lf 109962438312073) (lf 109962438312073)) (node (lf 16174686377) (lf 9372026952319524274228) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 1157552661676752978) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191861423) (lf 7231871356900223533078) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100615582834835) (lf 6862972507520915324956) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 9150548944137946316878) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 8781397851398063046664) (lf 14832804037) (lf 14832804037)) (node (lf 69277555056698) (lf 9003083049351756234778) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 122608365592731) (lf 6862999530218191224862) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 14093918290) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 97867541135396) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 8707773027779420438578) (lf 3408153) (lf 3408153))) (node (node (lf 128104447385737) (lf 8855401018067335692328) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 1157555956453589018) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 7231817309306648477710) (lf 2105565) (lf 2105565)) (lf 3473785))) (node (node (node (lf 113811198828687) (lf 9297915701458217795608) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412517) (lf 9371900852629469298742) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 1126030759531855982) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856689) (lf 8560172038198548529174) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877015) (lf 7600896313666168111132) (lf 14563877015) (lf 14563877015)) (node (lf 16711622825) (lf 9372081014206750490710) (lf 16711622825) (lf 16711622825)) (node (lf 122060287959250) (lf 8560199052099731406856) (lf 122060287959250) (lf 122060287959250)) (node (lf 114852675792889672658419804) (lf 9224173767756588924964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319065) (lf 7600959365160463040542) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 1157515273717448718) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 134151559610406) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 8560199085085080240196) (lf 3522857) (lf 3522857))) (node (node (lf 7315365933) (lf 9297996777246626889772) (lf 7315365933) (lf 7315365933)) (node (lf 1044949476249731208) (lf 1157522971909570598) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500509225) (lf 7231871352502177021966) (lf 66527500509225) (lf 66527500509225)) (lf 3539327))) (node (node (node (lf 7674638256168252850312) (lf 9298113859841822457880) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702859460773) (lf 8855364999165921312826) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 6051171642093026263048) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 7231862351899992031258) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073885339) (lf 8855364982673246896156) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393243) (lf 725162012505718792) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 97866064740366) (lf 14564384981) (lf 14564384981)) (node (lf 8523833455) (lf 9002956954059747770404) (lf 8523833455) (lf 8523833455))) (node (node (lf 3087335463) (lf 9298140884738121613342) (lf 3087335463) (lf 3087335463)) (node (lf 1564857) (lf 1157552657113350158) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 137452107808836) (lf 6376054815) (lf 6376054815)) (node (lf 3522881) (lf 9002956974950468698186) (lf 3522881) (lf 3522881))) (node (node (lf 7449600047) (lf 8855274920576303972398) (lf 7449600047) (lf 7449600047)) (node (lf 119860593516682) (lf 1157562554328760358) (lf 119860593516682) (lf 119860593516682)) (node (lf 1941613) (lf 8781532962685419290638) (lf 1941613) (lf 1941613)) (lf 6198817656675055681552)))) (node (node (node (node (lf 4899282953) (lf 7896107262643771342864) (lf 4899282953) (lf 4899282953)) (node (lf 7583703085) (lf 9150548926545760272430) (lf 7583703085) (lf 7583703085)) (node (lf 5436465167) (lf 1157554859760517188) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574767) (lf 8559982887014198624278) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116558702772370) (lf 6715371533333206204444) (lf 116558702772370) (lf 116558702772370)) (node (lf 105015642841255) (lf 8855392028460266979400) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262711230532) (lf 8559982879317617229832) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955257345633878072) (lf 7453367395972985421850) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915351) (lf 7895963155152276619294) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107741) (lf 11007172644) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 90170288537626) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105585) (lf 8707908129171172032550) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678565896) (lf 7896107275837910876200) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111747322053) (lf 1157562553255018518) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 137454926381166) (lf 761937) (lf 761937)) (lf 3514795))) (node (node (node (lf 13624369291) (lf 8855139800492854706200) (lf 13624369291) (lf 13624369291)) (node (lf 3624304691) (lf 8043618185729653817398) (lf 3624304691) (lf 3624304691)) (node (lf 1071978771065200842) (lf 1157554862176436328) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 140203773255855) (lf 8707610882799672016918) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782210711) (lf 9297942725255005323292) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 9372062995410194464846) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 8560090965708674318344) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 7453232293481722200100) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122608365592719) (lf 7600878300367170224158) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 17248911468) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 127554355527716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522841) (lf 8560235103986494619698) (lf 3522841) (lf 3522841))) (node (node (lf 8560081976655523119240) (lf 9372026945722454507560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7047094345) (lf 747687706754334756) (lf 7047094345) (lf 7047094345)) (node (lf 1777825) (lf 9224065669270903930894) (lf 1777825) (lf 1777825)) (lf 3391869))) (node (node (node (lf 927837191354318991) (lf 9297978751853001097240) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11363716799950966136882) (lf 9371909859828724056118) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965201) (lf 84671522357256) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 7748542320551616135190) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 9372081032898448162936) (lf 33539064487963) (lf 33539064487963)) (node (lf 122060287959190) (lf 8560235080896750436360) (lf 122060287959190) (lf 122060287959190)) (node (lf 114852675792886373586534460) (lf 8781532974780047196196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3557105701) (lf 8855337962174994251806) (lf 3557105701) (lf 3557105701)) (node (lf 9371806279240076607646) (lf 1157516373229092878) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 115460666966066) (lf 16980353237) (lf 16980353237)) (node (lf 3375413) (lf 9224281871739832057924) (lf 3375413) (lf 3375413))) (node (node (lf 1062952877965025444) (lf 9298140892434703007788) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1663051) (lf 1157536166049300518) (lf 1663051) (lf 1663051)) (node (lf 65977744687144) (lf 9002758783581515202574) (lf 65977744687144) (lf 65977744687144)) (lf 7600743184681767469072))) (node (node (node (lf 1466515) (lf 9372080980121890029592) (lf 1466515) (lf 1466515)) (node (lf 1499191) (lf 9150548933142830039098) (lf 1499191) (lf 1499191)) (node (lf 6040485971) (lf 7748272096877392019464) (lf 6040485971) (lf 6040485971)) (node (lf 138554908508340) (lf 8707601877799440515098) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 120409073868947) (lf 9371900838335818137628) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001260109979) (lf 882794046778015752) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564368585) (lf 127552879132686) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 9003074047650059616292) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11745435815) (lf 9372080983420424912926) (lf 11745435815) (lf 11745435815)) (node (lf 1548473) (lf 1157559254183215118) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 130855440597066) (lf 14967070935) (lf 14967070935)) (node (lf 3391821) (lf 9224434997425697816650) (lf 3391821) (lf 3391821))) (node (node (lf 97318524477583) (lf 7600959373956556062766) (lf 97318524477583) (lf 97318524477583)) (node (lf 59929625469003) (lf 1157536166854606898) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792233005) (lf 8707773007988211138574) (lf 68726792233005) (lf 68726792233005)) (lf 6715371526736136437776)))) (node (node (node (node (lf 40134926082057) (lf 9298086833846011674640) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 9371927869829187059758) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330891) (lf 1126007667640188996) (lf 61029271330891) (lf 61029271330891)) (node (lf 69276749652014) (lf 6125057705276382412822) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 1237015) (lf 7822176177757792567324) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9372026963314640552008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804051) (lf 7231862342004387381256) (lf 14832804051) (lf 14832804051)) (node (lf 1153058409375531192) (lf 9224254827052323602458) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86441664234464075638292494) (lf 6420241643651337650206) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091067) (lf 11141128230) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 111061009776666) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 7748515314347014651954) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402149) (lf 7896134297435675148328) (lf 128104447402149) (lf 128104447402149)) (node (lf 14228717765) (lf 1157522971104264218) (lf 14228717765) (lf 14228717765)) (node (lf 663585) (lf 7231799294908138962958) (lf 663585) (lf 663585)) (lf 3441009))) (node (node (node (lf 43432789811215) (lf 7822131139562495524888) (lf 43432789811215) (lf 43432789811215)) (node (lf 837769598330101906) (lf 7896107283534492270646) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1071978771065200782) (lf 1126027460996972648) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 62129722695761) (lf 7453286328980669349910) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386419859607) (lf 6863008536317934354460) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 9371909876321398472788) (lf 12416639157) (lf 12416639157)) (node (lf 6376054867) (lf 7453367386077380771848) (lf 6376054867) (lf 6376054867)) (node (lf 1144052860663316666) (lf 8781397866791225835556) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191210140627843072142) (lf 7379535385880762466334) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 17248977012) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 137449960325156) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 9224317890641246437426) (lf 3490077) (lf 3490077))) (node (node (lf 3959808045) (lf 7600842279266732589100) (lf 3959808045) (lf 3959808045)) (node (lf 128107132035269) (lf 1044925280483049505) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958121) (lf 7453223274187839537166) (lf 1958121) (lf 1958121)) (lf 3506557))) (node (node (node (lf 10035389090458612408334) (lf 7822320290746845429784) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 103915996995749) (lf 9372062982216054931510) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448465) (lf 107761266884616) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 9224281846451064619030) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 7822320292945868685340) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341787) (lf 141302814277665) (lf 4228341787) (lf 4228341787)) (node (lf 5973401673) (lf 8781695088973470040072) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180253) (lf 8560199067492894195748) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 98967590600869) (lf 9371873817837565493278) (lf 98967590600869) (lf 98967590600869)) (node (lf 499769) (lf 909815644944941070) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 134152364916786) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 8707908145663846449220) (lf 3359035) (lf 3359035))) (node (node (lf 1062952877965025444) (lf 7600878309163263246382) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6040436811) (lf 1044926381672955942) (lf 6040436811) (lf 6040436811)) (node (lf 16712016073) (lf 8560090969007209201678) (lf 16712016073) (lf 16712016073)) (lf 5829873768000938803216))) (node (node (node (lf 14161207443) (lf 6715326497336932417564) (lf 14161207443) (lf 14161207443)) (node (lf 3825655831) (lf 9298140900131284402234) (lf 3825655831) (lf 3825655831)) (node (lf 119861130461395) (lf 9224011622776840503304) (lf 119861130461395) (lf 119861130461395)) (node (lf 8120885303) (lf 7231871359099246788634) (lf 8120885303) (lf 8120885303))) (node (node (lf 8043618172539944263826) (lf 8855419025868775440412) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1126004373065261210) (lf 1157554855733985288) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 137448483930126) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118554334) (lf 8560090982201348735014) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1384489) (lf 9150368779262130241576) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 747686058896179222) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 129756465823826) (lf 14967038159) (lf 14967038159)) (node (lf 3391829) (lf 9224435001823744327762) (lf 3391829) (lf 3391829))) (node (node (lf 131404458745999) (lf 9298059828740921819182) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323595) (lf 1157552659529269298) (lf 130306155323595) (lf 130306155323595)) (node (lf 68177036410924) (lf 9002956941965119864846) (lf 68177036410924) (lf 68177036410924)) (lf 8855193839290336739344))))))
set_option maxRecDepth 524288 in
private def p29720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4438a8a5f14ba1c1c56e86970f521eac3d887190e361c7c3db879f0e6a023c42c81470192002c60d880f1793087422b8646811f1c4c3888a610e0e023c0468a4f1452150c57ec3110dad2b7615e82b710b202345144599862e152c34b86d70f52079e3dc87b680471c4438a8a5f03ce263c15d846f0e26095453087071792293c56e8c150b321a5c32d8a2900462bf460d880f003231360488858983716e41c4838700e12bf657e84a31f35008e388871714ba086c38a8a5f057609542f787070016065c3a4874b0e361c743cf87330c8e167c229845701922904407802310b1166638387130e22298438a8a5f04aa11bc0f3898f05762f2456e8a4f0e2e297410d86090bde16e42da859909d2191c520879f072e1c6c3a4819700160f3260ac7110e2e297410d871514be0aec12a85ef0e0e16e41c483870f561ebc38d871d0f3e1d2c323819708ae002c038880e9793196427285430d2e125480287a895bb079c38b87130c1209543888a4f15ba128c0048c1495bb1c4452781530e2a297c4c782bb07e21c4c53087170b6a17b41d783970202002c56e82490cb619cc5e44add8e22293c38a8a5f0e262984514839515ba3e5404880931836216446486910192152c18b8c338e5e1c6439c810883cf3e54388904303ce30ca5f5c50313cb12dc24341e78e221c5452f8a4109d21c5c52e84530e2609542f78a610e0e0e1c1ba865b056e30f434b85c10b7e1eac5f58c4d0e361e7c32381e704062792821c5e30e221c5c38986092086095438a8a5f14c230f432d8c33986628a2821c7150e2616e42da8671072e178c1e542558e221c5452f871714ba1c4c2dc85b50b8e172452082550c1219c47f4c3970795095612a87110e2a297c389871714ba172c4c783830c163fa4388871514be1c4c5308a290cb62cfa12ac2550e221c5c52e871514be172c4c78085048630ce38b87131fe2182a12ac7110e2e297438a8a5f0b9229042e5898f0b8e17bc3898a610e0e0e1c1c19043208a08cc305860920920e5c52786590a8630cc0de815302ba28a418882b704aa1b5c3ad87ad0f7530ce389871114c21c5452f8a4f0cb21c5c52e85c91482172c4c7802718663fc404c50498e221c5452f871314c216d42d784b5149e196459f50478e421cda822d0430e221c5c52e871514be172452085cb131e17bc3898a610e0e0e0c30586091fd228a432d8311208a0e341cb8a4f09ca150c36b87bb0e361e0424b50458e221c5452f871714ba172452085cb131e171c2dc85b50b5e12d41ea8027013a40fc04c50438e221c5c52e871514be172452085c70b7216d41e587170e2618243888a5d0e2a297c2e48a41072e19c2820c0dd0d522eca5e4cc1b00122f22619c07900e630ca81fc5af07120df403a810e98672e5461987110b6a16a426884c314ad40f617b903b8102091a81ccc4303da2f9281bc41b18a140d60198104a0671c5c3898608a063020c817c033000540b60e481c2a0571c442c285bc81db154c076810e81e70d24079813ca053179c35048ada0520c2c18388aca05322a418a88d8820311840805009a0120422813c1eb1a8503ae1ba85a9027903a607580e90005409629c90078b42401c24b47598eb20962811c14d021d405e10f81da82030e5c1e640ff8202000407f494f88b615e480b894f0b7a0f84810c4f70741407e143823a8cab1c5c2338654a03b0e5c2aa840aa03701d400150198e2e195280bc54d0a9e0e8280ac76706d5404e31e8620929f116c21c4927929e010401f8926929f253c01e89f6a007400c1b5501182ba06f2807c7210f31403610085c30409402e38d87aaa013168439c87b90f1d15760a6855ca00f1e3c802c7b90efd1e5638f87950b4115660a68559021d15762ae810ea0071d94800c7c50f853ffe2f181bc9ffb3bc42898ee69ff7178c1ea4ff98f721d627fbc4fd0d3d3fd61798297048d3fce2f586a09fe3089c190815d03a93fbe0a78fd30b6a0e2a7f6c10904b21cec7f5c7ad0eb53fa60ae832104e93f9e0de85c103653f96190822707153f8e13481669fc30e5c1ea4fdf8ab61baa7eec2691fb7066c0b24fd984c609127ebc4fb1fa53f56131809481ab053c27f80d49fa7053c06a413982960d2409c4fd180f2000a7e7c7c50ebd3f363dc87389f971c3c3228fc986d61e843d1876a9f8f1c2c38785fa9f8b128c2424fc38b421e243e2878c9f83098c1338d3c9f7f1e6c3bdc7c50ef503c62d785a907120dd4078853500fe04ea7dec5af0b52021404085349f771a3c5d84fb983d6071a7c9c4110c712da67c987130e221af4169871716d218e40f081c696d32da420887130e221aec28183df16512da638987110d76140c7d58b689f6f00d47dac07700053ece2088fae96d33e4c38987110d7614a435e82d30e2e071c0f081eb0c7210d45b44fb1883a0f7a7d7c4c107593eb624984769f57130423c4fa985c23e627d3c1ed03853e9603980029f47100c3044fa180e603027cfc1f302e53e4e38987111f261af27cec18702e13e6e38b87150b7216d41e685ec9f330a1411d4f97849e08e27cac7150e2612943384f939f1a2cea7c8c4a307413e3e1f883dc9f1b0b4c7c24a258d0228927c5c7150e2609943394f8988360f7a4e2c7170e26271438b87130bea17dc51149c5938a17c44e14f8780fa000a7c2c1ed038d) (ReplayFast.packedGroup 6 0xadc3898ad50cb61c1c3d486970e5e410c0c88874901f2ad400141918b8e1c4438a871715a60adc3898ad50cb60c5c2a5838707062c3c40780cb02a62ba40de8191136d410e15b814509da0312527c147149d401638a8713094219c27f6c36b018e1da4398c7ad0e613e6e3b4836a8f57051c3d54c4d8e621eb43924c459586024c51747858e3e1e1261ec7130e221c5c56a871515a6196432d8ac3012228ba61bc1f117cd1d763e2875c969314d435186d2956b1c5c38885b90b5e0e241c3837d08160f9401a803707c62b44036810f01d62ad4414890912ea00fc06d8b48986717bc20747358f2e1cd260dc2110c8d305e01a8002978b2c140b24aff862e042257ec07909052b7632d8afc954f1c7c0a3873501912a961c38383202129863a0878c94bf1684393c7310f5a1e4238ec71d0e4d1e2e390878a94bb1e6c3a0c7c50e8129662da85a900f201cc2684a4f98660322521c19d02c9290614380229453032c03980bc8eeb1e7c4c790330eea09cc12a89c9182e00245e249c98e2e1c4c38889c914522b52516c51508f128a62fa89da93a317d459b49c98e2e1c442f885f713b1263e25983a08f5f0f1c1ce472b8e421caa3cfc79f0f5e40cc0eb48c9857a1d2a3d7d0330e221c4c55487170f5e2a92407c1451fd91ede13981668f3f1e7c819838706fa076c0b1479f8e221e7c51690330e262aa438b8aa502ba1ebe10b89d08f3f40cc38a8711154e1c4c55482490cb61e7c3398c448f3f1c443898aa920661c5c552838706fa17cc0ed89d08eff00cc80d47758e2a1c4c33947738e721ee439747598e3a1e821dec38706fa075212ac38706fa076a0ebc38706fa075a10bc5f3166d008e38b87150e261c443838a6114ba297c12a8a4108a613a42e4875910b2051c15e80231392085c2f986470f3e1c6c398877f0191008e388871714ba1c5452f825514821724011871314c20e1c1be87730cb628a41de8a430be230dc0eb87170e2a05742f643bd8efe1c4438a8a5f0e2629843b9865b14521d6442c82bd0e2e297412a8a410b9213a422980230b7216bc1c3837d081e077c1c6815302ba0ef44c787750436065c3a7c7210e9d1dce388871514be1d6442c82bd0f6e1c5c52e825514821724274845300461c4c53087070b7216bc62286970be21ebc521871d0ee61dfc61e83bc8eff1c443ac885904aa2904005801b1836203a3acc77f0e221c5c52e871514be095452085c909d2008c3898a610e0e0e1c1be8a4f119202445148311056e1a5c3d481df0e32054c3ac48c98efe1c4438a8a5f0e2623245304a4f8f6e1dfc388871714ba1c5452f80230e2629844e485f3188a232632d8a588f6f1dfc388871714ba1c5452f825514821724229871314c21c1c32b8673149e272410b85f3062a191c3ce87190f6e1b5c2a580931191293e52787150e261c5c12a86730bda008c1c3837d14ad293e388871714ba1c5452f825514821724011871314c216e42d78c370be2290c527840e94b302445144a4f89661dfe12a839f0e261c445308a4f0e2e297412a8a41004616e42d78add0be20e3c60b42558e222bfc12a800b0b7216d452c877f072e3e6c1ea477f8e221c5c52e871514be29644c785cb0576008c3898a610e0e16e42d78a4f0cb213942a186970f521c643bf8497187b0e342074c158e2a1c4c3384b058116000a12ac71104aa2bfe52187110e2e29743898a610be2008c59b42558e221c5c52e871514be09542e5898f14b3008c2dc85af081e0e5c52c4ae1806e000a52cc7130e22298438a8a5f149e1964011871714ba0e1c1be8b37167e17cc33c8a5713911eae031874b8e4a1c6c39880c884ab008c388871714ba1c4c53085b90b5e1eac2f88a4314b21d2c12a840e94b31c4438b8a5d0e2629842f989c900461c5452f838706fa0aec15b898f1452295e0ae81de8e971c4438a8a5f149e1c4c53086590e9619c4582474b8e221c5452f8a4f09ca1c4c53086590e0e1a5c3d7871d0e961c5c52e87ab0be2290c2f989c9004616e42d7838706fa296420781df078e054c61e81970cf205744c747ab80461c4438a8a5f0e2e29743898a610e0e2bfc61b83c714b230543cf871b0f562b8452b8a4f0cb2139434b4a578e221c5452f802315fe2b8461b83c70e2e297452c8c150f3e1c6c3a48c1714ae13b442c8027131e00240cb4ae185760af44c7802710b1295e0118aff186e0f1c388871714ba296460a879f0e361eac3988ae10e2a297c3898a610e0e1a5c32d8a571452031c6264c1580461c4438b8a5d0e0e16e42d78647089e2b762078a4294b3086c10e898f004a203a52bc09f0e2216d42d484d70992295a12ac0230e221c5c52e871314c20e5c52185f115fe0f1c61b408f8d460bfa011c7110e2a297c38b87130b6a16bc3048023011e139427484ed149e290442c8397096a0244339408f80461c5c38986090bde1c4438a8a5f14c21c1c2da85af0b52023c32b86590cb6293c51484b50122024c20188591192051c2a5831704aa1c6439c87b7020e1b5406b853314b2145428b8c2084ab1c4438a8a5f057a051c2da85a90e5e031404f84c909a6295a047c2550bde1c4438a8a5f0e2e29743898a610e0e16e41c48387011e23242a583170b321b5c1b182bb057a1edc4c788590e321e74323845308ae2904407802700e1023e38b82550bde)) (q (ReplayFast.packedGroup 6 0x21d6389871100ba0e242dc838710e91e86010880f00ba1c4c3888707071216e41c38b6f13261e84322887588ae01b441547a180161c4c38887a10f4621d443b80cb12e921d63998adf0e261c4438a8ad70b6a16a415e84ed018e132404f8874901f01743898711043608744dc8025105500863898711004225dc40749938e261c442dc85a90c26109c21f8ab8920b16e42d4838706ea24124bbc0c312ed008601089778056075e2dc8387071201b2010c7130e2216a41ba8389027e25dc0a1805d1546114c00587170e2a1c1c4ba85ed034a06bc010882b043a264c03087290f2e1e940eb85ef1791075e5a787130e22075c4ed81cd16e1264e3898711070e0dd401e8201144d25d638987110b520dd41c4813f12ee16e45b78b9102262e9c03a8003006e25d2482c43f040e24124bacc250872107455c49058e261c4455c805d144e1864389871115721c5c513863900822dd246dc7a511731e5c3944895843a115c02f487589ae2b3a414cc2f1722130c567480f819621da3d4c4b3073d1dd6298853507ca406a3b9c08700051d9e38987110e2a2b5c2da85a907060dd426982a3159e19fc01147438a962bfc3a186d68eb7152c18b86d7020e1d0e3df873f8f2e1cfa308c611120a236c06f88948c2318444a680db15011ce65d7863d174d1c8613382448e331c6417382e118111c7e06f8bb28e371c843a3471997660b8c5cf465b9f92191a32cc05d0e2a1c4454485cb1325184606e80d912e10ade38882b71171125e17381c4856f1c4c3888a27143e41044fa419181ba2eca047cbe1050a2ffa044c27303a901760448b3f011e1c4438b805d121240fc38987150322203c33c41918e221c5c02e89090126305208fc2630131023e39c80898e221c5c02e89090e262b5438a8ad30cb2196c622405d8e261c4438b8ad50e2a2b4c2dc8389070e0e0c1be837500ba027c04780711fde20a443a80890f3e2ba400c89b70eea2cfc32d8a2f1fe20ada044c7110e2a1c5c569838706ea0df41c1805d013e023c7f78875057a13b42dc838900e220a4044871315aa0c5c2a5811f0cb22b0c24b901d153e006c0c8411f967e16e404485af08161c4438b805d013e16d42d4900509a62b342628b30811f1c4c388871715aa0c5c2a5871515a6002c0478ac3092e047c43a84ed0e311386158817c83230514270411f892e022438987110e2e2b5418b854b028a1c5456987070b7216bc1c3837d187a024451781070e761cfc38d871f0eb61efc08f86d702a617bc0ef8190892f022402e809f0e2e1c442d785a907120dd406b813b12ea036c56885330c2221d461e8f95167d023e044805d013e1c4c388871715aa0c5c2a5871515a61c1c2d785a907120dd432c84e5092e035c09d897501b62b4429b85330d4611bc36987bb0e36023a24bc7110e2a1c5c56984e50e262b5432c8089062e152c0a285b90b5e041c39d871b0f02125c1c6840b0e731dd459f4719828a0af4270c0c90ee6041a044c08900ea2b8404442b187060dd4151408980ba027c38b87110b520e241ba813b12ea022456880db1625022638987110e2e2b5418b854b028a1c1c2dc85af0112138443a8c3d020e2ec439f87750e3e1efc36b82b11865138602e87110e2e0dd42d4809f071204ec4ba80a30e2a2b4c27680890a061c4c56a83170a9605143088ac30cb2041c39d871b08f2023e3c0849481131c4438b83750b52017404f8389027625d41be80d9150e0224561808f09c10226388871706ea16a402e809f071204ec4ba861110ea044c61e8089006a0f943ba8b768113022400146118e221c5c1ba85a900ba027c1c4813b12ea16d40518acd08f6134a044c7110e2e0dd42d4805d013e0e2409d897501b22a1c2da837d00ee0bf4351852909c22b0c04488750146134c56644e18e261c4438b8ad5062e152c0a2871515a61c1c32c86d30f7e1c7c39f8afe86b31c5c389879f056f18444e48b3685630c5c2a587070b5e16a432b9005169109660428002832310344e4879e823f196c15b825880bb017438c87110e2e1ce43898ad5062e152c058c145021101763888717028a1c54569872f00ba21d427682bd018901763888717032228bc38a871300ba30f404886711729017638887170b720e241c3805d1052032c038405d8e221c5438b8ad3156a2b34270878f0e861c4c56a854b028a1c1c08f83590562008c05880cb12ea15bc2d0805d0249047e3d487110e2e0644517871515a62ad456684e113b21e3c3b387430e262b5418b854b028a1c1c1be837506d6032c33f8023016225d42b783350b422a1c11e82f901ae047c02ec05d15d1276638b871106c6086410a89b713b21c4438a871715a61c1c61e80cb154a1a5a55ac7110e2e064451787a90ece1c4c56a8317028a1c5456987070b720e241c380b3016a25d401182b106760dac61e80cb012201c4561882909ca086410a8697136e2764552c5c7154906463a1872f0e261c4438b8ad5028a1c5456985b907120e1c32d904310ea06442c784e109ca2b345618089161e02cc05a897500460cec092803b00da2ad44144b0f972a1dd4407c4b3101d2ad638887170e2a2b4c0c884e9153e1384566858f0e5e410c43a82b70ece1d0c3898ad5062e05143838b0f016602d44ba802306760dac092821900b626dc0138ae883231c4438a871715a6) (ReplayFast.packedGroup 6 0x3e41f383e500da18240ed8359042e247c59d40f981d61c4438986bd05a62ad448f80f9185606460f881c681d703e407580371651043e3888021143e1aa44fa40eb956a00ec48f87170e2616e42d4871f0c16270421f85af06fa0e24087803b070e0dd417f82050e2e1c4c07583e5167607c40c882b70f4227a45cf8b4281d70e2401d83870b7201b41ba80eb040a1c5c38983591676085e0f887a11012281c10b8a0a90131854404803f12591e864e18615137d1c7e55a803b0e2e1c4c1c3837d0e3e2c2c1f187a08e3f26f41be837505fe0e2455a803b01d60e1c48f82050e2616bc08789c5056e28740c889291416281438f89e8943b1c4c6288ac515a5064615b87170322185450e49c58392247c55a81f1158a07124e0cab5007600e24dec7170e2616bc2d4838706fa14dc1f287a0923f2ad401d87170e261c441c3837d06ea170c55187370c6a00dc1f183e70c121aec0ed82ff06b2247c59081eb137a27bc10b89f2937b2ad42e1803b15461c4c39b803707ce1c4435d837d06ea0bfc59081eb00021c6412389bb84ee05ca48fc389007603ac55281eb137a270448f89bb138a037c5d44aa58e262fbc56f8b9c81f32ad401d87130e220e1c1ba83d715862a8c1028ae9154a03e45bb8b3b03e22d0c5068a0b0d4a281207ccab500760e1c5748aa506ea0f5c551820515861c5c38980f91692182c3b38b77172a2cec5a18b9f03e227a25cfc1bf0d4e282a5cac71713a626fc30b8b3a96ef107455a4b498a061c5c389838706fa076c7c7860895d32ad401d83d715462b0c389871115d21aec2818fb095d30e1c01d8375040a0f5c2d785a906fa0bfc29b8ae9169227a453681f115992d261eb85af0b5214dc1c4803b01d6108c5668945008627b2574c3d70b5e16a429b8389007603ac3898711158a07c42118929141a282c502871f8d4e1c7a55acab515862ba259bc5b90b52170c21b4adf85ce275c35289ce958710442dc85a907ae2c2c01984370e2e1c4c2e18b370c162b7c1eb85af06fa1d9c2d4837505fe14dc5a48b3f15862d3e589851716852b0e38b871315852d261eb85af0b5214dc3898b131686145c4eb4b3f96260b9c5a14b378e2e1c4c1c3837d03b62cd63048b0f87e20f6a585c5b90b522a8c21e4ab5956a2ba6585803516512b4e4f686a513e52ad63898711156a2c2c5698ae90d76140c7c48b3a95ff06740b14ae995a60df4019837505fe0f5c2d785a90a6e1c5c3888b4316260b9c28b8a6d14f62a0430a8b3a95a700cc38b87130c161c442e1863903c22b4c56fcb6916412b4e1be837505fe0f5c2d785a90a6e1c5c3898b4303862c4c1738517158729ec10b8a7e93af273435389d6956b2ad40e487170e261c441c3837d03b618241f88ac315a61af456bc2d303892b4e0e4895f0b5e00cc1be837505fe0e2408787170e260e1c0ed860907e22ad4568c3d70b5e16a429b83dd07b62b340c8c191116b186c30c805c83231c5c15b861513de22d43558190959b2ebc28b8c50958b2ebc1738c5095872dd455cc41b07b52ad60e487170e222aa631c895f83c2070a4aec03f008224aa494c7170e22257c4ae861712512a9638987110d7a03e435d4aa38b7216a421c873693ef27dc5498617151d1e2649388128e6f1c5c388838706ea18e42e182008a371c2439687370f8a1dc43e187890f321bdc28d84150b412a1e0a282b90191298600d82150f552966387821b0b9a191a517c22900d928962bd8704942f160426749e393c6289450b40d181a202621e8c299048e0d2405c43cf879e16cc1e84a2788c2153c2de49db8e1e19124ecc46900d927261088642932719bc2ab86e692ef1c4c165866b0d3925d611481da920b021424348c9862e1b5243bc58906aa1c1243ac5a30b4e1032415c4f10afe116c2de478b8286111402187478b4229840924121824214643c587469053181c1d0410982921524084480f828a0c4c084474b80f212942424727857a13b4272c5a10e4e0312010c5af0b721394407840b004200d43a5480f870e0df481981db06b11e8630481da8ecf16e42d7838706fa076c206835889cb017438887130b720e1c010874b09ca00d42d483750b8216fc1018437144e2ae430c8b3a8e9b07a47e5474b800601dc03980790ecd1396010803b0e261c4438a8ad700ba16e42da874d158a13943a585c90b962a8c4dc83d3004a009c005880f105621dc0a48457119201823a6c74d0e971e843a580028f431c4c388807300f22964414474d804200ec38987110e2a2b5c02e85b90b6a17242e58aa313720f4c1cb80250016203c0138aa9105621dc227872982921ca23a5c02100761c4c388871515ae01741c485b90b6a16bc1be8033021e242c0a28b350b92172c55189b907a60094005880f004e20ac43b84570e530af4276874b00c101be5bb868f16dd008638887130b720e1c1c4802100de20ac2da874d0e520f4a3a6c7110e261c5456b805d1546172459a87110e2616e41c38389004201bc41587298b821e82010c7130e221c5456b805d001600842e485cb154626e44078027004a21dc41582bd09da075e22b87aa8043008440788750e221c4c0eb882b0292002c3a687970e52018a3d0c5bf12091d36388871303ae20ac01087a110ea203c005871515ae0174383874d0f4a1914309890502d206944dc82bb0329))) (q (q (ReplayFast.packedGroup 6 0x18f42e48c4914ce1bc430447078e2e008c30b8a388de3100c1e544d1916a1c5c3888a6f0c2e29ca0e0c0f10042171c2e2402186fa0dd417f80f10e2216d42d480210b82310461d8ba70dde0b9c0e082b70536135c5c884c914f10ade3888715151216d42d48023048e19fc03e84d714f107065d382e717fe070412ac27704750706388871518761bbc54480eb0b6a16a401189c30cfe1c7c53c4021870e0dd4078820306fa0bfc03781c1056e095401084110e2a1c4426889f513e219ec1ac89ea89a32784562402186fa0dd417f80eb0e2213445f38b9d0dde0b9c01083e1150214545ed8085090a2c1412244d1882203ac0f68faf04b230c21acc4b707590ade5f78359137616d42d48247137e01f404284d084ab03ac15b83ee83830e1c1ba80f104060df417f806f07ae03ac38a87110b6a16a41c182a10e32070412a87070de22f9c5e786ef1512008c33f828714f22e0c38fc9c1099d008602e80210e2e1c4c304879f0be240e2383c37507060a8438b87130e2227d44f989ef13ba1a944f683e10c12279c2f8871e8de307b47cc8c0684ab0dd41c182a10e22191412a8be70dde22d453946458e2a1c444fa89f10cfa277212ac37507060a8438b870703da078c6038285004628e451986f1089219147df842a838309545f740f180de0704075843507de03c415bcfbd000503c6075843507de140c2e185bf06fa0dd417d89830a5627444e982b717062fbc5e7828701e10ade4de85bf0a06274438b87110c72078415b80f18b6a16a426785c306ea0e0c1508713004603c417186a717f6130452a49d19f5630ba4c1c7170e2218e40f08719038d03c62e185bf01d61c5c38a8387070628e451d85cb0b92260c5188003037603c40128052938301fc00149bd850a0a345c242559f3230220e0c5c30b7e0e0c1ba8b6f137a07042e18b570b7e2dbc08787170e2a16d42d48b4709ae0a342648a5304aa29424decb5716f21c5c38a838306fa0dd417d8b5b05420a141718a39147609562e5817083830a9c087c0eb1f0d03ce52889890b96294a037c0f301d61c5c389825500de2d846168c2b021e170459b8c250dde017431e8c270c1607244de89c102f6070416982e320762fda4e0c7110b6a16a44048b8b09ae132450d49bd8e2216d42d481e1116a20245c584d71379043e12a8c2b17ae07b40878c2c8f430a0c11d435998a207b45f7406f81e6095403783590b822cdc4e087a102f605dc4e88081123e091a4f0c6ef0c45274638885b50b520df41ba82fb13a6135c4e889c3138a1bbc32c82e3170a106c4de49d1a06e274460449d380f61d9a4e8c5b50b52135c5cb89cf89920a1c52247a1966e03ac2da85a907060dd440484d7137e1e8415149bf8e2a1c444df49c181d616d42d481e11012135c4e087a10e2a1c441be837505f60ac44e288b50dde008c55b867f156127165c98c0709920b8c1438a34938730ec5c88bff0dde29024e0c5a90b6a135c38b871118a240dc5cb84c9125b2ac430b8aac86b303cc12a806f01d61c5438885b90b6a16a41c3838306ea080c1ac84371012135c153892d137f278c4df867d0cf627824dfc7110e2a278c011867f143524b61c1837501d60e1c1018809054e16a42da84d70f4224b24dec4c9156124b6388837d06ea0bec49681ed116a1bbc5e782e314e524b65f38c0717260a1417184c9146920260938058821f1e841c3837504aa080c07585af0b520e0c1be82fb05422024377810f0a6224a6041800290132f9c603828505c6277239cca391476172c4c1435998a22fbc0f68928856f0f9c604406f8e2e1c5438987110b7216d41c3837516f22c2c5ba82050dde017415b81ed116a2d5c55b85c116de01bc31e85c90ce22dc45498fe90c110ade388841b141909561ac81e11546170c4968809038e1c4c38885b50b520b4c17182b70e7209545fd84cf09822b1c3538ac8925b170c494cbef10120f9c6048255123f0b4c0e343e7850a05ca1accaa30b861c5c388837d06ea18e42088359185a202448f83e705f602041d684b70982121c61043e797ae0e0c1ba825517ee0a8414283e6923f0b4c171825517ed20262d785a90a621ce6041876686b31c5c388863908222a8c2e1837d06ea2d0c07c83590e720bec3d0c0810ecf03ac00147398ece0e0c1ba825505420f9c39c871e8ecf1c5c3898b348e731c5c38983db038a17dc2fa8a848e3f2f941428c0087cf1c4c0118a370d4a28f21acc3df056f1aac354802084ab03ac1c183750102091c0828127054d03e628183de81e703cc07c42178dde196207ccb43038e0b9c58940f383c20df41ba82ff0e2e1c4c079821701f218241f8855d15a1085e2d785a90a6e30b45d18c2b05ce07b445a8bd7166e085a07cc0f30b5e16a429b837d06ea0bfc2dc8255168603e415b88b5086e085a15bc7170e26310c56689cd14f617cc53f42178e261c445368a730d4a29c207cc717158a06fc17381ed17522e742e08b370e72106c4e940f383c21c5c388863908221c4c079860907e20f6c59440f38b5e0df42d4853706ea0bfc38b87130b720e1c0ed840d0ece03cc0df8b4301f21a945a78a8514d617d461340f98e2e29ec4e88a6881e716bc2d485370e262cfc4e689cf169e1a9461640eb8e2e1c4c38883890b7216a41c3837d06ea2ad401d891f040a03ac35e86bb01e6) (ReplayFast.packedGroup 6 0x1c02378c7110dfd1ba638986e88dcf1c4c37346e58e261b9232cc3270ab919165ee8bdf032a0dac3b485b98f5a1d22268c3f709a116d625f823a89a30fc41f983f509a216be1b585a1201e1dba268cbd1131e2fa20bbc17709a23cac7968ec51e5e061c0e68f9d02b609dc1468005049238fc6598073019602f404c84b70b53122423a44d187120a1476e8f99097f0b4c26084418d1611e4376843b8a061b0a0bbc17708763d047658f39030e05bc0f58de102e209dc1468e45000a32e403980cb145202e425b812708f2144c748443b9aae10ec22084bb839a070a220cbbb177a070c0e381cb039e05cc144827d06d61d943b787c50ee21d7c3cc82e90a2611e423b83dd097e12ec2a083f30b4110ee0f4843b039a0714220827d02d6056c6ac8305098211e4286851305d21d8c3af87710f8a1f3c3ab82570d1e174c341870f0ded11067ce8d58887707ac0f481e303c23b246dd84c108f2144c736843b04ee0a34710807b024e01bc07880b909ea15fc267443b977a2eec34586890d2a0ef637685030a1a1b0c37b82d30f8607143e281cf05631d941b5417782ee0ac41c4c28502ad0e1e1b587710edd0e0e1428f9c85630a14775817303d637140f082851f320b4c1708e770562140c10b8e29098a1a2c1bec6ed0d850ac623c83df098a10440788e2882ef0a140ab81771a6a0a147cc82b106eb06fc0b942b19f320b4c1428fab0a061b0c376868502e2172c2fd82558d8a1b0210bc07b024e40d20bbc2851a6e055e0b88157046d03c6019880881d711042d3843a811f1f143a84025830e093c0ad402389920eb2010c02501d624a41be83750e3e196417d85a90b72008401d80230b8610fc047817902ee009407587190c8a134462889c11305008e38f808f02fe008401d85b90b520e1c1be83750402196417d89bb00460ac421f83bd01e205bc4bf40f18e261c444f48a0d1416277c35388b517dd008e38f865913760df41ba82fb004a008401d85b50b522a8c26b80230e32020c078402386ea0e0c15087150b6a16a412a84d7004628d433d8a3a838324e401f880c815f19ec3408a46811f1d9c38f838706ea008401d808f0b8608140e08024811f0e2438f86590042023c1de85a90b7200ec21f838706ea080401280eb070616bc0798217054202ba2d7c37d06ea0bec010808f077a16a42dc803b087e0e1c10087150e221c644f489f113ea19f42d7408f804216fc5f08737011e05ca2d7c021077a05cc4bf44e184ee0b4c12343898ece0dd41c1871f0542009438b87150e261c441be807f0106095417c86bd0e321ce20e0c07f09c1043e347868881e714ac1f740af93be1c543888a0d0cfa2822012c02100760e242dc85b50b520e1c1ba80250b82170c2678205021e26f437889c303e226fc0bc80f300da02ba087c5a90b5e16e4010803b004a170c21f80eb0b6a133c1c38375040a043c10b83ef0e221c4c0e086bd0eea0faa0e0c021004a170c2d485b9007610fc2da84cf070e0dd4102810f042e1c7c4f1410f8b86170438b87150e222ab45588aaf0e0e30ec33e85cb148a05e44cf40af8b7216d41e98767015e00a2079c715038100960878021007616d42d4838707060dd426782a1004a081c1de89be804b043c1ba8383054216d42d484cf004200ec1c38201004a27740f589be804b1c44389810f004200ec55189e30d7a0e1c1ba82010b7e0e0c15085b50b52133c4df873713ce03cc0dd89d306ea0e0c150803b0e2e1c541c485a904aa04fc5288a53138a17240128a3e81e70dd41c182a101e6274c12a40f38e2e1c5407949e78e2a1c4438c8a7914ee19f451a49e38e261c441be837505f60be429786ba937b1304617497f884e2f9a10bc427137907060e0821712fe17244bc410f8b6a16a4267802100760e1c1ba8201021e0ef44df827713c6270c7cf89dc93c726fc13b85a90b72008401d843f0e2e1c445018a15143618540b98be6877b07ac61b410f821e0ef24eec4c117b51cde0f58be0877b008401d8737082216d42d484cf07060dd415383bd16d23ebc5ed43bd8f3e0dd41be82d305fe02041218263070e0dd4010803b040226fc38b8713077a182c01081eb17722f944e8c1cd03892716406803d1271270e2608c30937b1074615497d8d8e1ac2496c6ef0d65070638b8715038122d66048283172d1c1e38b8711125a280a010c71f00411bc626084c917190ade14d80c080431c4438982b7004119663888713056f1aec35e80eb06fa0dd417c80f7000509564de8b83050e2f3a10bc5cb0b9a27f20e0ca2112fa173c4fd40f18a56121a010c02101d6406a037c07b024e030202ec07b00050086078806f06fa0dd417f802103821bc410b825500ba0b9c377865902f20ada02ec5c70e2e1c5438987110b7216d41c3837d0dde017431e8ba90c12182c20183cb174207541d98f8b1f762a8212ac76701d63ef404283ef1f6630c210bc719038e0704378871900420df41ba82ff04aa22d43838179042d22d645a86ef0e2a1c4402e8a890b9219fc1d242558e3203c4603825501e21bc41be837505fe260c4ddc0730ecd260e2da85a909ae2712378c02101e201bc628871f0de11e7e03b82468e3f03ac7da46f186fa0dd417f871918121bc438f8617038d1c7e38b8715150619f411d46f18b8e1c5c38a87130e2216e42da805d1512)) (q (ReplayFast.packedGroup 6 0x40f413b83ab14671a24518c5cf02e128be0c381cd1f3a056c0e282770483092416982409443184c2f783d708de1a8c0bb84c10f222882512ca1b0a060f72510c4bf1a45287e0f581c28a1b143450e868f0d061bb435d8a1b0d8a0724331824902cd28767b38a0387660eaa320c6890d0613fe384833d0f8a1bda239c0cb005d0ef60c789dd0b861a8c50a84ff17562eb4260879708e60f7432085030a1a3abc34786890d06286c19e83bd03920ab450e81668a1b271450d447387e20f641d0848908e513fe0c789dd0b86130450183dd07b61904281850d0a0a13fc50d81c9039e059c0b1824902fe05e481e8a1d0e1a1a3c349869518963d2420985af05ba08e250ec6830bae1bb41d786bb073a210619287048c7f0eec1d544ff8c8227240108a1b0392073c0b3816304de05fc0cc819d08ea12241d0839f08c20ebc1e985d50bae16dc26d84f109fe1c3c31f86950716270c19786c30b5e0d540a181471081286e0e285ff05a609522d4c5a9073d28562898a0d87ba282623b83f109120e82503c273148528161fa8d6a94070fc44fec5a9074127be0e489ef13e305fc0b149ef87e217d41ce89eb875e17524f1c3f107420e7424483af0f71277e347866493bb063c2e184c113ba13044f18f8308ea122424989df1ec1278e26089e293d310741ed49e793760e724f1c475091201d41398fdd013219d4280869e93bf26ec1cf49dd8f223aaa4ecc2ed0489270e17789c293a71b0c36086fb0dba0e2a4e4c26b1fb527160e487b693870bd41c549bf84da059a0c7c5c31b12063c69d49bd849208e24ddc3af0755063e35181cd1f8e07140e182d303c213043c8844104ee05f40bf815b049208d40c782411805264e1da83aa92ff099c268437d86521baa186c07d0536091a155c2e104750056155837d061a3af426080150f223a123d6c2e10a3708e40e282490392059a00ac0151e0240f4268827704ca043c78d40158f5a0f74282850307b6104406b8be30d4610746e989391c6e0a1c11d868b0d1202ac1d582dd0d261a5400a851b01911eb61f8847508f212241ec83a7075e0ecc1cc8f0a861b0df43d6830d098225fa4c1c31b03b525fe3c88d18912b124c23a46418c82072c2fe478b867e1e2a43bc0cb012d1f163ca87cc861b0c3426087c510ee0f7423a8489112a09dc81e83ab07220ebc1cf8efa912b1a8c345868908821c2434a82d305ee07140e38bcb03960d041de47c588f211d424487c507b614142868413112a08ec1438d04912b11e428182d305aa0b7422086c10d860a1c13d86c50dda2e045be889492531b1431d85f8861b1304186880907ba0f6c2818411083a24e46e68929207a1a3c13b8688927303c410b81e1123d24a66e68dd7116b0994268430d898221dc1ed8411116a08ec11c81c5038e0a0413d830d03960784078841d16aa2d440fa87538ea61d2245ac3db08f2140c16982d505ba085c45a48c98d8a1afa45ac4790a0a1434281841d08262d545a886c10d86110436286ed04f622562fc86830c821a4c2d7487788ea12243e2480988f20f641d647c587e20fd41d08d428f87353c3dcc68f0cc217c42e847ad855634b21bec2ab1d760df477f826309a23a0c3d1c4c10f21134617b808104890df6260837d0f223a0a1becf1706fa130423a84790a1a2f7c5ee86a304760a0413d81c50472072c0e784d1070e1a0c3e786f68f3300cc02e4797874e1d861ed8687875e0fc41ce437d898211e4281847505a60df41438e35042e1e3c6e8437d85a608dc268837d0d0d134612484890d1a197433a8f18855713441558f0109821e4474284bf85ee40f413b84408557134435181cd097e09dc0e181c51f8e13043c887970f32063c0ad8479075a0eac1ec85cd0bf9063e19c82ab060a1d84174868f1f9e0ac40c782110ba51e665e5903d17311d8618282e90ec23fac12b47979dfe40f4741479380fa091a25fc1cd097e07123c8c51308f113462688d4a8f1f10741d646458c8616d63ac876289a307340e185b504f60a040e681c505a608d416a815b041a001432284c108f2140c286837d0d063f1c2e5868f0d2613442fe451b8ae2146a090c14302411e360a290088f0311545304727828e1c9a3a1c1450e85166638585988e231c4443b475b828a1d6a079c03701e51de62738a868eef1c3c4e443d180fa0f423bac70b11911dc63868adc8edf1c3c60d47158e2a40a23b6c2c71fc91dae38a8ff28d2f1c3434b4107828a041a37bc7090ded1b4638586d080c70524031405f8292017a323c70f0c8d03260a380c8818b051c06240c7828e031a369c70b0da51b5e38586d68d9f1c2c36746d58e161b52321c70f0c851d163cb87448ed31e8c3bc47538f461d4a3b3c7ad0f011d963dc87768b431e642d047638f2616823afc7910b411d5e3c785a08ea31e342d0436b8eda0daa3a4c76b06d5048e0a1812280c30524030412582860492229c45314b11ce63888a248e271c4c4c947378e2a3fda38fc151145d1c660a889d88e2f052444a47078e1e2f22080c4f7020103b60a680ec8e0b1c4c7ef407182a201c2035c15100d501a60a8806880db0544036413f829604fa09dc14b0275194e38b86528ca31c5c32846eb8e261baa350c7150d411c0e38887048d3f1c5434f469d8e2a1a7234dc7150d3504f60a5813c8e031c4438146ff8e22) (ReplayFast.packedGroup 6 0x540f08441097e13043c883ab1a460ecc68e44bf82ee00cc26083ab075a0dd4208805901e204440958b4d097e134481e825b054d12fe72183b31c7911065a585ef0b8600540f5844109820eac3c88db3076636ba220cb4b0bde170c00a81eb09820eac1d68419169e0ecc1ba84bf1bb10dd6142837508812d3e3518deb169e22541544b51851a0a147214b4f84ee0a1481e8dde969b13142824b4b968e2d2659d839e968f0ebc59f4b43851a1a2a59fc4c107552cee2448b37898211d259ac4110c620f6c1ef83f10a060e8436186bb05a60c7c2ab81c50dd6072433781669653400c37b4b2182ce091458cc1c915ad2c4e16381ba8cab1954117822b02c52c2e1f883a10966406c0198cfd13c633da2fac4650e3d063e1ed85f50c4105de0bb818e959b0214123418f831e2b32574c0771d8d063e0c7817782ee2b7e03c8ad095bb128c2414ad188360f7c2818487159312dc53b4aad991e0b846534aa1955a3a0a274c41b004638cc03e807b1541063e0bb81cd038607b40e282d3031e351c20d83df0a06170436086c50bf618f46be417789d205dc69d4a55878e0e7a3e1c5570dd513a60bb84e900121f0c6b54a3185c23a724efc5810e0524e636086bd069e1ce20bbc5c302ed1ee636186bb063e1baa3b0c3250dd50b16162869c8b9f021412244e982ee063c2e18d808733107414442a982e605c40f4868b0d1213a437b82bb14a90a96154836f05490a263b083a882ef05dc69d8ac90732290420e841315a20fd41ee85030aca10440bb8a1b0396073c144817302e207a42df80790d46121c27d84b7177e2f0434586890dee0aec801428987620a2413e82850b9e020c04287b88b9f0a14146827d051209dc1d8850307ea121c25b83ab0766173c4ef903d127238824efcb151632345c2848a508f732ef45dd8e6d0a1216ba2e7cb4d169616bc7e5853d0bf113ee2438485096e12243448a3107290ec61d884bd07550e660bb8ad11a6205dc69d8ac902ee16fc1cc8001010601fc04284fb051a132401180ad02e605c41d586890822107408881e10b9e01646e144fb9c163ea471043998b7e2da42f783d7158a1ee46758d3709f605c413b82851a5e090c1248399091212844ef8d3c873312141cc85031f1d13ee58b817f031a3164017802d073a0e7c27d80670aaa21d42de4ad38d8a19823dccb17075e0eac25b8483090e122424c84a10a062a1c69e83dd077e1ee469b4ad182ee2b360c78d34959305dc69641218ad20482563c079093e12120bbc00902ed2b1620e8fb117d60eb255bc4a3073d05de0c7817708761f0c537c5bf1ad51f0e7c883f114dd10ee2df8d8082ef05dc3e1843b0b892a962518a2f890a11fc03f8581073e13c426b443b839a071453783f11f2210ec2968aa5145e359a552cd1d05c2354a549cab70d7910ee0e681c303d607840e282d30d861bb437c86fb152610ec55284870002020c03f813b00b2367c5578dea954b12dc277868b09ae09dc14287931aa52a4e242847f00fe021425b868b051a0a1471e4a878a3e148c2de47c382ee350c53783f1073a0ebc53783f115460e8424487c31a9110ee208863108760f7a0bbc18f0bde0f5c35181771eb22a1c7834177831e2a4c2f783d70d462a940bb8ac3945e35f2552c1cd038607840e282d31e222f645ed8aa514de0fc41ce83a1075e0f041e284890f723c5425685bd0df21b0c35e8579156f1b1431c863b0bf52ad62508676956301e42424aaf851a3e72556c2e11dfd2a960028caa954712841d04aa19d020b8477e4a93831e17bc1eb86a31e262a1c7be4a819a9e07ac67e4a7988362902522c249046d28e64fe8ab8831f063c510c4c114ed27f61f888c9898227f22eac63d0ba909fe28983de831f09fc2e0818e89170a1c51c427f84fe122c5108ab91a7509fe13f8a21091634ec2608a448a0b0a34056448b84fe232451086a3039a070c0e28fc703da07a40f182d309160f742ff85030a261b1418586bf0dda1304345828504fa0ba47e7800918320ac2245c1cd04fe070c0f688c91442281213fc8c914421a8c53c8ebf176a2edc75a83f51482107c20a8a8107ba387c28284c508ea122c249875f0f2a402c3df8a890c7a1854345868304fe1a5a544c5fd0bf2073c3694a79919228840e68a79038629c4542c3f51a8529e60048f0c9193288453c8a850982291455c461f8c7a187c1ee81c70bf21bb428182d3119129160f681c30bea29143104a859a7611bc35181cd038607140f681e903c600142608a850f22171c1d583ad088e106454485fd0bfe276c185879b20023f3c37b82e9050a1a2a544c3f10f5e31a2543ca2f02ed2a160e681c303da17bc1eb86a302ee28bc6c44a8383e2070a53cca2114f234b2540c3db07ba104421185030a2636e449c8e6a8deb07bc37a861e94f313045378d4d07e211d42448399075e29ca53bc41b075929ce20d83a694e30f6c30c85fc94df07345124a6b8d1e1742530c1eb14b30a340b94375850a0dd23a2c74506d5110656b844086eb0dd411d4a558d2e402c3e44a5383d605ca528c28904fa16ba1c8c47507220eaa523c3dd05a610ea522c3d908f129061fa83da947b140c23c4a218b7e288251dc5131cfd28e612782369443184c2f78a21002928d61d78489073d288630985ef07ae11bc3518177144228bc26087911a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc3cb8f668d2305dc28d84c782ee00540d385ef05a6131c3458d5c8cdf0fd4337468b810a1cdc2e7824713ba09dc49c86ed0d6a2794345466f87e23c944f183a109423d22263c2d302ee00540d38d890bde0b8426383dd0a061b0450d81c902ce0924348866f090a020c03f8237050e386a263c3f5098e35aa4e9c3dd0dbb140c332c0791f89198614681708cab12dc2448482898f0fc44f183a109423652144c2630b9d078e1d084890ccd069e2df8289002a05dc26381c3038e12f416981c903c605dc01085c302c6059c6a182c707ea001c1ee85030d861b0433086ed0c661b142fc86650002020c03f8085155a291c36e81a70caa2d4c4e946dd9d120b8478146618d1e1982332c487090a12dc24486830b920e52330c6c30d821bb436286830cc212dc244847e898f0a24263826a89f714b40418486851300541448a2503d607840bb85ef13e20fd452083dd0822140c3328a1b039206fc0b382630df61bb427d86dd04de0be4337848508fe000403f84b71f32291c345828d1b3927c60f181770bde28bc042825f0e6e35b434789f1010a1bb4342868304ee12dc56686b9090d27c63e185030a3e0f7c37584110d7a18e4169863b038a174c0e489f08f871aec3e18484945f078c5178d531f523472523c6f90df618c459744fb810640c427d828519dd28960f081e302ee17bc51285c31a860fd452083dd0822140c3328a1b0df607240b38a470dba0214242848914a30ecc1ca4a4781062b144944a2fa06233c2512c1e10b861cdc32a8d4307ea29041ee84110a06286c33281c9037e1be437d8167049209bc49482f90cde1214000807f047204ec02c8dcc925340c46764737810a0ec232acd43083a2902144c1e1002a09ac0f581e302ee17bc6b3828907ea29041ee84110a06286c0e481670cca1bec32a82630dbb1a44360831905f11a4656387608cab09bc13286548ccb18e449486ba8cab1bb437d82f90cde121423f807f096e2d443454289a06233da135c5c31a91078e13581e3098d09ae0f1817704d62cac31981c3038e27bc523426b83c605dc2e185ef04d62cac31981c3038e072416989dd02cd09ae32a826b04ca0a240e3465589420e7c0b28675059e1cda144c2d3154214b436141e383c205dc2f78b351656078c36e81c9039e058c0b3817f0caa092431c826b051227bc1ee850315490a265968d8b0d720a240b88a2f0826106424486650cce1c3434886cb1666294236ec1e1165617bc0bb8b350b8607141698a93150205fc5968a2502e209dc14286dd04d62b346af46dd8b9e059c11381db1abe1b7455a4b2d82e209dc56682851ab12a06376817703d607840a985ef02c60594190826b165a2894540897500aa00cc6948fa91f82357a597c13b00b12cb60b28b2d1a1e33dc3cc8d231f52098c6ac4b2d89922d0a595c5ef02ee2cd42e18b2b0392058c0b3817f0caa092431c826b1a92353c34787970be6174a595c5ef02ee2cd42e181c505a62a4c6a48a251a9e128413586770d6a28ba512c9e3144909ae250826b073e28bc39b86b50ce1047e190821f0715005608f80151b0128763628796877b05cc13b828d050a39343c98f1e823f05dc1de811f0979277636186bd0aa21d821dec015097d062e5988b2d0715005608f818b098e05dc00a81c30392058c0cf8d4c802b17bc00a81c3039217bc4ee83bd02ee13040b1816702fe06745958a1d1ece331c34783bb0bad2cae1398176943b0ecc50e8a898d1e175a337c66f0d81062e0c5811f098d05b6142816c93cf0a1411b47978d1e198a25ec65d0979195632a822f073a118c80c44c7898e19760bf816e898f05dc25ed02d02c5062e2df818a8877133c05d425f84be27620c5c5ef0b86005208fc18b0876047a220c22b0ca10aee14282a982e205fc220418b82ee078408f85c10b8e062c26084bd098e07a40f18b4b05520aec1d587911d3a3a4c1da8c990a33098c284c1af02c90aee2e38177098e2d2c15484c102a61a8c1d583ad0822106428481710d161a2415d86f70f9216e40cb83b51ad5142613b828d207a391c0788de285531a8c14284c107560eb423a8689046e106432e82a8898f17046a644bd83d610744f48a4107e2279c7864441948a05921d8c2651641062e2df811f82ee11040c58d81076235f425f84c7075612f46b283f5000e0e542448c631a423ea403980cb023e355a1f9ca4119820eec1d443b181ae078435184bf03d60ec46be83f3082203c425e83ab098f0ecc6b244bd899234321f9ca4107b60f7c1d68c11181e0fdc1f98563097a131a1d8cdf91bd22d9c5b183f514820ecc1ca83b107ba10642098539098f3f0c28c44bf8b86351a0c5c4411b0212fc22086a30b86062c3cb841908260eac1d7839d07e235f41dc83dd1a422cac59785090c821e5434785c90f7e2a220c5c4bd098e13246a381e903c60a2420983a31afa062c6864b4f80ee39020c5c177169e01f45908b2b165e0924132818b1b052d3e69088099f52355a0c5c68f13c6175c33183dd03161b3429e85ae8a1b3a843d68f36897f11046c085c31a8e07ac3bf8cf4888311045a584bf09821e447558a031d3912fe5a5844103c217bc26084bf002a07ac1d583ad0822143401980f100b204445a68e510766399a286ce03076637ba25fc17713ba20241ee85030a1911065a585ef0b86) (ReplayFast.packedGroup 6 0x13b40638c4d00c1135626c85a509a92f2e27884ce979300f419f8124978b0b04110817503750d36042834d048e04e609c8349027a13345e2434d810a0d3405b813d178b15f42434bc18a2a11da5dfc1d303a20c0a414c8290cf12eee21a83ea8e331c6416481648e3300a438c8a1a97632ec45dcc427083a3cc25d9c3550b1204f22a8c5510dd12ec66f1841b1bb52ebe2bd86b90dfd2eb627e84f9073d253e2bb894e9757278c3694ba98a2211da5d3c269035706ac0b24ba388ce194a5d0c32516ed2e7e0ce8b98973b0ed47904b9982c60c840b2468b8b0a1a2a5cbc51107bd2e562948486929f13c44a74b938a9e102a09fc2c1172102de1a680b70b0604fa5c8c22706360c0a5bdcb7b15de2e3e0a8814f171d2a860a5814f15412e3e0ce8028971b05340a780771fa92e2e26183ac970b0bec07d4b8382a2053c0144b81864a180438983a096fb182c30683250ab61b9a5bcc45d0c5e08943294b778c1e182c5bac4630ca52dc603c84a307420e7c2418485078a15dc4a74b6f89de2da62bf838a96cf14a41f64b63869215f407a813a8cff0eac33f817096c313cc34f476b859e1daa083c54b03ce3f3436a82e7020d2d6e20183ea96af0ca430386e896ab06342eb4b518bb618a43294b438bb64062543c52907da0004242411f8a9e155424240218042047a513c021150d270e01089c2929f0084513482b804220aa3b6c021129d16f6010876c871700842de430380420e2a180c30106da0c0a59ac03705f12cce556896e93eb036c46c49f393e627d435289ec96630d0c37b482f90fe028c417492391d2256406c8a689243020c29680fc90f721ec49180dd12412cb60c6816e8bef07142fb86b096570b9c0e34b0b861616ba56ec283046d2ad61d783a8955b29fc06c8902954f145c1ef4aa58a2e0f72550c29b01712a4e2898476950300d402c42b780fa0ada533c4c508f12536352894c94c7298c30a8a6694e712942414a47812202ea51dc411075128be0428adc874b19ec1d24a2585c608ea344c2870d11286e0ce802e940b061c0b749fd93a6190a4f8c03720351a0e347868293df044c02349e587660ea24f1c1e70ead277e03b824493bb07b40b947778a2211e2364c2110eee1e6c3d287a720020e1c3ca86c90ded274e3ac87ca916b1c9437ac73101911a4e553836a8d1718dc381461f82921d8c3af871d0e6201841b180c880d701b4035822d005d13a681183230131131e18e9022882b01dc7ec43f7864e076a1f9c63d0bf90ef603f8482844714b4041848483df1a3c2e9401583de170400a41cb9f1a09120d3c05900a6022e1118070802b005453c81a7002a022c78381ed038e0b4c1de41a7802a29e400a81a7031f063c0e141a7802a069c04581ed0836373c3bf81ca83df005453c83f703de005404581bf02ee3d6474c863d082a078420d83f300460674726817d0536107e3d68f1e87ef005453c8015011606fc1fb4415883618821fbc1a71bd2106c01187991c9907be00a808b037e35941fa81ef0c3e35f20f7c1ed1a8d07960f683e6839f144c1ee41cb948228ec1ef415f82fe057a0dfca21002905b65c88b8f0715038609581fb00b1022e0bb8015011603840df81c902c605fc0cf81ef039605b430e80771df906fe0e281c303da29c42e083f10742122459b84e881c3022c00a8177000603840df81c902c605fc0cf81cb0c3a351a0b6c7ad1d0207b40b641cb942a187468c41bf838607b453885c107e20e741d78d47098229ca070c1a7006603840e4816302fe067c30e8cec81c3070c0f685c119d9022e00a81770116131c0f281c90396073c0b1817f03de0fdc345863d13de174c30f86f50bf20f6c1ee870d0d2a1a4c0df853d083e10542d78143028a03845d2461d83da05ba1fbc61d157107be000901a83cb131c000808b002a05dc35181c5038607bc0f28a7107e20e841ce83af07ee187434585d502fe2f12345c0771e6d18761f8839d075e0e842448a1508ea11dc26283d90c3a3a3c03e8e1687ef0fc41ce83af074212241fb8fc7010201ec3458f3717f218f44f185d10bf61a5418589dc8d1711d423b84c507b2187472144c7811600540d381770006131c0e4816702c605fc34588b5142a35f46ab863d0ba609943478d82916b346c4e982650c7a174c3478d288d17035c01989d319de18f42e988b50d1e33f2263c1770006022c00a81a7038629c434584c7142a35f46ab89e3164209946c144c79a36274c59089e304ca34a2045c01502ee022c0e48167049208e40df818f8836063a045c177098e000c00a81a7038629c458581c314e20fc43d6823301152776369850d83ce4052045c39d075e0e842448073011605940bf85d50a1a385c348c4c508e9187631e85d10cf61872263c0150d2205dc3d681a7098e274e67b80331a451a4600a81770f5a070c53883f1074212243458b371a411a2e00a81c314e2069c01989fd19e9131e0e489ef02ce187c12481bf0471069e21181f1031e070a00ac4c70b8205dc0d380150bde353415d8691140a0f742818a1b0392058c0d7868b1e4a001c65d47c383d612f2348c69100291e5e02080608d233e441f889d28cdf0a140b844c782ee00540d38d890bde131c0e281c902ce0924348866f07ba140c6ae868b810a097c39b868b090e1f0c17989de8cdf0fd433789ef0bee)) (q (ReplayFast.packedGroup 6 0x52c4a284410b6e0e040a0837b0b620e141b590151f361cd433081e70b7229943e4899100321de453a83330dd61a8455685c70bca152c3ba819714f6054c2f981df13991f26047896d1202075c0a88811088230443e4845714f525b60a58945029a0d0c12a4901829a023c469814b128a0dec2d8830f062e28ac4b78aac8f93053c42d814d11a60544408814b128a16dc0a0836b202a1cd40f3866114ca1dac1998a750a8a139c3e485ae8cc31cd427582d68667195c3348aad0a961b4a0ebc1511022086410e8991182229ea047c44102a2052c0a08745011e036418487f503ae166c2ca84e709d613b44b1895512da0ccc3e287cf070e086410e89190cc225aa3e7c5b702960ae415a8919126219b43b547c58b6e0e040a587c10d3a195c33489008667052c0a6833704ab306c30841d78296023c06c81510fea0c243a2814d04aa246400c821905721f14308833303ae25aa132c2b904c90cce0a8814b0fea05042dd83850ca218ac3e7895b00ae24ac225895d06662b6c60747c58e8a0ae40a8814b01b21fd418481410e120cdc13242558296023c06c8745088209543e282af057a0ad449d896d12623044379896a92df19ac37546f38296053406c8c1b0c2205443fa8457061216dc1c0814112ee1a7c162884312de171c32b86d30f7a1efc3ac87950de62f3a60dc5b70b560e041b98c0198021a7a3e2c2df0f8930661c283730405240e2d583730c661c0a3e7c5bb070a18b432847c5811e036412a815102961fd42208141029a0dec2dd85b1070a1f3c107821d125625ac32886610c2618bc316895512b6184436184550ae21ba437b88430f892406369896e8f9f023c06c814b0e8a05443fa814104aa0c247cd87310d27003406446618b760e142f4901885af006c064425582961c3c386896b182225b2047c14d06f616c40a7825512061bac04782b18cd619a404e426580320864349408f8b620dec0a6825512061bac0a5888d066a1d142dd838512021f3c80c88ff1832023c183830505ae22ac45e82b11146172c5fe826503bd0ac61bd838514ad023e0a681510fd2115c10e84ed057a1c3432b8141070e0ac41b587b30e82023c45c86970b92172c4718661029a05443f4814b111a16dc2dd811b00c21a2e00583d28cc316ac1b987030c2605340a887e9043a052c446866111661a2c476803f0e2d19865e4803d0cc207d260cc14d04aa240c2d8837b0d861ba23e7c5b106f61ba436186cb8b560dcc60042558296053444683350e8a0c2c60c8901057a13b412a86ca8f93045c06246cb8e1605340a887e90296223422085ab028216ec1c28373188e1bfc30885750d96171c80c88ff043a18f459446cb8296053444685750e1605443f481410f9223fc10e8457070e16bc3d986cb0d2d1f260a5814d111a15d438581510fd205042dd83850ca2184c37b87c90f9a1f3c80583870d2e083c36588b30f2a18bc22588ec98331b143a285b70702306435f8c1b0d3d309633688f298371104623814d02a21fa40a58c1b11fe17c42f9892311563084583801b0032238c2f588a2984316ec2d88c21078e103a610c15106f60e140a78031035e077a60dc14d02a21fa40a78c110bca228c0188019160d306636285ab06e61b0437f44418b560dcc35186ff088130560a8814b0fe208744a348d7829605344a480db11ad27d60a5814d13e927ce0a8814b0fe2115c22589470c56250a418c14b029a053c41880db1071275e48080d912d9210e06c854b12dd1d160a5814d029e210c06c8834888316c41bd86a30dd205440a5814d0b760e140a786110e1230246038945102229fc469885b0aea152c3a28c15042a087410c820f13ae29ec4c889f3088240642f385e90c5e29f45328a6d09da006c22a803f0c3d30560a688d30b620dec35186e914fe152c18b814b128a15d41a1814f10b605444088709028216ec1c28c1506d6306453d9019183629f42f28a6508aa13ac2d74c1b829a234c2d8837b0d461ba453f854b029625142ba814f10b605444088709028213b43ca845508960e9260cc141070e1e9c0a7885b02a220442db838108ae2f3c2d785c709da1a7c53e4c15829625142ba814f10b6054440887090b6e0e040a082b9057a264453e8c1114f6115c34f85c70bd6276c53287a509d61e52608c5bb070a179c80c47458b620dec35186e9029605343088c09180e234c53f8317128a15d41a1815110221c242dd83850c26194453d8617043a115c4f9814f10b60544408814b128a05041c283730406081401d8745146e05d44c880190572303e030871d0e911d1605082af0e8a0492604c14b029a1aac3538b32980f052c0a686a513eb27d44a542eb81020bac122462183e21882601c553204530062df870297ff0b2c33686a097f708a40384bf9894e12b41c54bf788060fb25f7c329043e07525f5c3ed08b20fba5f4c6d90d81189e313845d0ca52e063068b810c1d04fe1a28167027e05925b7c459023e121c5b7848497cf2d6c2bc83ec956b2ad41ce4be58702052c1b9814f054202e25f1c1510296014a5f0c6c70bfd2f7e06287311f352f7618b86d297b716dc2d584d69097052c0a789110142212a405c151029e2614428801910151c7e131816483bb00a401784690e3d07660ec837903b92f6615f816497af109c4f24bcf843a115c4ed44d9857a) (ReplayFast.packedGroup 6 0x3ffa43cc6d708a2278a32dc21d08ae196a40cc14d02a21fa44698119011e085410e88ab0c061f2a3b2c601180d16d622b85b50e0d1d7e22887570eca0fe2158c1191032023c5f486570bde052c0a6814f0be61844158814b029a22041a1856902a21f8c41885b70702053c4fa8c070a7a1b3c3da87bd20021d6437b86130d3e171c38388d50bce17943af88989033023c5f48657023217bc2db838102a2052c0a6814f01ba037c3ef882d0be618443558567066e1f34449830b0da21ed43de90010eb21bdc309869f0b8e1c1c44785e70bca1d7c43c47cd829e053415842578296053408c808f17d217cc308888d066a1d1432b814105b63024172866b117a0ad480a8ff904ad1f2e0a5814d11fe03644b547558296053408c85ab06e61bfc30885b707021a7c3a2808f02a2053c32485e70bca00c43e487550032007c40c47c98296053445180d912311f1e00c80628f6316dc1c0869f02a220440a7885b011e19242f385e513221d7e01880190eab2c1c3778b008e4f04643938a7c8ea304640a5814d16651c9e0a5814d13ad1c9608c814b029a28dc49980db117d1c4e36185ab06e6170c38146f5886a0fba366c38506e64032365c21d0c85191610e84570c891a4e0428acd090e0a6c5ed466d84ce277a328c0850b9e1c4c24245f38b560dcc37f45b987e20fb2220c1af02c5077e21183da83af075c35486a712e1075e4a68944811f023c08cc14b029a03fc588408f8b6e0e040a8814b028205341bd85b1029e1104047811901be037441687df03be223c387821d08ae075c2dc86130be6184436183370dd21bdc44987c70f96400429e830b03ce1d643a886d313b613b432b85c70d4222422f9c5b9029a023c08c80df029603740ef85f3111d18ce37a875e8be705340a8814b0fbe16dc1c085bf0b8618cc318869f10fa015c443889100822db45a985c90b9619fa2dcc5ab06e61c0c2dc8657029a023c08c80df02a2052c06e87df03be223c10e870f029e20b4220814106f616c430886c3066e1ba46238c4f112618f429e830b0da630fc3e085c1070e2fb415c82af02e116e60eb814d011e046406f8151029603743ef81df111e115c10e870f029e20b42db838106f616c437585b91126184429e830b066e17cc276869d112117ce0a5814f029a20b42db81410b5e0abc15e887f058a22422dcc5b106f61bac2d5837306231b0438041d7811e05340a585ab06e6159c3088703029a023c08c80dd01be052c2b288870ace18c4308411982a2052c2dd838502321fc40eb845708aa251c5a1893e83af052c0a881190fe2023c418814d1102075c46b82bd09da0c4429f81410b7218442b385f30b4116e6188808f1062075c46b84ed0296053408c88810a7e05042dc85a1057a05443f885f3801a17c682380c88b73023c0a581190aca250c101c6310ca1075e188814b0232023c0a685f10406075c12ac56704a90c460a58119029a16ec1c2870f0e12251c30886cb2031080e0a58119029a023c41885b7070213ac49f8c1b0c221a7c1888c150296251c2f881510fe20e141b985c70bd6243c00c82b900c61c9445c85b90f4a06544ed81690c26185c1018924862316ec1c283108be3052c0a887f10b760e1422b8455128e24fc188c5e52031075e047814b029a0464440853f02821e542d087bf208e023c0a5814d0232220429f8831088216dc1c081d70cae1a720ebc14b02a21fc40a6888106f616c45ee894b0dd619ac49782b50d2504662d8837b02321ba40eb86c282330c440a8814d011e036c3f181df11aa115c10e814b03ae184438481190ad220c4220814113ea1afc29e8c47189e17cc2f8863d1152233461f866d11ae0af427685af0f2a1b343d886968cdb05440a687e318422c1c00d8019119617ac44c431182a2053404780db0fc6077c46a8457043a052c0eb86110e1204642b48831088216dc1c0814106f616c430986f70f961f343ac89db0b8e1b0c37489f50a7a1e5427688d70d42195c3e381e70f9a05040a6853d0da61e5418884e7117619b446841df8b760e140ef41d7829a023c06d85bb070a1c9c0eb88d48e4f046404785b70b560e041b989030ca21c9c60088d68e4f184c0a8814d01b61f8c457803d08ae087438785691062050427687270f2a1d443aa87a50e8207d44ed8bc90b9602840b84727829a16dc0a8814b06f616ec2d8853d0a72141c46c88d10dd616fc318805716da2d942e484a10796232a328c5ab06e61c0a08cc14d011e036c0a58343067e184448188ae811f023c2dd8385023229ec0efc6510b7e40620cbc575166104660a7808f10b6065c53e84ed057a077c0a688d302a220440a5894502820dec1c2821d08ae0464199830f062628ac4e687ab0032295c4c84119829e216c0a88811029625140a683430232045419f833b0c2213644f68a370d96002c00c8bc513210cce10e836b11721cd438b81130189047610e84ed057a0c5c199811d022e2f7a199c3170a96115c10e84ed057a16bc08a8726832f077c047814f10b605340a888110296251422085b7070224040cb82b9056a26445158c11183629ec30884570aea1a740a7885b029a234c0a589450282195c336866b14ea2ab42a284e71755077e047814b029a16ec1c2870f0e1229ec30881d78c4a19420cbc08f12da24040eb814f10b6053446981511022))) (q (q (ReplayFast.packedGroup 6 0x340304265829e053402f883502a21fa4006810901b2053402f88d30296223419a81510fd2023c2db83810282018445c82650e4e1a740eb897717d222f4572830506d509960a6815100be1fa406c814b111a053c41a85b70b560e041b984d9013e028405188c311f20a8c153869309a5075e0a7814d00be20d415a88bd1836045a084c0d9029a017c0a887e9021209940eb806084cb053c0a6883502a200343f441d783ae053402f88d30ea20c2c385814b111a0cd40a78835011e17bc2db838102821c8c45c81e706d61b4415e86570d3a1c9a084c14b029a017c44681510fd20e141b9803b007a22cc102805f029a052c44681510fd200fc476803d11660464084861103ae0364469808f0bde184c317819713fa1f2a084c14d0296017c44681510fd216ac1b9830911da042401e88b30c6e306438987008213017c0a687510212150c479814b0232151c49188d306161c2c06c888d066a053c41a81510fd205041324309829a017c3a881090a8623cc0a581190a8e248c469830b0e1603644468335029e20d40a887e9028200fc132cc1b0e4e0af43a4871d00c2002c00d810111c5075e0a6805f11a60b9c08c41098ea2042408ec6a30b560dcc0a5814d02321d4402f88d30d4e1bfc3084109829a017c469830b0e1603640a5888d066a053c41a8119011e17bc2db838102821b543df87c1070e0af415a8727117a306c30885750f2a139c612869c81b3053402f88d30296223419a814f106a05443f48119011e17bc0a083850b3a165c22884570896248c3e588ed0c0a18043a888ad01b21b543e0838705720af445187270bce189a06cc1190b56052c0a683730d461a9c058c6110c561c0202fc1190162036456c82df00bd03660a8814b023202c406c87f5011e16ac0a68373042a083c10e887b12561f2c30181090c5a0c42084c1510296046405880d90fea08743e5808f029a085443d860512b2180c4218751061217bc0eb87750f7e1cfc084405f8296046405880d906121d140a0814d06f616c402f859509ce13b427589630e4e255460d87cf0c220e1c3e286a3181219a4373405f8296046405880d90e8a053402f82af057a0ad449d87271262306c30881170d7e30243aa86f30f95045e1bd85b10cd6041e36186e680bf05440a58119016203643fa83090e8a023c2f785b7028205342dd8749070e40541b587590f823f3439a866112aa041c132805f022e16bc42185490a8a248c06489630c02002c1cb87cb07aa171c32d4117823202c406c814b123225540a887f50612023c2f785bb070a163408b86430f9617a4329811d0ea21b540eb862b0c5a25744ad411d8296046405880d9011e0534301880f10f5045e01d814b023202c406c85ab0b76184c214843f12b5017e0a080b10612405408381510296046406c805f0fe9041e0a8814b023202c406c87f50612023c2f7814d08a2115c49187cb0c02041c3a840b18232023c0a8814b028205341c2814f128a216c408830f0162045c08e87270e1a13b421e8be90be618441a1833314f60fe42e385990c4e29b22ccc1410232052c4a281511022053c42d811d0e4e1c342768117061e0534047843d17d217cc3088343066629ec2ba80b10bde112c01f805f042a273430187510a961e543df86d680bf1d2438e805e887b02c459e44238a961b5a1fcc70d0bde166434b8a7f0f66180c1c382151399047608b80b1061e0544408814f10b6046404785ef0b6e0e040a0896d023a2b8c35085c70cb629ec38a85e5132200c400c8b02823b04644b6811701620c3c0a88811029e216c0a58945011e17bc0a0814d17d217cc3088709023a29ec10e8333070e165427387c114ea1b5c3348a7e823b052c0a68119011e2fa42f987b10c21045e058830f029e216c04785ef06ca0af415a87271456045c33587430ea1045e0a7885b057a1c9c15787250b6e0b12058c14f10b616dc32b80b1055e0af439282c50e4d02c60a888110162273410a830f029e216c08c8141022e166c2ca84ed101e1c9c39f896d06d5045e0a888110162273410a814f10b604642db814b029a16ec3c08a65022e165c2a485450f56248c53a800b00320e5c7fd8990822f0544408814f10b602c44e6878114ca085432b830f0296251408c85b70282203c527873b0e7e00643988991018a1dac08a87270e1a0daa058c657061e0544408814f10b6052c4a28119011e16dc1c084230ea21c2c2a5811d06c6086410e899114f61c54302872714d213b422880b10f1a1cec08b87310189047621187510a960544408814b128a023c2f785ab0b76047453d860514d2114438b871d0ed2017c1fc803b007a00fc1eb89ed14da18bc21e471782a2204404784230ea2047453d860514d20c3c39e8108823b152c38581511022053c42d814b128a046404785ef0b6e0e040a0814d023a115c39386a10b8e1c1c3d2875911721f1c4c8876b1836299430884eb0aea1d8a211c30f011e180c3038a7b14d21524211873d0161108e0a8881108ae087404785ef0b5616ec38e87690eb21c5c1fc86430076108c1eb8613087a29b2187c08f06be0d84189830f062e27345158a7f0c0629ec43e81511022115c0a7885b011e17bc2db80630f5622e427384ed0f4a29d439386470b8e2ffa43ec9cd14560544408814f10b60e041c2800b0032006c4c88a6502ba) (ReplayFast.packedGroup 6 0x18e08c803d00be036c0a681510fc602c446a8457043a016c41882bd09da042408980c70e661c7403140c9829a23340a887e3003603242f188ca821305440a687e308ae087439440c982a205343f185b70b76002c00d8fe1119503160a8814d007a046402f80db0fc602c446a8457043a15a402d8831057a13b438681410b421cac00680c500c102c60a8814d007a046402f80db0fc615a402d8831057a13b4386808f0bde16ac0a5814106e609540588899021216843b187950e56411c3b487bf019222a410a81d7119a180408a89f5115a1a8c35285af0c220cfc380862d115d032612a8151029a1f8c41882bd09da17bc1c083850c0627d43b888bb02ba0324005801b037a17a446541d782a205343f185b70b76085403183fb0016006c1c688cb0bd20f5208ac2550bde05343028601115a1b544fa4109807a046402f80db029a02c444c81510fc6016c41882bd0e1a023c0a584510896115446688cf119618142f488a902120854308834303ae041a058c08f023200f406d825502a205343f1856900b620c415e84ed0e1a16ac0a5814106e6083c228844b119a233c30089f5022a1a8c35280b0822b036c0a681510fc60504418856904aa083c22888cd0c0227d430288ad003208642f781070daa04543dd8731018d09560a6853d0a7627d430088cc841f006410c8175818a16843958060820f05440a687e30bde05042cb8451119a181430088ad13ea0e1c3e086d480bf016c08c803d10620af4276808f02a2052c0a687f1110214fc02f890f003205d4083845108ae25044a382078c0a21ec1898a4e82eb052c02f890f02a21fc402d803d0232023c2d5837302ea114422b89f31282251c38086010d8105d6418814b02a21fc400c814d110214fc15e84ed0e1a17bc2d5814106e617c43d385a10aca250c0ba89470c561c0a0bac5cb0e0d017e0a581510fe20464047814d0b760e1402f8c15042a083c43d89250c0a250422881070bba18b4329405f807a052c0a688810a7e05443f8805b023220c415e84ed0e1a023c2f7814100be18442b38117127e05d40eb810708a2115c2258941128e250c302860116f221ec4fa892506261b541a0850c820f046401e814b029a18440eb8567110214fc02d883109da1c3404785ef02820dec2d887950f7e1dd408389f483af0dec2d886a30dce301a0bac14b02a21fc40a085c70bd205d208bc01b08aa18ca02fc03d02960534440853f02a21fc402d811910620af4276870d011e17bc0a0805f022e171c2ee81758b6a251a08bc14b02a21fc42db81410b760e140ba89470ca627cc2d090470be20b5c08b41758bde16ac0a08373023b191408dc6130e05017e0a58119007a20c402d808f0bde16ac1b985910aca250c02f8109128e1c0c0a581510fe20af427685b70b76184c36587a50f4e19842f881178d1624fa084c5bb070a18ac329405f829616442f785c700be191c2ee894680bf052c0a887f110620af43d286610bc624fa02dc03d0232023c2f785b7070205440a58141029a053c02d80db0a7e03743f888391292042408b876b0d421c5449f85c700be251c275870f0e0e1e9412a8794822f042401e811900b6036c0a580dd129214fc04785ef029a16ec1c2865717d217cc3e6861113ea159c60383170dae1ed4800811706b6305437b85e70c26194a08bc65700b6046401e80dd01b6052c4a487cd13ea0c5c29f808f0bde1b5c3de8759021205443f885b707021a7c2e385e700be191c4a34109807a046402d80db029603744a4814f107205443f8808f029a243c00c810917d217cc3e68611180e2e0c5834109823200f402d80dd0296036c4a485b707021a7202fc45708aa251c2f2893e80b700f408c805b00bd036645a806080bf052c0a688d701be224202dc03d0b6e0e04158869c807b04642db838102a2053402f88d30fd200f410c821d11461f2c02d87270bce1a7a02dc05f007a04640a688d302a21fa410e87cb00b60864451820f11660d8c0a5888d029e20d41c0837309da0364063809f0142230c0ba82a681b3017c01e88190ea205340a887e9042a22ac047811911a608743e5860511d2151c1b085ef0e5e079c08e86d4818b044c08d8a5f018d016e0a681510fd20864451820f1166053c41a83810b760e14005801b00b6238c2f481bb0ca607f4584403d8296053402f888d029e20d40a887e911a6046408482650076044c01e803f116623b418481d706be0c1445e81170e4e13b4062808f029a017c08482650076052c44681510fd200f4459803f11da0c2446981d7060a22f408b872702320c1c45586030f96184412b811b01b20cd42f7872d0e6640043ac82070c8e172c3e441d78296053408c805f0212099401d888d02a21fa401e88b3007e23b418486110e12044c4698335029e20d42db838102820b6c187872703ae3e6c39880c709ce1a7433488f2861f13b415e8fec86130e141b9863704090b6e0a6805f02a21fa40a7800d1069081e0a6838506e61bdc33e8613118605d41034257829a054402f87e9029622341328119022604244698335029e20d40a0837b0b621a8c16d86e70be6184438482570e4e13b415e8f9b0e620ad600680c684cb042406c814d00be234c08c814b111a0cd40a7883502a21fa40a0837b0b62099435182db0dce17cc308870904ae1c9c15e87490e3a)) (q (ReplayFast.packedGroup 6 0xdc417c473d8392183a39dc27302ca178433a473380ee3cb2397c6d90c1d1cb6171851a872313041c8472983da1c9e4de87258cba0592391c4c114591c7623b84890cf708e433d86b08e33130c53b47178a2611dc1c983dc84ff106c13f46f18b021bc238ac6d917d21af45bb86f386e21ce20d5c67303561bca389c3550e051c360e4860c8d131b643448be88e031b6433b46ff85c2407a379c4f90d3d1b5e299803c8dab0b8c7cc42fd8a223eb2103c3730b620dec17e82068da30b9c7dc46cb80ee376a353c0731cb91a5e0398e388d2701d470e465180ee194225ec1ed0979199e03b86668d1701dc76246898d7619fe1a5870285530a0c154467d85962d8233dc6c5049219da330c2e11f09114603b866087f7114403e83fa8cdf01dc79d466b80ee3772334c52f07d9131634784c50d11165e03b85968c8b01dc322466780ea39b2330c07500e6383a32dce4b00fa3c722cec0790b3919460398e3e8c8b01e4795464380ee3c7231bce2300f639ba319c07300f23932317c07300f238ca316c0731cb118ae36286668c2301d474d460580ea39fa2fbc4c30f2117ce03c80751d0111c603a80791d31083e1fa83dd072211c410745f185c6071a2e5c0750b95166e03c859a8bcf01cc03a8e168b9301d42e445b580f216d22f2c07900e639822eec4931525175e0048d328b9701e475045c980e6384a2dac0731c4d16760398b4e8b3701d40398e148b3301e40398d0c86b310441ac459780e638f22cac24d0ea5164628a82e512f915a682387c0832b06543a787a68acf01e42b3415f82be05c22b3c0771e3d153617385f68a931324501453f89920a1c056453d80ea3a9a286c28314a5142e29783ee89db109c1d644d9839a0fe2269ce9f05c23ca2228c0771c4110f60c383a488530ecc51d43fb80e638821fcc2e103890f660bf866e87ab130c1c843a5850605c21cbc07500e638621c3c3b319490d461a8813a86d7130c1d5436385ce1ac21b0c34506050d7e347868886b70a1c11b434387de2fac5b4433585c636aa199c14f029a0252189c2e11f2d0c4614d80c4861f07b452c4309810a090a182c2e71f090b7e2a6855507d9093e12789e685b701fc265849b09050b5e242857709ad0af61d682b5882228f41f742b180f22e52132c3b3167d095e2948b6704ab2dbc1f74225849e2b7210ac4c31405083e1fa839514820e8c1c842078a6a00f2101c0951fae026a0ebc70f0b6906f60a48644837308945a841b7833a1c62031c21100c505d61608bd88283100c5f3411d8e161d6a08dc4570d9504660dc837f036d045e03e8aa0822b152c3ba410989fa1daa083c085090503761a58bae81b7156c5ab40c98cfe175a062c07d048502c626483aa811f08444ed40638c32276a02fce03083637d202dc3fd073a116c1f5403d8296053408c80630c2200f402f80df01ba023c02d85650406221a047c6a30be5016e08c805f05be052c0a6811900c6184402d803d00be03740a780df105a13b40a887df0e1a023c2f785ab06e603143d380c910f60c1c10a80b10b2e14f429d8893110a1804447811b0c8502c63e085ef029605040a685a10daa02c444940c9829a05440a587df028203242d0845108ae2214302888e8193052c0a680da818b016c08c803d00be03740a5814f029a037c41682bd02a21f7c386808f0282032443d80c501b714f429d88930c0e2212062c119029a052c01e805f01be050402d870d01ba05443ef814f105a0af4064887b00c61844276808f0bde16ac1b980c51126180c08e888e81930c1c10a8386818b016c08c803d00be03740a5814f029a037c41682bd09da05443ef870d011e17bc0a0830b0daa0e1c3df821d042a1e54447887b08a21814442406380b6046401e805f01ba052c0a7814d01be20b415e84ed02a21f7c386808f0bde05043558567066e018c449853d06161b543df87c10f2a0e1c2288457042a2214447860510f5018e02f8337007a016c08c80dd0296053c0a680df105a0af40a887df0e1a023c2f785b7028216ec031853b0a72221444486010c0e223c43d83070cb6171c2e48fe91105018e0478119007a017c06e80df0162159c376805b0296053c0a6882d057a13b40a887df0e1a0e040a0837b06e61684823867d0cf621fc44580c5001a031c04f8062818b052c0a7814d105a05443ef85b70b56134c04f82b4816305340a8814b0fbe114422b88850c02223a031c2a30d86194202fc05b0e1a00f408c808f02a2052c0a0814d106213b415e805f17d2018c06d853f0fe217cc3088567022e00f40a5814d0232023c02f8be900c6036c2f986110ace05443f8853f00b620c4276870d0bde0504058875f07b20e92058c03d0232018c06d814b029a023c02f8be90be618442b3853f00b620c415e84ed0e1a25040588207029605443f88141128e115c31940b18296054400687f080c700f408c814d02a21f8c418800d0296053408c808f00be2fa42f98611007a22042b481510fc6195c02d8831057a13b438685ef0282018c05888d5018a0d8410a88a90c0a180c466887913e903160a68141106205443f1814b110215a405888d5068605d422881070eca2332058c21d08ae05d2031c119011e017c5f4803d0a16141c3a58c3480bf05440a6803d0232017c06d87e31062031429d853911a2018c00c80c91131) (ReplayFast.packedGroup 6 0x7f6006876c83bf003481541c1801a16f20d3c00d071506960068302831708ac5d1415d806a1bd20a6c42703e218840e1863b0e1904b6019812d034d052e5ca852900020fba01ec41b154d0036006838106f60e141b9814d0316052c006839f09121a4401e414b86e60e04006814d06f60e140c5803d075e0daa007c4a504ce19da006cb270012001c00781c1162e2b9c591800d007a2e3c58e82830f6e29140a5400f8382003c0ae838106f60e141b981a483ab00d45dd400f964e003c0e0c009171a2c5a0d2c3910315003e591800f066609245a0817b85c608e2007c07900ea003a0a7c2e1032100f601e8b0c829b01e40bd414b8b6e05342d8814f029602720a8c081205d052e25a8079066502860c3815a807b0544591807d014200f40a5814f017208f4199415d86f60dcc294803d05f2070443f415182a20286050807f029605340a7884282a308cc1bd8373007a0be40ea80a100fe08cc2d5838102a2052c0a685bb06e6053c07e8037006610e405d80b9096e0a840d2802b0b821b340ae41a58b6e05442dd814f034a0f320eac0a100fe05ea0e0c37b06e62cd20bdc14d029e128c04b416d88060e7208bc4b71375028603985b70b56052c0a7843a801f16ac103400d801e003443e9031022d00360ea8b8d001a003c0ea8b8f0b5605440a5837b0b760e141b9814f02da000401982f903b6170c21b87030b8220e435e80570c0e05ec1ce80b917b62064586814b029e0284428883b014e2182050c0a1147e028c49a40a1814a02844a9416d801a07f40074117801e21ec3bf86d6802707c44f0400f90f6003c00989c1001a22040a5814d10f21b5c07d811701f9004e36685b70b56135c2dd843903aa00345c785c107a6170c0b68789110620641ce81c107e2004c61c81df184507061b9838105462bcc4e78aee82db16dc2d584d70b7610e41b9838105462d7c5a28b5916e6106c4e7400f83aa00345c7815307020dec1c28373001e1b342e081c116f62d14009816c8383053c0a58001017616dc2d584cf001a075436685ab0b7610e42db8b8f0b7617041e9814f0296000405d84b7156e05762db85bb07a620643c48b6d14062d72009c5b70b5616ec1dd843907a61e22007c1d5001a2e3c2db85ab070216ec1b9809f0546003c5fa8af316b217045fe843909ae0f4c1dd841d09922a32007c1d5001a2e3c04f85b70b5605440a585bb0872135c0078013050e13240e040138b6e027c2d584d7139d003e2db809f0b56135c0008151029e2bb414384c910aa203400c88351311003631a887b001e00345ea8bcd16fe0a1c264823b05c22e6c019878f16a5003e43d863500022f92006cb0d10f60e041b9829f001e075431a887b000207242db81510b76053c199815d005200341e98af317fa0eec0c6884b1015003e31a8001066621ec1c08373053e072400785bf1f4e3012007c63503aa05740e4800d8506053c0a88029001a0fe450f8af100662bb2006c151029e003c3fb800d1091003e0a8814f0026003c3e948858d1e2d5240cc81918260eec57b4883883a109c614488190fa21fc4404635910a220c0a8814b00a218d402948859612072450f8b1c910716ac2dd843717c6072459c8a83161121f62d5837b0b620dcc43e48818b560dec2d8837305f614c401e46d78b560dec2d883730dad21fe0a5814d06f60dcc0418921170921f617f8537007921ee5c681d490f316ac1bd85b106e601f403d86d683ab0dec1c281d4907316dc2dd883890b710741d44843817611ec04b41a5805206941e546d785f21b5a41cc5c107a51f6600f87d88f1305440a58788906b0574199483183d605ba40cc3b3076a2bea3c4c9270f12201c02187f28f1305440a5878883fb16ac0a8814b0b76014402981fd086d045e2db85ab029605341bd8373029e045c17c80f7124210ea408c4a9095e0e2a407c2cf0feb089c0dd425b8336096c0b247f1975a1a7a3d5c17904851bae03b824706e20d1c1e887ab01963f9a372c1651722059a2cfc6e50dd6147c2ab834289f31a7c5b084f90905164e213862289eb155c35d43f78e061ce42c0890486cf13d4060435d817a04ea09ec59f06ce0d742c9861513b6274c37b40e581ca04f2081c465081502de11383f6812708f404289050686024c07f8103006602da1b0c2bf06c11fa63268b7c8fc713041428a33167d1f7e06581dc8ab302542ac80988f9f36c46f985171c011f363e687cf0a2614547ab47cf9eba145c7a647cd9d3e3a642888e968f971f2c73d8e730a2239c23e5cffd0a2e145476e47c9852e0a6c09d4343810a121216fc2df06851f16148807d0f8a03123e3c5c116ed08fe03e823e8f8b0a4c3e0c2c9017108fe149825d047d11ae23586528f67157c81147b180ee08fa3d5c29b02f91e9e06580ba8f1b19dc33884fd05961a7a324c6490f17183430487818652155c373425584aa0fb21a1c4ef06851da63b4839e8eeb1444356477197d640ac1f7476b929e100441583ee8ed30e844a784848ecb09dc5144763806e345a3afc27302c91d6e2b9878a83af05240eb41bd8e1e06f20dcc467037106de1bf81b680c711240314669806e19a2285c0370a151b2638586c88eab29140b3431b86360be23a9c6d90d751d467e985ad20451d3e20d83a88e930a14529474580ee341a3a1c4c111291cf6362873c8e7f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc29785338f52102a10ecafd0a65065610e819489bb26cc4dc89a5136e229c26e870b08921a82313c7010c4b025c2ecc321011115d626e828e8aa7138c35045018a861b3a147c70b0a860a3a279c371065d10e62d685b308150d4e1158652865f099c18d428f8eae079c36742718b46153c344420d814e018a0b5c2ad02d60ce4147419786a600820cac2ad02d6065207bc6d90d7a1d4c2a7857d01ea14ca06ec54f0aee069a05fc2670e0102963a98be90dfa10e204bc0a50ea6140c7d58096814b1cbc36c860b08c619c438082cb017e153c05240bf8e5e1b64305846305962fa418c834b034a193c32686890b4a2332052c57b034e1a6405286fb0c9a09c40d240a58de6194a04bc6d90c1619c42ec80970d82037435e40978db219c430585d905a2065c25b8afd0e0209cc18c86d90ce2182c2ec872f08c60b2c2f786a3012e0dc41a582f50692194c313875310b21a7c3d48c03068a12dc05f80a51c4e002472640978e02099c18c86d90ce2182c2ec82cb034a193410682f901ee03bc04b40a589b613f419780a7014a20f441d882d062a2112197c82f065e15bc051884710a2214c42b8709088e1a82197c937126a24f418ac56b088e1c2c350420d8d3e16943444197832e136c2a94197919e1c04139826704e21cbc36c860b08c619c416585ef0cae1a8c46b854f034e1a6428084fd09e61ea406e86bd0c4a1c5430985c30c9a18a460188cb034a0cbc1a4820d032e15142a188fc832f065c24a420d941e20fc55e8961157e269c43589d5041a0c542ba82b9117d065e3be878520021efc3678969032e2b3a38ac73f0ca518962a7852f0815037636c860b01ba189438a48d78e0209c436c860b0ce20b2c3a98be9069606943268702919f16942a9c6d90c1619c438082cb0bb21a7a009c4270025131e1e38a550a1206bc467447b84ce091453984a50e96027423d8553098d235629483e891a3100c810816c8283100c5ad814111a1234e0f885f08bf318f42fc48d187420e7422d8436919f0244018487f83e221fa36dc6d90db6103242cc5bf0f190536201814c83171b641ce872f031618221a8c5111f610156065802a80a7014c1a880548b5700042d5484790b2029c42348c1918223c434088f6907f050c0a3883e919b1be434f837f0ca5232e11781b48f2f083400c87969187330c1c88cd6917f1c2459448bd8ad615b44d242d18a020b4434f438f889a15041c7443b9d6a0ecc75d435d80de10ec1ae47d9917a1f6440a48bd803a006442f48bb9aea073469948b587e22ad2459c3fd034d22be0f99012915b1284242480f84e61edc3af880f0ce922ae13089d888f711ec077809c915300d412b47a7893a069a35bc6b70f4d228e1fb86ba913312841cf4893819602e2448c0731452032c3b58bcb073d223613382429017099c122867785a63ee2193c80b101a17040038c650cee098c62e85c318d20ecc193874f02fe31840b1803703920fe462b4677901a05940bf83278b82001c63283b3151219da076c32701d919de406880b000222344488273094a1d2c33b809b065603b2448c00718d522362e0800718ca0994631488784c62c82406c0091019202e0048887000e000c1c680791015222e13183108a6f15dc29b43b180ee0ec2443cfd10006001c03b839100ea32d4441c7ad1929220617181c490ff109c809435981e20d6403741a98352058a43ece57002a398243dc41d161e0e82060c111096e030243cc31d01de1eca42ac1a506f62e840b3436186320d82425c57908b2069a424c1f702f908061b683790401210e01b852b04a903a633b8077048a03a404d423d847a24e241cc165005e02441cf47d3859a06ea372c39d073e116421b455f819611a6017802908d20f2a275c6c50cc513a6251822289cb13a404b434f8a52121216fc90505be0d0a09dc355027503a618f855f01d2408a19dc07b15c10bce0a3854509c90656229801d0b9a0652031c06300860cfc3e9421f85e61b0c1a78246824b0cec2b981248037006c15784eb018d081680b821f06da081230fc49d07410da63048bef0c190ca65e788db06510d9630f836506d20362211c4a515f90c5e18b84228d4305142a589e3022917a611785e917450e3e271838f200d0f0e1e1839e83670ddc0d9444b8286112c01f85898ae61d1a09dc58902750ca622b86e4821319dc08441b386f20c9419481670365046635081190376089c3db483586320d1c0d2482b8f56059240cc51107b9197e11c84770cbe1ac20fecb5b17ee07f40b648118d520712406c00718b1202e6518391193d1fde22d81a68fa7297409247a788f619da3c4c3b319610e1e1c38c9e8ee30eec5ce476d8b06133a3b5c583017213523b4c437073d1c361708e7a8deb1bd46b082e11a551bd617382e31a351b9610e80608daf01e4251800c8d9b14b481e809309a118d600080cb012a0c9c2ac45bd824e02ea2ddc0730f4d16de0d081a3034916c61df839c8b57128400644b586ee0b1c2ac448389de133a006c00d090510ee000805488730c640d2400d801a1da221bc00d10210b7e00682de879b00343b84255801a09521b0c00d06c10e2e006876a870b00343724257801a095a1c0c00d17f10dee0068bbe827f003409f4373801a2dba199c00d16e10086006802086070034513429f801a270a103c00d1055) (ReplayFast.packedGroup 6 0xfe0a286570a8a00fc10d80d90f4a1e1424a84e313fe010440e403f92e62a744138a2315aa0cfc01f84e30e121622030c09f0bde152c08a87b50f761ef43a0875d0ece1d64030813700c612542c784e3103627ec5e4895680c72aac4b28a4b023a2082030c09f0bde02cc1a481a50412191c18d823300c228440b58a4a80c3125427384e310c5007604f865700c602cc1a48139034a00ec104806111de241c48488e50fd623d441b857109c600742a1836480c3191c3cd87a50f3a400445c81e700c21404092814680c31f9c3ec8060824b242c463833d0ae2185437b40638cae015c0928063028e1fb44838041116d018e36785010b1a23d447588b100c62222092c7b50f7a1d043ac8125026f086c323412591de231444787eb023b00fc09240a38db219c438082cb012e0c8430480190d3202fc0528021023617042df80890b8e17bc32b86a3014604dc22185a707fe1a2435c80ef023a230428087bd0eb2087414f82090c8e2424462868111f5047636c86090ce2006434c80bf014a1c0416580970642008408d85bf026e0ffc2d38689014617bc32b811d01ae087209bc6d90c1204dc00c80bf0ce21a640d385250bbe14ca09bc6d90c1219c400c8699017e069c2ef87530dfa14cc36c86090ce2006434c80bf014a1c0404b83210a16099c17c411b88ca08a45fd806d034e069452a840b026e2a02051c7010db219c41658097004200642e085bf0112177c3048699017e02942f0801b0bde051c05181a70ac2046a051c5ef0db2182433880190d3202fc0528701012e178400d85df059617042df80890042051c2e385a707fe1a2405186b900ae04ec5658a5b0d022b5209dc13d0276010630c80410652375413981851b8d051e5488a491416207c0ca8ab28237006436c86710bbe046c54e83a31595046e36c86710032177c3048699017e02942f0801b0b8e17bc09e87a9023504f640e83a31049046e10d80d90f361dec08d813b94320e8c4ff411b88921864020842b07ae102a07bc6c10af61af206cc4490c8d02fe2df8270814b116442581df0ea5006e36c867100321a642e386090e02025c19082cb0bde195c35180a50b7e17042ef808904e2036435e8753004203bc06e85770886119426b809f017e02cc1a481a50412006c07b89ab1372266c4c688a5109e1c2427182af134615c417940f78a020c5c44f401b8f761ef439887590c8e266442687ff0036262a06cc5c70bde1a8c38881970b02285c0d384d70446110c232809f0cb202fe05f858d01b21e740f386cf134615cc48e40d981b215cc3fd87071341036648d876f121902fe05f889d132a1fec4d0899d1346152c27181d6817f036405f89b51302018c48e40d9922a25ec03189a8817f0364280828f0f6a138c3a0891112f22f243fc40a580321b6433885df0db219c400c86990c12025c38082cb0b7e09c405f83ff0a16069c29280a509e62fa205fc6d90e0219c416580190b8216fc04485c70c12025c2f786570d46028c07b844308ca02fc0cb80d90276267c48b8997134e26c42b9811a827704ec2b5856f122504ee09d857513460e8c4cd413b930e24544bd899d041a26a206cc14302921fba05fc0f7088602fc00c85bf0db21c0433882cb0b8202242e38609012e17bc32b86a30d7a03bc09d88bd01b21c2c09e8681112e26142a98986827b13744d6413b933e26cc4cb89a7136226bc09e85710237138c14740f7803216fc3d486d90c1209c420540d993721a044c640bf803216fc36c860904e21a242d3853281471b6430487110d7a1d4c07b83bd16c5022611e8939068a0a82010c3470041006636c86090e02025c1908671059617bc32b86a30d3e0b4433e878d0b66169426d832f032e0d2c05f87a90872052c2858659014600647f8811b0c261c0c1b88088818f089c80840198cb205fc018801901b2051c00f80c7027608640de856b088e0a3c15c8826837b23bc0de8ab28573051c2b5828f120e288c2a2804106c9086647d8acb037b1de42b481148277208447a8ac115762aac22a870b0275031e00f82b90b9a114c64b8cb70f4a1bfc39a80c681b305fc01883e108aa0364419886d10de21ac433870f027715ac35040d988aa052406c887310e206f443440d9803a115410c81490e1e17342298cd719861e9424788b90f2a01842128fae8033196400c83e110be2194430886310ba052418a40a3845201b40d2803506aa016200cc1470cb2028c31380190b861c4a051c1470cb2189c00c835502762ecc150835c8033006454b8815152a2a2c54c89f912a21c3c2a580a28033151400c881b15362a7454789fb12ae1c2c051c33f0146112a00cc70f0032201c40987f308920cfc0218817028e15ac05187468033086c15c8019124e115c06c46278fca239446e88e111ce237c18ac457037b15ac2ba411b8c52046c3fc899b132e26644ca854b0379046e18a862708aa1c2c18b86a10f7a1d6408d89af0ad6268218ac7fd0ff60c544004629913a226c3f0889f114222942b5844702920a3a313c9ab1362268c4da8545037b15ac0de43e18fb61f443eb87d5062a1f721a5c6d90f1a1c0433882cb0d3e18241a586c107c210e63d4843886970cbc36c86710e020b2c34f85a5069618c438140ef81de1962197c6d90d7a1d4c338870105961a7c2d985ad0f1a182404b862706e2)) (q (ReplayFast.packedGroup 6 0x65a1a1c529120a0d0c277840305020e2a2c1c5831cfd185e74085e18b863a922efc5b31a41176668f85b3144234822b4c5b30ad2002468e8b4b1a4117563768f928ad30b2c2d98e730ad22d2c73945cf8596348a29bc3bb0e9d109603f8424863f0214007874b0e4214dc18f85508a6f003c3a584230dc614da2e6cac90845167e2528018859716cc68f85bf0b820b2c7438a211d010b2e2df85b30596167c2decb4b1d49167e2cf8d1e8b671b5c165459f83da106c4ee86230d0229da165cd1700123472162c69d058a0b2c121458f89861dda2c6c41b0dba0f7a2c4c2e302b1033e1438a2481331ea4259807301320e8423083d30b5a033c272415982b207122c1c5c31d3915d613b8236872720641c98ba889e301dc7c38893145215cc278876c8ae708b44498a290b0603922b8c3dd039a20442ff456f89821dda2b5c41b03da071c1ef86ab0c4515a673782651ce9158659d80188abb12cc00c4137826e059a2a9c2730f6e12cc41440d580e60352191c4c11325009e13987b70f52009c09b41e397c21b1c1f881e28133032c03984b3074221dc04c83230ab9152e1e387a88a8b098c31a81668a87130431f4137896604dc1d0431d84ee05c2160c07704ce1c84259809b063a15741d0422d80aa11cc11682c1036914f60ce8aff004205f212cc5ab04b114ce131813e833f067c38f413f861204fc2e743c58982043a1e0c3c507810f36207840d094212641e687b88437352410d8d4480bf017c213841d1ee5147e2818faa8a3b13246894501839a356a27bc5110a2e3a32279c4f305c60b8475644f39e8e0b9c74844e78ea6161434444dd87e61a1c2ea432b86561eca216ccab19ae061c651419787d210b40cb44678a0619ea217c46702d9077e21781de893b00d40a043ed89ee13c4083412d893a04b40d383ed0502137224ac675092a19c226ec001090d136e24c812c89a7036c374832502cd133e70086c71bfd125619286e886430c840ed448f894211fa23ec461079511ee27787a688d701846bf445981022b8222bc227130511562c087b8807f1aec01f86c087830f040d3438b88a6127446a87f70739022e2d58aa307162262029c05300e2022c1b88b2e88a7100445944499e521bbc79244218a3e2b1a140c5770afe0fa210ec40707820e7210dc6d71a8e2cdc10e86d71a8e114c6a08d4f098a34143478b1f16361224246849107420e7c1f883af039e2a242e88d1902fe086c3cc816519da09241ed82370cc608e4224842104f60a045854453843a1b5c6a38d4f08a63544131816502fe2a241d7839f09122ea2229c6d71a8e114c6a7444b9412073a10ecd4f0896354410e86d71a8e114e260810f0f2209dc81e8d18843b34b46a78d41043a01cc2458d04843b353c696800307320c4c10e444b8dae351c21cc51108ee14442448f8f074110ce204861e884b069c18184cd090d102e17385150d6510160038c528633091c18c8242825b148409643e1880a0ffc0d343bd89a60b9c1718e8a86cb34c40028c5e835306a40d2435d839a34c20cdc199033606921aac60110810d2e1b58a350d2105660ac8238867f058c19ec1c911010cbe04288a8863713043c7415b839a056a18bc45908150b1e0c3883081cb032c02a802f045a01240da836f058e039404a4315810a167c19289d8818f099c06342eb9f72138452941a183422122130c26105d5024e56680930b9d005e00b8d8d05a23564529828d062a343c6be83511f7235cc1738d23006e3e1a18ac0171b1a0b446ac82770cee2b32168c2e31f71005e00b87491ab1005e0f5801700fa29646874017802e107453083151a1e0bdc03e83df1a460b442818513096e24146be431583d605cc530874904ee343c3c98d5885a31e3c00bcd7305a207ac1d58a6102de343c0bf83af002e11cc63242f3806e020c12b42d1896e13045ca8d7c815b130c05642b985b6157a082c0370a5e0412157c3f507290a3e1248a1d047909c616388348463382420e8f7684570b041638308843b34640198cec84331a3c3424023884e008a106c9d904860a440d242098836008a100c0b3034a0974149824283bf10cc0d341d787222ba20dec2e7032106360c6861c832f10c40d34195800a31720b5c16b1e7e145c795416b8a26145479a414986e20a8a0a3c0790a7905160e68880827b01d4708413b8a06057209cc3f1039d04de04c809d00ea1962096c51d034d03261dd818d0191049600080bc823b01dc443411b8766294432a83aa82330a643754115859e0462077c3bb0f1103a62d3812c81bb2e040b340d98106210a063c4b301d1031616380c6817f01e423d40bb80f616f2059c0771155029630b86c8814701ec05d406b818a024405c402b982e01ac015409799d6073467c4063846211aa030c1cd1a6901061428e4080370d1c10082f88033025c00c87010456176200cc6d90e0200642df801b0d821af439c83710c4900fe2c0867e803700642df80a3003600763a985810d11006e05186d90ce21c0416580970642182400c8699017e0294010811b0b8216fc04485df0bc2006c2e385ef0cae1a8c06e85770d7203bc22184cf09ae11bc111847d013e007403081470082151401f80b300c612543c387830e561d6409b882714461e5c439406389ce138c432403f80ae00fa020ca991582293441181951425) (ReplayFast.packedGroup 6 0xe0e264835e82ab035c03b866707f617dc76340d781ae00241f38155087a35f206bc38301ae11fc0048aaf02aa10f223fc3e702aa2abc6be40d787ce167406b847f00121b5c6a9447f81ae11fc36b864288ff035c36b847f0012061c0aa81690a0a35b45448005075e0f3462f447f82aa002421ec6d71acd035e06b83e71aad035e1f38d0d07ce055406b8169087a061c00480051aca318c3cc83cd05820ebc5448d82887b05546be83e7887a0f9c2b980170c4d10f623f8383087911fe21e857302aa0d0c2f3443d8ae6152c1f3c3e70ae6005c0aa862d087a11fa1f3c65b0ae6005c1f3465b8ae6055400b87328ae7005c06b85730c9b1dfc1a185688ae715cc0aa864d155e3562326c573155e055406b8017098635cc0a887910ad115ce2b980d7002e19163d185548ae7005c6aa80171a16005c002815502d23e1c6308b470ae5190e0048d088c5b055400b8d728aab40bc2b4442d868618b20aac155002e18b41a1842d02aa155403c8d568aab01dc0aa442d885a055400b85550c4f17dc3164555885a05542a5c7a308a110b62a58155002e15542df862d05c21984216455582aa005c32281550c86005c2aa86268c87055400b85670722196c2df830f1ea5152e2a581550002005c7d4901b0ad118b603a85688a97055400b8645002e05542a58627800a01dc659454b8a9605541c880170c8516a625b80cb017505560aa902f01ad05560aa80170b521b5c004801702aa16a46b18ad114dd16a600282250b7e16a46668cdb0c03106c45a8ab88b531ebc1f88d71157236022a0c42105b606c421243d1884210920d8c067079201520aac0170ad20d0c00b856902aa35540d88139032906c60048d5302ab005c2b480d7000a0f442df815504fe04e463441558b7e00140d8815519a506c60d883c71a16130c2d443d1800a002400b856901ae0dd4289827f0b7e331c0d88a671ca10dd60048d6282ab055430e4201837e33120d8c0cb07a208040d88065005108960048d6481af12e40048225002e035c2b48cf109d20dd467a44b983d61802219c6d71bf10dd62608374874b05dc6b44225844a33bc00b82250ca635541d282c71ab10e960ca87af07e227a2112c01701ae15a481e8277044a3e740048cf119e633dc2df800519f6314c3d783f11571089606b80170ad240f413b8a5281af035c03c822501ae005c1d28fa908661e8c33544338636167408984b8874b10cc6fa86cb030e01cc1d28da0886710cc286847f870618b2219c73307cf2abc328422581ae01e406b8017044a0f9c3d18cf487cf08941a186ca844b01dc004822508fe0f9c28683990c650f9e23f800907323c7a112c005001201dc1f38f2b1e9a333403983c71cae1ea41128f6e87cf10cc2df83e70a1a1a9a1f3c1f307cd10ce32881131699003610e8433001a126421245058e96108c39082670d6d12e62648504871f0f741ef8477088a10642a0838f075612e480346018c4e05ba23fc5131f6110b67cb8f78827304e43d740d781ae005c01c8002879b15cc7d240c184ee03021c5c169030a10b200bc60108fa005a103c52900022d9c1f783cd080211fc103839e802f180423d86010a52005c0b48ceb00f2121c2428257096e13bc326866306ca13b476b838b14c2388a331ca031a6d19363008529002e01e424384b719d613b42df8d3a8c03180400b8d34810711ac50f4017802e193404143738b7e3a82041c601002e142c334852f010633d43008009002e14bc2858669010607ac6b28403097635fa00bc373002e002423d8d1c86e7180400b8d208107020c1b9414b8296235426584cd07c1180633186010c9b01d460b46018c0219346758d1703d611641f38d2e8cc718043268d168c0327c430080350c9a3e943318d1b1a02055e14181568ce314941f746639f6e1802015c3c701961ebc1fe802a8c032d2c3008459006e194c0b4800919e2409c7d28d09050605ca329c0091aa518063268ce90c021d2468d464d8c9a194c00b82e10cb21e846814659806a3e9232ac4270751194e326801705c23ee4675464d802e34bc7db864c857b130415e41cb84ce072a326c0171a5e005c3268cea89c307b4270464f84ee0a342788d9a8c9b005c175807d14c2340a323c4271f5d13864ee84e1038d18c60f5842713dd005e32380170c621b5c40440178c8e005c01a863102823e940ec846f09aa05a415284c11f521404683828d138d191e00b86471f6e00246a98d650a5205743308d6a8c8f005c01a86310722354c1708fa50f423422318cfb7002d18a67d28d0e86870b840ac40178012005c678834308f633d21a1c01700122d2c6784017868607ac50280168c47109c457447b8a5219921a1c34308f618a400288090c461ebc1e68a548c5311ec1a180050aaa188e7d48c5c8aab0f1c5a4447b868600247d48d52879b0ff42aa84030a5211ec00083cc86870024311860119e216fc67a83158a5202141a188ad062911ee29488ad172a115423d46238012188c5a583648c4700243008cf1078e16fc0b6862319f505560aa8fa6862b0c5410f88a28c4f055450f46258012359a311c0971f4d187e0e68a1e80632f2c018460180ee0baa121c2770485159e0048566891f3e5c6c1408b8116123a27ac52911aa065c31884f480371b0c35d8601003618e223ec07911510e2e563857308fa))) (q (q (ReplayFast.packedGroup 6 0x305c6de4045808a34d2060c0c101c50116510808b008a07cc76882611d6e130444a81cb1dc909862e082651dbd07ce04580451a62098460b86ab1f0e07cc67542618b82095e1328d36808b095c1308ec50bb2022c7688fa90982198c501804484c334bc60b8d17029e33aa12bcae11a65022e0458d3a84970b4c0c840f9883629dc25b80f9120908ae14d80cb066e28a43b584828283109c5c5401180220ea2045c6d71a6a28e40458d32808b170476f401180220112045cd3b01160504103c4031f210506045828f04960502045c08b1a71077e01a81df07dd02663cc8098812f129c256838103be19c2045c2c10b8208ac130808b012e0c3c12b408b8b56081c69f84a105c619ec281808a845734e416085c10dae09841158097812e0c3e01a8fa520360c3c1a58d02861f39cc03083f8812f34dc31e831d012e0fcc1fc83f10cd236b2115cd3d04ae00d47d2901b061e08ac778430f85c60c3c4be8e750a2a3ba212bc3331dea21fc6e54207840e095a130c2611a5d0e6e36385fa8667234c675430f806a0b8c4be86c70a0616e42fc426184c21704160c9f10dae2d2c7768eb91ce6005c77881bd061e370432c8e2684c308cc1eb80530dae01dc60b82611dd23bcc3238dc284c327c41608077182e0ccc130828f88062322130c33304c22f1c73c8ef90d1e13043918b37167e11e4248848d076e143c320426186660e6c26082610c8e3724147809715ad0e6e00987231b590cce7768e731b82109c0f883ad008e27bc25b8111056e389a18ec4270c410ad6000814084c313b460b8dca849700d4776814d1b8101762018aa280a701740298ec51dbe092c76e826104ca3b42130cedd1d6e3b7c0648b3f19420ebc34587a9079a3b94712828d0789092e125866684b31414130424b9d6e021476f80c91942096477284a3020e12dc1d5810f075e0a341e68e2480a7014c12582b5000206341fd42b59d923acc00b8ecf01922cfc3918c9d075e39b41e68037031a3882125c24b00a62d2c21d8b3e8497014c125829180020af2125c24b05d60a4460b8dc285232cfc1d780170192099464f8edb079a1c8c7118e6f006e0632125c2eb08de130459f83af0f52305c6e18dc90192043c3278c6e83e7005c3b186d11a7d063626182b51715014e0298eb31d8e063403c8ec303e6305c6dd41f39d92005c4f2841101e639b43688ece831b06343428dba831b01e400b8ecf031a1b44736418d8a5603cc20884a309020eb2029c0531dd23aec19286311b85014e0298eb9031a06d63558eb4831b0c741998c9a80a71164029818d010a0c940da811b07e2075432d41b59f6e36f2029c45900a60ccc0c6ce73031a3edc6e0418d802e1b44778405388b234d4192818d006a05740ea84350a420ff422984db020e132c029418d819231ba02ecd2d036a01747628ee3031a3b8c0f68d1f1dbe3b1423784e102aa2cac773418d81023b7c0c68ca103e640bc6df41f3884e2e2c71283cd075e195202ec05d1a5a005c0f98ecd1cda0c1476741f39a7606d47db81f284570d2c715405d9a5a06d422c8ec91d9a01747618a03042a27944ee84b71c42109c13b806f1b75017601b805d069638820f9c64719d506d669981b51a5a34d433e8ecd03e640c46dd41f39d9207cc21389e51d8506d66998d351a5a06d411541f39d9207cc5968c9d0c463b2c201821d025a0e82115ce6d002e3b3c1828ecc836b06d47e884a30cca041c1f284b713760e6a0dac6311a76005c0da8ef51b86109c14841b5802e34fc1f5822b036a39bc6de82e7049506d60da82b917ae366a115c09f04560ecc32a865a87d70324637842713ca327a1f0c03503be0f841f54631810a305a18ec3bb0cfe0eaa115ce6f1c4618c46de41b5810a005c0bf822b036a0dc41bc82ff063a091a371cebb13ca3ad236ec75b01c51b3e8178cf48d971f0c67746c98506294c5128e008a9709cc2a546bd83d61c9a35dc2a91b451ae614380411c651ade8188d188d57002469646a7800e315a350ca851a951a6617182e11c391a2617087a08d0f1eb474e468580f2305a340c9e11ec6404c7b2467f896e28ba33ec52b006e0b7a33bc2831449120625b84808ccf175c6b146639d6e002478242c38a0a0b0a330c5e71aa503b607687b686bf35b41af8d6681db01e40768002880b1014678465b99d60024678462d99d6189e0028c528bcf001c62e40ed80f212943a5827301da026a2b9cc6d000e35ba2b6c4a5101d156e003832718b515460b287f502cd152e04d80b782ca02dc0b3431f84d20592161c31f0cda09c405f82f105860a9a130c31f0e96003c1308550864b0214175429183e6278211ec291052e08340d28325047913d62448ad2851f0914147824689331f7c0b1412d893204b21c5c153071512d627a8a86859b0b3425a411991160462006c07f0019134e2ad84d2841b3fd41064505810a1412013c0270ebd11fe201860e86cb20341b2434180e6224a138c07711190886110827081af054c06b40a586820292044c2bf01110cde14d8890849b01dc405406b80e601aa125c1911dad062614282370476043c10c8171049a092c19b856d031222fa21ec0d71a6905560aa801701ae3b743f18155002e035c345415582aa005c03a87a30ad1055606b81551da615242da415581ae16d40aa83831dde1ea41f3c3af0161) (ReplayFast.packedGroup 6 0x2ef2079c5bf0466014c20e83250dc5038e18d8b3f1da20ecc76f405d8b860172042c4c90c7d0176045802380ba196c36b802280bb170c02e406b8b4e103a02ec13300460174042806b01b212dc276878f0b823dcc1d583b30dae3d4a042c02302660174366812d010a038c13a808515a2004c72f40e3810a03ca035c29b159a241407a82b680bb01740998023069a04b403580e3056e12dc36b822481c7021413a406b83fa002404284ed096e041c251822a80bb04cc011834d025a0214035805d01c6344a02ec141001201740098e1c80bb01740de8e5480bb01740228a8280d702141a7831500d6190a112c009044909d65628e5c84572b4472542258f1e3d4a096c0090046132427686d71ad5017602e840307421e2c217812c80d70a6c03540238012008c112802319e2170c01184c109da35aa089c3bb1acd008e099823304ea044c5a580230cd637cc1158da3099229dc2e18dfc8047044c2e18275169604cc03b822b0732008c72b42b584ee0f12089c275169633d409984590b820b2410e8403056a23441d08d7d1a4212bc21b822b018e05341408d0d1b061a6c6c084c902261a3c0cb857d12cd0b262e1846b1506360213ac0bd04ea18b215ec2d313a109d62e18005098213b463442618a6e37e20fec1f1123e0c32011c4c900461e3c7b641df9f4610bc130413384ea04cc0fe8cee826707f432d8133057a0f5c0fe81df05923f4217fc43919fd04ce0fe8cf5057a288409942bd8dae07f467989f119d233d426c828f19f107f60fe86530dae07f46ab864704e3170c6ae41fd83fa09c415e866705db01e456242c989d200e215ec6d704e307f413882250636199a138c1fd07322d2c6b841fd83fa09c406c86f502b109c623d80091fa200045ca84b709da092a0fec9f103f9092e2e18d6a83fb170c0fe815909820b8469041fd82b213b41708d2683bf162467f41a3890e121401f84890c55065601b81fc8267170c67d411987763d3a07dcc79028a31fa060c74b094a119a05fc5c3087d02ce0e48a8280cb0b9428a8a2d018208ea02dc4030cd101160e68d10803b00246b7400d806201e42e1805b006202fc0228065206200340bb8d5b0b8235747c482090a06341c243803f0572032c00e832b0dc2068c08c400d82ee02cc0068d5d0412341a05fc045032a09d2059c58d1e8901162e1806500b600c481880b30b66011418984d91b2a167c6c740b395a200c2033c421084a019c02a40658b86016c059803100ca16cc6ae803d1ac102ce13a803100ca0d0c2d94065a06200c202dc5c300ca022c02d8374812f049c07d40658d0a00c202dc6d70061012e15e8f1c8063170c02d8077012e012c0458065006200247ad82091e990196025808b017e016c01880bd07ce3fd41cf80b30b6e00bc016809100ca0832018c04b011602fc02d80bd1a1a3fd4186831105da00c205ec00518c5025e7db805a8097025c03b805a80630a6c0d085b7034a05f416487c5017a04cc0258030828f1594812409780b609d460b84c100122cfc59b83af09120e7c0a885690f22358a02dc2ff1aae170c17f82710116016c1a1824a80b7016c1a1859b0916051a02dc0bf03be016c26c86ff0bc9016e02d800908e1016e000805b012e166c1f3839e85ff170c17f83911696354a187c0190db203dc1c042ff85fe09c4216808a85ff0a4413842c1839a17fa138c5c304e2355c60b864d011509c660b864504e10af613f8f2484e309c460b8d5484e3305c326827483bf006425584b107c214940ef426188fe0d4c7d1424b82d201d413840bf8b860bfc03b82ff017e092c04583cd04c2159c171901f0b3109867548f3f05c201cc80f8e6484970bfc03b80bf02d20f3419b83cd017e0bfc2e1849d0116092c7468f3f1e720b9c4e8424b80e636140a2824a817f0bfc03b85c304c202fc13a82ff057a0d0c03982c10b1e341a160cf311c7e2e2c205861b16550af613080bf05fe0e4403a82c084c302fc13a82ff04c20c3c1a1827f1e69098603a82bc817f0bfc03b83cd0b860e441ea82611aa60e4468e80bf1ad509861ea83cd04ea12741308501092e346a130c2ff093a07641ea83cd04ea170c171830100e6135426089cb039a09846c743d587222d2c6b743cd80ea0bfe0b4877f05fe305c19bc2710b8636146b8803d1b010bfe2e182ff06670024045430f86863d2a17fc77f182e0bfc39187a31af50bfe0b485d91696160a160cd1f0bb210e474e42bd8bb23ac213ac5c3011503a62bc80e884e3176430b40578f92015a130cd251ab602fc6c9424b9efe39840678f3883e707cc4fd8a010c2a27da0f9c1e113ee186c30c8a9e83af0a740fd835680ff01fc60b41cb8d4a1c7205fc51505ca24b2045c04500f2022c05f808b008a072c0eb8ed31d860204737827f05223b420e5c04503960e440f980750dfe39ca0f9c3910b69072e0458045039601d437f8e6e8397022c7698045000218dc15e827f1da102fe76b83911dd902d61388423016a02fa022cd3b03962b4402241cb9a6601140458c1703962e5432d84b709d9072e60b865b002634fa079c52b090a121c27784d70afe03ca0a0c29b04962b3208cc2750129038e14d831101b20d3405c8091069e0a6c1888acd0632097408c82fe808b34ec69a80450116038c1ea8d0281c7388c26180e314ee3b42071ce230282)) (q (ReplayFast.packedGroup 6 0x391a073ce490e323d2a04ac109012a036c06f840311a205b41d080dd0f1607445d1842f032e0f4c0d3857d02810256084809501ce07543cc8169028609b4134824901b6355c11382e303fe07140e4833f0eaa1fa413b81bb034a04c41a041d582120254073879903aa347c3d68d5483ab042404a80e70f32075421c833683ab1e6421c833081cf2d2c0ea87c301b605a46ee8df905c607e40e281c902c603740b387e916fa05fc589840700da18ec4f58054812b04241318167012a098c5d38fa50c6a0dec14c80cd85e21ec204ac26302d201cc1a985510526033411f809501ce02e20a1c16700e63e943cc863506a504d620385b08213047408485bf026a050c3cc8d85060a0b8c3948d80860b3cec795803d1d19050e2df814303aa0b8c39487c31bf907563e18e00826b042408e85bf026a07543cc830505c61ca46938a151aed0c166ae8d55048b14447c441d582860b8c39486bd19f5050e5d8814307520ebc1ce83f1157235520a1c7c31bc504d609a87990662050c37a872882873ac450a8f7a826b1f0c67f4109835a01cc06d840302da04cc09d83a101ba1e2c140837b0bd204d4523816481b712cc3db87a90ebe263c139855301b6042209bc137023a050c0da82a91cc106d61a58d1082873ce41a58e44826f04dc0398c171696050a09dc1b5073a0e841df8436826f047409b813b026e0c1421c816b8696396a09dc13b0f3205ac0ea4137826e0912182cf390cee3982161cdfb1bee163c6d342459cd20aa47a341ff82f60c1479d41f985c60b447c28dfc83ab3ce43d68ea282d710e41ba8f2e827704ec0a1c7c31bf504ee21c87c31bed04de7bf8f77142a1f0c75687991c11026603080410132127401a8eeb1f4a38a4045813b14cd026604c8143042601840b58edd1c4e04dc1ee83f107ce0e720b5c16902d6144418f416b941a299c71240998286084c03080410f321f2c04c80610f3215a404f816b03aa3b741738aa507e2125c39e86b083ab01843cc856902d20b9c50680530cbe3b920b5cbc31dd63b8477b82e717522a945cb81c70922123436e41439de23b9c0308a0d026f1dfc3e5404182d217bc1868245026e05ac161834d062a1b5418a8041023a305c03a8ba7006a3e940a181d5060a19ba0eac34b07c1050e0ae81d5086a050c2be8a8103c207fc0fc81a50cba2e6218ac11d182e01d401a8fa5079a0aa43d68e1c808305a42f78315006a3e941b183eb16960aa40208a2487d70f5465a80c91e6d0f561a58d0686c72d2c1b143cd87aa3cfa1a9c3cd02c90d362f78169026e05ac08e834d06a60fac35d87ad067636c21f5ccfd0b220aa4673833b19d10d4e08e8cee869b0d4c6f2833b0f5a36da161c1690bde04dc0b582c3169617bc0d680351f4a0e041a68d5707cb0aa46864305860a3a321f0ce47060a383a1eac34b1c910d3603b826306990b0e1218cff19de16fc67d82e30e5104de01382c3026d0f361668550870306bc1e38838869b02dc10142278f5a3aa20b5c5ef069a05ac113836307021aec3bf87ad070b0aa470a43819bba1dfc1c243639e7e0aa4732416b869a17bc11383cd07aa1dfc1c084391e66347c363816b06c50f561928439055236821e6c5ef044e0d4c1e1c77f06620aa470e8a151cbd0d4e6f282a91b550d362f78073044e0d341a987991b0a0e143d68d20870b3cf47958e8d05ce13dc4be43539bba38046ff82e312fa1b3c3e7434d8bde089c1958799069a0d4c1c0c43906eb1eb468f4353887235521a6c79906620cde3d68d2a86633cd450a8e94865733fc21c8cf2864b10e46ed42459a6a091403080351f4a0634681431f80a619dc712424580c21dfc2b487cb048a34cc2a683dc848b3bc450a8ee6844f01dc131816702ca115c12241378f6e1d7c09b82270fa50c56131816702ca1544113837703b50c4e189839d074212bc1e0431388020ff41e08768848701dc131871f02fe090c0b8430d80760c1e3e1806085931ebc22085f5098d0b0e25987a90ebe263c13985eb09a619e215bc5c30f8d0ab61c686a0816b02d4161427584661ae20ebc6251a6d025e09881d680f701ec04b401d803a34fa126c6a71a3908ae3558d42844b06b41c240e18066038209bc273026d06de0db805c83fb00c475c400d801a01720d6c1ad063d008e0a98022806300c402e41438a9e14d403a8ae10a6105062bb85ba81eb0b8c288865e80c3018467540df881212bc1d0406181be017403080f51d7210f475c8141049a3b1a0a0c2d11de103d602e80f51a5900ae039802a80c3037c02e8061028203d402e814303f9084e2df808a83fb3ad43a18ec08287018406f805d1696050621e8eb881eb01743a4831b01c703d4045406180ba34b403082d11a7d0186045805d00c20f5c07a406180c2037c071808b1da63b7420e85bf13ca0502071c08b0b7e038a030c05d1a5a017404580df02860f5c0298133169601820dac3fd080205be21b83c3034d01867758061143d050e045805d01be050c2df831b00a5050e1cc8edc82833ba41a88ef48267100c32483a0825b0eec44240df8dae037a090c49b09c903d62df805281bf022c02e85bf01be014c3a481b481e718ec53540df81e616fc20e846f0f1e0f6c1ef85630a76216c21d844d09be07ac0b78a1f1f7205cc02382ad04260c1c198814301be029c2d7812105a2) (ReplayFast.packedGroup 6 0xfa204cc169004a035c0308095075e023c09d85250b460474136876101321bf4361834907560ea425b84110b15027605b809d01aa026a04ac08f02760b2408e816d073a025438285250b46026437e87b881330be4360409586da09b45cc81b3044a03da047c7a90bc61d7a012c6d70049020e072822d0681010609a816e804b05a401280df0082036c04a80e70106023c20188d1093a06540b683a101ba1e2c180842f01f60f4c0d38197174e15ec2be837b054a06e41ab408f804a010404a808f07ca020c6ab408f804a010404a8083011e0aa43e180990e5a0f0a04ccda1087236aa047c7c3069638fc6ce8a151c1e11448174083823a010604c802501be020c201816d0742263c3c580a101060094201898f0081020e0418099011e36142c48d568107020c01280c70132037c05e840302da0e843c580a1814203ee0ef8ba306f21b9a050c8d108060e8406f81970a06122424e8477014102f6041809902d2023c6be8f9d04ee0a340028d0d09e2318a050ccf5058e35f2047c099011e0d2c5a3839d073e0fc424480bd10322f040508d0a817b34546bd8799039e34aa050c7991a3d023e25c832a810700940418403018e01060b683af0f5e04cc04c8b3f0081020e04c85bf010601dc04780410f5e40bc1f882cb014204247b6408f80821ebc1f8808f01432ae46b8408f9eda0e646fe408380ee0d2c04183c70f5e29541f88489011e40bc1658139178235ea047c04502fe11cc0478ab91a15023e72e83991b51020e0028c6914423182022c61d106233ea020c041030a318a020c61d1b0100960128153008204da012c08f010601140128099030607e401a8fa50369023e04c8025008a020c0478c1700ea1bd44e8408f8c3e073467b8f9d0142274411a8cee81070114012809900ee020c60b81f8810701dc60b80830c3e056c0c38df8810701dc60b81cd0c3e056c0c38e07092e36cc01b833b031a3692022c0bd078e1ea4012802b011e020c04c8d7f008a305c03a84f31ab63e5c6c840bd811e009404c81b1069612e40a180351f4a0014644408f8106009404c808f078e1ebc52a802b0f520fc424480bd044e305c03a86f5091e355a05ec61f069602f460b807508ee345428a8d00817b36740a28daa811f00140478cb50daa3372047c61f000a0d2c04780351f4a320c0a28c8c811f03ec6384083804a026403b808f017a305c0418dfa817b031c0a080bc811f01dc0478181182e00ac022c34b1b4e011450f4181811e01dc60b81ba811f031c0478141878e1ebc52a83f10952073403b85fd02b618ec0bf82c50bd9023e03b8c1703a9009604c808f004a05040c041839e7216247bf41819b2616246ad4141839a187c0a08f9d0142274411a816b19dd050630f89d1028205ae3bf86f48283381c1718dde804b023c04c81411afe026404781411aea02640478025028201dc0b48d87058e3e7413b8181205e364c0b58d248303382427882c28283031c56181cd00ee187c0ad81870302060c0c784bb13a23e9c0f48140831f3dd46fa8497205e347a0a0c1cd1b1a125c5cb82d9082605048178d22828338145b58fcb073500960a08099004a001465a858919b90096047802509661ea44c7846107a616b427e8494804b0504047809904a2073430f800503fe063c24b81d9199e33540128cb283b327442c782e319061e64648418f997a33940128ce28283023c04c8141031e06c60028cd8831f0e2c0adc17113a209dc120815a8283031c12881cd000a063c66782bd0281063e0e68005097627447d381e105a605046708ce319be0e6c3638b970c7617543ba41419f3a028413b82490f61023e0478d7f031e023c52a84890f5e0fc40d8877f059605045e08f768363023c0c787af07e20842047c08f031e0f1c3d487af07e202640e681b1044e1dfc16584d9092e3cfa0d8c08f031e026452a848903621dfc16584d915262f0479a41b18132063c1e387af0c3e0d2c52a84af10ea10343728531088611944e8825300aa0cd20c7c099031e1ea41d7898f07e209440028b3f19ba15c4666418f813208fc0f1818f0362001466841b1873210e4704408f818e023a0b5c5150895023e11887af14aa12bc43a816f08ca110c29883c70dca0fc40ec80770466026414981b1205e0b2c047816b1ed62a947bf416b93a20b9c6c2408f811e04e40b5429384621ebc52a84af10ea05bc23284430a620f1c37283f104660264129846b143e089c6fd42538f5e0fc40ec808f042308446fb88bb143d023e3d783f10016171c0e6861f13a20b047d3830b038617f40f4808f06521e6c40188050ef63f3c2b286a9085604e41744231813208c411fc0bd047e09460028c66848b07841ac423f800a07341a58c6d092e0b2c3cc8c54846302641188077037508c60c78098844f187c26782c08423206411883da83c7063c7b583991bf5063e30f81e3000a07b40c78c7483c7171c0e6861f000a31f463f8aeb07362f840f184bb089e084412982510e9907fe63f858918e107e667c82c71b0d075630f862683770bac0a1c00518f1050640c81cf1d5904265528f8081cf036c073840302da0e842ed878a81cf025408e85bf01ce042479586d51ee104263008e631e7619dc7c040e781ce35546bd82e30e5235da073c0e702120b8c2c787291a2504266cb87191a29039e073858f048a)))) (q (q (q (ReplayFast.packedGroup 6 0x26401287ad097a023c1ec855e813301e42d681208053058c5cc89750051023e2df8d2680ff0aa43e18ce680f70f6424c4045804a023c03d809d008a3ca471e8cb100fe3c742b58f25016216fc3b8407f804201e404c407b811e01ec0108045004a01fc3cc809d19623ca47458f1d0a2e3e2479280c90b7e3c8204ec5e7011f00940b48021011e15b407382a9013a393c642812d1ca5027601281690042023c02280e700f601e43cc809d077a26f42a8408f804a039c022808f05521b5472a408f81ce01ec02280250f320ef401287ad1f0a023a073c0e7004a1eb412640e780f61e6400382a9008a1b5464640e381d611b2033c0670ab1027613482cd02c9008608e802080cb098c04e8166804301946ab80650042038c60b87ad0552166a071c065008a038c3648da305a23992071c065004201147d2803719ea1bd47dc409d9f4a00dc31a4065872202541c8802100ca0114012809d182e0aa43d6813c813b027472a850d1be102761688a250506367a032c391004201140128073182e3e9401b83bd038e07ac6f880651b5d026660b807b804a1f0c202402180420ec404c8d5700421edc0e4888100f602661c8809900421edc0e480251102354a04cc0451ac200843db81c9143e039c02280990f5a038c6c68cff1a56085404e8a0281c701140714099804202643db81c9143e01140128df101d201140128c1f183a195c1c740e9808a00943bf87cc81cf008413985090f6e072401280e711021982073c045004209cc28480e3804a15ca068c0251add026601087b70392034450f88811bb6125c04c40d1808a35ea04cc77f1a3d01ee0228f3f0f5a1f0c03d8e00811f16fc74e4021823a00840478d5f008a355c6aa82fd1ac101ee3bf8ea8804300846c180450042023c6bc83931b310086047804501321f0c3d682a91a42361467a8d0d00f617c401081e11afa10a40784099808a0094249809917521f0c2ee82a9112a34ac2b98cff013b16a468a4099808a35ec1718a2505a21eb4154872704ee33cc68f82451a15023e0128d6d011e02560128d52811f01140128d631aca03d46b74021824e00cc04e802105f601640288371068a117c1a0807080f7085c019812700f6043429885770b7603a2033c7510405011604a8533008a025403c8067172a12dc17988a9011e280c3e18ddf0f5a36ca047c09500ce01e417988a9004a1f0c6ec87ad1b5d01160d6809500ce14a43a58079069e126c34e8b950b7e00fc25b88a907560eb41d7841111aa01140bf816506aa17b2033c09500ce098c184827705120b4c07140678576355404782bb012a16fc03380791ab2280c08d89e5096e0fc41fa841115fa121c24d83031ab6192c306860903921ad45544067811e0aec0b480950b7e02640128f211e4e1f0c6ec80c919622e9c068810f07560a341d780671c79034625b84c901ce38f204cc079094a108c1398675101e03445b0406785b6019a047c0950132023c07d84fb096e280c1d6903100bd03ee25e8d270f5a3572047c09500f200940474099812a01e4012808f013213ec25b83ad01f640c45d840fb812a14b403c80070f8603ec08481a304921424392810103da1e6463d4099800e12f46ae84bd0f861eb404c8db4811f03f404782a91aaa2b44792408f8f86023c5688def0f323942047c08f0f32392a084c4bd1b29040615484bd1915026625e80950f5a0aa464c8541013103f625e86871e4903ee252873a812b047415d8d570722025207bc2bb0d950256121809481c707140e4815e812b03ec15d802502d203dc07e80951e42038c2608f27078a150c13b828d196238f43c88341024e3a2a04ac0250b7e3c9420d8a77171609fc1ef84b70b2e38f47458503012903f615d8025037e3c8a07dc0f70576009407d40f7804a0aec08e80f681f7047478e80351f4a063471e40f78f86376206ac63d01a9039e2dd8a2902620a82072c37b02c5038e3af82730db2006433984ab0356045206ac5fb0ba61b143468672817b0e442cd40bb888206bc3ef4021835a0d1c11282210042058a04ac0330176049c10b80fd05ea0234112408f8f8633ca012c6d7004a035c06a808f02d2038c04a80bd00ee10f400b8a150aa9035608e80bd811e2d2c6ab4099897a386a047c02501ae05a404c84b30f52263c0478461002e022c36d8858813302543bf802501322d2c21e4099812a026401a8fa516960e1404a80351f4a05a413a82aa81330dd43008b4b0f5a16f47538ba50c020094351818906e502560b4802501ae01840478095023a039c677408f811e026204ac095004a035c03080e701ee02f45a5828507ca05c40bf8498817b2d2c05e4095812a27c40738b4b1be618042df80fa813312cc013880e812b0394012809901ae018408e809502021f0c25e8de2812b0394012809501ae018408e8d590f860352080c3130a4a16942d180270df2065c20187b8817b02f463b40fb969637f207bcb4b0865039e01280d7060d039601280d700c21f0c3d68ce881ab37742a18c70817b04b46ff4095812a026601280d700c21f0c05e8099169637ca05ecb4b1b61026650a8cf4812b009406b806102d204ec2928095075e02642018a3b07d102861bd81a8813b0db41368224813305a401280d700c2025409d85250b46023c16481ad0132059c0b2809d06fa115c08086bf0b0a) (ReplayFast.packedGroup 6 0x1c442c082a7011a028a069c39919d903262378094810f06dc02e819d14862bfc2e18205064205240be407d84b601f414d83110a7a091a036c08700da33f4076805c810f01742e1806d19fa021c07880db0809021e0368cfd140e0172036c05d00da03240ce8a4315fe077404880cb010e2bf406982d6819301b436b840480db170c078806d00ba04b42e08657019233cc17f8dfd04c231da036c05d025a195c2e185c1033a290c57f821d03ba06dc12481d100da03ec1bd80f1005a051c064809101be032c3b9808d07420f0401c83f1025e03fc281810f07ba0d6c6d0412d8b86017420285c1033a290c078812c828f043402e412d84c604b467b826519e904b66f8833f1bb1043e6f283251bb9041e7ee837b020d03c60788cf5166e1224249814681e305540878de90b8203c467e8df90d1e04b46f9840303be13d41d0412d80ba14dc1048c7702b6368a078c05d01e21b641b885c1056e2c64096415b833a1262087c5c1098201740ad8deb0ac233f431f810f18e609dc0ce8aff02fa07244af415b82aa056c2ae8cfc82b7130459d839f075e33dc34783a70d0618542e841559bfa05545a58dee82ab09942e08e02828f006467e4143828233b408e805c828308cc0294139867a110209bc1dd012204d603c834e811f04dc04786d702722b7c6f7408f826a170409a8139026e1b5c0478adf1c05023e02e85c713ca280c20d8327011e04ee0ce82b8826f04dc09a805d0dae379c00385c118ea37d40ce82b9076602c46d041398b8604d209bc1350b8604d423d813719ce0bcc02e81391b5e222c3d68dd8827304d42e0813700f22e5425b8ce705e6280c6d9805d11161eb46ef413780f204d402e809f0a5211ec1a78b9509de00fc26b85570b4e0a04207860715fe101209acced0227008406b8060819b0a5c06640e584b6170408980e4820f041c0b140b980020d9c05c4109852a0422099c19902c504b60c58407061d042e37081d304da042c196412b857e1f02093c15300460cbc0184125871a02d2090c5b3012904667d28d04822f008400b41159e260e44786411383320dec0cd86e116ed04360ce871e82130a741bd410783360dec4df410195fe07442e08ba710aa067424c80cb053a04c405c40fb86c214f207bcfdd06f6059a078c9c906f6058c0b3826f033502d60128e54812b02545a58082814b32043cc8c8e812b12fc01280838106008407880fb01e2020c05283890129029604180f101ee008403080b50fc6029207bc0f1010600842df8ed501ae3d8c36a805281e3002407b80f1010503de04180210b7e002412b40b5810600840308ed30a3e0572041c4bf0b8602d426085bf1e122f445e980830cae03dc1dc83b7166e11e40a383ac81ef2cfc25f40b5897e09942df826a8107020c25f85c3010603dc78785c302023c140838e7f006e063405a41078b8616fc78481011e0a2f4430981071b9e3eac28a850f0a0e13047d78b3f0d06043c20b83b909fd041e2e1815d006a140c53380b48203130418d8dcf0f221dfc73f40f78b7e170c3a182651e31020e07b802101063b6406b80fd1ed1020e07b80830b7e008476a824f00a5020e07b81010042020c03084c10efe39bc083800302aa28b476d410780c200d43c88ed08107035c2e185bf01ee04040108aaf0a86093c59f8597075e03f472a80831995040601080fb9da6035c07e8f5c81073e940658083045a1dac09240f781ee099407d40fd8b12014a07dc021001234d207bc0210b7e075a07ace0d0f5a38b2079c529090e0d3c27784d70b46115206ecd4913ca350a05acfa51c5d014e04a8009004234bc04a8009004202d41eb816900a502d604a80090169003e336826700ee003c252874b10f2026a05ac09501ba05a405a839101e3008469a405380a6008410940dd812a03c406e80211a7a1d0c69a40dd8042022c2df80f507520eac20884b7020e2414244849b072a0fc407983030c960da406e860881e7041c04585bf1a6e34f4079878a81eb0ecc69b40f18042025407882591a66008407a8d3881e3025407880f7004234ca07bc02101ea3bac3a18ef681eb00841078d3481e302540108d331a7201841fa90310b662a940bb8d3e812b02540128cf1004212e403040e984ba069204ac0e90129029607480f1014a009407a40f1804203c4074c07701d103d678e80d71e5215bc78f40f1804a3b0a074c0a5004a03a460b80f10042199a078cd6501ae00842608777003903a601280f0814b01e404a80a51f6e05a405a40a5982e009407880f51ad616fc0788021206216cc07485ef01ae35b46b18b251ade359c5528aa716560b9c28b81871f3a07bc544844508321ac4359827d07720292074c0d701d103d606b8d630ad635ba078c0211a6103a60108d691ade0d7424b40e79aba317429b8d5881bb1ad431c40c98806077c1d0878101b901460958050813b046465f40998226317a047c4c91b5101ee1d583ad00be0ecc31f8c73083a32fa02accf72062348a024c6c30e2203fa022cd251a221e6467c4021804214cc012807b1aa603dc03d8045097a341c6ae85490b7e3562022c045004201e40018ba702d2012413b82a102e204c40bf85bb022e11ca024ca29068212dc02483ab075e015203fc0d3013101ee010807b00fe40c43d682a91a0101fe03f807b808a0084065807b2062)) (q (ReplayFast.packedGroup 6 0x97a03ac0011fe901c6000809a80b31bbc357404b80022b14676404985a2014a017c4b50129007e0108568802f00846a2400380060006000801f00950006046805900ee00bc0248071072211bc00b800111860e0c6644001802e01c4261802f0722000423c850300f23ebc20880751d3617dc1f78f4e80f3021400b407780e211bc018807700910166038846f0062012402c807794860924041405980e2005c024836b08de00c403b83bb0f5a016203bc071002e2e2c26184790aca11d429c836b09c6111c32b839115ea2be48034059805e01c41c88610809701c402580170986000423c8b8b0a06144c20883ef1a89012e0388391011a1812017c07100f200ba021c5bf195d00be2e08071072200bc00f846f022a012c0218f0480970a44038404384fe1812017c0c900e1007e0128049002e0a0c0b9817102fe078400b807109860124141839100020eac5c580ad01560ebc20881110086030c00f8059005e31ca024c01700e20d2c0258071072211bc03b8f2100a61704024404b802e01c4261839100ee02345f88bf301123b0c2378053009200045c5847506d611e41d780ef076e0ee429c85651436168406185c30e3602ac054818d1772012c1458122811b01e4038408980a601dc038846f02a600c402480798696005a038c07900e1020e1ad801680e30234041807101120d0c2f9408d811207f4041807101121eb42f940898106005c3448025004201d474c80091ce5020e03b807100a63bf2038c5c11afa01c4058801680e301c40188077075e0eec1cf8089010632d2044ca430122286a041c071073e00c4000901b160a290c44140738aba036a038c07100e50206521824906b501ce03b85c11e6e005c80f82e10b9501c66b28549002f01cc00b404186fe0ddc0ed8fe2802f1d1400b87ad008204f405e87450f5a005e00b8391001216d200bc04100ea01dc0068d050e8a005c5c48b871c96388c3198e1101ae144c72a82e51f2e0e3a020c071004a010400b808110fa020c00b80891a8a028c01840898082022450a83968113005404040838102010400b80771c7e39140df8e408103005c03b8081010638cc732872d0061020e0208017010600c42e080891cb6396472f817b0492059c0b281c902fe13742e18e5c811310e450a8692810738c421c8e3a810338fc72084391c91010603b808d001a02040458041002e02240418d44811301dc046800d011201dc046800d0102022c02080a11c721b5c5108e3281431624092408d80023f44000901b014101060008fd1008201dc046800d0143028400b865101471eb42e440a181422d2c70a40a180ee28543d68e40811b01040128081002e38347188e3304fe1a5a044c0531c59020604080890b86008400b8d451c7610e431740898102008403b80410b8603d2040c081004a3412041c0fd1cbd020603b800c80f700846824017802e1b5c1488d0c80e300047e8401780e2005c09e4071817a005e00b8d0500e201dc3d6800c80e301c42ce401780e216740388021002e01ec03c8e6480f70b947cc407180ee0e4471e80711c5e008400b8e550a2a0b9432f86b30d62072c729407180ee0e4471e846f0f5a00c2034c887045501461f9863d0bf6151c369403f80a201ec01f8d4f01d601a40208d430cd2142c1f184930d22046201fc03f00a201ec075850b0a5e01c2034c051007e020403485c11a8101a601f85c100d101ee2e0803e80e316fc273406980a203ac01f82f300d201d40d680fb020a042c08880a10a7e04a4719406980a2020400680eb05e6351a028c77f022500fe01f805105e603ac028903102250146028803f01d60104285841101b90146020802101ae020c04540499dfa0e4477d403f80ea00fc179850b0cd20ffc01880ff1fba305c14f81050b0e02fa01fc081001a037c040800d00f600fc0448051148606742e1902f03ba023403681010092140c7d880ae80a30224040800d1fba020400680a303a603fc0d280710b8601a4070845f00a101c6040800d01fe01c402885c300d10226040800d01fe03c203dc081001a1edc07f807a807f020400680ff007e01ea034c081001a03fc034807b81e2028a034c06d008201ec0e484b709f6010419384c115063d6a01fc081001a010427d85c30a5a088c24f8089007e132c0808799084a181c30183cf00d2038a051c081001a2bfc1938081001a01046b68d6702ce041c347824909d6028a044c4d50a5a088c7ee810709360a7c04484d681ff074409940eb9a8a03ac6a384fb096e1e3c49440eb80820e446a140df80321b642e08fdd04e612ac34f867281470dc4307860b01462dd437d86be80b71dfc0304041804a0204020800d00b635143bf80d280831b5c02040898dfa1b0a020c041011200842ae805b043501062df8089035a03ec08580a101be010437e812f00ea149c81a805b01d6162c25b802119da1e3c6a240fb85de0bd405040898b860222078cfdd053d02be6bc8d731aaa342c2628d7080a300cc0fd8050811301d481780f1073201d481785c1020e0dbc3f8805b01e203ac0448b4b1ed9022654181f10392058c0bc84ed0b26109c0574081810203ec04485c31fea1b34072803081f71b3417b84150466014c018822a8147183c30584631725022636b84d1207a0afc17b8081012a022436f85c50082149c361821f0092) (ReplayFast.packedGroup 6 0x6c02b8d8d00b20b8469182f30f32017c5208d7280b3013c6c4801b013e001c63281911f2e3e6411c8cf70116352412486290f3218d457f40578d8e0b8c02c404f80ae013c03cc0b500a63502027c0570092013c6ae887f14f233bc0418d54809f015c006838d009e006a02bc04900ae01ec0a08d45076602c40038d0b18c201f42eb40578092020c0a0814310fe353402e8007021a31a2016c88b0059008e0118cec80930ccc29983330092003c6ad801b06660e34027c13b064d0126010800f1a9500b6007847d017e0ec402e40138a060282007c013001e0122009c02d0b861b5c009804f1ac602146b5402d809e1b5c02481411a85004e02780830092050c1038141005a350c6b785c3002635aa027c04f00ae0c9c03c833280af170c027c04f0092001c1d985c7071a05046a78c5b01622a24682817f0571013e02785bf00ae170403f408581f2012203fc049028200b46a88d4505da050c03f8d4d04121e64682407f9a9a00f468c40578b7e170401680490282354402b8d4d1a3206f437782e702861acc01a850305bd013e02481411a92170c027833280f30434024406f86f6066c0b140578cfa0122027c533009300b4027801b00920034037805700d901be024806f0dae013c016824b11a635ba037c049009e006c0068089064d015e083829d0b861dfc06481311f41012602780490dae00b402b822b00c71b5469f4057804200b43968d50809f014c6a08271001a00b40278aff03920714541816b00d9013e193800d01da170436b8f27001a3c84027817f033a02b2027c6d71e42170c792802d1e4e3ca4006844900261a3c341821900da12dc26482771c7a015c037817d1f4202243b88301077a1c4402783cf14c6174202bccb11c7a013602680028093012407e81530dae00b400e404982a600340248153001a3502024c02d1aa20b8c7cb80c11a9d00b636b802d023a00b401f805700c601e40ce8a43011201fc2348091009101e6016803f00f200840354079805a00846a04063805a17042df8021016a3502026c19d0099015e01680210ab6167c03c80630b82015c00d809b1c7a3c840428cb081370474016405780c601e401685c100ae00fc04d8003015201340bf80ab1abe3c84056c0ef151102ae3d68d1c8153023c0318003005a015c04d803f00720ac40a584cd07c610fc22e860d03922a0c0e28a311e4901e6031802d007e06745218aff000601e409b803880f300b402b80630136000c0ce847d009a006c78e80791e49026e03a80e480f3082471e4063815e00b202bc02d0042170c01f8e7f0a660382016c05701ae00b202bc02d0d46022c30985bf0b3e34f458a8d370312014a016c22b001a01d401685c307ed00b6006807500ba11f42e085c301520de40fb8057005a026c0e085b7045e18341e78421062e02ac0f983331ad5015e23e80630452183403c8102805b00fc006805d015207dc0be85c100ae00b41b2405787da0f2c2d3845b00ad02ae04c83b500120e1a054c5c3001a01d405480ad015603a2064c3010de2025a026c16317320594084817d003e013406440b5816a171205dc0210712022a05ac0b50176008419940bb81b6033c04580b5003602ec2ad40db819e022c05a85c10036156c3cc81af027201fc2398d5107920f42067c009016b033c04583890dae02d2067c6d7019d004621381f10021033e01080b58b82350a057c0211a8501265588afd0a46135a020c04114862bfc043832106e20a8c0d0401b80361704119801b001a01242648081064e02bc55b80ed06bd02be1f38048810308cc040800c803f07dc0fd81a48037012400f801b015e045c01081570cee1c343d040af804214ac0ab806102ba022a017c6d70455006e00d802f003d01ae3d68d18805f00bc1718d4d0322020c676402f87ae02d46a88ced05e635340a78d188037007c1eb8049046601ac06780b51aa20bcc09a8529056213bc26b802f0df210c400d406b803e016c1c6806b1aa2033c024406b826a0ac427784d7005e168c035405b8dae350a00fc04900b6055c0108061050608ec1709031003d016e057861300b6012406d8d4f045635141cc8ced01be40c403440df85c20d0c1fc81c7047608e45db8bb504160ce40fa82790b29036e6a287ad05da1adc67640af9a8a2b7c6a6407b87ea02ba02dc05b1a8a17346a640498dae01240108d0501b6170c689404984660034682807b00c2044c0048e550092367a03dc07b0106199a06dc0db010627c467381f1038e13b434c84b70561036e03d8d0a816b351423e8d5080f701ec06d85c3016a0ecc501874f0a3902d603d85c30b822b7c733407b80f602d206dc0df016a008406d40df8dae170c56f8e50816b02d40048d02816b08cc00680b501b71b5c71740b581b6035c2c480b4811317040ce86d70571016e007808901be1b5c006805b001208ac07180d70b120072071c0531df5037e06f8089894a09cc3af85bf0cea0b3c04440e18f5a3bea06fc5c308de177c36b822b1f52014a06ec1431bb1036e0128e2280d317640908e868003000403440c9800204aa061c0010a9502fe00080f2817b000408040678002019a057c001023502b6000823c8157000418c40a980020832051c001105502860008254813700043d5408d8002080a044c00109f1020e0008c1680f3000408f40778002))) (q (q (ReplayFast.packedGroup 6 0xc47ee82630046006a00bc001006215d4124817902c9002e000803100da02dc59d8070800f001c0158017000200640838327001617040ce8a4315fe02543af8249039202f401c806d03f600bc2ba817c80732a0c28e800114063e0c44a8f7c8047041c1b68fdd005a098c44580228033047400c8327005306740658028803301041934017800e00ac00b811d1aa6170400c80390466010201cc039033a00f424c40398b82006600c8039007e3d7c0df80430a3500fe00c8543007d010e1718572807f00e4100872d199500f63cc80aa8073003c125803f007217040218f5100023d347a7863d0092012c1438e4b0c8e00f2025cf4f18163034512823b046e0b5416e8249148632fc02589c501a9012e32b817f0326058480a81c903ce0142024c69504f6174c15982368087010c0418aff13e207241fc8a831b5d010e0008d6501322cfa01fc5c11e423c8c01f863d00023c7c260831d0c7e00bc6ec403f8002025479240399aa600e401f833b015500fe01c85c11e9e3d440068f530c7a0c7401ecde70f320dd201cc0010b8200e47a68f4f1eaa1314725403993e202aa00bc019098200346b58007002e00e4276806c8073020c6b140198002359200bc007005600e400080171d32107c00080171d3200647ae803d0b863d6a01cc0070b8200ac0038017007e0f5c3d68e9b0982010c00180811c22013401c40438c7e324a01fc0171fba041c1b6803f005a098c4458066807f1e8c74540358016000c01780388033096c03a807700dd005e3bf806d007e35bc00083511ac9001e00380af0055001e0158007002e00643d680428033008408e8d40800f00ac01080071aa2012401f811d006a01ac01f8e7d0a2611dc7d68489003101260158021055a352c015803507b6008402581c90f6e353c24980491129012e00081c314e202546a6404987460aba003c02b000e00d600080211a8d001e0158035002e00840248bc10d2227c4706804b1cfa11d40038a25096e1d94647404b804201941918c8e809300ac01a801713e200842498d4f0f6e072424b8d18808700844f88d18806b000401083931a8d00ae00080950115007e00f817c804703dc0668066803300646a7400582a608ac0028d4501a600146a2803502a61dfc50a8068800b00d400280091a860a3c6a54005800a012c6a140058002351c0118043009e08cc0e680050092071462d8d4f05a600ac3cf82b51a91013e00082331a8a00146a3802f063633b2021c0430069012e0a986aa8093031c6a040239a82008c01a8d450686346401b818d0231010e1a58d04806b00046a340239a8200246a183431a321dfc1cc80228067100c04883a0805f00cc0418053005e00040188d4509821dfc3c88068806700cc01780530106010c6a2804b194e012401a8ca88097012c3bf87a31cf9012e26082650f22012c0a88e7e8097000c3bf834b0a8a3832021c0830086012c0168d548097003c6594043801e00bc02187a30efe3242021c77f005a1e8c68d4033805e020c01980430b8600b42e08f430efe3a3c13f8f2c808700cc021802f00a6020c6a2804b0efe0e0450a8e828097014c0218033005e012c77d8eff0e8606bc3af8d4e80970ec46a787430a323c22021c0010106014c0188d45005e1dfc3d185ce806700040178053010600cc0188d45194e010c654856f0e8635446a7871712fe15a2021c0010062351401ac34b142a0292019c02f00a6020c01a8d45195a000c0198c8f04fe010a024c7430762353a01ac02f010600d42e08cb6806b00d40cf85c319bd00d6510819f199d00be0008053010600bc6558cb5199a00042e18cdb000200c4104888b190d00be0008d570002351c016c001021a00c200ec4b300e6030a00dc0b70119003e13180a2801b0254000c001001a12e4000800f001a015400d811319fd003e00d800f0002044c006801d01fa382200ec00d09720006000800d02a600ba006c01b00c20084000800d1a8a000400d804a801b03640108533005a1eb4006401b806a0124027801b01ae008400e8055828a014a027c01b00a6013c351802100c5013e00d8049004234fc08b81771a65012600d800f004234e401a800f001235a201ac02500371b5c000801b045500b60008d18803700b400d80010f3234643d6802d805a098c006402d827e00366a080018b86000400680788003050400686d7000100362e086d70092003401a808f084e013c02e802d00aa0bb427684b709920ea41588e4b1e3a01f404e405585da13b43d684b709f60ac468f4035809e003402e8049005a003c36b80ed006a037467e8ded00ae37c201ac1f1084e1a02009c0e71aa9003636b802d00aa354c016804f00aa004c024801b001a00d417087991a3900d66b7847d1ace358c0e2853703922bfc62f401380aa00b46a9877f009200b402c805b006a0b8c009892c80b700b46b1405988362a9c68e4055823a0154016808b001e1dfc6b481cd092e347202ac04f005a0474045801d001e049c1d28666809f00b402d80bb00a5012636b8d6b005b013c6c4800718ca00b46ac804903ca3522024cd59001a06743d6816301660152016c02d0e6e0cca016c04f1b1201246c580591ab200b46c686ef0d8e1ab4357850305a60b9c0498d22805b013c0298d491ab236240248a791ae600b4093808a80b3013c6c58d890092) (ReplayFast.packedGroup 4 0xe000801100621eb4001834b0c02005c00c8db0802f00043bf89f11be5002e0008031033a2e7c00f40038002004401887ad0b82005400d81e102fa067400b8003018a180400e877f13e2002c6f9401d99d200660418d1e8007000401887ad000600540b3824904da08e40cd82d30031006e0008031000600540e381c305a607240b3816304da066c00b8019803233a409880971f4202e450b40198efe27c40948fa1159233ca00bc0170efe3402008c0010062005400c81f1084e13b45418047096e0724088816715fe3e8412482370022029c62a40198732000c5a5800100621eb400d80370031006e00080951ed9006600085e0802f339c000834b19e9003e000800f006100560008031003a006400b85c10efe020c13b8015005600046ab8a151a35005613b823b0002006401880170efe006c041803b05c2347c2ba824902ce340408480010dea0054022401b800200c400b877f010609dc00d8a43148a00d200dc0010062005c0ba8019013e0a8c1b6877f04ee019c12482370696006a00cc0010062043414d8018802f00040188023033a2bfc3ef8001004600b40188a4315fe0674164801704ee009c0ee8087012200cc036887b005700047998f2d078a3caa011c01700460a6c5a5801a8047005c00c83d5003700046ab40198002)) (q (ReplayFast.packedGroup 2 0x3400580830006170400785c3002500360008011000600c42e0800f001a005c67780191e723d041a583bb1c8a00a465c40199ab221fc6ae401799de00041d48427167e3cea008c0010006003c0368399001a00440a6816d168e3cea008c0011e56191c79840038002003401887ad0022000c693877f19f5) (q (ReplayFast.packedGroup 1 0x406b8002800b014c000c001000a000a000c007000200c2003c1530007001c0058025000e000c696400b969600040108d470007000401880151fba) (ReplayFast.packedGroup 0 0x6001400380010012002c17180d0801700140ac8002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29720 : (runProg 6 (evenMask 217) (s29720,get4 s29720 0) p29720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h35 h50 h51 h53 h57 h59 h66 h67 h70 h74 h85 h99 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u123 := (R u59 Z2999 59)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s29720 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u85 85),Z5550,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1955,Z6516,Z1955,Z1955⟩,⟨Z2774,Z7157,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z449 65),Z5062,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u59 Z1373 59),Z5746,(R u59 Z1373 59),(R u59 Z1373 59)⟩,⟨(R Z2131 u97 97),Z6766,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u59 Z3018 59),Z7416,(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨Z668,Z5184,Z668,Z668⟩,⟨(R Z1517 u85 85),Z6014,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2287 112),(R (R Z6917 u6 6) u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3260 u123 123),Z7583,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z990,Z5338,Z990,Z990⟩,⟨(R u96 Z1653 96),Z6243,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R (R Z7018 u6 6) u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3710,Z7829,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z184,Z4885,Z184,Z184⟩,⟨(R u96 Z1232 96),Z5581,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,Z6604,Z1992,Z1992⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7309,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z518,Z5082,Z518,Z518⟩,⟨(R Z1408 u123 123),Z5787,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2170,Z6798,Z2170,Z2170⟩,⟨Z3104,Z7468,Z3104,Z3104⟩⟩,⟨⟨Z747,Z5211,Z747,Z747⟩,⟨(R u96 Z1556 96),(R (R Z6052 u6 6) u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R (R Z6939 u6 6) u70 70),Z2332,Z2332⟩,⟨Z3339,Z7691,Z3339,Z3339⟩⟩,⟨⟨Z1021,Z5393,Z1021,Z1021⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6312,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2471 48),Z7060,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829⟩⟩,⟨⟨⟨Z310,Z4931,Z310,Z310⟩,⟨(R (R Z1302 u81 81) u121 121),Z5671,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R Z2029 u99 99),Z6672,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2853,Z7346,Z2853,Z2853⟩⟩,⟨⟨(R Z564 u67 67),Z5131,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1444 96),Z5848,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u59 (R u35 Z2203 35) 59),Z6841,(R u59 (R u35 Z2203 35) 59),(R u59 (R u35 Z2203 35) 59)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7498,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z777,Z5259,Z777,Z777⟩,⟨(R u32 Z1581 32),(R (R Z6098 u6 6) u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R (R Z6960 u6 6) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,Z7718,Z3460,Z3460⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5426,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1857,Z6379,Z1857,Z1857⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7088,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3879⟩⟩,⟨⟨⟨Z378,Z5015,Z378,Z378⟩,⟨(R u74 Z1339 74),Z5707,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2067 112),(R (R Z6723 u6 6) u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7378,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5151,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u21 Z1483 21),Z5934,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2248 48),Z6871,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3193,Z7541,Z3193,Z3193⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5292,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z6140,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,(R (R Z6991 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3593,Z7755,Z3593,Z3593⟩⟩,⟨⟨Z1148,Z5526,Z1148,Z1148⟩,⟨Z1899,Z6428,Z1899,Z1899⟩,⟨(R u115 Z2663 115),Z7123,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4822,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1201,Z5563,Z1201,Z1201⟩,⟨Z1967,Z6532,Z1967,Z1967⟩,⟨(R (R Z2781 u114 114) u117 117),Z7166,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z489 74),Z5066,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u59 Z1378 59),Z5751,(R u59 Z1378 59),(R u59 Z1378 59)⟩,⟨Z2136,Z6774,Z2136,Z2136⟩,⟨(R (R u59 (R (R Z3023 u51 51) u57 57) 59) u187 187),Z7420,(R (R u59 (R (R Z3023 u51 51) u57 57) 59) u187 187),(R (R u59 (R (R Z3023 u51 51) u57 57) 59) u187 187)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5189,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1522 32),(R (R Z6030 u6 6) u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2304,(R (R Z6922 u6 6) u70 70),Z2304,Z2304⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7591,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z996,Z5357,Z996,Z996⟩,⟨(R u96 Z1657 96),Z6255,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R (R Z7023 u6 6) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4900,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5597,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1997,Z6614,Z1997,Z1997⟩,⟨(R u115 Z2820 115),Z7315,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5091,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R Z1412 u123 123),Z5816,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u74 Z2177 74),Z6808,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3115,Z7473,Z3115,Z3115⟩⟩,⟨⟨Z762,Z5227,Z762,Z762⟩,⟨(R u96 Z1560 96),(R (R Z6072 u6 6) u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R (R Z6943 u6 6) u70 70),Z2338,Z2338⟩,⟨Z3397,Z7696,Z3397,Z3397⟩⟩,⟨⟨Z1028,Z5399,Z1028,Z1028⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z6332,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2475 112),Z7064,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3859⟩⟩,⟨⟨⟨Z328,Z4940,Z328,Z328⟩,⟨Z1307,Z5685,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z6688,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2867,Z7352,Z2867,Z2867⟩⟩,⟨⟨(R Z591 u10 10),Z5137,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1451 96),Z5856,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u59 (R u35 Z2209 35) 59),Z6845,(R u59 (R u35 Z2209 35) 59),(R u59 (R u35 Z2209 35) 59)⟩,⟨Z3168,Z7516,Z3168,Z3168⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5265,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z6112,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R (R Z6965 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3510,Z7727,Z3510,Z3510⟩⟩,⟨⟨Z1095,Z5453,Z1095,Z1095⟩,⟨Z1863,Z6392,Z1863,Z1863⟩,⟨Z2645,Z7092,Z2645,Z2645⟩,Z3883⟩⟩,⟨⟨⟨(R Z400 u70 70),Z5032,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u74 Z1347 74),Z5720,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2074 112),(R (R Z6727 u6 6) u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,Z7391,Z2984,Z2984⟩⟩,⟨⟨Z650,Z5160,Z650,Z650⟩,⟨Z1489,(R (R Z5956 u6 6) u70 70),Z1489,Z1489⟩,⟨(R u48 Z2259 48),(R (R Z6886 u6 6) u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3208,Z7546,Z3208,Z3208⟩⟩,⟨⟨Z936,Z5301,Z936,Z936⟩,⟨(R u32 Z1640 32),Z6144,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),(R (R Z6996 u6 6) u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3616,Z7767,Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1159 21),Z5534,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6437,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2673,Z7130,Z2673,Z2673⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4854,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1210 32),Z5568,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z6543,Z1977,Z1977⟩,⟨(R Z2786 u114 114),Z7297,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 Z501 74),Z5070,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1388,Z5766,Z1388,Z1388⟩,⟨Z2142,Z6782,Z2142,Z2142⟩,⟨(R u59 Z3055 59),Z7439,(R u59 Z3055 59),(R u59 Z3055 59)⟩⟩,⟨⟨Z724,Z5198,Z724,Z724⟩,⟨(R u32 Z1532 32),(R (R Z6042 u6 6) u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R (R Z6927 u6 6) u70 70),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7612,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1005,Z5368,Z1005,Z1005⟩,⟨(R u2 Z1727 2),Z6272,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2458 48),(R (R Z7028 u6 6) u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3760⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4910,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),Z5653,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2017,Z6640,Z2017,Z2017⟩,⟨(R u115 Z2830 115),Z7324,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z544,Z5108,Z544,Z544⟩,⟨(R u32 Z1420 32),Z5827,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2181 74),Z6829,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7485,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z767,Z5242,Z767,Z767⟩,⟨(R u32 Z1573 32),(R (R Z6076 u6 6) u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R (R Z6949 u6 6) u70 70),Z2342,Z2342⟩,⟨Z3434,Z7708,Z3434,Z3434⟩⟩,⟨⟨Z1034,Z5406,Z1034,Z1034⟩,⟨(R u35 Z1820 35),Z6340,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2480 112),Z7075,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3863⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4992,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1322,Z5694,Z1322,Z1322⟩,⟨(R u48 Z2045 48),Z6700,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2890,Z7358,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z605 74),Z5141,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1458 96),Z5865,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2237 u99 99),Z6858,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3180,Z7523,Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5270,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z6117,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R (R Z6970 u6 6) u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3536,Z7743,Z3536,Z3536⟩⟩,⟨⟨Z1134,Z5480,Z1134,Z1134⟩,⟨(R Z1868 u99 99),Z6409,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7101,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4733⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5043,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u74 Z1352 74),Z5730,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2084,Z6737,Z2084,Z2084⟩,⟨(R (R Z2993 u114 114) u121 121),Z7403,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z657,Z5172,Z657,Z657⟩,⟨Z1504,Z5970,Z1504,Z1504⟩,⟨(R u112 Z2273 112),(R (R Z6891 u6 6) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u59 Z3223 59),Z7551,(R u59 Z3223 59),(R u59 Z3223 59)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5306,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1645 96),Z6152,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R (R Z7009 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3620,Z7802,Z3620,Z3620⟩⟩,⟨⟨(R u21 Z1164 21),Z5539,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1924,Z6493,Z1924,Z1924⟩,⟨Z2748,Z7136,Z2748,Z2748⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨Z158,Z4863,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5575,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u35 Z1988 35),Z6553,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2797,Z7302,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5077,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1398,Z5772,Z1398,Z1398⟩,⟨Z2164,Z6789,Z2164,Z2164⟩,⟨Z3092,Z7446,Z3092,Z3092⟩⟩,⟨⟨Z738,Z5203,Z738,Z738⟩,⟨(R u96 Z1546 96),(R (R Z6047 u6 6) u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2318,(R (R Z6933 u6 6) u70 70),Z2318,Z2318⟩,⟨Z3331,Z7620,Z3331,Z3331⟩⟩,⟨⟨Z1016,Z5378,Z1016,Z1016⟩,⟨(R (R Z1759 u97 97) u114 114),Z6297,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2465 48),(R (R Z7035 u6 6) u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4926,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5659,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2025 u99 99),Z6658,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2837 u117 117),Z7328,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z559 u67 67),Z5114,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1430 32),Z5837,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u35 Z2191 35),Z6834,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3147,Z7494,Z3147,Z3147⟩⟩,⟨⟨Z771,Z5252,Z771,Z771⟩,⟨(R u32 Z1577 32),(R (R Z6086 u6 6) u70 70),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R (R Z6954 u6 6) u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩,⟨⟨Z1039,Z5417,Z1039,Z1039⟩,⟨(R u35 Z1826 35),Z6352,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u112 Z2484 112),Z7082,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3875⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5001,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1333 u10 10),Z5701,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2058 112),(R (R Z6717 u6 6) u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7371,Z2958,Z2958⟩⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨(R u21 Z1475 21),(R (R Z5879 u6 6) u70 70),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6864,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3189,Z7528,Z3189,Z3189⟩⟩,⟨⟨(R u2 Z900 2),Z5280,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u32 Z1628 32),Z6126,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R (R Z6986 u6 6) u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3564,Z7748,Z3564,Z3564⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5505,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1873,Z6422,Z1873,Z1873⟩,⟨(R u115 Z2659 115),Z7118,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z4744⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5057,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1363,Z5742,Z1363,Z1363⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6743,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2998 u114 114),Z7407,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z664,Z5178,Z664,Z664⟩,⟨(R Z1513 u85 85),Z5991,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2280 112),(R (R Z6896 u6 6) u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3251,Z7561,Z3251,Z3251⟩⟩,⟨⟨(R u115 Z971 115),Z5330,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1649 96),Z6168,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R (R Z7013 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3675,Z7812,Z3675,Z3675⟩⟩,⟨⟨Z1184,Z5544,Z1184,Z1184⟩,⟨(R Z1948 u6 6),Z6505,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7152,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4805,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R Z1196 u85 85),Z5560,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1956,Z6517,Z1956,Z1956⟩,⟨Z2775,Z7159,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z450 65),Z5063,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1374,Z5747,Z1374,Z1374⟩,⟨(R (R Z2133 u97 97) u121 121),Z6768,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R u59 (R (R Z3020 u51 51) u57 57) 59) u187 187),Z7417,(R (R u59 (R (R Z3020 u51 51) u57 57) 59) u187 187),(R (R u59 (R (R Z3020 u51 51) u57 57) 59) u187 187)⟩⟩,⟨⟨Z669,Z5185,Z669,Z669⟩,⟨(R Z1518 u85 85),Z6018,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2295,(R (R Z6918 u6 6) u70 70),Z2295,Z2295⟩,⟨Z3261,Z7585,Z3261,Z3261⟩⟩,⟨⟨Z991,Z5352,Z991,Z991⟩,⟨(R u96 Z1654 96),Z6244,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R (R Z7019 u6 6) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3712,Z7837,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z185,Z4887,Z185,Z185⟩,⟨(R u96 Z1235 96),Z5582,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1993,Z6606,Z1993,Z1993⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7310,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z519,Z5083,Z519,Z519⟩,⟨(R Z1409 u123 123),Z5788,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u74 Z2171 74),Z6799,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3105,Z7469,Z3105,Z3105⟩⟩,⟨⟨Z748,Z5217,Z748,Z748⟩,⟨(R u96 Z1557 96),(R (R Z6058 u6 6) u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R (R Z6940 u6 6) u70 70),Z2333,Z2333⟩,⟨Z3393,Z7692,Z3393,Z3393⟩⟩,⟨⟨Z1023,Z5395,Z1023,Z1023⟩,⟨(R u35 Z1770 35),Z6320,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2472 112),Z7061,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830⟩⟩,⟨⟨⟨Z320,Z4932,Z320,Z320⟩,⟨(R (R Z1304 u81 81) u121 121),Z5679,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2030,Z6676,Z2030,Z2030⟩,⟨Z2864,Z7347,Z2864,Z2864⟩⟩,⟨⟨Z565,Z5133,Z565,Z565⟩,⟨(R u96 Z1445 96),Z5849,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u35 Z2204 35),Z6842,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7512,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5260,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),(R (R Z6100 u6 6) u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z6961 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3462,Z7719,Z3462,Z3462⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5427,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,Z6383,Z1858,Z1858⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7089,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3880⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5017,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u74 Z1341 74),Z5709,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2070 112),(R (R Z6724 u6 6) u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7379,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5152,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u21 Z1484 21),Z5943,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2253 48),Z6873,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3201,Z7542,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5293,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z6141,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R (R Z6993 u6 6) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3596,Z7758,Z3596,Z3596⟩⟩,⟨⟨(R u21 Z1149 21),Z5529,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1901,Z6429,Z1901,Z1901⟩,⟨(R u115 Z2664 115),Z7124,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨Z141,Z4839,Z141,Z141⟩,⟨(R u32 Z1203 32),Z5564,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1972 u70 70),Z6537,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7293,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z495 74),Z5067,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u59 Z1379 59),Z5761,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨Z2138,Z6775,Z2138,Z2138⟩,⟨(R (R u59 (R (R Z3025 u51 51) u57 57) 59) u187 187),Z7434,(R (R u59 (R (R Z3025 u51 51) u57 57) 59) u187 187),(R (R u59 (R (R Z3025 u51 51) u57 57) 59) u187 187)⟩⟩,⟨⟨(R u74 Z703 74),Z5192,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1523 32),(R (R Z6032 u6 6) u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,(R (R Z6924 u6 6) u70 70),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7592,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z998,Z5359,Z998,Z998⟩,⟨(R u96 Z1658 96),Z6264,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2453,(R (R Z7024 u6 6) u70 70),Z2453,Z2453⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4903,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2001,Z6616,Z2001,Z2001⟩,⟨Z2821,Z7319,Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5097,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1414 32),Z5819,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2178 74),Z6811,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3121,Z7475,Z3121,Z3121⟩⟩,⟨⟨Z764,Z5230,Z764,Z764⟩,⟨(R u96 Z1561 96),(R (R Z6073 u6 6) u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2339,(R (R Z6945 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3399,Z7705,Z3399,Z3399⟩⟩,⟨⟨Z1029,Z5401,Z1029,Z1029⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z6333,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2476 112),Z7067,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3860⟩⟩,⟨⟨⟨Z334,Z4942,Z334,Z334⟩,⟨Z1311,Z5689,Z1311,Z1311⟩,⟨(R u48 Z2039 48),Z6689,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2869,Z7354,Z2869,Z2869⟩⟩,⟨⟨(R u74 Z593 74),Z5138,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1452 96),Z5858,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,Z6847,Z2219,Z2219⟩,⟨Z3175,Z7517,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5266,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z6113,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R (R Z6966 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3512,Z7729,Z3512,Z3512⟩⟩,⟨⟨(R u21 Z1099 21),Z5458,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1865 u99 99),Z6405,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2646,Z7094,Z2646,Z2646⟩,Z3884⟩⟩,⟨⟨⟨(R Z401 u70 70),Z5036,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1348,Z5723,Z1348,Z1348⟩,⟨(R u112 Z2076 112),(R (R Z6728 u6 6) u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,Z7398,Z2985,Z2985⟩⟩,⟨⟨Z652,Z5165,Z652,Z652⟩,⟨Z1498,Z5957,Z1498,Z1498⟩,⟨(R u48 Z2260 48),(R (R Z6887 u6 6) u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3210,Z7547,Z3210,Z3210⟩⟩,⟨⟨Z941,Z5303,Z941,Z941⟩,⟨(R u32 Z1642 32),Z6145,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R (R Z6997 u6 6) u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3617,Z7798,Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1160 21),Z5536,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6440,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2674,Z7131,Z2674,Z2674⟩,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4860,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u32 Z1212 32),Z5570,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u35 Z1978 35),Z6546,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2787,Z7299,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z504 74),Z5071,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1389,Z5767,Z1389,Z1389⟩,⟨Z2144,Z6783,Z2144,Z2144⟩,⟨(R u59 Z3060 59),Z7440,(R u59 Z3060 59),(R u59 Z3060 59)⟩⟩,⟨⟨Z735,Z5200,Z735,Z735⟩,⟨(R u32 Z1533 32),(R (R Z6044 u6 6) u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R (R Z6928 u6 6) u70 70),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7614,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1008,Z5372,Z1008,Z1008⟩,⟨(R u2 Z1730 2),Z6280,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2460 48),(R (R Z7030 u6 6) u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4914,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,Z5655,Z1254,Z1254⟩,⟨Z2018,Z6644,Z2018,Z2018⟩,⟨(R u115 Z2831 115),Z7325,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z545,Z5110,Z545,Z545⟩,⟨(R u32 Z1424 32),Z5833,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2182 74),Z6831,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7490,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z768,Z5247,Z768,Z768⟩,⟨(R u32 Z1574 32),(R (R Z6077 u6 6) u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R (R Z6951 u6 6) u70 70),Z2343,Z2343⟩,⟨Z3436,Z7709,Z3436,Z3436⟩⟩,⟨⟨Z1036,Z5407,Z1036,Z1036⟩,⟨(R u35 Z1821 35),Z6348,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2481 112),Z7076,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3864⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4994,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1325,Z5695,Z1325,Z1325⟩,⟨(R u48 Z2047 48),(R (R Z6713 u6 6) u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2891,Z7359,Z2891,Z2891⟩⟩,⟨⟨(R u74 Z606 74),Z5143,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1466,Z5870,Z1466,Z1466⟩,⟨(R Z2238 u123 123),Z6859,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3181,Z7524,Z3181,Z3181⟩⟩,⟨⟨Z883,Z5271,Z883,Z883⟩,⟨(R u96 Z1607 96),Z6118,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),(R (R Z6982 u6 6) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3540,Z7744,Z3540,Z3540⟩⟩,⟨⟨Z1139,Z5484,Z1139,Z1139⟩,⟨(R Z1869 u99 99),Z6411,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7102,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4739⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z5052,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1353 74),Z5731,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6738,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7404,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z658,Z5173,Z658,Z658⟩,⟨Z1505,Z5986,Z1505,Z1505⟩,⟨(R u112 Z2274 112),(R (R Z6893 u6 6) u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u59 Z3228 59),Z7553,(R u59 Z3228 59),(R u59 Z3228 59)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5308,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1646 96),Z6154,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R (R Z7010 u6 6) u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3656,Z7804,Z3656,Z3656⟩⟩,⟨⟨Z1167,Z5540,Z1167,Z1167⟩,⟨Z1927,Z6495,Z1927,Z1927⟩,⟨Z2749,Z7145,Z2749,Z2749⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨Z159,Z4864,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5576,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u35 Z1989 35),Z6560,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2807,Z7303,Z2807,Z2807⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5078,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1400,Z5775,Z1400,Z1400⟩,⟨(R u74 Z2166 74),Z6793,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3099 u123 123),Z7447,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z739,Z5204,Z739,Z739⟩,⟨(R u96 Z1547 96),(R (R Z6049 u6 6) u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,(R (R Z6935 u6 6) u70 70),Z2319,Z2319⟩,⟨Z3333,Z7624,Z3333,Z3333⟩⟩,⟨⟨Z1017,Z5380,Z1017,Z1017⟩,⟨(R (R Z1760 u66 66) u97 97),Z6298,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2466 48),Z7054,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3826⟩⟩,⟨⟨⟨Z300,Z4927,Z300,Z300⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5660,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2026 u99 99),Z6660,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2840,Z7331,Z2840,Z2840⟩⟩,⟨⟨(R Z560 u67 67),Z5116,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1431 32),Z5839,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u59 Z2192 59),Z6835,(R u59 Z2192 59),(R u59 Z2192 59)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7495,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z773,Z5253,Z773,Z773⟩,⟨(R u32 Z1578 32),(R (R Z6088 u6 6) u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R (R Z6955 u6 6) u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3454,Z7714,Z3454,Z3454⟩⟩,⟨⟨Z1040,Z5420,Z1040,Z1040⟩,⟨(R u35 Z1828 35),Z6357,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u112 Z2485 112),Z7084,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3876⟩⟩,⟨⟨⟨Z359,Z5007,Z359,Z359⟩,⟨Z1335,Z5703,Z1335,Z1335⟩,⟨(R u112 Z2061 112),(R (R Z6718 u6 6) u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7372,Z2959,Z2959⟩⟩,⟨⟨Z622,Z5147,Z622,Z622⟩,⟨Z1476,Z5883,Z1476,Z1476⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3190,Z7530,Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5287,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1629 32),Z6128,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R (R Z6987 u6 6) u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3566,Z7750,Z3566,Z3566⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5508,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6424,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u115 Z2660 115),Z7120,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5058,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u59 Z1364 59),Z5743,(R u59 Z1364 59),(R u59 Z1364 59)⟩,⟨Z2110,Z6744,Z2110,Z2110⟩,⟨(R u59 Z3005 59),Z7410,(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨Z665,Z5179,Z665,Z665⟩,⟨(R Z1514 u85 85),Z6006,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2281 112),(R (R Z6897 u6 6) u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3252,Z7578,Z3252,Z3252⟩⟩,⟨⟨(R u115 Z980 115),Z5333,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1650 96),Z6238,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R (R Z7015 u6 6) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3680,Z7814,Z3680,Z3680⟩⟩,⟨⟨Z1191,Z5547,Z1191,Z1191⟩,⟨(R Z1950 u6 6),Z6508,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7153,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4808,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1198 u85 85),Z5561,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1958,Z6518,Z1958,Z1958⟩,⟨Z2776,Z7160,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z452 65),Z5064,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u59 Z1375 59),Z5748,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6769,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R u59 (R (R Z3021 u51 51) u57 57) 59) u187 187),Z7418,(R (R u59 (R (R Z3021 u51 51) u57 57) 59) u187 187),(R (R u59 (R (R Z3021 u51 51) u57 57) 59) u187 187)⟩⟩,⟨⟨Z670,Z5186,Z670,Z670⟩,⟨(R u32 Z1520 32),Z6020,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2300,(R (R Z6919 u6 6) u70 70),Z2300,Z2300⟩,⟨(R Z3262 u123 123),Z7589,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z992,Z5353,Z992,Z992⟩,⟨(R u96 Z1655 96),Z6252,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R (R Z7021 u6 6) u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3713⟩⟩,⟨⟨⟨Z186,Z4892,Z186,Z186⟩,⟨(R u96 Z1236 96),Z5585,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u35 Z1995 35),Z6608,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u115 Z2818 115),Z7312,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z522,Z5086,Z522,Z522⟩,⟨(R Z1410 u123 123),Z5813,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u74 Z2172 74),Z6800,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3108,Z7470,Z3108,Z3108⟩⟩,⟨⟨Z749,Z5224,Z749,Z749⟩,⟨(R u96 Z1558 96),(R (R Z6061 u6 6) u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R (R Z6941 u6 6) u70 70),Z2335,Z2335⟩,⟨Z3394,Z7693,Z3394,Z3394⟩⟩,⟨⟨Z1025,Z5396,Z1025,Z1025⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6321,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2473 112),Z7062,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3831⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4935,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5681,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2032 48),Z6680,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z7348,Z2865,Z2865⟩⟩,⟨⟨(R Z588 u10 10),Z5134,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1446 96),Z5852,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u59 Z2205 59),Z6843,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨Z3158,Z7514,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5263,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z6106,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R (R Z6963 u6 6) u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,Z7723,Z3465,Z3465⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5429,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1859,Z6384,Z1859,Z1859⟩,⟨(R (R u115 (R Z2626 u99 99) 115) u123 123),Z7090,(R (R u115 (R Z2626 u99 99) 115) u123 123),(R (R u115 (R Z2626 u99 99) 115) u123 123)⟩,Z3881⟩⟩,⟨⟨⟨Z385,Z5019,Z385,Z385⟩,⟨Z1342,Z5712,Z1342,Z1342⟩,⟨(R u112 Z2071 112),(R (R Z6725 u6 6) u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7382,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z646,Z5153,Z646,Z646⟩,⟨Z1485,Z5951,Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z6882,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3206,Z7543,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5294,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z6142,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),(R (R Z6994 u6 6) u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3614,Z7762,Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1152 21),Z5531,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1906,Z6432,Z1906,Z1906⟩,⟨Z2671,Z7127,Z2671,Z2671⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4843,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1206 32),Z5565,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1974 u70 70),Z6539,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7294,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z497 74),Z5068,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u59 Z1380 59),Z5762,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨Z2139,Z6778,Z2139,Z2139⟩,⟨Z3052,Z7437,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z704 74),Z5194,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1530 32),(R (R Z6038 u6 6) u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,(R (R Z6925 u6 6) u70 70),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7593,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z999,Z5361,Z999,Z999⟩,⟨Z1712,Z6268,Z1712,Z1712⟩,⟨(R u48 Z2456 48),(R (R Z7026 u6 6) u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4904,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5624,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2006,Z6628,Z2006,Z2006⟩,⟨Z2822,Z7321,Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5100,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1418 32),Z5824,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2179,Z6812,Z2179,Z2179⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7482,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z765,Z5231,Z765,Z765⟩,⟨Z1570,(R (R Z6074 u6 6) u70 70),Z1570,Z1570⟩,⟨Z2340,(R (R Z6946 u6 6) u70 70),Z2340,Z2340⟩,⟨Z3432,Z7706,Z3432,Z3432⟩⟩,⟨⟨Z1030,Z5402,Z1030,Z1030⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6335,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2477 112),Z7068,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3861⟩⟩,⟨⟨⟨Z340,Z4948,Z340,Z340⟩,⟨Z1314,Z5691,Z1314,Z1314⟩,⟨(R u48 Z2041 48),Z6692,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2870,Z7355,Z2870,Z2870⟩⟩,⟨⟨(R u74 Z594 74),Z5139,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1456 96),Z5859,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,Z6856,Z2228,Z2228⟩,⟨Z3176,Z7518,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5267,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),Z6115,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R (R Z6967 u6 6) u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3514,Z7741,Z3514,Z3514⟩⟩,⟨⟨(R u21 Z1102 21),Z5459,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1866 u99 99),Z6406,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2647,Z7096,Z2647,Z2647⟩,Z3885⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5038,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u74 Z1350 74),Z5727,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2079,(R (R Z6730 u6 6) u70 70),Z2079,Z2079⟩,⟨Z2988,Z7400,Z2988,Z2988⟩⟩,⟨⟨Z653,Z5167,Z653,Z653⟩,⟨Z1499,Z5958,Z1499,Z1499⟩,⟨(R u48 Z2261 48),(R (R Z6888 u6 6) u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,Z7548,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5304,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1643 96),Z6146,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R (R Z6998 u6 6) u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3618,Z7799,Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1161 21),Z5537,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6446,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2680 u114 114),Z7132,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4766⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z4861,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1215 32),Z5573,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1980,Z6548,Z1980,Z1980⟩,⟨Z2795,Z7300,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5072,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1394,Z5768,Z1394,Z1394⟩,⟨(R Z2159 u10 10),Z6786,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u59 Z3061 59),Z7443,(R u59 Z3061 59),(R u59 Z3061 59)⟩⟩,⟨⟨Z736,Z5201,Z736,Z736⟩,⟨(R u32 Z1534 32),(R (R Z6045 u6 6) u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R (R Z6931 u6 6) u70 70),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7615,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1014,Z5374,Z1014,Z1014⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6284,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2461 48),(R (R Z7031 u6 6) u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4916,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1255,Z5657,Z1255,Z1255⟩,⟨Z2019,Z6650,Z2019,Z2019⟩,⟨(R u115 Z2832 115),Z7326,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z548,Z5111,Z548,Z548⟩,⟨(R u32 Z1425 32),Z5834,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2183,Z6832,Z2183,Z2183⟩,⟨Z3134,Z7491,Z3134,Z3134⟩⟩,⟨⟨Z769,Z5248,Z769,Z769⟩,⟨(R u32 Z1575 32),(R (R Z6080 u6 6) u70 70),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R (R Z6952 u6 6) u70 70),Z2344,Z2344⟩,⟨Z3437,Z7711,Z3437,Z3437⟩⟩,⟨⟨Z1037,Z5413,Z1037,Z1037⟩,⟨(R u35 Z1822 35),Z6349,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2482 112),Z7078,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3873⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4996,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1329,Z5696,Z1329,Z1329⟩,⟨(R u48 Z2048 48),(R (R Z6715 u6 6) u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2892,Z7361,Z2892,Z2892⟩⟩,⟨⟨Z616,Z5144,Z616,Z616⟩,⟨(R u21 Z1471 21),Z5871,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R (R Z2239 u99 99) u123 123),Z6860,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3182,Z7525,Z3182,Z3182⟩⟩,⟨⟨(R u2 Z895 2),Z5272,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1608 96),Z6119,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R (R Z6984 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3542,Z7745,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5488,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1870,Z6418,Z1870,Z1870⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7103,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4741⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z5053,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1355,Z5733,Z1355,Z1355⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6740,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7405,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z660,Z5174,Z660,Z660⟩,⟨Z1508,Z5989,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R (R Z6894 u6 6) u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u59 Z3229 59),Z7556,(R u59 Z3229 59),(R u59 Z3229 59)⟩⟩,⟨⟨Z967,Z5309,Z967,Z967⟩,⟨(R u96 Z1647 96),Z6156,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R (R Z7011 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3660,Z7807,Z3660,Z3660⟩⟩,⟨⟨Z1173,Z5541,Z1173,Z1173⟩,⟨Z1930,Z6502,Z1930,Z1930⟩,⟨Z2750,Z7146,Z2750,Z2750⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨Z160,Z4866,Z160,Z160⟩,⟨(R u32 Z1221 32),Z5577,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u35 Z1990 35),Z6565,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7306,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5080,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1403,Z5784,Z1403,Z1403⟩,⟨Z2167,Z6795,Z2167,Z2167⟩,⟨(R Z3101 u123 123),Z7449,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z740,Z5206,Z740,Z740⟩,⟨(R u96 Z1548 96),(R (R Z6050 u6 6) u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R (R Z6936 u6 6) u70 70),Z2326,Z2326⟩,⟨Z3335,Z7689,Z3335,Z3335⟩⟩,⟨⟨Z1018,Z5390,Z1018,Z1018⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6300,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2468 48),Z7057,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3827⟩⟩,⟨⟨⟨Z308,Z4929,Z308,Z308⟩,⟨Z1281,Z5661,Z1281,Z1281⟩,⟨Z2027,Z6664,Z2027,Z2027⟩,⟨Z2841,Z7343,Z2841,Z2841⟩⟩,⟨⟨(R Z562 u67 67),Z5122,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1432 32),Z5841,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u59 (R u35 Z2197 35) 59),Z6838,(R u59 (R u35 Z2197 35) 59),(R u59 (R u35 Z2197 35) 59)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7496,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z774,Z5256,Z774,Z774⟩,⟨(R u32 Z1579 32),(R (R Z6090 u6 6) u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R (R Z6956 u6 6) u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3455,Z7715,Z3455,Z3455⟩⟩,⟨⟨Z1041,Z5422,Z1041,Z1041⟩,⟨Z1844,Z6359,Z1844,Z1844⟩,⟨(R u112 Z2487 112),Z7085,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3877⟩⟩,⟨⟨⟨Z360,Z5013,Z360,Z360⟩,⟨(R u74 Z1336 74),Z5704,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2064 112),(R (R Z6720 u6 6) u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7373,Z2962,Z2962⟩⟩,⟨⟨Z628,Z5149,Z628,Z628⟩,⟨(R u21 Z1477 21),Z5914,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2243 48),Z6868,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,Z7539,Z3191,Z3191⟩⟩,⟨⟨Z920,Z5288,Z920,Z920⟩,⟨(R u32 Z1630 32),Z6130,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2389 112),(R (R Z6988 u6 6) u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3572,Z7753,Z3572,Z3572⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5521,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6425,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u115 Z2661 115),Z7121,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5059,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u59 Z1369 59),Z5744,(R u59 Z1369 59),(R u59 Z1369 59)⟩,⟨Z2122,Z6745,Z2122,Z2122⟩,⟨(R u59 Z3006 59),Z7412,(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨Z666,Z5181,Z666,Z666⟩,⟨Z1515,Z6008,Z1515,Z1515⟩,⟨(R u112 Z2285 112),(R (R Z6898 u6 6) u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3253,Z7581,Z3253,Z3253⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5336,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1651 96),Z6241,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),(R (R Z7016 u6 6) u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3707,Z7819,Z3707,Z3707⟩⟩,⟨⟨Z1193,Z5548,Z1193,Z1193⟩,⟨Z1951,Z6510,Z1951,Z1951⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7154,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4816,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1199,Z5562,Z1199,Z1199⟩,⟨Z1962,Z6520,Z1962,Z1962⟩,⟨Z2780,Z7162,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z488 74),Z5065,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u59 Z1376 59),Z5749,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6772,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R u59 (R Z3022 u57 57) 59) u187 187),Z7419,(R (R u59 (R Z3022 u57 57) 59) u187 187),(R (R u59 (R Z3022 u57 57) 59) u187 187)⟩⟩,⟨⟨(R Z694 u10 10),Z5188,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1521 32),Z6026,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2302,(R (R Z6921 u6 6) u70 70),Z2302,Z2302⟩,⟨Z3264,Z7590,Z3264,Z3264⟩⟩,⟨⟨Z993,Z5356,Z993,Z993⟩,⟨(R u96 Z1656 96),Z6253,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R (R Z7022 u6 6) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3715⟩⟩,⟨⟨⟨Z187,Z4899,Z187,Z187⟩,⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1996 35),Z6612,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u115 Z2819 115),Z7313,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z531,Z5087,Z531,Z531⟩,⟨(R Z1411 u123 123),Z5815,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2176,Z6807,Z2176,Z2176⟩,⟨Z3109,Z7471,Z3109,Z3109⟩⟩,⟨⟨Z761,Z5225,Z761,Z761⟩,⟨(R u96 Z1559 96),(R (R Z6062 u6 6) u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2337,(R (R Z6942 u6 6) u70 70),Z2337,Z2337⟩,⟨Z3395,Z7694,Z3395,Z3395⟩⟩,⟨⟨Z1027,Z5397,Z1027,Z1027⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6328,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2474 112),Z7063,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3832⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4936,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5684,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2035 48),Z6686,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,Z7349,Z2866,Z2866⟩⟩,⟨⟨Z590,Z5136,Z590,Z590⟩,⟨(R u96 Z1450 96),Z5855,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u59 (R u35 Z2206 35) 59),Z6844,(R u59 (R u35 Z2206 35) 59),(R u59 (R u35 Z2206 35) 59)⟩,⟨Z3163,Z7515,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5264,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z6108,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R (R Z6964 u6 6) u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,Z7726,Z3467,Z3467⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5448,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1860,Z6385,Z1860,Z1860⟩,⟨Z2628,Z7091,Z2628,Z2628⟩,Z3882⟩⟩,⟨⟨⟨Z386,Z5029,Z386,Z386⟩,⟨(R u74 Z1343 74),Z5716,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2073 112),(R (R Z6726 u6 6) u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7384,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z647,Z5155,Z647,Z647⟩,⟨(R u21 Z1486 21),(R (R Z5954 u6 6) u70 70),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2255 48),(R (R Z6885 u6 6) u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3207,Z7545,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5300,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1639 32),Z6143,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2404 48),(R (R Z6995 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3615,Z7763,Z3615,Z3615⟩⟩,⟨⟨Z1155,Z5533,Z1155,Z1155⟩,⟨Z1912,Z6436,Z1912,Z1912⟩,⟨Z2672,Z7129,Z2672,Z2672⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4848,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1209 32),Z5566,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1976 u70 70),Z6541,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7296,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z498 74),Z5069,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1381,Z5764,Z1381,Z1381⟩,⟨Z2141,Z6780,Z2141,Z2141⟩,⟨(R u59 Z3054 59),Z7438,(R u59 Z3054 59),(R u59 Z3054 59)⟩⟩,⟨⟨(R Z721 u70 70),Z5197,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1531 32),(R (R Z6040 u6 6) u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,(R (R Z6926 u6 6) u70 70),Z2308,Z2308⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7594,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1002,Z5362,Z1002,Z1002⟩,⟨Z1723,Z6270,Z1723,Z1723⟩,⟨(R u48 Z2457 48),(R (R Z7027 u6 6) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4909,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5649,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z6632,Z2007,Z2007⟩,⟨Z2823,Z7322,Z2823,Z2823⟩⟩,⟨⟨Z541,Z5104,Z541,Z541⟩,⟨(R u32 Z1419 32),Z5825,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2180 74),Z6814,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7483,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z766,Z5236,Z766,Z766⟩,⟨Z1572,(R (R Z6075 u6 6) u70 70),Z1572,Z1572⟩,⟨Z2341,(R (R Z6948 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3433,Z7707,Z3433,Z3433⟩⟩,⟨⟨Z1031,Z5404,Z1031,Z1031⟩,⟨Z1818,Z6336,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z7072,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3862⟩⟩,⟨⟨⟨Z346,Z4950,Z346,Z346⟩,⟨Z1316,Z5692,Z1316,Z1316⟩,⟨(R u48 Z2044 48),Z6698,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2879,Z7356,Z2879,Z2879⟩⟩,⟨⟨(R u74 Z595 74),Z5140,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1457 96),Z5862,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6857,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3179,Z7521,Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5269,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),Z6116,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R (R Z6968 u6 6) u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3515,Z7742,Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1104 21),Z5462,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1867 u99 99),Z6408,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2648,Z7097,Z2648,Z2648⟩,Z3886⟩⟩,⟨⟨⟨Z404,Z5040,Z404,Z404⟩,⟨Z1351,Z5728,Z1351,Z1351⟩,⟨Z2083,Z6734,Z2083,Z2083⟩,⟨Z2991,Z7401,Z2991,Z2991⟩⟩,⟨⟨Z654,Z5168,Z654,Z654⟩,⟨Z1502,Z5966,Z1502,Z1502⟩,⟨(R u112 Z2269 112),(R (R Z6890 u6 6) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u59 Z3222 59),Z7549,(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5305,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1644 96),Z6148,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R (R Z7000 u6 6) u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3619,Z7800,Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1163 21),Z5538,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6448,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2734,Z7133,Z2734,Z2734⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u2 Z157 2),Z4862,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u32 Z1216 32),Z5574,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u35 Z1984 35),Z6552,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2796,Z7301,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5076,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1397,Z5770,Z1397,Z1397⟩,⟨(R Z2162 u10 10),Z6787,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3078,Z7445,Z3078,Z3078⟩⟩,⟨⟨Z737,Z5202,Z737,Z737⟩,⟨(R u32 Z1535 32),(R (R Z6046 u6 6) u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R (R Z6932 u6 6) u70 70),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7618,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1015,Z5376,Z1015,Z1015⟩,⟨Z1749,Z6292,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R (R Z7033 u6 6) u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4917,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5658,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2024 u99 99),Z6656,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2833,Z7327,Z2833,Z2833⟩⟩,⟨⟨Z557,Z5113,Z557,Z557⟩,⟨(R u32 Z1426 32),Z5836,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,⟨Z3141,Z7493,Z3141,Z3141⟩⟩,⟨⟨Z770,Z5250,Z770,Z770⟩,⟨(R u32 Z1576 32),(R (R Z6084 u6 6) u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R (R Z6953 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3439,Z7712,Z3439,Z3439⟩⟩,⟨⟨Z1038,Z5414,Z1038,Z1038⟩,⟨(R u35 Z1824 35),Z6351,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2483 112),Z7081,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3874⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5000,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1330 u10 10),Z5697,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2050 48),(R (R Z6716 u6 6) u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7370,Z2946,Z2946⟩⟩,⟨⟨Z618,Z5145,Z618,Z618⟩,⟨Z1472,Z5872,Z1472,Z1472⟩,⟨(R (R Z2240 u99 99) u123 123),Z6863,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3184,Z7527,Z3184,Z3184⟩⟩,⟨⟨(R u2 Z897 2),Z5273,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1624,Z6120,Z1624,Z1624⟩,⟨(R u112 Z2386 112),(R (R Z6985 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3563,Z7747,Z3563,Z3563⟩⟩,⟨⟨(R Z1143 u85 85),Z5501,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7104,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4743⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z5056,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1360,Z5740,Z1360,Z1360⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6741,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7406,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z663,Z5177,Z663,Z663⟩,⟨Z1511,Z5990,Z1511,Z1511⟩,⟨(R u112 Z2279 112),(R (R Z6895 u6 6) u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,Z7558,Z3235,Z3235⟩⟩,⟨⟨(R u115 Z969 115),Z5312,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1648 96),Z6160,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R (R Z7012 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3672,Z7811,Z3672,Z3672⟩⟩,⟨⟨Z1180,Z5543,Z1180,Z1180⟩,⟨Z1932,Z6504,Z1932,Z1932⟩,⟨Z2754,Z7147,Z2754,Z2754⟩,Z4787⟩⟩⟩,⟨⟨⟨⟨Z161,Z4881,Z161,Z161⟩,⟨(R u96 Z1229 96),Z5580,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1991,Z6567,Z1991,Z1991⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7307,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z512,Z5081,Z512,Z512⟩,⟨Z1407,Z5785,Z1407,Z1407⟩,⟨(R u74 Z2169 74),Z6796,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3103 u123 123),Z7452,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z746,Z5208,Z746,Z746⟩,⟨(R u96 Z1549 96),(R (R Z6051 u6 6) u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R (R Z6938 u6 6) u70 70),Z2327,Z2327⟩,⟨Z3337,Z7690,Z3337,Z3337⟩⟩,⟨⟨Z1019,Z5391,Z1019,Z1019⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6308,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2469 48),Z7058,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3828⟩⟩,⟨⟨⟨Z309,Z4930,Z309,Z309⟩,⟨(R Z1301 u81 81),Z5666,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R Z2028 u99 99),Z6670,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2852,Z7345,Z2852,Z2852⟩⟩,⟨⟨(R Z563 u67 67),Z5127,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z5842,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u59 Z2201 59),Z6840,(R u59 Z2201 59),(R u59 Z2201 59)⟩,⟨(R Z3155 u117 117),Z7497,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z775,Z5258,Z775,Z775⟩,⟨(R u32 Z1580 32),(R (R Z6092 u6 6) u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R (R Z6958 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3456,Z7717,Z3456,Z3456⟩⟩,⟨⟨(R u21 Z1044 21),Z5423,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1856,Z6377,Z1856,Z1856⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7087,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3878⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5014,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1338,Z5706,Z1338,Z1338⟩,⟨(R u112 Z2065 112),(R (R Z6721 u6 6) u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7376,Z2965,Z2965⟩⟩,⟨⟨Z634,Z5150,Z634,Z634⟩,⟨(R u21 Z1480 21),Z5930,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2247 48),Z6870,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3192,Z7540,Z3192,Z3192⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5291,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1632 32),Z6138,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R (R Z6989 u6 6) u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3589,Z7754,Z3589,Z3589⟩⟩,⟨⟨(R Z1147 u70 70),Z5524,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6427,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u115 Z2662 115),Z7122,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4751⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u59 Z1370 59),Z5745,(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6747,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u59 Z3009 59),Z7413,(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z667,Z5183,Z667,Z667⟩,⟨(R Z1516 u85 85),Z6012,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R (R Z6900 u6 6) u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3258 u123 123),Z7582,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z989,Z5337,Z989,Z989⟩,⟨(R u96 Z1652 96),Z6242,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),(R (R Z7017 u6 6) u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3708,Z7826,Z3708,Z3708⟩⟩,⟨⟨Z1194,Z5549,Z1194,Z1194⟩,⟨Z1953,Z6512,Z1953,Z1953⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7155,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29720 ok29720)
