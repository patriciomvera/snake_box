import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s31488 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3391869) (lf 8560181047596826542106) (lf 286731)) (node (lf 3154436111) (lf 6715326490739862650896) (lf 3154436111) (lf 3154436111)) (node (lf 133055538430163) (lf 9150512902146787754038) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684415537923154006) (lf 1157540566511796298) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 43433863667727) (lf 1134990677303123992) (lf 9002920943954426413126) (lf 43433863667727)) (node (lf 12416639129) (lf 8855401009271242670104) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 9150666041026793046100) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 7453376393276635529224) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 32437539397643) (lf 1116985074618228776) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564833) (lf 8855220868584682405918) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 1125988426924900364) (lf 778329) (lf 778329)) (node (lf 3375385) (lf 82472901722126) (lf 3375385) (lf 3375385))) (node (node (lf 1315079681447600162) (lf 954873077803057219) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 13826097355) (lf 9150548923247225389096) (lf 13826097355) (lf 13826097355)) (node (lf 9150666052578913616040) (lf 1098966830100152346) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359055) (lf 16778215444) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133852274697) (lf 756683904920084496) (lf 135250937036836) (lf 40133852274697)) (node (lf 11879702673) (lf 9371765723749927010320) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254343) (lf 8043699252721969889338) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957968363702) (lf 1108019659557224564) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26939175854089) (lf 927827290380328988) (lf 9224471026222716846154) (lf 26939175854089)) (node (lf 1126004373065261210) (lf 9150296715071022415900) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066907) (lf 10805583892) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 78074720927756) (lf 1056889) (lf 1056889))) (node (node (lf 119859250970779) (lf 1144008871808360492) (lf 119859250970779) (lf 119859250970779)) (node (lf 14295867593) (lf 9150485867354883948574) (lf 14295867593) (lf 14295867593)) (node (lf 2105561) (lf 1157540562485264398) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 7748371179367729233934) (lf 3408159) (lf 3408159))) (node (node (lf 15503532199) (lf 963883575726948387) (lf 15503532199) (lf 15503532199)) (node (lf 5302214671) (lf 9372026947921477763116) (lf 5302214671) (lf 5302214671)) (node (lf 201219084238894) (lf 1107975679092113444) (lf 201219084238894) (lf 201219084238894)) (node (lf 3408225) (lf 6125012669280108625942) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033271307) (lf 963849490866397200) (lf 135251071254566) (lf 5033271307)) (node (lf 134152768102564) (lf 6346382606463792283672) (lf 134152768102564) (lf 134152768102564)) (node (lf 118211661586583) (lf 9150512912042392404040) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360920) (lf 738665108095533064) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1243022086335823893) (lf 819741997224189982) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058221) (lf 9371765730346996776988) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 9127862280) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 7305604284502109274124) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 918833285130903604) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007486189767) (lf 9298239963929923944478) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876133) (lf 108862456250388) (lf 1876133) (lf 1876133)) (node (lf 3457321) (lf 9002902898769591320590) (lf 3457321) (lf 3457321))) (node (node (lf 92919941079177) (lf 1080981565829988387) (lf 92919941079177) (lf 92919941079177)) (node (lf 999912930287337614) (lf 8855364992568851546158) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 1107976778603741222) (lf 2007157) (lf 2007157)) (node (lf 3342697) (lf 7453376400973216923670) (lf 3342697) (lf 3342697)))) (node (node (node (lf 112710479126669) (lf 810731499300347928) (lf 127556905664586) (lf 112710479126669)) (node (lf 1107989974287311014) (lf 8855193843688383250456) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385289) (lf 9372062994310682837068) (lf 5973385289) (lf 5973385289)) (node (lf 138005018534075) (lf 9002704737087451774984) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 963870386419859607) (lf 1134993975838007326) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325111) (lf 9150566931048665137180) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 88520081440780) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843072142) (lf 1080963973643788342) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 8043618178033072422952) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598065704) (lf 1157552657650221078) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522881) (lf 10334978068) (lf 3522881) (lf 3522881))) (node (node (lf 12550791341) (lf 1144046255204073507) (lf 12550791341) (lf 12550791341)) (node (lf 16174948553) (lf 9371864822732938641460) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205973) (lf 16375881844) (lf 136905641205973) (lf 136905641205973)) (node (lf 3252619) (lf 9224110711864247484442) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1237129) (lf 3539325) (lf 8560199061995336056858) (lf 1237129)) (node (lf 12819226791) (lf 8043492064049366286352) (lf 12819226791) (lf 12819226791)) (node (lf 51132995624981) (lf 8855401025763917086774) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204444672243) (lf 1157562556744679498) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10671497359) (lf 756690503801831452) (lf 9076743949046417866822) (lf 10671497359)) (node (lf 16711622837) (lf 9372080980121890029592) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 9371927891819419615318) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 8560199052099731406856) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 810742495423397932) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 7896026205547059920926) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 1157507577135939598) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 6051225688587089690638) (lf 3490073) (lf 3490073))) (node (node (lf 98967590600869) (lf 1080973869248479267) (lf 98967590600869) (lf 98967590600869)) (node (lf 5167996941) (lf 9372026945722454507560) (lf 5167996941) (lf 5167996941)) (node (lf 8389238829) (lf 1125988427864424474) (lf 8389238829) (lf 8389238829)) (node (lf 3293523) (lf 1098987168514752532) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1188989886728896521) (lf 783705504496336912) (lf 8560181053094384680996) (lf 1188989886728896521)) (node (lf 16174686381) (lf 7896107262643771342864) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 8043735281518988918842) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 5239505895649074839560) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 82209907429036952849055752) (lf 981870486713819164) (lf 9224416987425234813010) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 7379454319987958022172) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 725157614459142152) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 747674506507747340) (lf 2105593) (lf 2105593))) (node (node (lf 51129237069845) (lf 927837185984806947) (lf 51129237069845) (lf 51129237069845)) (node (lf 125358554317000) (lf 8855364983772758523934) (lf 125358554317000) (lf 125358554317000)) (node (lf 9445732885817342951584) (lf 1157559254183215118) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 7453232281387094294542) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981531660455) (lf 1080977167783411779) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912858300615) (lf 7600878309163263246382) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663492304) (lf 11141390374) (lf 140753663492304) (lf 140753663492304)) (node (lf 3514795) (lf 7453223278585886048278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 1116971880478433296) (lf 7748542329347709157414) (lf 1155085)) (node (lf 31339772698647) (lf 8043483061248158040088) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 9150548940839411433544) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854496202495295672) (lf 909801896485748744) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 927828389891694622) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 8043618171436002656284) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 909801900177178632) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 91268860657676) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915343) (lf 1080962874132037667) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023109831) (lf 7600842277067709333544) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 725164212468531222) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 9002920913168100835342) (lf 3424565) (lf 3424565))) (node (node (lf 97318121808009) (lf 1135024762163740707) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448841) (lf 8855401021365870575662) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 13288128545) (lf 68727329169461) (lf 68727329169461)) (node (lf 3260781) (lf 7748542320551616135190) (lf 3260781) (lf 3260781)))) (node (node (node (lf 112160656195725) (lf 837753098071392280) (lf 127557442535506) (lf 112160656195725)) (node (lf 1107989974220062870) (lf 7600869289869380583448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 8043744299713359953998) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 7748371176069194350600) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 84628054252200188107210772) (lf 783718697226534947) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 9372026939125384740892) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 725164211797442572) (lf 6375989279) (lf 6375989279)) (node (lf 3293455) (lf 9224263826554996965388) (lf 3293455) (lf 3293455))) (node (node (lf 270361) (lf 1135007169977540662) (lf 270361) (lf 270361)) (node (lf 14564270217) (lf 7896107275837910876200) (lf 14564270217) (lf 14564270217)) (node (lf 128108608430249) (lf 1157560354231730198) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227975) (lf 909817289648668692) (lf 3227975) (lf 3227975))) (node (node (lf 1523886) (lf 1144050653250650179) (lf 1523886) (lf 1523886)) (node (lf 50033618231379) (lf 9372026952319524274228) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 17249026170) (lf 139104664330421) (lf 139104664330421)) (node (lf 3375481) (lf 9002758790178584969242) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1368207) (lf 3506559) (lf 7305658340891777351716) (lf 1368207)) (node (lf 3288719377) (lf 7895963147455695224848) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262711230484) (lf 9150566945342316298294) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775308983) (lf 1157560358258262098) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745353871) (lf 810733698323603484) (lf 8560235117180634153034) (lf 11745353871)) (node (lf 1531963) (lf 6641539521041959993372) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 9372081014206750490710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061709118619870) (lf 8560235080896750436360) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10404369013426501148682) (lf 918828887084392492) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105529) (lf 9371765731446508404766) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 1157516373229092878) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 7453178238191565750286) (lf 3244315) (lf 3244315))) (node (node (lf 125356406571173) (lf 1144024264971190339) (lf 125356406571173) (lf 125356406571173)) (node (lf 13758980237) (lf 9150395803058917769260) (lf 13758980237) (lf 13758980237)) (node (lf 200119438377004) (lf 11007172644) (lf 200119438377004) (lf 200119438377004)) (node (lf 3539285) (lf 1044946171204288532) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11342651529) (lf 900799095143424016) (lf 9076707901557701165092) (lf 11342651529)) (node (lf 1482805) (lf 8855364976076177129488) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 8855419042361449857082) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 639585915219591176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674566190327676371080) (lf 1116978477548199964) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 8043555121041219354652) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 725162012505718792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 1044912086343385100) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280076) (lf 1080959575597277230) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15302557900) (lf 8043744273325080887326) (lf 15302557900) (lf 15302557900)) (node (lf 1990885) (lf 1157562552718147598) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 115458251046926) (lf 3326245) (lf 3326245))) (node (node (lf 22542605918217) (lf 1135020364117164099) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 8043618181331607306286) (lf 113813078204559) (lf 113813078204559)) (node (lf 138005287182579) (lf 1157533967026012198) (lf 138005287182579) (lf 138005287182579)) (node (lf 3228003) (lf 8560036930209727168534) (lf 3228003) (lf 3228003)))) (node (node (node (lf 24740957888523) (lf 1143993478645309456) (lf 8560235097389424853030) (lf 24740957888523)) (node (lf 11437512784544570728486) (lf 7600770210677578252312) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 9076770979996205891734) (lf 9372081006510169096264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727731871803) (lf 82472499068936) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 9371783744745506291740) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 1044923633363648520) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 9076545758776975998988) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798358) (lf 1135006070465912884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 7379517376979811090472) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 10805755926) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 9002956941965119864846) (lf 3391803) (lf 3391803))) (node (node (lf 128104447385737) (lf 1080983764853276707) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 9371927869829187059758) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 13556596769) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3244399) (lf 9224281846451064619030) (lf 3244399) (lf 3244399)))) (node (node (node (lf 25839664226315) (lf 927825091357073432) (lf 134155988795496) (lf 25839664226315)) (node (lf 8120639543) (lf 8855256894083166552088) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 9371909873022863589454) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 8560036922513145774088) (lf 8389615709) (lf 8389615709))) (node (node (lf 972865490711134344) (lf 900812289283219496) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325167) (lf 8043537107742221467678) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 891801246301208588) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 9076707888363561631756) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 954865381221621818) (lf 1319065) (lf 1319065)) (node (lf 50033081278475) (lf 9371864816135868874792) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803241) (lf 747686059164614682) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457353) (lf 945847186716147732) (lf 3457353) (lf 3457353))) (node (node (lf 11068316686594672459788) (lf 7895891089861657165840) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1522266157846519874) (lf 8855337975369133785142) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9150688575524852891828) (lf 1157540566243360838) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3473785) (lf 111061009776666) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1630375) (lf 702640709056036880) (lf 111061680865316) (lf 1630375)) (node (lf 7583703081) (lf 9297969740255699828752) (lf 7583703081) (lf 7583703081)) (node (lf 16443449557) (lf 9372062982216054931510) (lf 16443449557) (lf 16443449557)) (node (lf 140204310323383) (lf 1108013062487457896) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 927837191354318991) (lf 837755297094647836) (lf 9003056054142271029322) (lf 927837191354318991)) (node (lf 16845873339) (lf 7822131141761518780444) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139083) (lf 9298276037806919712880) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061708849987774) (lf 639588114242846732) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 102265185861787) (lf 963864884028997667) (lf 102265185861787) (lf 102265185861787)) (node (lf 9445588753034933305504) (lf 9371783745845017919518) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 1157533965415399438) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 9224065669270903930894) (lf 3440925) (lf 3440925))) (node (node (lf 1324087980348203042) (lf 1135019264605519939) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 990906280989769868) (lf 9371864818334892130348) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523472943) (lf 1044925284308811812) (lf 8523472943) (lf 8523472943)) (node (lf 3490139) (lf 1044950569250865172) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110512261243017) (lf 927820693310300176) (lf 111061815083046) (lf 110512261243017)) (node (lf 134702591025317) (lf 9372026932528314974224) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 9150666026733141884986) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554745) (lf 7748272096877392019464) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004497941) (lf 756691601501478942) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 6863008536317934354460) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 747686057956655112) (lf 8389369947) (lf 8389369947)) (node (lf 3260675) (lf 7305586270103599759372) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853224602) (lf 1135002771931029550) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1468216364308684866) (lf 9150566932148176764958) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1908965) (lf 91270269943828) (lf 1908965) (lf 1908965)) (node (lf 3260711) (lf 137448483930126) (lf 3260711) (lf 3260711))) (node (node (lf 89462576903014139050622984) (lf 1117009263874179139) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8191291231262545068174) (lf 8855337970971087274030) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 1044926383820439590) (lf 16846348531) (lf 16846348531)) (node (lf 3178857) (lf 127553416003606) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42334217707533) (lf 756688304778575896) (lf 134153707094086) (lf 42334217707533)) (node (lf 105015642742935) (lf 6420223625954293252120) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 9298122895628379537484) (lf 5973401685) (lf 5973401685)) (node (lf 1702429936633724986) (lf 6051225685288554807304) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10671562903) (lf 1080950779504255006) (lf 10671562903) (lf 10671562903)) (node (lf 4228309023) (lf 8043699236229295472668) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 1125988426656464904) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 127552744914956) (lf 3178765) (lf 3178765))) (node (node (lf 122608365592731) (lf 927841584031490102) (lf 122608365592731) (lf 122608365592731)) (node (lf 14027399367) (lf 9150404808059149271080) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 1157536164975558678) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 891795194289242132) (lf 3408193) (lf 3408193))) (node (node (lf 8560081976655523119240) (lf 1117024657037197347) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448465) (lf 9372062977818008420398) (lf 14027448465) (lf 14027448465)) (node (lf 134706483601589) (lf 14094180434) (lf 134706483601589) (lf 134706483601589)) (node (lf 3178869) (lf 7305649328194964455450) (lf 3178869) (lf 3178869)))) (node (node (node (lf 43433863553039) (lf 1080947480969371672) (lf 137455329034356) (lf 43433863553039)) (node (lf 8120639529) (lf 7896107267041817853976) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 9372026966613175435342) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 127552476479496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 963862685005709347) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 6715398556030482104350) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1044923633632083980) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 9529622542) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1080966172667043898) (lf 1351717) (lf 1351717)) (node (lf 12175256454401242972170) (lf 9298086847040151207976) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9150666052579048063144) (lf 891801247240732698) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 14093533204) (lf 3244363) (lf 3244363))) (node (node (lf 11611185293) (lf 7379400270195359711248) (lf 11611185293) (lf 11611185293)) (node (lf 133605361377491) (lf 9371864823832450269238) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511255) (lf 1157560357452955718) (lf 69827109511255) (lf 69827109511255)) (node (lf 3219847) (lf 135250265948186) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548875) (lf 3416479) (lf 9002902905366661087258) (lf 548875)) (node (lf 4228243471) (lf 7379409277394614468624) (lf 4228243471) (lf 4228243471)) (node (lf 133055538446547) (lf 9298086854736732602422) (lf 133055538446547) (lf 133055538446547)) (node (lf 1684415537923153974) (lf 1157552661139882058) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 9961593097067841052682) (lf 1143997876692082712) (lf 9076707920249398837318) (lf 9961593097067841052682)) (node (lf 16711622839) (lf 9371909843336049639448) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978123) (lf 9372026969911710318676) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345000124) (lf 7748524298456525225992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50029725442059) (lf 1134999473396146216) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105535) (lf 8043591150937750011934) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 88520215658510) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 7453160223793056235534) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 963880277192015907) (lf 99517413531813) (lf 99517413531813)) (node (lf 14631403723) (lf 9371909852132142661672) (lf 14631403723) (lf 14631403723)) (node (lf 8389533773) (lf 1157559254988521498) (lf 8389533773) (lf 8389533773)) (node (lf 3195219) (lf 909835981346619412) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40134926016521) (lf 756683906732064784) (lf 137449960325156) (lf 40134926016521)) (node (lf 16174686383) (lf 8043618164838932889616) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 7896134307331279798330) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968232630) (lf 1157560360539963508) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 82208726765350394861289480) (lf 954848888547205148) (lf 9224480033421971603530) (lf 82208726765350394861289480)) (node (lf 1548349) (lf 9297870667660967264284) (lf 1548349) (lf 1548349)) (node (lf 138003676356811) (lf 141303619682337) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 7305550241306580729868) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 810743593928343587) (lf 1286173) (lf 1286173)) (node (lf 15369609417) (lf 8043699237328807100446) (lf 15369609417) (lf 15369609417)) (node (lf 1777825) (lf 1044923633766301710) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 9002749776382260445198) (lf 3490079) (lf 3490079))) (node (node (lf 12282355879) (lf 963883575726948419) (lf 12282355879) (lf 12282355879)) (node (lf 6375989319) (lf 9298276000423524368428) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 1157560355171254308) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 84672461881366) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1812062219) (lf 981863889644314640) (lf 137450094542886) (lf 1812062219)) (node (lf 134153036538020) (lf 6715317487938654404632) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804116164759) (lf 9298086864632337252424) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 747672307484491784) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243039678521868309) (lf 819741998096760862) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685058205) (lf 7379535384781250838556) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 17248092168) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 927840484519739427) (lf 34636696870935) (lf 34636696870935)) (node (lf 13893181639) (lf 9372026940224896368670) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 111061479538708) (lf 16577798375) (lf 16577798375)) (node (lf 3522857) (lf 9224263827654508593166) (lf 3522857) (lf 3522857))) (node (node (lf 128104447402149) (lf 1080981565829988419) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 9150512897748741242926) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 1157560355305472038) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178861) (lf 9002902903167637831702) (lf 3178861) (lf 3178861)))) (node (node (node (lf 112711552868493) (lf 810731500307120152) (lf 134153975529546) (lf 112711552868493)) (node (lf 1107989974287310998) (lf 6641602569237720039448) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901717) (lf 9372081008709192351820) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513306) (lf 9076491713382424199176) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 13745439023113) (lf 1144001175226703902) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 9298140883638609985564) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 141296639574028) (lf 6376087583) (lf 6376087583)) (node (lf 3326221) (lf 7748524300655548481548) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1116992771199516707) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 8855274917277769089064) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 1098966829831716886) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 891797393312530452) (lf 3547567) (lf 3547567))) (node (node (lf 12483674284) (lf 1144046255204073539) (lf 12483674284) (lf 12483674284)) (node (lf 14027399313) (lf 7822347327737772490804) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 17248977012) (lf 136905641074869) (lf 136905641074869)) (node (lf 3277175) (lf 91269800181786) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1368201) (lf 3359103) (lf 9002920919765170602010) (lf 1368201)) (node (lf 11745419407) (lf 8855148803294062952464) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 9150548930943806783542) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538391) (lf 1044950573076250706) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745239183) (lf 774704902311346204) (lf 9224317901636362715206) (lf 11745239183)) (node (lf 12416524441) (lf 6198817663272125448220) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 9150666042126304673878) (lf 67626072629275) (lf 67626072629275)) (node (lf 8523833463) (lf 9002920909869565952008) (lf 8523833463) (lf 8523833463))) (node (node (lf 10404224882845128286218) (lf 819749694678155308) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105533) (lf 8043600158137004769310) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 725164211931660302) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 6125012664882062114830) (lf 3522841) (lf 3522841))) (node (node (lf 1026919682631073957) (lf 1080973869248479299) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027432139) (lf 9372062974519473537064) (lf 14027432139) (lf 14027432139)) (node (lf 200119438671948) (lf 1157562553523453978) (lf 200119438671948) (lf 200119438671948)) (node (lf 3342675) (lf 1107994367903711252) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1188989886728962057) (lf 810727101253836816) (lf 7748542328248197529636) (lf 1188989886728962057)) (node (lf 11879653521) (lf 9150485859658302554128) (lf 11879653521) (lf 11879653521)) (node (lf 103367511432038939215151174) (lf 8043744288718243676218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 6124949611188743929864) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059469) (lf 981870486714081308) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107771) (lf 8043537106642709839900) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 1157503178686709768) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 9395404812) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025421) (lf 963865983540641827) (lf 33537051025421) (lf 33537051025421)) (node (lf 14228750536) (lf 9150512888952648220702) (lf 14228750536) (lf 14228750536)) (node (lf 548899) (lf 1107974028549603342) (lf 548899) (lf 548899)) (node (lf 3227941) (lf 7748380186566983991310) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 1117005965339246627) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 7896026214343152943150) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663492272) (lf 11141128230) (lf 140753663492272) (lf 140753663492272)) (node (lf 3539297) (lf 91269531746326) (lf 3539297) (lf 3539297)))) (node (node (node (lf 15944059559947) (lf 1116971880478695440) (lf 8560199068592405823526) (lf 15944059559947)) (node (lf 34638307581975) (lf 6198817661073102192664) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 9298239987019668127816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 1044909887320129544) (lf 2056315) (lf 2056315))) (node (node (lf 30238650343447) (lf 927828389891956766) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 8855274910680699322396) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 1157536164036034568) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 7453232280287582666764) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431771) (lf 1080962874132160564) (lf 52231030431771) (lf 52231030431771)) (node (lf 14430101703) (lf 8855220874082240544808) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 738678859641421846) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 9076707889463073259534) (lf 3359031) (lf 3359031))) (node (node (lf 128104984289445) (lf 1135024762163740739) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436448785) (lf 9150548926545760272430) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 13288874054) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3309933) (lf 8560199059796312801302) (lf 3309933) (lf 3309933)))) (node (node (node (lf 112161729937549) (lf 900803493190197272) (lf 134154512400466) (lf 112161729937549)) (node (lf 1515577) (lf 7379517368183718068248) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 8855401038958056620110) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 91268592222216) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 84628054252200188107210760) (lf 783718698635870248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 6715371534432717832222) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 747686058225090572) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 7748542315054057996300) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 1144014369366392867) (lf 270353) (lf 270353)) (node (lf 15638012041) (lf 8855337967672552390696) (lf 15638012041) (lf 15638012041)) (node (lf 136904835899593) (lf 1125988427595989014) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260743) (lf 1044925280483049492) (lf 3260743) (lf 3260743))) (node (node (lf 1417261) (lf 1144052852273938467) (lf 1417261) (lf 1417261)) (node (lf 12470404365078758056002) (lf 9372080995515052818484) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298276040563618513108) (lf 909835987185123398) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3408249) (lf 9076545766473557393434) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1630351) (lf 3539327) (lf 7453232293481722200100) (lf 1630351)) (node (lf 7583703087) (lf 6715398548333900709904) (lf 7583703087) (lf 7583703087)) (node (lf 14564368595) (lf 9371927874227233570870) (lf 14564368595) (lf 14564368595)) (node (lf 140204310421719) (lf 1157562557281550418) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13892837519) (lf 810733699330375708) (lf 9002956974950468698186) (lf 13892837519)) (node (lf 1414164371881811994) (lf 6715326497336932417564) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 121510733439179) (lf 9150666044325327929434) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118619838) (lf 9002956938666584981512) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 102815008792731) (lf 927836086473162787) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450145) (lf 8043618172535514284062) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 10805690382) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 8559982882616152113166) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 927853678659469347) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 9297969755648862617644) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751503) (lf 11006910500) (lf 8523751503) (lf 8523751503)) (node (lf 3359063) (lf 1098989367538040852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490266249) (lf 900799095143686160) (lf 9224281854147646013476) (lf 13490266249)) (node (lf 64324987297813) (lf 9150512881256066826256) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 9150566947541339553850) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 5682236760618164142088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850316) (lf 1116978477548462108) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 6862972507520915324956) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 1157507576733286408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 1107962482066096140) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 1116988373152940067) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 8855401012569777553438) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 141297310679060) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 127552879132686) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241189) (lf 1144027563506122787) (lf 57727112241189) (lf 57727112241189)) (node (lf 122609439694991) (lf 9297996778346138517550) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 1157536166049300518) (lf 16577896691) (lf 16577896691)) (node (lf 3260771) (lf 108861718052886) (lf 3260771) (lf 3260771)))) (node (node (node (lf 42333143932939) (lf 1143993478645571600) (lf 111063962566726) (lf 42333143932939)) (node (lf 11437512781245968597014) (lf 7895918115857467949080) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9076798002144061472918) (lf 9298086866831360507980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243499579) (lf 7305586267904576503816) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252047977422454807) (lf 981871586225446942) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341791) (lf 7527172387765978988572) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 1157552656710696968) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 108861046964236) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798350) (lf 1144013269854871604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259986953) (lf 7600878305864728363048) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 17248206870) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 9076743918260092289038) (lf 3522875) (lf 3522875))) (node (node (lf 128104984289417) (lf 1080983764853276739) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027448525) (lf 9150666020136072118318) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 13557309514) (lf 139104933028083) (lf 139104933028083)) (node (lf 3285391) (lf 8560235088593331830806) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43431850270731) (lf 963853888912646168) (lf 135255500439656) (lf 43431850270731)) (node (lf 3825639449) (lf 9150404799263056248856) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 9298140911126400680014) (lf 14564384921) (lf 14564384921)) (node (lf 8389615677) (lf 108860778528776) (lf 8389615677) (lf 8389615677))) (node (node (lf 972878685320454294) (lf 927833887449874467) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325151) (lf 6862963501421172195358) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 909815644810723340) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 8560235083095773691916) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 963872580610506787) (lf 1319057) (lf 1319057)) (node (lf 12175256455500821782594) (lf 7896134297435675148328) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132506789159081) (lf 1157516374034399258) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539273) (lf 1044926379994693652) (lf 3539273) (lf 3539273))) (node (node (lf 11879686309) (lf 5829873768000938803216) (lf 11879686309) (lf 11879686309)) (node (lf 120410953392339) (lf 9150485880549023481910) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298262528114529304756) (lf 1157552660871446598) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3506553) (lf 115459056353306) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 891803995751956616) (lf 702640711203520528) (lf 115459727441956) (lf 891803995751956616)) (node (lf 7583703057) (lf 7379517363785671557136) (lf 7583703057) (lf 7583703057)) (node (lf 16443482325) (lf 9372080996614564446262) (lf 16443482325) (lf 16443482325)) (node (lf 140204310192311) (lf 1157560359734657128) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1187857) (lf 900805692213190684) (lf 9076843030437243453514) (lf 1187857)) (node (lf 12819325083) (lf 7895918118056491204636) (lf 12819325083) (lf 12819325083)) (node (lf 121510733373595) (lf 9372063014101892137072) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 5682236762817187397644) (lf 2105473) (lf 2105473))) (node (node (lf 119857371906203) (lf 1080958476085649452) (lf 119857371906203) (lf 119857371906203)) (node (lf 581699) (lf 7600959365160463040542) (lf 581699) (lf 581699)) (node (lf 2105565) (lf 909815644944941070) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 6125057700878335901710) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 1144026463994478627) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 7896134299634698403884) (lf 1695823) (lf 1695823)) (node (lf 201219084517454) (lf 1157552658589745188) (lf 201219084517454) (lf 201219084517454)) (node (lf 3539291) (lf 1126027458379579412) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900812294652559497) (lf 927820693310562320) (lf 115459861659686) (lf 900812294652559497)) (node (lf 103366442524836) (lf 9372080975723843518480) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804653068499) (lf 9372026955618059157562) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775456473) (lf 8559928836122088685576) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46731190542357) (lf 783713199668355102) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 7896026204447548293148) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 1157516372826439688) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 7453160222693544607756) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 1144009971319816227) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762355195970) (lf 9298140884738121613342) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15638241445) (lf 141298384551956) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 7453376396575170412558) (lf 3309863) (lf 3309863))) (node (node (lf 89464347826477860678582280) (lf 1135023662652096547) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 936862535504150670) (lf 9298077843139431333934) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880275) (lf 1157552658723962918) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 134150485868566) (lf 3211625) (lf 3211625)))) (node (node (node (lf 42334217805837) (lf 774702703288090648) (lf 135253218738246) (lf 42334217805837)) (node (lf 135802505322663) (lf 6715371531134182948888) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 9150666036628746534988) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140443) (lf 84671522357256) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 118209782161559) (lf 1116979577059827742) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 9371864809538799108124) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1157562552315494408) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 134149814779916) (lf 3195149) (lf 3195149))) (node (node (lf 8191075032088930599054) (lf 963870381587218467) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564270279) (lf 9371765736944066543656) (lf 14564270279) (lf 14564270279)) (node (lf 1621361844068098120) (lf 945844442500841494) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440961) (lf 1125982378402168852) (lf 3440961) (lf 3440961))) (node (node (lf 8560118005452542083208) (lf 1117024657037197379) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432137) (lf 9372080992216517935150) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028069) (lf 17248698450) (lf 139104933028069) (lf 139104933028069)) (node (lf 3277173) (lf 7748371185964799000602) (lf 3277173) (lf 3277173)))) (node (node (node (lf 25840603750411) (lf 1116976278524944408) (lf 137455463252086) (lf 25840603750411)) (node (lf 8120639513) (lf 9371864807339775852568) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 9298276019115222040654) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 134149546344456) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 17044376608779) (lf 1080956277062172707) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564861) (lf 7379481342685233922078) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1157552656979132428) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 891790796242714638) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 1116994970222878778) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175256455500754599946) (lf 9371873823335123632168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855486620552901755048) (lf 909815645750247450) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260747) (lf 15570108436) (lf 3260747) (lf 3260747))) (node (node (lf 12684992653) (lf 8043483056850111528976) (lf 12684992653) (lf 12684992653)) (node (lf 1089990970954121427) (lf 7896134305132256542774) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827109511223) (lf 1126008769299300422) (lf 69827109511223) (lf 69827109511223)) (node (lf 3244411) (lf 137449289236506) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 141841429446666) (lf 3441021) (lf 9076689881661633511450) (lf 141841429446666)) (node (lf 11879702695) (lf 7600770206279531741200) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 9371873831031705026614) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 1157559258209747018) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 9961593105863934074890) (lf 711654505380560924) (lf 9224281872839343685702) (lf 9961593105863934074890)) (node (lf 12416622761) (lf 9150666008041444212760) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905995) (lf 8855419057754612645974) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606779068) (lf 9224263824355973709832) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 50031738724379) (lf 1144006672785104936) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 7379517371482252951582) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 141296773791758) (lf 761945) (lf 761945)) (node (lf 3424537) (lf 9076473702282449567758) (lf 3424537) (lf 3424537))) (node (node (lf 125905692598437) (lf 963880277192015939) (lf 125905692598437) (lf 125905692598437)) (node (lf 14631420107) (lf 9150666016837537234984) (lf 14631420107) (lf 14631420107)) (node (lf 8389533741) (lf 1107974029354909722) (lf 8389533741) (lf 8389533741)) (node (lf 3227987) (lf 945864778902454292) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40134926082057) (lf 774698305241579536) (lf 7453376408669798318116) (lf 40134926082057)) (node (lf 11879686313) (lf 7527172381168909221904) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 8043708259921224646714) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 1126035157578367094) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907429036952849072140) (lf 963856087935901724) (lf 9003056058540317540434) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 9371657643955939688476) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 725156514947497992) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 7453124193896525578252) (lf 2105599) (lf 2105599))) (node (node (lf 15944730714125) (lf 819750793317302307) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674953) (lf 9298077834343338311710) (lf 15369674953) (lf 15369674953)) (node (lf 2105553) (lf 1157552657113350158) (lf 2105553) (lf 2105553)) (node (lf 3522847) (lf 9224110705267177717774) (lf 3522847) (lf 3522847))) (node (node (lf 127005875364007) (lf 981897974504865827) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302181903) (lf 9372080991117006307372) (lf 5302181903) (lf 5302181903)) (node (lf 925801) (lf 1157562554194542628) (lf 925801) (lf 925801)) (node (lf 3473761) (lf 9076491721079005593622) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033287691) (lf 1080943082922598416) (lf 7453376409769309945894) (lf 5033287691)) (node (lf 1098981675520925860) (lf 6862891440528599253016) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068487) (lf 9371873840927309676616) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812229816) (lf 9126969352) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243039680132481045) (lf 837756396606275614) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091061) (lf 7822257242551085383708) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1157533965012746248) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 954862082686738484) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 9372080983420424912926) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 141302814277652) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 7748542316153569624078) (lf 3391789) (lf 3391789))) (node (node (lf 128105521160359) (lf 1117010363385823267) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465225) (lf 9298086850338686091310) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 1125991177113255974) (lf 68727597867061) (lf 68727597867061)) (node (lf 3195245) (lf 9076689879462610255894) (lf 3195245) (lf 3195245)))) (node (node (node (lf 112711552966797) (lf 819738699561877528) (lf 135253487173706) (lf 112711552966797)) (node (lf 1107986675685179542) (lf 7822194189957278826520) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973385241) (lf 9150539936938691559502) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513274) (lf 90169080578056) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 31337759301653) (lf 1144001175226966046) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 9371927859933582409756) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 725162012774154252) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 8560181039900245147660) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 1116992771199623222) (lf 270367) (lf 270367)) (node (lf 14027399305) (lf 9150422822457658785832) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 1157559254720086038) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 747687700647411732) (lf 3162439) (lf 3162439))) (node (node (lf 1425580) (lf 1135043453861691459) (lf 1425580) (lf 1425580)) (node (lf 16174948497) (lf 9150512901047276126260) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 16510099574) (lf 139104664461525) (lf 139104664461525)) (node (lf 3309943) (lf 7305658335394219212826) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1630345) (lf 3383707) (lf 9076707896060143026202) (lf 1630345)) (node (lf 12819226767) (lf 6420223621556246741008) (lf 12819226767) (lf 12819226767)) (node (lf 12544200349672429731860) (lf 9298122883533751631926) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204444672215) (lf 1157552661676752978) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13892722831) (lf 783712100156727324) (lf 9003056051943247773766) (lf 13892722831)) (node (lf 16711622825) (lf 6346391615862070296604) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 9372026971011221946454) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800671) (lf 9076707886164538376200) (lf 8523800671) (lf 8523800671))) (node (node (lf 10404368998033204142090) (lf 837764093187670060) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515697) (lf 8855256897381701435422) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 1157515273717448718) (lf 1827037) (lf 1827037)) (node (lf 3162395) (lf 84671925010446) (lf 3162395) (lf 3162395))) (node (node (lf 125355869667493) (lf 1117002666804314179) (lf 125355869667493) (lf 125355869667493)) (node (lf 114912724082829) (lf 9372080988917983051816) (lf 114912724082829) (lf 114912724082829)) (node (lf 200119438671916) (lf 747687708901818404) (lf 200119438671916) (lf 200119438671916)) (node (lf 3391829) (lf 1126008766681628692) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342585993) (lf 810727102260609040) (lf 8560199067492894195748) (lf 11342585993)) (node (lf 16174686377) (lf 9371864802941729341456) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038389123694614) (lf 9298122885732774887482) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440393833) (lf 76974940848136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114910844559497) (lf 1080949679992365084) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074925) (lf 6641602571436743295004) (lf 4094074925) (lf 4094074925)) (node (lf 138003407790235) (lf 88519813005320) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 891789696731086860) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069837) (lf 963865983540813870) (lf 51129237069837) (lf 51129237069837)) (node (lf 15302492360) (lf 9371873817837565493278) (lf 15302492360) (lf 15302492360)) (node (lf 23757078562) (lf 1157560353694859278) (lf 23757078562) (lf 23757078562)) (node (lf 3260709) (lf 108861181181966) (lf 3260709) (lf 3260709))) (node (node (lf 26940786663461) (lf 1117005965339246659) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 9150404811357684154414) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663295664) (lf 17248337958) (lf 140753663295664) (lf 140753663295664)) (node (lf 3162467) (lf 7453232285785140805654) (lf 3162467) (lf 3162467)))) (node (node (node (lf 24740152582155) (lf 1134986279256350736) (lf 9002920926362240368678) (lf 24740152582155)) (node (lf 65425170161687) (lf 6862900447727854010392) (lf 65425170161687) (lf 65425170161687)) (node (lf 8191327264458147414166) (lf 9372026963314640552008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 1107960283042840584) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47830836387863) (lf 954849988058832926) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 9150422815860589019164) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 945844441561317384) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7748380185467472363532) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 1116991671687872547) (lf 34636696838159) (lf 34636696838159)) (node (lf 15503843527) (lf 9371729708147047514152) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 1157515274254319638) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 9224281842053018107918) (lf 3424567) (lf 3424567))) (node (node (lf 101716168319113) (lf 1144031961552699427) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965257) (lf 9371909855430677545006) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 13288611910) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3342701) (lf 9002920917566147346454) (lf 3342701) (lf 3342701)))) (node (node (node (lf 112161730035853) (lf 918817891968114712) (lf 135254024044626) (lf 112161730035853)) (node (lf 3825655861) (lf 7600878297068635340824) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 9150548944137946316878) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 7453232278088559411208) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 819747495654899752) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 7379454321087469649950) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 10805673996) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 8560199054298754662412) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 1144014369366499382) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769480) (lf 9371846801737359360040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 1157562553255018518) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 11140382740) (lf 3293511) (lf 3293511))) (node (node (lf 4094009381) (lf 1144052852273938499) (lf 4094009381) (lf 4094009381)) (node (lf 1522263958689046594) (lf 8043618185729653817398) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298276040563618513076) (lf 1157536168196784198) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3424633) (lf 9224119719063502241818) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1368215) (lf 684626310546522128) (lf 7748380198661611896868) (lf 1368215)) (node (lf 3288702993) (lf 7379481334988652527632) (lf 3288702993) (lf 3288702993)) (node (lf 14832804051) (lf 9150666024534118629430) (lf 14832804051) (lf 14832804051)) (node (lf 135805995245751) (lf 1099005863232700520) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13892968591) (lf 819740897712562204) (lf 9076743951245441122378) (lf 13892968591)) (node (lf 1414197357364871227) (lf 6862900449926877265948) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 138003542139091) (lf 9372026973210245202010) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099733975230) (lf 9076743914961557405704) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073885339) (lf 927836086473351212) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105521) (lf 9150422816960100646942) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 17248141326) (lf 1826977) (lf 1826977)) (node (lf 3375389) (lf 9002704740385986658318) (lf 3375389) (lf 3375389))) (node (node (lf 1324083581899038754) (lf 1080976068271767619) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14027432077) (lf 9371765739143089799212) (lf 14027432077) (lf 14027432077)) (node (lf 8523751471) (lf 17248321572) (lf 8523751471) (lf 8523751471)) (node (lf 3424599) (lf 1107996566926999572) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110511187435657) (lf 918813493921341456) (lf 8560235096289913225252) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 9371873810140984098832) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 9298140900131284402234) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 78074452492296) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7674638256168252850312) (lf 1134992876326379548) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 7600842270470639566876) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 725164211529007112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 6124994649384040972300) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186381) (lf 1116988373153112110) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 9371909846634584522782) (lf 47834058006599) (lf 47834058006599)) (node (lf 16242229476) (lf 141297579147284) (lf 16242229476) (lf 16242229476)) (node (lf 3211559) (lf 134149948997646) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 1144027563506122819) (lf 57727112241161) (lf 57727112241161)) (node (lf 122609439662223) (lf 9371783754641110941742) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 945847192018108454) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 111060741341206) (lf 3309923) (lf 3309923)))) (node (node (node (lf 24740957921293) (lf 702645109250031640) (lf 115462009143366) (lf 24740957921293)) (node (lf 101717107859607) (lf 8043492068447412797464) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9371873843126332932172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702429936701104218) (lf 7453160220494521352200) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1252047979033067543) (lf 981871586225709086) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341883) (lf 7896107269240841109532) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1157559253780561928) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 111060070252556) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550765582) (lf 900819985864613942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135754527527676485877768) (lf 7896026211044618059816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 891801246972297238) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 9224317870850037137422) (lf 3350935) (lf 3350935))) (node (node (lf 6789194545579406164104) (lf 1135026961187029027) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448521) (lf 9298239972726016966702) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 13557047370) (lf 136905641320661) (lf 136905641320661)) (node (lf 3309935) (lf 6125057707475405668378) (lf 3309935) (lf 3309935)))) (node (node (node (lf 25840603766799) (lf 963853888912908312) (lf 137454523727976) (lf 25840603766799)) (node (lf 8120639541) (lf 9371765728147973521432) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 9150666037728258162766) (lf 14564368585) (lf 14564368585)) (node (lf 8389566557) (lf 111059801817096) (lf 8389566557) (lf 8389566557))) (node (node (lf 7969822190145161576584) (lf 927833887450095656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 8043555122140730982430) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 945844441829752844) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 9002956940865608237068) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 981886979388497978) (lf 303139) (lf 303139)) (node (lf 99739700883462732043010058) (lf 8855364989270316662824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835670185) (lf 10805788698) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162443) (lf 13288128532) (lf 3162443) (lf 3162443))) (node (node (lf 11879686285) (lf 6420169578360718196752) (lf 11879686285) (lf 11879686285)) (node (lf 133605092925651) (lf 9371846809433940754486) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040562678857908) (lf 1157559257941311558) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3539321) (lf 127553684439066) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1122313) (lf 711647908310794256) (lf 127554355527716) (lf 1122313)) (node (lf 11879702701) (lf 7896026197850478526480) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716114) (lf 8043681238323460374586) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805189939383) (lf 1126027460996972648) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9346855575561) (lf 900805692213452828) (lf 9224416983027188301898) (lf 9346855575561)) (node (lf 16845889723) (lf 8043492070646436053020) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066955) (lf 9372081028500401651824) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 6051171644292049518604) (lf 1056895) (lf 1056895))) (node (node (lf 981886983952629915) (lf 1116987273641484332) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 614467) (lf 7896107270340352737310) (lf 614467) (lf 614467)) (node (lf 1810593) (lf 1157536164438687758) (lf 1810593) (lf 1810593)) (node (lf 3522845) (lf 90169483231246) (lf 3522845) (lf 3522845))) (node (node (lf 11745435815) (lf 1144026463994478659) (lf 11745435815) (lf 11745435815)) (node (lf 5302214727) (lf 9150539918246993887276) (lf 5302214727) (lf 5302214727)) (node (lf 201219084517422) (lf 1098968479837356068) (lf 201219084517422) (lf 201219084517422)) (node (lf 3318163) (lf 1126035154961088532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 954842291477438480) (lf 127554489745446) (lf 1006739467)) (node (lf 1098981675520925860) (lf 5829873772398985314328) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631447) (lf 9371864833728054919240) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 675614712372822024) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801155093) (lf 783713201077731358) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 8043600157037493141532) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 9127075848) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224588) (lf 819754091852234787) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762757849154) (lf 9371927861033094037534) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2007269) (lf 1318932) (lf 2007269) (lf 2007269)) (node (lf 3326247) (lf 7748524301755060109326) (lf 3326247) (lf 3326247))) (node (node (lf 89464347826477860678565896) (lf 1135023662652096579) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 999913480378728590) (lf 9371864819434403758126) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846315731) (lf 1098969579348983846) (lf 16846315731) (lf 16846315731)) (node (lf 3260777) (lf 135249997512726) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9887797121270329483274) (lf 783709901133471768) (lf 137452242026566) (lf 9887797121270329483274)) (node (lf 135801968320663) (lf 7379454317788934766616) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 9372026965513663807564) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 7305604282303086018568) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14429708439) (lf 1116979577060089886) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 8043735265026314502172) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 725157614727577612) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 135249326424076) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 963870381587324982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638012103) (lf 7379535391378320605224) (lf 15638012103) (lf 15638012103)) (node (lf 1621361844068098088) (lf 1157540563022135318) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473729) (lf 738675003700232212) (lf 3473729) (lf 3473729))) (node (node (lf 8560118009301034123400) (lf 1135039055815114787) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948557) (lf 9371765743541136310324) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 15570575464) (lf 139104933028053) (lf 139104933028053)) (node (lf 3211639) (lf 9002749782979330211866) (lf 3211639) (lf 3211639)))) (node (node (node (lf 43432789794827) (lf 1116976278525206552) (lf 7748542346939895201862) (lf 43432789794827)) (node (lf 12416639157) (lf 7896134288639582126104) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 9372062995410194464846) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 135249057988616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 32437673631771) (lf 1080956277062393896) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 7600842271570151194654) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 1157559254048997388) (lf 14966972575) (lf 14966972575)) (node (lf 3293463) (lf 909805195020632078) (lf 3293463) (lf 3293463))) (node (node (lf 1315075283132653602) (lf 1135009369000796218) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 120410416455883) (lf 8855392010868080934952) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150634525732254580904) (lf 945844442769276954) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293515) (lf 16375513108) (lf 3293515) (lf 3293515))) (node (node (lf 846773498580074636) (lf 8855139796094808195088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119861130461395) (lf 8043708257722201391158) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528440148023) (lf 1157562556476244038) (lf 66528440148023) (lf 66528440148023)) (node (lf 3277179) (lf 7453376403172240179226) (lf 3277179) (lf 3277179)))))) (node (node (node (node (node (lf 1171593) (lf 3506557) (lf 9224263834251578359834) (lf 1171593)) (node (lf 11879702671) (lf 7895918111459421437968) (lf 11879702671) (lf 11879702671)) (node (lf 48933972369429) (lf 9371900852629469298742) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537855774774) (lf 1157560357721391178) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 9961593105864873598986) (lf 711654507528044572) (lf 8560235114981610897478) (lf 9961593105864873598986)) (node (lf 12416622745) (lf 9372026936926361485336) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694859) (lf 9298140915524447191126) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 7748542312855034740744) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 50029859659787) (lf 783720897659125804) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548465) (lf 7600878300367170224158) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 725162012908371982) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 9224047654872394416142) (lf 3473689) (lf 3473689))) (node (node (lf 125906229502117) (lf 981894675969933379) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 9298239969427482083368) (lf 1679437) (lf 1679437)) (node (lf 7583932461) (lf 1157560354500165658) (lf 7583932461) (lf 7583932461)) (node (lf 3277139) (lf 1044943972181000212) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188972293469110281) (lf 783705503086960656) (lf 7748524313849688014884) (lf 1188972293469110281)) (node (lf 11879686289) (lf 7600959357463881646096) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 9150512904345811009594) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957162926262) (lf 1157562559697469558) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 82209907429036952849072136) (lf 963856087936163868) (lf 9076843034835289964626) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 6862945485923151052828) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 1157502079175065608) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 8559928838321111941132) (lf 2105597) (lf 2105597))) (node (node (lf 33537051025429) (lf 918829986596020270) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369674957) (lf 7896134291938117009438) (lf 15369674957) (lf 15369674957)) (node (lf 1712289) (lf 1098966829294845966) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 91268994875406) (lf 3178789) (lf 3178789))) (node (node (lf 15503581351) (lf 1080977167783411747) (lf 15503581351) (lf 15503581351)) (node (lf 100948774286038799349235726) (lf 7600869301964008489006) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 925745) (lf 11140382753) (lf 925745) (lf 925745)) (node (lf 3490145) (lf 90170020102166) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033385995) (lf 1080943082922860560) (lf 7748524314949199642662) (lf 5033385995)) (node (lf 1499191) (lf 7895909108658213191704) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 8855401035659521736776) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302006923448) (lf 891787497707831304) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1243039680132513813) (lf 900806791725080606) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12684992669) (lf 7896044218846057807900) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 909801896485855240) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 7748371178268217606156) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 963869282075574307) (lf 34636696870927) (lf 34636696870927)) (node (lf 14430052551) (lf 7379481348182792060968) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 135250735710228) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 8560199055398266290190) (lf 3391797) (lf 3391797))) (node (node (lf 128104447402121) (lf 1117010363385823299) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465169) (lf 9371873826633658515502) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 1157562554328760358) (lf 66528305913909) (lf 66528305913909)) (node (lf 3244397) (lf 9224263832052555104278) (lf 3244397) (lf 3244397)))) (node (node (node (lf 94568470151309) (lf 837753097467224088) (lf 137452510462026) (lf 94568470151309)) (node (lf 9076653869361651826838) (lf 7379481339386699038744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 9298113889528636407886) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 7453223270889304653832) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 31337759301641) (lf 774711499381112872) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325179) (lf 9150666010240467468316) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 1157507577001721868) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 9076689873965052117004) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 1135007169977434147) (lf 270365) (lf 270365)) (node (lf 15638143177) (lf 7600959370658021179432) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 1107974029086474262) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211591) (lf 11006148628) (lf 3211591) (lf 3211591))) (node (node (lf 1523884) (lf 1144050653250650147) (lf 1523884) (lf 1523884)) (node (lf 1728595) (lf 9298086853637220974644) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 17248993398) (lf 139104664461493) (lf 139104664461493)) (node (lf 3342711) (lf 7453232287984164061210) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1237135) (lf 3441023) (lf 91270471270436) (lf 1237135)) (node (lf 855780697969049742) (lf 6715371526736136437776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974726248130400632852) (lf 9371909859828724056118) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672183) (lf 1108000967859552338) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198713999) (lf 783712101566103580) (lf 9224416980828165046342) (lf 113811198713999)) (node (lf 16711622809) (lf 6420178592157042720796) (lf 16711622809) (lf 16711622809)) (node (lf 104575551798932480008470554) (lf 9372062999808240975958) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138711704186634616894) (lf 9224281838754483224584) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404369013426366930954) (lf 900814488306475052) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515681) (lf 9150404802561591132190) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 747686058359308302) (lf 1827033) (lf 1827033)) (node (lf 3195163) (lf 7305604285601620901902) (lf 3195163) (lf 3195163))) (node (node (lf 125356406538405) (lf 1135017065582231619) (lf 125356406538405) (lf 125356406538405)) (node (lf 14832738507) (lf 7822230229749414133804) (lf 14832738507) (lf 14832738507)) (node (lf 200118633070636) (lf 11006148641) (lf 200118633070636) (lf 200118633070636)) (node (lf 3424597) (lf 945866977925742612) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13490069641) (lf 819734300642795536) (lf 9002920925262728740900) (lf 13490069641)) (node (lf 16174686353) (lf 7896134284241535614992) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 9371909862027747311674) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 7453115184498247565320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6493974569610265067656) (lf 1080949679992627228) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094074909) (lf 7822194192156302082076) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675210) (lf 141296371138568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 909804095509004300) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 1080959575597105187) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15302557896) (lf 8043735266125826129950) (lf 15302557896) (lf 15302557896)) (node (lf 1892581) (lf 1125988427059118094) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 111060204470286) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174565) (lf 1135020364117164067) (lf 31338833174565) (lf 31338833174565)) (node (lf 122609439695047) (lf 9371765740242601426990) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011328954544) (lf 891803996489564198) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3195235) (lf 7748380190965030502422) (lf 3195235) (lf 3195235)))) (node (node (node (lf 42332338626571) (lf 1134986279256612880) (lf 9224281855247157641254) (lf 42332338626571)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 9372062992111659581512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979451) (lf 1125974681820758024) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447000599) (lf 963857187447529502) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 9297996768450533867548) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1157540562082611208) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 8560036924712169029644) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431767) (lf 1116991671687995444) (lf 52231030431767) (lf 52231030431767)) (node (lf 1035945575865450695) (lf 8855247895680004816936) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1108013067185733798) (lf 747686058896179222) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3359035) (lf 8560235084195285319694) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160357) (lf 1144031961552699459) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416017) (lf 8855419035764380090414) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 17248600134) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3211631) (lf 9076707893861119770646) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1171471) (lf 927825091356811288) (lf 137453047332946) (lf 1171471)) (node (lf 3825655833) (lf 7896026202248525037592) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 9298122896727891165262) (lf 14564384969) (lf 14564384969)) (node (lf 8389615733) (lf 7748380183268449107976) (lf 8389615733) (lf 8389615733))) (node (node (lf 828750302635278472) (lf 837761893560287267) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819226783) (lf 7895963155152276619294) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 17248124940) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 9002920912068589207564) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 927843783054671907) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 9298077839840896450600) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 738678859909857306) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342663) (lf 909818389160312852) (lf 3342663) (lf 3342663))) (node (node (lf 3020201997) (lf 6420151563962208682000) (lf 3020201997) (lf 3020201997)) (node (lf 1522266157712302146) (lf 7896107283534492270646) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9298276040563618382004) (lf 945864784204152902) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3449251) (lf 108861986488346) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1630359) (lf 684626312694005776) (lf 108862657576996) (lf 1630359)) (node (lf 3288670225) (lf 8855220860888101011472) (lf 3288670225) (lf 3288670225)) (node (lf 16443416787) (lf 9372026953419035902006) (lf 16443416787) (lf 16443416787)) (node (lf 140204310323415) (lf 1157559260223012968) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 113811198828687) (lf 819740898585133084) (lf 9224317903835385970762) (lf 113811198828687)) (node (lf 12685107355) (lf 7379409283991684235292) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439131) (lf 9372063002007264231514) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118423230) (lf 9224317867551502254088) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120409073901723) (lf 954857684640227372) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 9297996769550045495326) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 891801246435426318) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 9076491716680959082510) (lf 3391773) (lf 3391773))) (node (node (lf 1324087979945549858) (lf 1135019264605519907) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14832738445) (lf 8043618180232095678508) (lf 14832738445) (lf 14832738445)) (node (lf 7583948847) (lf 1157536165915082788) (lf 7583948847) (lf 7583948847)) (node (lf 3359067) (lf 1126010965704917012) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110512261177481) (lf 918813493921603600) (lf 108862791794726) (lf 110512261177481)) (node (lf 93091568025198314593222676) (lf 9298239956233342550032) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 9371927876426256826426) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 7453124191697502322696) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7674638256168252833928) (lf 1144000075715338268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 8043591149838238384156) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 738678858701897736) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 82472767504396) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084556) (lf 1135002771930857507) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512367419458) (lf 8855419026968287068190) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16443580645) (lf 90170758299668) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 135249460641806) (lf 3227943) (lf 3227943))) (node (node (lf 57727112224777) (lf 1080980466318344259) (lf 57727112224777) (lf 57727112224777)) (node (lf 999913480378728646) (lf 7600959373956556062766) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16443662547) (lf 1157540564095877158) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 115458787917846) (lf 3342691) (lf 3342691)))) (node (node (node (lf 42333143965709) (lf 711652308504789016) (lf 127556637229126) (lf 42333143965709)) (node (lf 135802102669479) (lf 8855148807692109463576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 9371900864724097204300) (lf 1777753) (lf 1777753)) (node (lf 1702428837122097210) (lf 9224047651573859532808) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1252047979033116695) (lf 1080950779503992862) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 8043681221830785957916) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1157560353292206088) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 115458116829196) (lf 3326217) (lf 3326217))) (node (node (lf 122606218076303) (lf 927841584031383587) (lf 122606218076303) (lf 122606218076303)) (node (lf 12101532535098593320968) (lf 8855256902879259574312) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129453998121) (lf 1157533965952270358) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 10066509844) (lf 3375425) (lf 3375425))) (node (node (lf 8560118009301034123428) (lf 1144034160575987747) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948559) (lf 9372026949020989390894) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 17248632906) (lf 139104664576213) (lf 139104664576213)) (node (lf 3482023) (lf 90170288537626) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43432789811215) (lf 1080947480969109528) (lf 135256305746036) (lf 43432789811215)) (node (lf 3825541145) (lf 8043618169236979400728) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 9298239990318203011150) (lf 16711885013) (lf 16711885013)) (node (lf 8389566525) (lf 115457848393736) (lf 8389566525) (lf 8389566525))) (node (node (lf 972878685320454280) (lf 954855485616971816) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516145) (lf 9371720695450234617886) (lf 516145) (lf 516145)) (node (lf 17114587351) (lf 1157540562351046668) (lf 17114587351) (lf 17114587351)) (node (lf 3326229) (lf 693632409685622798) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 1080966172666970147) (lf 319523) (lf 319523)) (node (lf 12175202411205714526218) (lf 9150512894450206359592) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9150666052579048063176) (lf 17248239642) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195211) (lf 13556596756) (lf 3195211) (lf 3195211))) (node (node (lf 12684992677) (lf 6862891436130552741904) (lf 12684992677) (lf 12684992677)) (node (lf 133605361361107) (lf 7896125297933001785398) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 1107994370789785670) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 134150754304026) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 22541666230281) (lf 711647910458277904) (lf 134151425392676) (lf 22541666230281)) (node (lf 11879702697) (lf 9150404794865009737744) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 8855337977568157040698) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363734) (lf 1157562558757945448) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 44531361898509) (lf 918820090991370268) (lf 9076897073632771997770) (lf 44531361898509)) (node (lf 16845856923) (lf 8855148809891132719132) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356819) (lf 9372081032898448162936) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 6124958620587021942796) (lf 1056893) (lf 1056893))) (node (node (lf 119859250954395) (lf 1135001672419401772) (lf 119859250954395) (lf 119859250954395)) (node (lf 680003) (lf 8043681222930297585694) (lf 680003) (lf 680003)) (node (lf 1777873) (lf 945844441963970574) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 7453223274187839537166) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 954876376337989699) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 9298113870836938735660) (lf 43435743043599) (lf 43435743043599)) (node (lf 201218144714798) (lf 1157559255659610148) (lf 201218144714798) (lf 201218144714798)) (node (lf 3375457) (lf 6051225692985136201750) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1812045835) (lf 963849490866135056) (lf 134151559610406) (lf 1812045835)) (node (lf 134153036562613) (lf 6198808653873847435288) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804116164807) (lf 8855365006862502707272) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 693629111150739464) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46732801187861) (lf 810734797835231262) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091067) (lf 9150404801462079504412) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 10805641224) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 84671790792716) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 837768491234181172) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 9150666011339979096094) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547813) (lf 2105364) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 8560181040999756775438) (lf 3424553) (lf 3424553))) (node (node (lf 101716168335525) (lf 1144030862041055299) (lf 101716168335525) (lf 101716168335525)) (node (lf 999913480378695822) (lf 7896134300734210031662) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1126035163149394130) (lf 1157559255793827878) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3309929) (lf 137449020801046) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9887797121271134789642) (lf 783709902542848024) (lf 115462277578826) (lf 9887797121271134789642)) (node (lf 855785096552431766) (lf 7895963151853741735960) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401625) (lf 9298276018015710412876) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 7453178234893030866952) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14429905047) (lf 1134993975837745182) (lf 14429905047) (lf 14429905047)) (node (lf 8523341855) (lf 8855419025868775440412) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 1157503178955145228) (lf 6376087631) (lf 6376087631)) (node (lf 3260685) (lf 137448349712396) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843104910) (lf 1080963973643681827) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512009) (lf 7600896320263237877800) (lf 13490512009) (lf 13490512009)) (node (lf 1621357445551554600) (lf 1044923634303172630) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506497) (lf 747682203089190932) (lf 3506497) (lf 3506497))) (node (node (lf 8560118009301034107016) (lf 1135039055815114819) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432081) (lf 8043618184630142189620) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 17248878696) (lf 139104933028021) (lf 139104933028021)) (node (lf 3228023) (lf 9076536759274302636058) (lf 3228023) (lf 3228023)))) (node (node (node (lf 43433863536651) (lf 1134990677302861848) (lf 8560199086184591867974) (lf 43433863536651)) (node (lf 12416639145) (lf 9298086838244058185752) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 9372081009808703979598) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975708) (lf 137448081276936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 50029859676187) (lf 1116985074618007587) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 8043564129339985739806) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 1107974028415385612) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 1044913185855012878) (lf 3326231) (lf 3326231))) (node (node (lf 1315079681179164706) (lf 927851479636181027) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 119860593524939) (lf 8855401018067335692328) (lf 119860593524939) (lf 119860593524939)) (node (lf 9150666052579047833768) (lf 1044923634571608090) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342667) (lf 16509747220) (lf 3342667) (lf 3342667))) (node (node (lf 1433647) (lf 6198817656675055681552) (lf 1433647) (lf 1433647)) (node (lf 133055269994707) (lf 8855364996966898057270) (lf 133055269994707) (lf 133055269994707)) (node (lf 69826975031351) (lf 945866983227408458) (lf 69826975031351) (lf 69826975031351)) (node (lf 3375485) (lf 7748524308352129875994) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p31488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16145ca869b062a0c2c31987ed0d8e1bb48c68cd322ea33545108537043617d42f591810a6607f40c18578a31b1a943548c19180e118c3538c1b0b861a6c31987f10d921d043f686c70dda1aac60b858317f216145ca8315061646248c081fd06460dac0bc8e17037a17d40c18b5aa30301240318a2102d646028c5c27904f62d6c01c8a74a313086410d8b5b006e28828c3c429181d461635286ab182e1a9c60d83212307160c5fc518187a202a28bfcac100ca04f28bec7eb22f7200c4005179a2ea288400f917781ee29d28bac525062e0c5403180b6a2e717146f151718d4e1a9460d86a91832301c2e18de2a2df1fdc3d6516d8a420c5c18880f3001203da8b5c51b062e0c2c09e516986160c0c06382a0a2c316f48b05167863a01141bb5165873a37f235cc3f1000a1e1c3e986b88da31fdc3685163a1c606628b0c6a70d4a198c25580c68e7b1cf4881d1030675457e1198180a2bb1a9427d8528a2b708940c181d4a2b31174350827105ae17f417c8631226e1d6a8abc513077d4556181851302bd454e0b78138a2a3142c347880b0f3d45360b784cd2299453e2da8534a29b13bc294513d87aa13bc8a2913d0a520df423a83308b5f1aac1f085aea297144c28a8318a29316e413151478d5616ba8a2c4c709920cc28a1c37d07711d663ac82f8a28316942cf513d87aa44f42944b1b87fa0ffc2de84b495f72c6c03c807715f52c6e58d8075176d4476311911d0c4216ec1a3844ca27f16cc310513d86b60ee2311c6230a66189a89dc6cd0f5544e60cd825ea26f1b1c3f6513582de135c032813a8f4f1b2c3d3850a90172034405470f8e1e1be63fc86f8a267077400c836c8e231f8438851318a720cba897c5750c9144b60b8911f0a420c623a4c7ef0e9144ae2dc8534a253060c160823ca24f151c29a40ef82e203ba892c4d50d0d448e0b68171149542de37f90b70a5944861918534a23f05c407a511d8a96152400d511b8e6e44663f086e68e9f20343a746558b26195288bc7850ff71f843fd511586ba0d3a889c1f900cd1e4e29f85348857142c215879f101a1e4a3e1c7f70f851abe35787c30b15444687181948b63418c83385b120c9443e39c86fb8fa61bea5b2c6ab0d4e1a945ed8bd70b062ef25b1c525062e0c5403180b296bb1aac3548b6516ba154c5b150db8b76436a3b6c79d0ed9443602390ca8d871cf41f886c30f15442e86a873298271aac3548c12a2130dec8628338a20f1b0c39e51058e7a0cf4881c6c30edd440618f8baea1ff050408880870e1e1b963fc86e4a1fb0c6c1cf90caa15f0c6c0bb86ab0d5215dc2bc835103560ce40ca8d3f8eda1e7439d4c978d72001260ac6ab0d52155c2ac8c1498230c7c6084c138aae15646454c1188462ebe19e83f1157f1d9c3fc87828ef31f843bc40c78d4e1a9406386670cc616d42dc85bd157d1ab63568004957f376c18f817721e22afc6f1831f0d521a946f38c11175e0fc42fe85ff192d304618f8177070a0e6c29687af0d661f3c60885ff084616846e7820107623452608c31f180a0fb255fc31f0606064c18882611bce2afc1f68de3180b102c69f4baf9bae12246bb4abf8616064c28d8317175e0e0c1c283910276301455f8d76980b1aa43528c110bf2304a55fc6ab0d520c5418183e9180a17e460a8abf0b2a03fc5d68b0f012e083a602c6a50a42146c20e8c06975f1aac35386a5215e439c2fc8c17180a306c2cb8baf03c243d62c28b94a15f149428983b7169f004c1de47318d861cc2063d0af169e031c6ed831f090205dc29a85b91bce14b43d986bb0f0e0fc421184271b9e005c6a94b4fa15e376c240819302ee1aac353831506220c2c2a0853d0a72075c6ca823d1bc6377c2d281b3169e43d45c350c387220cc21f7c31f07dd031e8578481018e05dc6ed8de3063e34fc20590f2a15700fc860470d86220c2c11f40c7a15e1204063410f800a430c0c040c78a5e14cc35386a90bda08c42f584050d4a19941858d771bb60a441888d3f047642ac0ff81e503f233bc01f8125021e031c38686f58fee1bd2855c52f0a661a9c35485eb080a35dc18f83ef0f0e1aec35c87830d661cd429781772156065487dc1ab031943e601f8125021d43de2cc859517fd43860bb90e08f131e743c450f1a1e214b287ac31f0b9243ce29683ef21e31ecc877c7d30f0d43b63b386b321d71ebc29650e9841e07a2873c6ab0d521a9460c8c150b263002872c59317f5438e29687350ff21eba870c201033142be25390aea1bf0e746fc50af9bae0c742408177217635dc6eb8047063a42bc1bd83a121bb004c68a50db8d521a9418883030c3e1884221825ea1b3049406350d78f6614b286ac7f70e4d434e11d85ec8db31fdc36c50d1863a1ada35ac7e10d69433e2ff8bd8a19b17f463e50cba1760dea3bec79d0ef91ade1bc87790d6e432635a8004a17742ec3bc50c7867a431685e877697a31aa4352843f0c3d1afe29687b50d7b1afc35e8004979f0c7435586a5179e2f442c9837aa1871c9c3fb86aca183049402f50bf867a1d9c35986b18d62001285ec7f90ecd42ee35b90b98f6214b25d3c6a90d4e2e9c5e185c5178942de36187b6a16b1f843d850b38ff21cd2858c31b063a37b2857cd771bae373c18e8047073a0dea856c177033142ae0fc8cef007e00121f5c31f07d5) (ReplayFast.packedGroup 6 0x29ea87ac6ab0d4a148428983110606114c1338c8d019e053a869c6ab0d4a149418b8315069600341a38c79016a313451c802100ee32aa6cac6a50d56149418a8317016a28e428983c7079631e401a839107711d2e406874a99b70c5c188852101e5328e259864b0cf1318e2128c8c98c31ea43844b998aae2e625fcc2b702652e9635586a5174a154c5fc4ba58d561a945d28c4c98bb142c052879b0f49315e2928317062a02340594c558e0a1fbc3d1479b8d921bba06cc5210a260c5c188830301b2447c00381608d9b1b343cd41538e3e054a61ec39d18f93066406871e982f1aac35386a5168a160c5a147dd8ff21f7256dc1751b2928b635586a70d4a28b456d8c9c97f315645c44be18a7e063a5d2c55516d92e660118cd2972b1aa435386a5193e17f46484adb8b0e2e92516c6ab0d4a28b2560c31506220c2c181800b002a44b253dc6ab0d5215fc3528c9b150e2e246268559004a334a516c5830b122e8201acbe11732170435d804915b6154401a86a90d4a31843558c5d0d3614942898315062245b453d816908d618cc3f686c70dda2fe45608a2d04360f4405480a5003a01bc0ea8019033a0efc5ca4bf995b62e6429b80350d561a9c18586a9062215e429990d297eb0a840f44be1806a1a943548c6106220c2c13a823b17c12b062928317062a0c440168ac103a92f76319874710061faa5ccc6a50d4e318c01a86a918c20c44185823d22e62f825b8c311061608ea5b2c36b0659071e35586a90a8e071c2bc4b5b8d9a1bca35dc315006a1a943538c630d56317418581fd0d752b6e35486a518c21aac62e8adb16e215546ef4adb806a267618a83111337077c00581d6806b1a943538c630d56317435d81f900690cde8768336806b1a943558c5d0b4a00d211ac5250a420c5418880332265080e00c81dc806b08d41018ddf0d661a943548c610d4e318c35585250a42146c18b831506222dc42bf80350b86315c20e836b016e03dc5168a7b003e32ec8b0866f19b51fc635386a51b5a19bc6f487b38cca1e1e14f80c6806b377c35586a90d4a31845b882790afe1acc0bc80348407377c35986a502f21aa463086ab0b8208d45b8857f04f200d635286a718c60c2c28d8317027a2b6c15b81670a420c4401a8a2d040600745ad42038d561a9462e83d104321a6c18a8303037a1cfc36386ed0eb6029c17c806f0406083c5b240358d561a9462e82190d52318434d8525062e0c5405b801d006a06f453d874108d61b243f88632846b1a9411a8be10d4e318c3558c5d03061aee2c28b988d6714ec35586a90a8e070c2bc42358d521a9435382311bbe14ec4cd899d0d560c4418182350bda14cc2d985b70af2070c130814f0a5a08c435386a90bde1a944ce8c610f661aec3c384051bce2f746ed42358d4a1a9c63186a918c209d415885c50462377c29d81791336267434d82350e8e1b143f5863308ce30f4296818f0ad21ebc35987670e6a1aa43528c610d4e318c2e28ca30562377c29d899b133a1aac62e8525062e0c542bc8577035607440e18351016e36fc5168195032e086c8ac833b06ba37d25eec5fd07d91eb63d6852c96b7007c5ad4bbd8e2e200c3814b95977a01e462a4b5b81ee29ea560c01101691606188830b048915fe2c0852f0afd1dc63f885f58fae1dc22f7c5f50a6217ba510c3150622001c0ee414f8d561a9c3528c1b182e053c87a474382f209120a7c6a50d56305c3538c1b029e460a0c3c6ab0d52061c0c18580829f1a943548c1922da29d413d8169172a2fd423386ab182e0f348b88743009201940318ac11442086c8c086eb0dda1bbc36286c70d921c5c382875d0f4a053c0754743a2e21a943548c190d4e306c5fc85c517ba45b453a827b0d56305c5ca8bf50aa6119c1e68315061607f40bc818306ae2d6c3b98219037a1b343a14bf98d4a1aa460c916d14ea09ec3558c17172a2fd42a98467079a1a9c60d869b0c66160c3f88bf90d921dc41ab91718d4a45b453a8b9517ea00740109175144133560e8818c980f00240794b958d4a1aac60b86a71836460c35286ab182e301c5ad8cd5003a1a9c60d8521062e0c442c29179172945ae2db8534980f1a943558c170d4e306c2c28b9522ee335400e86a918321a6c290851b062e0c441858321180e170c23184bd22d6154431987eb0d8a1e3420880f714ea02ec8bf516b8d4e1a9460d8321180e1aa460c85c306461aac60b8cd5003a16145ca83150622077c0c185f50b4a385a66ac6a50d5230643558c170d4e306c18a8311230a15442aa8b5b22d6077c2c285830a822e545fc818306422f742fa85c519a945ae35286ab182e1a9c60d91830d4a1aac60b86a9183246142aa8b5b006e288401c8a75231646248c683210646463c8b88b9500aa45ac56051718d4a1aac60b86a9183215545ad86a7062a0c2c0fe9171030617d28c7c6a70d4a306c3548c19180e170c3558c17062a0c2c67e85850bea2e540c181fca31b1a943558c1707a21aa460c846b02d21a9c60d804901521bac37686ef0d8a1b1c36487170e0a1d743d280eb029e2b0403290f4829f032435386a518361a6c28983170606131415b850b02620be40a780f902ba2c428c2d177230a46328bbc6a50d5230642908317062209ec8c59176a31b1a943548c19180e118c3538c1b0b861aac60b858317f2)) (q (ReplayFast.packedGroup 6 0x13a41908c830b86118c20880bb180e2a1a13ac6ab0d4a09d2274c4e9011233ba274c6a50d5600d40c386cb04eb015c0178a3883e3150419741878d4a1aac0c3827503e22fa405c84e884eb1b2c35586a50d52326c5d2857f001235820f8c6cb02f2130436287450d4a1aac0c18ba1000e1a9c35286ab193a0adc0448525062e0c540598a3900aa08540f841878d4a1aac3538c9d09821b143548c9b056e1d1c0bc827517d21bac0c38183174a3512375c6a70d4a1aac64e82b709821b1426286cb02ce1c5c09780f90a8206340e08d3b22d2079a13ac5c504ea08da365c6ab0d4a130436285031906149418a8317011202dc51c87170a420c4436580f7150e02e45f486eb064200d402b8a2d194e060c377c01f17111bae35286ab062e0c4429080f7150e02e45f48525062a022405b8a39189a29ec364818300aa2e82365c6a50d56149418a8317011202dc51c86a7193a13140b38bf900ae1aec1908c4d0d4a1aac2928315062e022405b8a390a420c4407b8caf00422a1a281c6a50d561e343538c9d098a1aa464d85c308c6104435586a50a420c5c18880bb0a051b2635286ab0a4a0c5418b8089016e28e42908311194e0084281c0f7150d130635386a50d5632740b380890d52326c2928317062a1c0c3f584c117d245b4543846b04f603ac074801d017602dc6418a39003e00845c48c4d0a06060c5d083210b1200d2281c69b062a0c44185824503be17042a8863289831a9435486ab19361c0c26084e9a2da2a1a260c27502ce11ac05c80e887971f5c3a042d783f2063215ac6a90d4a44fa0a9c6a90d4e105c2db85ea82731fbc38241138eb60be2051c2a11875022e29c857681131a94355916d150e028c0898013001e022c0468c790112355c1ce8d5903ca018c1c040898d4a1aac051916d150e044c0448b430022003c18883030e11044e35286a90d56326c2928513062e0c541888303016a0024005802f005a05845d2857f16861c246b040a38d4a1aac18a830314721b2c051801d000e0024006800b006631341e781130aa204e41078bd682731a94355851306060c5c0b08b430d52326c8b68a8704f611ac0b480490d36084403a80a91a121bb487a86c70bee1fb431841138d4a1aac51c86cb014600cc62683cf0016007418a831103ae05e435286ab22da2a1c0b480490d4e32740fc8ba1056a08540f880a90e8a200c37540a38d961a943558a3922da2a1c69980a3189a00840898cab198a1aac35285250a260efc1d28c7882271aac35483150622003c0088a211966075487a853b0a8615da051c6cb02261a943558a390d52326c8b68a8704f611ac0b486a7193a1a6c28d831706220c2c11a8551098201bc0078011014631e41e382d717ae02445a184e907960bdc10a8ba122b62fa42e280b90c662ba43f481390d9e03e40a943cb8d4a1aa43558c9b22da2a1c13d846b02d2012434d83110606029437686c90d8e0b641e542d78d4a1aa43558c9b22da2a1c13d846b02d2012434d83110606084405286ed0d921b1c16b83cb8fda053c31885f704cd028e260801100de1b2c11a85510d4a1aac8b68a871472044c3548c9b04f611ac0b480490d4e327434d8093012a2d0c5eb82db04221b2405280a30a060f2c071803502aa0c8438f8c830d9e170c3f486328d931a9435486ab193609ec23581690d4e327434d83110dda1bbc36386c90fda1d7431982f90b8a0ad45f4915b1741130635286ab22da2a1c51c86cb1a6614946ca91570d961a943558a390d52326c8b68a8708d605a402486a7193a1a6c63c917517ae01e41088d19014a0e8c1ce86ef1a3a1b241c887a5006a13042855175862a0c0c869c19d041d34ce35586a50d52144c18b831506220c0c00b8013003205840ee81d51686151429d90d30aee32341a180cd18f201dc68446cb8d4a1aac51c916d150e05a40248b89003e085c3658a7b17ba1b1c37680a901460f1c0378c79068636525eec217003e1a9435486ab193609ec23581690d36149429087050e7e1fb407580c917ba0db42a881bb0c62064c2fb90f497bb1aac3528513062e0c0c1a1801318f232ac0b0807716851b2e35286ab14722e2410b916d150e007c3548c9b04f611ac0b480490a260c5c1888303000e0024006800b02c22d0c36580a90dda1b1c38280eb0e13032c12f814e8d971a9435585250a260f1c1df8c7882271a943558a3902262f741e583c7079e00d463c8c4d068614942898391076d044e35286a90d56326c8b68a8704f611ac0b4869b062a0c441088217042a2f5c5c48ba1033a044c0768caf0e12002400686cb1a661fcc0fc90f503ae17dc2a8863097bb1a943558a390d52326c8b68a8704f611ac02486a7193a0c541889173003a008400f8c4d171208d42a8917503aa044c5d0806b17ba170c1908c8297bb1a9c35286ab193a0ad40bc86a9193645b4543827b08d6012434d86330fd61b143a281f08227007418883150d4a1aac00f8b8922ea07540bc8021189a08d42a886a9193609ec23586a7193a1a6c089915b17d217145ee8236a2eb1aac3528513062e0c0c0088015033a34140b08bd700ea2d0a089c6a70d4a1aac64e851b062e0c4418582b705620aac5748be9187604e48ad8113002206745a18d0500ea2f5a8b9c16901da02a48b8c7050fde1bb2899c5250a420c5418881dd06da) (ReplayFast.packedGroup 6 0xdb2379c20b03d11bc6009802e8ddf1aac354854501170d7404546cf8a921b3a375c27903791b3e2dd8bd08d930e4403446158de609d63b18772805f144c181802f001600342928315077e083c30a402f8d4e1a940178c51062e14942908513062a0c4418180b5147609d400c801701ea05845448b45004232ac03a820f17b509d604486a70d4a1aa464f802f18a2154c29285130d9234946f982751c060ee41cf8c7e8d93149418a802f0d561aa428983030afe0efc86986158d4e1a9463f86c9011109d635286a70a4a0c5418b80b5147602243548c9f005e31442a98d2519a6185404e8541065a0e4467d402f805e1a94353827518fd1b2e3d486f084eb1a9c35280890d52148428983150606165c5ed820f1582068c00a800b00322a2460d911d04e900be292851306860efa016c6ab0d520c5c2928315016a00bc016857e814b086c1e880a48d93165c5ed440f862e149418a840f016d1b1e2d9861e84eb114c13a46c58b6614dc35dc5430a69187629285130779185604486a70d4a149429083150622077c1b68b8d173231422c0c5b3046915a61af832c82a714f40a942758d4e1a945ca82751921140e3d4871a89d316cc29a4275819e35a211ac53d0a69024e0498ae515a20424552409381262c6407f8c36830f16d433240d98a9a083a051c3b10709024e08280fd1679022635586a50a360c5c1858089012604f4574409381121a943558525062e0c54188830b0606061c06480a3016e44b451c8a87012600d402b8ca701c6338a049c5250112024c28d83988147024c04485250a3609d40b386a70d4a1aac64e84c5056e007406c8c83046a028c09880890a4a0c5c18a80571472103e00380b284eb0e6435d40a38d4e1a943558c9d098a0adc00e80d9190608d430a8a870d52326c235827b014609d42e080b90e1a2fa213ac7170d8a1fac35286ab003a03646418615150e1a9c64e84c5056e08d43548c9b08d609ec05180b917d2024c044869b0a4a146c18a830b0c660e6401a8a2d03fa060c5d28cef0112024c28d8525073209d401a40a382ce028a11ac18701921aac35285210a260c5c188830301f205745a180ff0b02325206cc093030e032435386a50d56327415b84c50d52326c34d85210a36144c18b83110606170c23180d901f205745a180ff192a12d4258864b07ce19e440286c70f1e103c05d850281b31a9435486ab19361a9c64e818701920adc2628521062e0c44281846302ce09ec05d80a381da2ef4097409381b2028c35586a501263254254818701921aac35285210a260c5c1888303000e00340b0844d16863234066850281b31aac35280a3030e024c64a84a909d21aac35280a301f215a4641861d0d561a9405180f90ad2320c06c86a919360c54181830b0622061c064912d150e09ec2358525062e022405b8a390126325425484ad0d4e327415b84c502ce1a6c071801f025e2e2438b86c50fd608d42a886330c6217042fb85be8ad31a9435486ab19360c54181830b0622061c064912d150e11ac3538c9d056e13140b385c3017604bc38c86c70f1e104206cc6a50d560c54181830b0622061c064912d150e149418b8089016e28e40518093192a12a4290851309d2187400f8b89046a34cc2b4844d01b232340668b428c3b1a943558525062a0c5c04480b71472329c02b83210d7513a635286ab062a0c0c1858311019244b45438525062e022405b8a390a42144c6268a7b004234cc667844d18c63312049c4810125036628980c906060c5c0b086ab0d521a9429080d900260044543844d0c3e43d2049c513030e032418183170146048c08d816101260e121d3c3110606097c2a582628147061c06486ab0d4e1a94289831706220c0c0ae8b43074e325407f8615150e032c0a780a31b16452433140a38d4e1a943558c9d06160c0c325865101450e9e0c380c90d4a1aac29083170622140c35286ab074e13a464180bb1a6918560c380c919b51606274850381e62a1a274c6a50d560c0c289818701920c5c0ae8b430d4e32743548c9b0d36148428d846b04f603340658c8d029e0fcc22784b30bee187430a864b0a6a13042e28be90a822dc2260c2b7098a19e48be862e874f1a9435583030a26061c064831702ba2d0c0a08089062a0c4418584c1074e00d41c08c571472015c66f8007002244b465381d50dde2a1a1d3c36f0d561a941be83a718f113060c381410112130466f81251a09130606486ab0d4a0c54188830b0606001c0098011225a2a1c89980cd019643d429d8c8d029e150c30a8534874f1a9435583030a26061c064831702ba2d0c07d814502820224292831506220c2c26087ff1002201436786c50d8e1e043d083a7000e004405b912d03aa28e45438b8917ba29ea1d3c6a70d4a1aac64e84c502ce02244f189e10d52326c34d8525062e0c540598a39078e001428583a70d821174233910289831a9435580890d4e32743548c9b062a0c2c0fe8ba1098216045f485c51b3e07bc67e44c1856e131434d851b0a26170429e81531945061e27484c10d8a022435586a5030e339c00485030d92320c1908c4c830f1a94355808906160c540c381fd1742149418b805503de28e46a68009016d13a60c38089062a0c2c01a81fd1459061e0c386cb09821b143c686a70d4a1aac64e84c50d52326c29083170622))) (q (q (ReplayFast.packedGroup 6 0xd144028c4c945f0e9c0cc806f034a15341818315041e1aac352880517910e9e0d2854d062a151418883a70f0f00340ee43a7833201bc0d2854d06060c5410781e90a92151435283a715820d145178dbb1c3608045e3868b0f0e387a517cbcb0d561aa45178ae8874f0664037854d06060c5410785490a8a0c441a08349154a36ec70d820104c21dca0d2c5210a260e9c2a5844b033201bc29986a70d4a0c5c28d8c490cca198c14f84b122aa312c0d24a2f95fa28ec56841a58a2614940cc806f077e0e042a58547145e06940cf81e11736313c5bb83a50b262e546fc4a2f833201bc0f28bbf16c630ec5938075145d2d765ae8ae90b262d7a624c3a71892069c0f44c4f874a37ca5cccb9918e131261d3854b1892312e00a8b8a98930e9c0d3830b06060a842908513074e152c2258525033201bc1df81e5158230b41c0838516c6045c5df8c3b80f2020450343a7989206640378303062a083c1d385431876310c6258c4d9696377a625cc490a860e9c6218c3b033208040378303062a083c2898525077e1aac3548dbb179a2f2c5748afd1477165451d4afd8d561aa457e4c49833201bc1818315041e144c18882610a42112c6138c150402311e3b98de6984f01bc1818315041e144c29283bf0a42112c6e783a515812ca635586a916512de6256866296bf2d7435486a716f2193c5af8555184d2dfe6fe8b7f1c4d305660a8dc298870c54188800903b930ee2928521186f00241b64b9b8d561a9c6358c6f0b0a2e6a617cdf31c36108c7064bcd874a36c25dfc6ab0d4a2efc5e4cbc90b262f3260acdb1084636da552c6a9154a3052616c3a1074a37b2609c66f1be92dfe2118e12954b1aa45bf8c131549066668a80110331307e18d833898370df4196440f8d16103a60acb7f189215545b44c0d83021c9e296916f0e4d066686e8198970f0c0c188826116ae2e1a603c5a51a492fe6345814f15d236ec1278d6097ef053c8738de70bf243945ca4bf3829e2fc63458de697d316946ef4bdd8d561a9c044864d18ed066629986a70d4a06643328bdb853e031c6d64b7996f2155c6214bd78cde16944ef4b7d86360cf42cf8bb90ed11e662e18b7c891b123434787990f5220423d8c66f0a5a195c3fd87b097a30c6c88290ac97971aac35287ea977b1a9c3528c6f18e2193463447f18d4e1a943f88a2d185e19346164b8186362e0419e4bb98fc21f425dbcbb722ca38225dbce271c26362c7048bad89123042543c14f0b26302251dc55918e91fc635386a5150e30aa0cccd1503321fc400783a78d521a942908513074d1fc62a18a39144214cc6ef85a514761fc45c4c1531bc52d2e35586a90b4a2d2a5c3cb451bbd256e6ef840f8b4a02220cccd150d5614842898311060609846e7831b081e112c0078b57170e053c6048de712b61a2c2c985950332371a207c40f03fe373c181831104c2379c5c48b8d801e2d5a5c4c31b029e1a2c6e3817722c52e063b4868b0fc21f442d0440f86060c4413085330a4a1484289830b03ca07a4150800f08a62d5c5c08403076e045c04c840f00c62e342928513076e053c35590e721ee17e45c44b8d8d561a9c6068c090b062fda5c5cb87171a37e25c3cb8b170d2e9663e8bc31743165463a4ac18d561a945608bbe874f0e9c226862297332fec2fd8c6c972b1aac3548c8b0bf630225c6cdf1084e355a5c5c423085235725bfc6ab16fd2e265d490df1c0d2d5e5ab8dac96bb2ba435586a91476193c5ae8c390ab2307a51dc6ab0d521a9c51d4b879c2210946b44b7f96fe304c6234ae98d521a940448ba515d2155c6274b838cb2445c1f84b4b97a62d2c2ac8bb8970314cc254840296ef1aa43528089191e15545c14b71863642fa5b2c42316b343c41f84b458d561aa45a28c1517e215545f94b579bce093c6a94b458d561aa45ab8b590aa62d425a1d0e3032d2ca66048b550aaa302a580ce071bda1a942908513001e3564229842917992bf65ba8b770aa62d9a574c6a90d4a2e945c54ae58d1616823b9c6a90d4a1dca568c6ab0d522f0c5e08553176d2b06638859518d51dce3b98ac10bf617e45d54ac18d4a1aa43b9814f0bfa2f323e7c7f90f9d06668828198954b154c5c04a899c46054c7084a87990e193c64447b78f6e14b253dc5ff0cb128ee64c8b870ab2312a51cc5250a42001c1b64a2d8ca619440174a278a5e0cb250bc593142e01dc58048058b32165c044480182ee44423ffc6ab0d4a2cb4594859515f91fb64d9852c8fd72edc6228595187d1f5e57d8a268dcf050435ac087000a1ad4373470b82ce02ec13b80ec84eb03b41aa82750e151e3e2eb85e50a691e3611380b28f0313c434c4773975a433c5e54031806203d23a3c3e5045e02d23a2c2cb0d091d061e991428e7b0f6c26485288e4b1a9c14485df0c8904f60b7813c8d7716e435d471f8a722d9238dc50d0a220e62366c46f09ea0f5429440d9861a0bf406c449182ce138c07f80d102a212443668724898705ac02b84c302651c660b382b300aa04ca38bc2331ee91c3613d846b0e13142c62a80e88e0b11cc07947038b721992378c73d032d00be35286a7062e0c44017800f0a42001c07a8a8900221bc437785130606097c60d8d53019e324422684530a86436a378cddf0de21a9c35286a9193e022429285210aa615546288b8d0066) (ReplayFast.packedGroup 6 0x2c06290851308960c6c292829100220efc1c2848116022e0e3458e111a5a2cae1d28bae96030c6c3528c71074a2e0c6904a8781be370c345895a8f671484289844b0c96037c292851b076e12bc3d98a21171630bc007840f063638447038d2d073a121c0228b2b146343141bd4a218a4a144c1db8bbd185a20141ce8d1d1c0e082c3458b008f67146c289864b095e14842258c151b660e745de40df8d4e1a94510853101be28c43d98dfc946328c4016817714420c6c35485310d4a18841238a870c3d28c606f8a3122c237a2543c41f150d28d651a80c6974f0a7c0f44735818e2eda06fcdcf144214c401686a90d4a2f040c9831506061cd406f9169146212a45d34bc18c42187c20f8247063605dc543cbc1150e0cf25e0c31b02ee43b25d3c0df144214c41c18339864e100206fcdcf14420ce429886a90d4a00b430f86210326436c06f8b7a950f20148b1433982ee42c429687af0ff21d9c0c98303062209842928513076e0c5451d8a87067a0ce44ff8351001e386c1078d1504022b42543cc2d150d28ee181831104c22d5c5f94a31946228ea510cdcf144200b40c990db00662dec0078b77170f0e9468a4b7782ee14b43d787f916ee080468a4703818e0a7c35386a50e052a1e0078d14947319bc70b4a21950e2e9c0c985250a262f045df83bf144228e40078b8697832a1c8b08de90a4a144c1db8a87005a14d46e785b71bce1aa4352868b1bbe378c6eb862d18792e9e8b481931b9e0c0c18a873583d207fc107831b032605dc29687af0ff21cd45c690ac9463064c181831503fe083c007819316ae0c0c18882610a42144c2258b8b0d5628c2543c5210a26112c0c986ab062a0c4418182611b9e28ec0ff820f001e2d5c5c58a31950e28c251dc1930a42144c2258303062209846ef8a3b100a311a51dc1931b9e1484289844b174e0c4418a8ac11716003c68a80090402077451d4ba783260c0c18882610a42144c22586ab0a4a0e6c8ab800f16ae2e2c518814f0b2a30225cac5b90cc52dee01686a90d4a148428983110606097c226862696ef1aa435287670e6a0cf45e090ac874f148428985310a760e9a5b1c29f0ccd0e9e20183a708a52cb60168539215d2cae18d833906a6002466b4a358d4e1a9414f8a2f0ccd28ce2118dda94632d5c5c58bd08fff091c20f8bd08dd31e7437443a7862a0c440cc800903a9069e0ba8c0c834b10a419e4199805a1aac35485390af100ce18d831f1be100b601683110a9a069c18a85450f0d00b601681a1034d00b60d2819900de1494289831506060efc10781e9005a30b45e68bbf22d100b60cc806f06060c5410781e90a2614941df81a50a660c5c01983a70ffe00b40b0811701ba100a3ffc5431bcd00b618183110a8609840cc806f062a083c5ca86ab0d521a940168a35146617ec87b402d833201bc01643a786060c44019854304c206640378315041e07a42898525077e45a46d88dc306362ddc4ff90c6806706640378303062a083c0f481e50a2614941df81a7034a14cc29786a90d4e1a9418b831103ae077459581f9030602cc2f687ff22d22efc0198201178e2f1456883a68fff01bc1818315041e1aac6dd8dbf0ffe16945d3807514612c26584807714392cae0d3819900de0c5c289830318860582590c2011b8528d65968075146928ce595807514651b9e02186e693ff1aa435289ff219a053a4ffc5f90bfe30021d3cbc31b75069e1d385471bbe0e9c0d389fe95fb0e441c049ff874e2bf418b819900de06941d3854d0a2614941df8773185a2efc8aa83810d5607945a58b6300f202045058a030aae27fa57ec54d0a8e1494290800b06d90e9e0cc806f062a0c0c10783a6943f2c3c03b8a1e945718b43024a17964201dc51547738d562bf43b985590aaa30fa3b9c6ab0d5231d42ab8c40874f06940cc806f0d561aa4352831703ca1dcc5bd85450a92370c70d820116960d0451d83a11c0e0e045df8b6322aa285c1d34b7b8ee6066403785250a262dec5e48dc30a860efc5e68a3b1b752f265bd877303d206940cc806f0d561aa435386a50a4a144c8b09169077e2efc8588c2d178e28ec5e28bc30a8615fc6fc8e271c0e0d44326804522112f0e0cc8c2d216206948b086a90d4a153c6f98e1f1c061934022837b0eee1fe43b38735067a43845e0c41f048e188a3b9c1a516f62f042a28bc90ee62f0c1a29161169636ea5e4c5f706220c0c1304bc38a8a06943b9834508822d2c5fc8e1e97832dec2fb819900de1494289831106062f041df8bcd04c22e525e0cb7b0bee07a40d2819900de14942898311060609848b483bf172a30b45dfc4a907092e565d486a90d4a2f1c2fd8bc296f72dec6d64b77833214cc35386a506160c0c1508d730cc62ddc021848106f636ca5bdc20103312dde0d2853316bf1a9c3528b4d894e198a5a4c4a705412a9618d833d0c0a1dac3f1c7d30fc506060ba81808ffb1f4c3fe4a3b8d561aa45a48bc30aaa2f021d3c08917b215545a641a5834a153418a854506221e1c0cc806f034a15341818315041e07a45ed81a50a920c0c2a6831104c228ec0cc806f062a083c1d3841f0a8a311c35486a5100a08046dd8dc31b8e1a2c0448c7d0aaa2dea51dc34d034928be25680c6874f06942a683150a8a0c443c383a7033201bc0d2854d06060c541078545145e)) (q (ReplayFast.packedGroup 6 0xe0418a86b306160c0c5df82a11476079a07ac19906220c0c5d08199002a037c0cc86b315b60c6c2898525074e0efc01983170a420c0c2298161177a27fc7138d2d1c0e35a43f8804501ea120486540f5862e148418884030c4e14c406780d1038e03d452843a7802206666e780330a4a144c18a830b06061cd40cc83bf041e2efc5fa41998a42144c0cc83a7171a0c0c188826117ed0e9e181873500660c2c1d384a905421d9a1d3c5210a26066439a80330706037c01686ab0d520e9c1fe83210aed1d9e04a81e8866f0c6c19b47358a4a144c1db831b0066037c0168315060628cc1078d15185a37a439a87af083e0fe419e85350ece14ec3fc8adb21d51ebe2928513076e0c0c1888a3304c234546168b828e6b0c0c188826106361a9c3528735083e0cf43b387f90eee1ebc3f68e07164201145e38bcf0c9a2f123f6c6a50d161fb239ac02d080627fc2988dc3164242ba313c6a7029e300c3268bfc8333003c2294033805a1aa435285210a26066401985b90e0628c2019cdcf01be189c3598adb00661494289873515820efc1c2848116020e946908b651a592c0639a85130a4a2b041df83850902379c6088dda95831cd40cc80df0c4e00b410586f303ca2b043308ad18a7214d2560c6b3062a0c2c543c38314770e440fe473581be189c29085130896066401686ab0d521a9c35285250a360edc0088bbd0e6a12c414f866503d214c42bc819b1705288685e87288e6b189c0cc8011177a149428983b70d4e1a94333829f002a2a1a313cdcf03320c0c18882610a42144c22585250c4e1cd41df8385145e370c68883a513fd1cd6007862703320c0c18882610a42144c22586ab17162d5c0a78c090e6a12045178dc31b6e164c60847358d4e1a945ed86668c4f0664181864b0066037c01686ab0d521a9c35283151b5a05dc39a829f0cca07a4298820f0aee15e4007835103562e2c5ab86f0833306646e7433782ee1bc20ccc5250a2628840cc8011077e0cdc1c0801501be1acc01686ab0d521a942908513062a0c441858303089a187c31185310af244e41c881fd03c90cde01686a901be1aac51086a5033228ec12e86210a6215dc1a886b30c4e107c0088adb00662ef419b4a3b8a2628840cc801101be00b435586a90d4a14841888303089a187c31185310af244e42908513089a14941df8bbd1582376c2128d528333288406f8033147606640d58ad1074a20144008d1095a32ddc6d64a3b9442003c5bd4a2194762b4451080151bd2144c29283bf0a42112c5c58b01170e2eda510c0df0d662b6c5de8a2116fe38245e58d309443146c28984af0a42112c6258a2095a328ec06f8d15184e0e9460a8201165928ee0088a339bd2003c51d47b3852207ac0f340df9b9e037c3d986a90d4a00b42dd861f083e0c6c3538a330cc6436c24084a700222ef419e87670ff21ddc68a8dd7008a0dea519cddf0a26149406f87b30b7600b486d8011077e14d435486a50c3e107c310830b060628cc5df838105420c8c0f4819b16ba2e6c3b94a338a2614941df8bbd1bd20c6c68a8dd7008a0cf43b387f90eee2f0215ac5a513b9037e3d980df005a1aa435285210a260ad42dc8a318c42187c226825d1b590ad63d9802d0a42144c5688a331462107c226825d056a37a42898525077e2d341c284810636376c5958d14969b144c29283bf0a3612bc5de86a71bb6378c6eb84870cde31ca518c7b314661a94354862304ba144c2928ad1077e0c6c5a68385090228c47098d6d1a6210945954a318f661aa4352862304ba2e1c5184b4d8d4a1aa4311825d177a2d325ccc487175d2d366f48a3186361a9c3528ddb1aa610945d7833d0ece1fe43d7852d139219344e647b38d4e1a945188b990f6616f45a647b38f6637a25e1c3a518212e665688b87173228cc28985210896379c188830313fe2e8600a826297370e946984b998a2614941df8ad1802228ce06f8dac94631ecc06f802d0d4e1a9429285210a260edc6d68a3100222ef46f485bd0a6a198c2558de7146600542294a338a36144c58d83251bbe27fc35586a90ee62f0c0cd8ac115a217e45d04a3181be1ecc6d685250a260edc290844b00222ef45188a33053e07a40d18b8393fe379a519cde70f66149428983b701be36b40088bbd14621a94353851b0962199c290844b14662b040f08b9a950f144c28d84b10a42112c188830304c62e2c4ff8c691c22381c2448d8694631484289844b0d561aa47138e1f16fe27fc6368ac118d615540cd8b7293ff27fc35486a517311ece292851306160c0c32587b317062a1c51882a103d2079c10583bf070a0e0401685250a420c54185839103fa1504005853506da0fdc0f84bc38d521a940448c7d0aa631125c1c0df0f66149428983b7170614840088bbd1786114c5e48dde979701145b84bc381be1ecc2928513076e2e0c0088bbd002a2f0a5e4cbf10d521a942928521011231f42a98c3718892f0e3f883110606098c4ff8de697830dec2d28bdc8fe31a94638868b1c0e34b402287f0977b30b41ce8d1c976f1a9c3528c6f1846193c6384b838d521a946dd8dc31b661a2c1ce8c7d0c5a054c6df4a318a4a144c5df8011077d1fc618d8bbd067a120451847b3950e312c54387b30a42144c225831b0a4a2c043f881e90902082c1df8b830d4a022463883a5180d) (ReplayFast.packedGroup 6 0x2a1600980328d8f022401686ab0d521a9464285f90d8e0fbc54447158a36192c28984af07ce022401686a90d4a0fdc682861f0d162a22098c0890d561aa4292851b0a26324c61c8c5b096a045408b839901f22b9c59f8049065e0b7c27581311a0a1c548b68c8b18322a1406681509a8b1a9c35585a513ba277c1a887ad0f861ea42c54a3780b228da69dc68b0c012e966718ba49a6b301c2c84d338366065268ec23302fd34663b48c1e8e4f1c9c3d78d449a0b146c28983f3095d33f60d9817d2216065267dc195220e1f0267bc31f063a38040a98e0496572cac19e4b8397060e125afc5bd16bd33d60a0808699df04f408d4ce78eda307a671c3150606004c66fc019041d2f4e10081948ebf45ec3af4ba597a61aac35486a51749336e88390ac99a7121c1f84bd58b262f5263ec31f18f92c360bb90b894e329c40668b0c901b00f440647e1807a1f82667ce110d16384a662c7292166065a65dd0eb0f5615825ecc6d70edd2f4e40286ab0d521a945e9859317b12d2e5a588050ee532be6578cd3036632ea657c1b1036e36ea653c2830c8d328e26982bd0275327e26384b4993b088c2d64c9b85de057a64cc039051603da64ac47508da0d3a648c53d0832323e1ad832e991b1694603858e99130d442bd4c8789ea1152641c39d06ed31fe6b08d5f063131f62138b2098f311cc07b4c758cf245ec3ac4c73849e065a638c4ab17f131be0f590fa98db0c1c186823e989710a46254c6b8582087418c4c6999ee33d418c4c638c5a173262bc541188a08b419683dd228d315623c80f298a308a42d64c4f8c0a1ce63f18738989b19dc25c86269793109c5e44c4b849e181a624c4230675311e14281dc988b15042d7822d04520632621c1cf17c308e45f04c4187be1e3261fc62b0bd530f61bb85870b3d30ee2de840107fe10bc24f4c378cd6198c15f8686985f0b1434347c785061912134c39f0f8d099613482fd04c91f1e3e38c1e985b07fc8564c278a720d741964c238a7a105c1984c15849e3c02609c481083e2fe22fac28d0c890d5e1ab85f50f41127e24a849f0a513036334868705f61a62603c7c30f59300e86a8bc097fb105c1ff4bf98b7a100a5fbc76d176d2fd63b6833c97e70f742d64bf187ae16b25eec5a50abd2f6e20583ec979f16d429b8534979b0dac8984bcb866210141f74bc9849e035a5e3c35f065d2f060d8817c977b0f4c1964bb7873a0cf25d7c24f21592e8687783f097371c8c17c4b99a18a0dea5c6c40506612e2e29c9131065a11b42678528970f11c43224b8389020fc25bfc62b0aed2dee3a8875896ef0d44202832e96cb06c44004b5d86a60cea5a6c62d0b9d1f463e8852c965b0e7c1bb90c506792cae55f83ec9643038c06a86fb192d2c0611c81bf17c12b062a0819094770f7c05a4a3389b20b2c09e4a31872e0cc2406c09d00b9200e1cf8b708ff3405c3868f1c8fef06dc0be47f18ef20dea3f7c7890e5d1fb616486868fc3027486486dd00b91f6e2da82348fb31f7430247d38a820cc23e8c78907d91f1e1bb87bb86a21ea61c3832c8f2716d43c9479d87120dda3a9c7530a151d8e3be837a8e1b0e7c19e46c3863e1b0a13ac46904e9130634f84c0897705a4386449189761242385c4650e1500c614580308eab1aa489746338d4218ca318c6a10c6104c60b38130825f059c097413382ce04ca347c69d0d1d18be350862e82fb05d40be433b86360cea0bfc17502fd02a60b580a881db05a407640e982d203a2075c16901d519e634f867886ef0c741bb4379863a0de21bac31d06e90dce18e837286f70c741bd47538ec61d4a38ec7630e391c8e3d48722800b1d5400246ff8eaa1bfa37bc7550ded1b8e3aa86e28daf1d5436b46fd8f3a1bf2370c79d0dc11b563ce86d48f2b1fbc3ca474d8fde1d323a8c8030ea11e5e40687968f731f4c3ed47138fa61c4a3dac7e10f8d1b763f086dc8f571fe43dd46d38ff21b4a3d2c7f70fb11e8e3fb87b88a5b1ed4296450b8f56142a3d0c7a50a151e7e3d1850a8ebf1e84285475d8f3e142a17cc75f05f11b063ae82f8800b1b04002448d8d3e138432684b909190fb618f83ec87e30c7c1f8415182ca0542053c16b014d065e0bb8196832b05dc0ca433d86360cf20aac16502a91d0627787408f031a943c047458d4e1d123c6c1730f191c160b88704814b05ac05247af82ea457a3b3c28522b51d8635391248eb70a1489440b782e602da058c173016102be0b980ae816b05cc05a40b382e602ca09bc16f026d04ee0b7813a82c305b40b0415d82da05722d6c6ab0b5916ae35585aa8b531aac2d440f782e203da078c17101e103ce0b880f28d0f1a9c34346498d52192234cc6a50d31191e35486468c8b1aa432246438d52190a320c6a90c81056e0b6815a82bf05b40af46978d4a1a5a34ac6a50d291a4e35286928d231a9434846858d4e1a12341c6a70d051a0635386808cff1a9c33f474782e61d1a3abc2c7226906ee0dd873f85f21d6c39ac7ef0e7d189e17c850b22761d821e0c75705f10eee17c87630ec10e9e18d8423173103d629690b50fa1037e1e08511077500ce07a802d006616ec56880de862f08041d286e681eb00cc06f802d01ea071e2de8ad08333011487e40f5806603d46fe8df90d1600bc0a98c1281eb037c0cc80f50066144c29283a7077e)))) (q (q (q (ReplayFast.packedGroup 6 0x1afa0a9c03502a5053e0bb8b42826306d40ca40c78066053c01a802d0d561aa400c8017018e1e641a583470aee1c546dd40c7829e00640098d110a4a0c5400680b50a260c0c00b8161006a00b435586a90622099c6e182b506960d1c2bb82031b76031c0988ae9168a17ec50b42b5829e00646e183110606005c13380131a22375c30e83a113fd053e0a786ef0065053e01981931bae14942908513062a0c441818017001a004c88f8161016a077435c835106860d1c3cc8267029e0ad46848cab1a5a06d4127830b95d62d540668a5a856b0c4418181930f32099c15a8b29061606d466b824f19650c2e5778b7300ee284215ac3110606064c1338521223e0c74354830b0d9e32cc6b481b50bfa0ad2367c24f01a2033c66b81b514950c2e35586a907422ffc5a985551801053e188830303261e64133851302c21aa418a830b1a4a31fc70d89ff049e053c58485f9143d1ae60098017032605dc6eb831d0ee61b3c3cc841f132e34947068703008a387c24386b8932f064c00b87730f320d2c38ac315062200340ee87148ee70c541888193001a077400980171bae0c0c133877316ae2d123b9c177063a0c54188830b0606349463f8e1b049e1dca402c351183d1e6635486a506220c0c12f86228e4f30d407e8ae28d37010c67a46158dca021201ac5390069169e30a835482cb43540bf40358a82267451c81650b0e16942a08035063a14e46cd81750a7a1c9c70b40359472169401a85a682cb28e42d2803502ca169e29c8e0282cb20140178a390b2a16942d387990066150401a8531005a1aa435386a50d361494289831d150a0c8c6298bbb16de317c4cb83bd067e025c13c861f18b22c942fc845d09ce059416f8da30c621fa43fa880b07761a3c0f68a2c950b1aac354857f17d228e629280350a261a9c35588050f3231dc54283bc900b201401a8dd6900b14f46f1854100661e6429c8805006a1aac29285130cde28e46d2800d0032004c65783bd16e92b9e023837a94731a9435385310cc61204332831d053e2b6c8868d76900b14f429c87990a8200d429886a70d4a16942c18d9b1c06385c0ba831d0cde387c331848121760dca3ccc03314720e8429c87990b4a004c69247998066004c402853d0a7228e41d0839b0066150435586a91a1a34946948715064a0d7c3cc8caa900b20141cd8ae700651e7e89b879e947320141cd803314722b9e6718ae696331ed42c64a39806a15046cb839b00661aac35485390a7a380c70285a50e2a0c941af8ccb0f3306dc3cc8b848e2b338c5a540f581ea2b9215ac8ff1975022618f90f2806b00d415a81eb0e2a1aac353831f1472169404489dd21721ed43fd858b15ef0e1c32bc1e707060a44240865681131c5451c85a501121a2c3378af70a7a388a57bc5a501121934298802d0d521a9430f841f17422bda573c02f0d561a9c5ea8bc4945f07fc0f242b58e2a28bc15a8035806a376a15ac2b516321c5418f86ab0d4e2cf432685910f6a2b9c4ee90b8967b14c401686a50d52187c20f83f10f0a43bc3da8af70b212c6638a8531005a1a9435482b50c3e107c1c3838309020fc43c290ef0f6a2bdc573858c95ef0c7c3378de30a7e2b6c86b4ae78b4a28e629c8dde856b1c5401a864b056a28e4667831f0d1614f4711866f0a721aac3538e1b0b4a16344ee8c06947302242c1802e856b0ad43458a2f8a7214f451742b59c220c7c15a8e230a7e368c0ba8a2c856b0c7c33785390d561a9c70d82b5145928be044802f0b4a28e2516c7ad191a1f0c70d85910a6e19bc71147158d4a1a9c29887150cc637a238ac0350a36144c38a84b3145e00cc00c8dac8e2b1c546f4470f8282010c088870f01ad1ea60bb8773a1c6438238ac5310d4e1a945bc46b5884e2d6219cc31b0d7d00d63b9871516be1aac3548513060600cc36783b102c22b9c19c86b51ada389c6c58141006a1ea446b88d9167e17ec2fc90b701ad1ea62d286ef1c3d00d65af80330d9e1dcc1d88ae70e2a1ad46b683391b160504289830302c21a94044802f182e161401a8af706fa1d5c3d480928d6b1dcc01983b106722d7c3678ae70e2a144c18181610d4a1ad43458089005e160c337853d006a35946c1837d02822cf451687a916311ad63b9803307620ce45af86cf15ce1c54289830302c20e6c35586a71ad2361c02181410a7a388c337802f11be2d0447085950d692d3e374808686730ce43dd4ae79a6234b43458089005e16943378d250a6e34a2544c04321fd1eee2548382867314c43b9837d06711ea6185830305411dce5af830b06062efc15083150616150457e81fd03cd1c5600b80328ce32dac5b68595168d031e01980c70a4a144c5a78ba482a700b429a41318aa2080c3b940c78d8e054c24080c7026237a2063c02d0d4e1a9429a86670b6a16e414f8671018e370a363c019006519c63168de284070c54188820282a70d443d481311bd2375c18e855306a2054c86890d7008a43bc3384203801a080a338c32f080a0fbc544802d07d716f429a415386220c2c0008379065e1dd43bd84050f8643bc2c783ef03d62b6c6ed819102a608fa098c3510c9616940448d450c9e193433886730cde1eec09886ab065e1c544e883eb1c0a43440228a851a510fae67b86ab13a2435c877840502a61b1c20f83eb1c0243440228a899a42) (ReplayFast.packedGroup 6 0x405c1238177201e2a1406689a1067a1dac3f181b903fe01d441f83d912de27042ca89cd0c0e0bb481082570066089c0f241b982ea2d6480b833d0ed2446406d8f1d1b26363c0bb900f150a00044958085040a08240cd803311f209f45be821902a2251c15682a5123207844b940db82ea2d6480b8f1d048e05dc8078a850002107c5c2833d0ed21dac88c8bb90df61f8c30d8b8903fe0814104819b010e02145be85a1043613ac16f82591fae036c06480d503720a5c14f80332046095c5b741b982ea3f5c20f895702ee403c54281b90066095c810868b20461e143338b6309b204720dcc1751b26363c151830504c618440a888ef11fe0a4c13d8b7a82a305d40bb801f04ee1cfc0dc40db82ea3f5c6c98d8f02ee403c5428fa702a2095406d87210e4600cc3a882a3052e0a4c17c88ef04ee219a12cc00102ea3c745ac9017083e2e1419e876922322e240ff808704b205047d34b8b81c63d9a5c4c17516b2405c20f8b85067a1dac3f1861b171213d487780df077e07a41e981e505c20e0c15d848107e2406c2548b48971305d478e895702ee403c4648929136601d441c8595134e002c3a3461b883e091c0ba86890c36181c8104b8582ea2d6480b8aa5874a3c7212cc41f02ea2d6480b824702ee403c12e902104b22a941cd833d0ed61f8c3038b7916812a960ba901702ea3c744ab83a5067a24a4464876b00ea1f8c41c86070b2a269c1f2c3e512df08bc2d6425982ea05dc807825d2042095412c841f16b2405c78e82471b26363c542800103fe08140cd803305460e9419e8b7d154a1da488c8bb9010e021457281470436408c14c8b7912de23cc14a827916f52de606f84f5077e147c1e986a508952dd6345860696e711bc12047f187420dea3c2c48102ea000425684ab2032406c1f8878507421fc25b7c68b20412d8e14f86670cd6079c2da87ec91a705044694b5f8532079a5acc17502ee2d5e00c900e96a7007c43b4115857a04548a94b4b871e0d6c01a4b43968607a24d2c4f902c1255e4ab89a502ea05dc80781a303d12d06345902292af255c4d28175168205dc80781e904122d2a4d2c17502ee403c5a082e516a62d2c4abc17502ee403c5a08f1d09fa13e427984ff070a40641d089b3134a26844ab85ff2042152c31485b90b76408c243901a96a705d45428177201e2d0478e813f00022d4c0ff81e116ae13f4279838520320e8404389130dca1ba43bb87d518792d5e10282e51936058414b825500652d4e0ba8b411e3a07945a9851109fa13cc27f838520320e844d989290b2a31444d34b5385ca05d40bb900f16822d2e00a8160968b07ec0f34b4383ca089415d8032968305d40bb8b3f8022403a59ec1c30a8e15f2594c2e103d12c960f981e4950b05dc0b781731b522a14889800b19da32fc592809d0022344a592c1771b52002c65f8d3d02e605c440a80e3002a3542591c33f07712c266b881251a712bde0a0809d10392bd60b9816f00ce05cc0b7831f0d9201a46e98387008a07e454290c90ef22a3256ccad915b7344c0b9816f008a374c01e86c919d92b660b9816d02de2b6c04c800f15b2004c1cd8d512226372c676803f008235d46e9811b090212a45798dd895b707840b9816d02de2b6c8898ced007e04646ba4af3884a440256cc1eb02e605b404c839b15b12b6e0f58d9102e605b456d839b002202646d481ff000e32fc574c1b1032a300c3994adb83d62b666c8830f0626003c0098007002235446e58cbf03aa36a40d88ad90e522f0256cc16d02e242f4859833d032e033c0688a4a951b0e848b34a8582ea364253ec17302da05c453e89f100ee294a523c223228d290e1f085a8947313e40ad4a358dfe1dba516c46d143f13d401a4a1785ca13cc08b815c92b70c748654755858e454a39ec0b704420792377c4710c8d142628285070a12193c16a8c748d9b0a343aa46c783d2079415d822703f91ace16486848d5711fc14780f68d53451c3428563179e1a1a353c3670af91a9625383828a53079417181e68a43132426784008a3701b40348227016900b60168c6a893f00b45c54319805a30ea121c02d093d0906016873c840700b43664153805a44f2063c02d229900d60168528806700b418c402f84860c14120402d818e00bc5af8ddb005e00b401a85350b72379c017802d006a14d42da8de3005a00d4063802f0a6a28d40198dad02a61bcc1d886610709054e0a98d77018e00bc51a8dad063e3454021851b1bbe1acc101451b980a031c017802d006a14d42da8b5f0d561aa4290851b0b4a18b420e8c8082a700bc06386a70d4a12b45b1402f805e0c7c3638de90066054c0638035005a1aac3548dad12b616cc6f1866f161a1ed43fd86ef0aee377c2d2858d0b1607ac57b46ef86a21bbc1af8cc28ddf0c7c3778ddf036a285a4adc0331bd2379c34586ef12b5285e35586a70b4a277435c4a118e4e2cea017c03302a600bc2dd8dda881f03fc567402f9bce37a4207868b005e19bc5c486ef1c1927fe01e86bc933b2ecc5da864d1761265e3f783ee8f33157c637858e8ee70e4438f46cf8c5a1b3a38ac1eb03c91c0e27582df22a11b3e2d289d88d7343ac3d58bdc8c3b2a6c0658a468a4b2a4c0668a428a272b6459180fd18410c56255811a86232a3457a810515e50c0e1f984b0856b0a7c0f3420395b6)) (q (ReplayFast.packedGroup 6 0x18ac2aa857f207903060bb8ec90712264c1b78799099e0e641ee800106ee020c2a0819101821764617486783ce07940c681910ec60ae443348ef880a1e623fcc2b90ff11e660bb8083000207c43e98351070e0ddc3bb8775217a1eac3e18c1f206e05dc1ae903d06a2020c2a085a50f31234e14f811e8bb310143bd90ef0eea1bd41188177082e17642f48f6d207643641f78fe30902121c821889b853e19a2300c17707420e743008f2690df079c0f2886785c61fe610f80328f9b135c09e478589a604f23b1c191050a06323a8c1cd03191d36000805d0dc7163c37187cc8e9707e416b828503211ba633790428ce7003c5fc840108da114a300c013206d094604181f70c02094232ccf331e1a38d477c8f2d06a6049444d461b9da60e9475046018a82020a2d0c1251ed915b63b287a317b914ae267803487830634160818e8527070c0c64253857e079a128c191038b0ae40f3414d87a60ef2060c913134e16144d740ad82ee410c3459040814316944f0409b84a61d340894083818205d40bb900f015a020c2a580a10032405c04d8293067a1d9436881a90356002c73280150c363e9a060c17502ee403c0088f1d0142006480b8001018240645968387001639941a88353065a14e480e40c182ea05dc807809b015a020c2a581a903ca030c11280c109022a1a060c0ad02ea05dc80780830a96026c0d481e5044a07a41488019202e0a4c050833d0ed21fec00a8fa70016004478e89572202406c2dd853501821884344865920462e9c25388d31fad0306146856d03bd028604d80ad02ea05dc80780830a9606a400c9017002a3e9c542841f084a406c2dd86290c4a0a340f482e71685026e0ba8177201e006480b80151f4e020c2a580ad000207fc10486e90136107c212901b0b7618a4201868909e21a5c24085a1094e1f543b19018813705d40bb900f0dd2082410281ff0016399400c9017002a3e9c04180111e3a17dc4ab8d931b1e2a14000833d0eca1da43b586f50f8644645dc86fb010a021c2d0809b014202740a0814d0d123b147eb81c5204614ac08d8121024604d40f08f67006601ac07180c104d60e1c06a82510e960f0433982ad0b2114ae19e87690ef205d4000848122020dec80d84a9203107160ba8177201e020c0088f1d0b720a7c3c2866a8107255c0ba8177201e14ac810808303fe082c78e86e9038a005400c8fa7202e06940a086010ed23f5c5dc8ae520460a7c3c281208e7f13ec34c472392c627142ff89e68e4316942fdc95f13c217ec4ec46e982ea05dc807820b1e3a0e9400c9016838b255c05688c102ea05dc807808304163c740ff90210002232404386e90faa168457285ff2046233c00c8b78810702b40ba8177201e020c0d481c52042255c54281e916861c84173829d1682238a041c17502ee403c810800b1cca00547d380111e3a006480b860105260cf43b586fb0ed244644ab800103421c8404180d3003e22e2390c175018607940f48177201e40840e280151f4e004478e8019202e1804149833d0ed22ee454281411fae2e9c14d90230d2600cc3458ae5044e01d442841c582ea40840bb900f0032405c3008293038918060ba8177201e10a40dc429382ea05dc8078019202e004455241c582ea05dc8078019202e0cf43b590ef038a406c14983ec838b05d40bb900f002a05d40bb900f0032405c19e81c50a8e40740058e6506a614cc300801107fe100427684530a3e11bc1df897e8c0305d47d3901d2042007420b8413203e19047b380f10c5a038c43d41c58eca1b440ba8177201e02b400c90170352005400581ab038a3e9c3008e648c372e2c015429382ea40840568177201e14ac00a801900163e9c80b8e65034a1d943688293035206ac0e28601a03a3d9c1a982a381c600aa149c17502ee403c81084050032405c29580151f4e06943b587e30eca1e8c0058e650a8e40741a982930c560a3c14486010ab616547b38923017a2172149c17502ee403c2a3901d0a6614bc7d39021052618b480f85f1050e3d9c0718873190e21ba149c9ab190e2712056c17502ee403c00880ac84b711f464c42598aea077a12ac4ef09ea100a056c17502ee403c05681b9802a3e9a06dc4a717f1030e0f482bb03c902b606d817516b2405c78e895702ee403c54280ad119e10a4810825b04ae030c019820503ca089c0fa800b103a3b1404e8e648193081411481e4818705d480b8f1d074a255c46481751e3a030c7eb80c905220a6415f82bb2046237c0dc864d11c6086627d8696837328bc54440c992ae05d40f381fb058e3b1444281251ecd030e4ab829704aa0462056c0c901b605d45ac90171e3a255c00081411fae06e405682fb060a0a5c13182192032030c1bd8481023a095616381e6818705d480b8f1d02823f5c0dc821920320a5c4ab87770eea42f437a87f9084a033480d85bb07fe0464202812301863d9a10cc175052e255c0f382c7023a12042548af3203506e60ba8aa4815b05d478e81411fae032406d8b59202e091c0bb900f150a00040dc8219084a10a480d90210b760ffc12d854b04ae100c26380330902128425484ab2032408c1bd877b0ffa02b4102885d08f2002c88f40ad950a07fc03a81e905221964344861f08ee00d406f886f107202b488f4219867a28d406a41b982ea3c740a680db16b2) (ReplayFast.packedGroup 6 0x1b7c2eb8ca30ca2315c32a82dd06420e2c01a84db090a1ba41be821304e209b435183d1042224dc49288bb12462234495885d1266117406880b9097509b64ee88ad10ee25244ec85fb066a09cc2604211842205ac1e8826d0b2a27aa136c45d04da0adc158889088bb131425c88a884e309c44c1846910e509b6351862704da16544b5427188be117443d426d84da09c44a64213908a209c417881910622134424883f0426059c15b855322b1121630d84850cb1195602e801901be1954374465180ba006428c84cf098e451c1c180df0ca21ba605689b28dbf17bc04f83308c87017404181f701921b7c0c281830c8614d437486470b661922374c4570105190e299854b0c8e190c28b84770d0a17ca36fc05d010603240d4854b08ae191a064c05d01062a1429d81c30a8e03242bc85a10db61b7c0f2829383e60a4a36fc1e101811b6e0f381e903ee07cc10480328cab1804242c45b09091946300845b106a21142c1884c8c033cb41ce8f2e8193020c02e8a85019214ec06081f7052607a410480330b4232741f08b3c8b43070c29d8289031d0a4e0fb8547038614ec0f081a905c2063c13e8032818314ec149405d81062a140bb80c1207201741c382dc816707e405944e987ae16a21f4c53b0d7509ae2cd8696824714fc27440b383ca079c2948122813f135404f408f8442023c05940ad815a24bc2cc89a6815b16542c9892880bb05dc060903901062a142a082dd07160e3c1c8826b078e07dc0f9805d070a1dec1f480ad0b370bc42adc2e703d102b60bb8083150a030481c83c703e60b741c58541072207dc1c2838f0ef60fa42d6855b03c20a7405689b313c2165c49d455b82ee030481c80830a822a1416e838b07220f1c0fb81f3070a0e3c3bd83e905d241040f482ef041a3c9c3c6855b015a26cc471807710a1156e0bb8083150a030481c83c703e60b741c585410b5a07dc1c784a3006a115c2fd85a5207a0d9c0f88577083214cc3b0866488af11ec23b81f085d30ba459443e982ee410476480c12072020c542803308ae063c11c827d051240fc3b087cd0f020fa43918fe3095a1ba44e485fd12cd115e0bb904101060a340e7827f207a451c3c0872080bb020c0bb8a85018240e41e381f703d60b74135904107223b241c7838b0a820df43ba805d08ae07a427282f10e7d1396333848f8cd616d4343445782ee020c0f981f7150a0a7414f80331fc61d5c1f4818f051a073c13f903d228e16944e089d90bfa257a1f4c17704fa0a247b68125112a22942fe88b0878f1504433405d82ee030481c8a8501060b741c7809f20860e6c13590410716017436d86df0dc242f487787cb0b2219bc81f83c703e20d4460f9037075e2d2a04fc6b304a61a1202ec00102ee030481c8a8501060b741c88ec900be01741c7838b0eea0df413590411b4e36ac1f4803522ba136c1d783b309fa02b481b8f2713d6238c4eb89cd0842027c26280ff08461d743cb848e87d305dc8218a850106030481c82dd071e0e2c3ba826b2082115c0f8840508320fa481f445782ee410c5428083018240e416e837d06ce40f462285a506690fa6337859113921f243dc85cb0bfa17e44b389eb09f60bb434a43c7880a05dc0609039150a020c16e838f0716105c20c903b006a0fb41d78423206d0cd64e889dd0c9a19444f0897709f60b9c34a42dd8c020e02135c17701062a1406090390a82219c0fc8ec903e607ac000838b071e16b41f4903d0b4a163c3a687c50f961eac3e786e100be09ac1c289a70ef60f1c4e084e505ba277422b90430cde40fc2d985350a9240dc19a89890ab60c8461f445782ee020c54280c12072150443381f91d9212b42d08fe285bb05dc04181f91d92030481c8da71b562a14359865b0c9612b4251865d13c23f8c01a8977025a04ac22b82d50ea60a52135c17701062a1406090390a82219c2d2838f071607e476481f303ee17dc6d38dab07360df43ba91410b3627040ff82dd0422139c0f486550d66192c5d3829d0d1e3f8c0198813025609ac1dd46558d1227440bb89dd0c9a2e5482143e982ee020c54280c12072150443381f3071616b41c781f703d61b142a1903f0ec214d489585bb208640ec337859113ba1f243dc87fd0caa0df43ba89d513920fa44dd85cb06422dfa32ac385135e120432a477b89da00d4237846d03e11dd610184f503e211b401a46018a821f4c1c1832d08ea13bc26383d5006917662768b7284a3094401945678b4a163a242c8270102207222dc07900ee22ea060c60101062a1406081f90a5207940f38541024707e416b874b0ff20642060c8ef02ee020c0008ec90a821e641c483770eea1dec36c87c321de030409181eb03221d8c2ec81c5047d048e1c481770002017c2c881230cda116c81f866f2086121481d8f6d024a3f8c25588d2890b05dc1f7848109123f8c5d3829f0cd2047433385b905de13f434c445b82ee105c7b6903b024a0fbc7f18481090e410c2da889a818300040bb8ec907120ddc3bd90ef0eea1e943e186d911de1e64041854106de369c6d589930642133c4bf83990786147c1ee80c103d6017c2c884c5056e159c2e0841720760fb41f7845b090e12143afc75f0cf1159e0bb8083207e19bc82188f31286063c2e289ab051a19243228567225523ce4d3808302ee08c40c185cf11e6))) (q (q (ReplayFast.packedGroup 6 0x400186c9228e01c466e85a5191a014402689fc80e301c403d85270626451c000800321722ee40b9816d0b4a450403e807314151ba60b6817118122ccc0658a808ce305b40b88c0f166a032c541407b80f619c419a84811bca354421383f10f120004001852c8ce301ec33886e90e43003c68946e995ea0cd236fc16d02e229440678b268ce30cd40b9816d090219c432c46c38a8a4452338c0110026001c04c81ff001e01fe361864306020c3c13383e70a461454225867107e21e0c85e90b30dbe370467f8d6700fe42b236fc17302e20cec36f8cb1004600944f846df82e62ebc6758cb900fe008c50e46c386020c3c13383e70a461454225817302de33c46fb8d551b5e109c12787208ce30f9c2918515089619c46fb8d551b5e109c36181948ce30c04187826702e6190c1f88783217a1be4859819519d6353c65c807f0676287401080d48c87108c2128d6680f71b142a18ad109020cd40b9816f0a3a14541f385b909661b2403d80130cb101ee03d80110cb101fe0b9816d02de05c4338407b9b9636a42dc86430cb101c60b9816d00f601fc0388a048cb333b401e8d128c870f9c291851502e605b40b78171013207fc0078119089a0a443218659084a0fc43c190b3215a19c630e804b0561196600080031ad61ec46b143358e460cd42a18ad10b7637622fdc5430b762b4219ac5fb0c0219c432c803d0dd2001c30086710bf6196401e86e900261b7c0b680110a4614541878527062605c40ee836d0ec20cd41be800f0e9a36d46668e0b089a356c0da8b6914ba0334576474d86260c3c0ee8527228e145418084a709521a5c6bf8d71196a06d43a647618ec212a46bf835319691b7e36f8dee866b05cc0b78335144a012c5694761999a0d4c70547539a7e307a338c5fb0c02145418783090a4e0c4c1808043007e337463480130022129c34b91470ce21d4a3abc03f19d633c467c8523061e05b40b78527062632940ee836d036a0d4c55480fb15d919c66758cf119f2148c18785270626001c04a8ca503ba0db40da83530ce11d4e6758cf119f2148c18785270626001c65281dd06da06d41a9874d96da2d9c2c98b6a8e4717ec3008515061e0c2418983010e46010c01f8cdd18d2004c00884a71a021a546758cf119fe148c28a830f06021a2c0078ce504ce114c12791868e4717ec3008659007a1ba400980111bb212a40078d711af236142918515061e05cc0b7830104ce114c6a4824f08521c8650e804b15751ba668f84a91a151b7e2548d788d9f05cc0b786c88cb30c3c1848313060231a42548ce88c0318046e9804119da19560b9816f00d1194665881b11a95190e0b9816f03c2019c676461b8b7614d2300c5fb0a4e14741cc45fb82de05cc56c80668baf19bc69a44c1861e0c4c4cd44858272044a22ec5370c6a15f222dc17302e206ac00f803b194911560b6817115da032c52e445182e605c45a88a6b003e286a19ac17302de013c02989f8811f0f640474303898e13b418142cd8232133409e42b1940e032c4f840eb84f611ac0759171014d0a0622a850f08a109c603a82db02a909b613f821f03360772128c27b0c5d068e27f816083430e44513418587620e02064c54b225502b6238864081431b440144083884a0fb202ec0830a82020c0648251150a017405086db034208140f385ab041607e400580af0032068c0c2818f050e02b20c2c185050e095e2a0818e834701740d081a300320054102820b001603242d581ff000238d473c8e731ca216941d28b7d12be167c0688b4f0fa902b62d2805d0342081410580830142079c0fc8251001602bc0ff80c900023b647998e7920ae027405683a5010a0d4488c8d1884a301740d08209040a020c54281bf04a1084e300821187420e9482941a1814207a20a8c4cb0d09028605081e101062a141e340a18192017404180a1061a06fc0f281f90022005400580af02a23ee476c8f3303420a1c140818f0a5e06a20d0ce79013a20540718f7a82a30c34057808300ba2c040df80c90b5606840d482830502095c0a841a1861a16ac057808300ba2c040df852f0a96063c144828702a305442d28185908a2d4c47d41519cfa1b3c73d40ad813a20544188025104102860f280c900ba020c54281f703e607e401982cd05c20a74172829b05ce006432180a10352004400a800b0a9602bc2d58185015a06841df850d0a1e13d4342813b223e0db40a841a1815a01740d4854b0016005400880190a32144428f83d50d0a04ec88f845302a3084c0b581a10d46086c0a8833500ea230445c88df110a233c2aa82b722b105460b5893711d2223442e82b702a10686497807511ad028602e81a10141061679987211e6d0286041805d03822a140fb81f30066006417382e503f2032400880af030a147c2879147077e0284056c0ad1192116c40e40ad815a209c0408838815b01d422d892881433ccc05680a0830b0174542808303ee07cc01982e1002a07e40e08011015e060c0c2829d05ca0a6c1738643059a447c108868104da09c419a845d0b8a213446f8967056221fa22ec8bf10c220ac158893c866b212446d896310f60ac603a80cb1e0109c673d8edb1e6a3eec57b8ff684db24dc49288bb1246217449980cb0b8a3eea108c05d0a6a005404181c1002202bc00c80c9150a17042d985b708a2) (ReplayFast.packedGroup 6 0x4cc154811302720be43658259163e0a9459b83bb0f222024184851d05a61a1c2e085e9165e12fc206410182c6067c07e81330552044c09c865301720404076440d81761042169c19f055203f404d816d02de1b0459d86790b8a16142e08b030eb60c42152c527062615cc8a3425980420f3c0768237824a02a2099c16d0d461a8459b80e7167104060b6819f01fa05cc50486530612149c28e831300422c7c08086a30d3e2cdc3548b3a8203067c0b680fd11aa2a14329817314120404002878b00422c7c05c82a902c605bc1dd811305f21e4409c850301d2130c289813306422cba099c4c3150a12fc38c81330fc2340c009840d1a8210941f8419f8ca60c3c0b9816d02c605bc184851d06262a744fd82d30c122b8c34385c1033e177c2ee8ab715ba0a9413980bd08ca32841538aab01ce2b7c10d811302721d240768237003a00840bc825915ad0a9e00f8217090a03b20cfc51d061205bc3048ae30d0a1a1c2da816d153a0b4c329852706262b84415914715be20c43fa82a7054a2ac455b85e70a6a067c55585551bb9067e18783130306075c0cf81e88feb05bc0b989fb043611ac13d86a10b8214540b1830107761fd4417483182de1824571851d0612123e24786848cd716d4335482b8a3a0c2434286870b6a19ac33ac51506021b1434c460982da05bc54e82d302e627ec32985270556182457086750aa220c4235827b0d3e05bc187816306120eec3fa86330b82171411f8ab68ceb09ec235882b0d3e05bc0b989fb02c6149c189914715be086c1dd82f90d96318433686750ccd1bde2dc86688ceb05bc1898527228e2b7c40487f502e627ec1e8846b04f61a7c455816d153a026c54281630cea19e428585c30b8a05240a287b7014a03a437b90d88ceb11ac28a83010cea20be12885f70d3120ae0b7816d0a2a149c189830110561a5404988390aa2451c417483982da05bc54e84eb0d3e05cc4fd8163106a2b7c10d83d10776189c3fa86750c6520d629383130b5920ae34f816f02e627ec0b185270bee20ac2a886310fea0eec418c21504362ac46288ade9057026c0b78527062620c2304c66d02de194c04d852706261824333882b1063451c70e882f8b4a2b7a415c09b02de05cc4fd816d153a209c66c8021003e2b5c2ba8aaa904f001c0048d2f028235aa304c66d0a46145418783010c121a5432285b50cd11826336816d02de2a74329809b02e21824307860d157a038406586691ad5026e28a83010c961a5c04d47a182da05bc58a80ff1599103e0b6816f081d1e7e0b6816f02e2291407f8a4c8f37029409280e88d8303f42628b3a8ca705b40b7817114aa03f452445718d4209ec235879f0c61039e29383130ae2451a04dc51d0612192c342816d02de024c3298827159230d426282b7162613ac16f817114ee05cc511869d0a2a058c29383130b5a30c42ca821b07a2164c4ce8c2501360edc1de806f0d821e843ae86270f36306405380e702a91b0622f846918560cfc60e41bb8f361b0204dc51d0612192c3428653104e149c18985ad1862164c0b98a2304361654345816d162605bc5648c35056e13ac16f817114ee1a740b18301105620bc107819303762d840cd8bed019609bc04d41bb8436007c13b85a5037520be0b98a230a4e0c4c2d68c31043605bc56482b702e229dc0b68b1312ea2a140b1806f041620bc2d287b7220e42b46dc86c51b8120ae28e83090c961a143298827184a05cc5118527062616b4618821b02da2c4c0b78ac9186a0adc27582df02e229dc4ba869d150a14540b1882b077e01bc105882f0cde1edc66d8dbc905f032c1378b9b02a920ae18983010762083c337816d02e2388469381411ac6112412e80e08ca705b40b786530c9e2842413c16d02de1934207c40f162d20860b9816f06120c4c03481fc8bc31784324481d8f8a1dbc60f481985e2083c2a58698902b08740fe4755899a1d52402c71102191fe603287cc8fab089c05b47cb808600123e4c419083600d23e2c17700091d8602287608f5705d42964799858208ea3cbc38307a60e123c6c4c907311e0e3d587288f030f5c8a34761863a0e848654757899207c41ed877a8e9b083410380328e470e441bf46cf87a616f429085bd17f228b42004651882644c2300c54315a1116e17d829d0b36139219ad0b91772450203fc54506ba14e42bd400180021802038c071007a011467940719a36010466e4001866a0f9c291851d090200041cd837d00e201fc20283ef0f0642f420e853d100a0cb203fc00106fa05cc0b786c900e20ccc291852706560cc429c836d000e196203ec1ef02f901ee20f910080e3372c000837d030a1b3c32c405180a200f40218ce880a3337401f8d0a800305cc0b786c900fa0144291833507ce00040098515001e1134189800700f60c3c00881dd0a4e0db43ab845b00fe32e40388d4e88b732d46a4807186a61094038407f8002001c03d817302da0044009807d00a2148c19a83e70a2a003c2268313061e077404c81ff0a4e0db40b783010006120425681190d2e097c0f0807f0c4619242d986290a5e063422d86511001116e212807106a632fa03ec00100e7004c6e5407182e605bc0b88a2914f22b545b4804b08b5014603d8ddc800301ec0b9816f0002348c01e86c919f100061c0838700f605cc0b785270626)) (q (ReplayFast.packedGroup 6 0x2a4073810902e605b408289f3106a2a7c1e8821b0d4605c451e809b0a460c3c184851d01d61a1c55184b9055603fc049866705aa169470e810108be11a42358a9b152e2a84322856b0c1614d2080c16d02e205bc51e852302c61d74313880b04de09ec3478a93154217dc3e340ff8a3a0c2434382d281d703a40b780a901ce04240b9816d020a27cc41a8a9f07a2086c3518171147a026c0b185c101d62a8c25c82ab0cf2201c3d3846508be11ac54c8a9b1542178c09c8a91012609cc28440eb8a3a0c2434280e902de02a4073810902da041441a8a9f09ca05bc0b6851d06121a142da817313e60f440b88a3d0a2a058c18086990bee14d43c785db15322a8425b85a50ae103a605480e7021205bc0b6810502e228f428a83090a3a0c0426e84e11536024c34c86970c26185c29a86690d0e17942f38a99152202f469e40e7815205b40b780e7152a040c4628a850d7d039e074851d0612123c0b9816f015203fc4fb883515960f4410d816d01d2024c34e80e709c61e7c04d8163081e199c25c85a51c3a03ac3d0827b08d6189c3d386770fe618ca075c17302de27dc4138cd90042007c5618575154d03a60b780a901fe149c18980e90b5a2b2a074c0a901fe05bc0938ab301ce05cc4fb84e30f3e1454184851d06021a6434b80eb0bee16e43d0846b020212e456786870b8203a412886170c321fa45638ab918320344138412781ce02a427180ff0f3e14540b783090a3a0c4c18086990d2e17dc2dc80eb0f4211ac08084b9159e1a1c2e080e904a2185c40c86190fd22b1c0378ab9183203440aa410181521e7c235827b02e605bc07f89f707a21a8c2718163061214743d387f30c5e1704343866881d71454180869902e605bc07f89f707a2086c35184e30f3e0c3c0b6816306121474189817105a204e455c80e1158e032c137845f0b4a31fc31a86871ac6313420740e982de0c2428e84b9096e2b3c562878f0d0d039e0b9816f015203fc4fb879f02da0bdc16f814702860b6c16c809315662ae441a82d115961e841e880eb003e066c55340a98202149c189813302e2040453b80a9186611ac13d819f02de2b240b98a2302da2c4c187816306121474189821b07a2039c39386850d0e16d409480e9055e0acc093812b17be2e5c8b985e7003a007c5b081830ece449c0ef412982e229dc0b98a2302da2c4c0b782df028e050c16d82d9012603ac5d88bed0cea007400f826d16c103a60a283d10436189c17c8129025a1b2c63080a5028203a20a2c21b0289039e10d846b04f60adc0738145829605240a282f90d9631843cd40e7856e13141e8821b08d609ec313850b028e050c5ad80a5024a12ea054c19f020205c453b816f159205cc511816d1626026c291830f02c60c2428e82a5015209dc137827316c22fb45ef80e705a230c404983d109d606f434386450d9a1c9c2fb8c1d098a11a438141bd82e229dc0b78ac902da2c4c0b185c10bc6177c6148727097e11943af419f8202149c18986a3026716b461840a982020a9c152813302e229dc0b78ac902e6288c0b68b130136148c18781630612147418982f90eb2044c3658c61046e45ec39a8c1d04b22d8400f870b1852067c34386490e4e15442b781bd186205e41e8858501522e5c02481fc84b3040415382a5026605cc511809b01ce09641e88c30854f05b4589816f05be0b6404982d117d90a960b78101159205b458983090a3a0abc15b8bdf090a1c9a12cc17114ee05bc5648173144605b4589852302c60be43ac8c6122f608dc60e86cd033e30a425f84650176189c0a280e8846f3184365846904b1067e2e085dd0e4e131433c413382e6288c10b821b16c2039c6184101813605cc0b6816302de194c0cf80fd0552282408085010a0e1414232845f08d211ac5978b31163e2ce40998139012608dc15383bb042e086c57882a5166d0a9e291816d04ee09cc5788b030bc61b3211bc523061e05b440988090d1e17dc32285c10bba103209cc5150602183434c413382da05bc16782d516160b44049410182da067c07e817314120aa4329830f02c605bc184810115e2007c10b82770266024c41a8b370d460f4409c82cf16160b4459c8555046e45cc05480b90dda2c0c89b87350c661bac2e08742846f09dc10b801f02da05bc184831300920154092831101da07f4383817907961baa09cc277042e007c17c82a70d9608da099c65304ee05cc0b680fd1412085c00f82a902c6149c189869d05aa0a9c17c81250d9602a41e88138820305b40cf80fd02e62824329809b02c605bc184851d0266040417a826f04f609cc5858b391606039c59b83d105a2024c20885f70c222cc4273868f10221e9c36084858bbe1a1a208c16d02de03f4168809302e628241e882a90a46058c39287c70d822cec33385c11c4a19e4403868d0f4d0b4628a83010c1e1a62080c19f01fa05b40b7810105a20b3c16a8aff1616024c0cdc19b05a7145418082d28337066c28a830f0612147418983010d0a1a1c33a81d70d3218643c942d38d321bdc34b4101833e03f40b9816d1412149c1898101043604e62d68b368203067c07e813302e605b450482a90ca6026c29181630776044c17c880902721b2c12c8b1f02022c0c1698b390d9a17042ef86c1081b19e459d42d3833e03f40b681011606194c0b98a0902c6) (q (ReplayFast.packedGroup 6 0xe44196484d843a2132439c73b21c1219e27e83be90c31524091485d87c61f523a1c31d0f6d14b60228742862f0c74296417782ee0c5a428c31b0d79103618e840c903b0c6c40e42af8b7a0aba3abc7570fa5204629b8810909b0484177820e827f04fc090484989020482422c5490a6920fe1f08c508ff307440c7459f8b3e1fe241cc0c920c920d61cd8b2a8ff342f48598c1f0ff2065239bc05d0e6d1ade02e86b6856f017415b48318c5615f2417c05d084a0ada415c3dd1031209e2be8819845a16b2409c42307d920462d986350bd5040e2d981028c171094243860a874f0e741d3480b8b361a4a17ad0b321aa0bd2083c1070d791cd602e87348b3b109c2ce4809808a00f476a480789122b9a401c22b01691a4627b86908b3b093c2ce47f983563222083c427020d1fd61798698820f1bf43c481068b3f168c2cf459d890e2dd42ce83f08fe7038c06a411182820442167c3010a3a0c2415082ce8a07140c0be475da20e1cc417a4107820e2f2206bc0430282035c64b46fb808605043ae8c968433086430f40d78df6035a3f4d0d70fa31f8c5ba47cb80823af23e2c2a101251f0602280411d3d1eb62d986350be11eae01f8ea08f4f07e40c845ed8c6a187a0c1c5f1030617b21b0c3610b5915c614d81e285cf0b9c34c40b3816607e42b847a18be617ac377c2890ddd1e7e20883fa8f3708cc5a647938d2e18a23b8c2b9047d0d563b88354818b038c06243b58cf6198a1d6c3b5075a00d2002c05d00091afe02e86be8f2312b41c142f583660bd23c7c03f1d491d9e0f581ff19f91d7e2d28f3e85db0bb4251849905a11d7638981108b3b1e243f242ed870a16741c14107820e0fc210cc62505da08623adc23702391d661c38c828e93102c1f74745850619223a1c39f17321c32099c5a502651cde21287368e7f1e243d5473d8a6230da39bc31b0a5a1db43c4860f07e20dc435f473589120222393c77f19051c663b68608867305dc19c470b80ba0ce2383c1ef0f5d1c0e3048abf01051bde11491468de3129c1c2431786360c5a373c2010dcd1bb62d281b519f6157a375c4ad07091b5e0d886cd998a05fa365c1b30e5e1cec17ac17d05ea34ca360c1ff174d0c4618d87ca84df0c6c02e80430d7d03b6212805d06360c42069c0d301ae09bc07646b7800a1ace3b7878b05f11aa602e90ec8d4f40740da900e8d3f06cc68e468d863619e602e852c8b1f0174875420b841607922b6c56d183d140e281858e8cef1ed42c5414b82960efa33ac369065519ce0a5838309460efa22fc2a708bd194e3f78d1c8ca31cc468e463388e603c2317d0bd176d189e2868519076d141e2838d1c8267167c0998d328c33038c5304613836606dc737461186a606dc151460f884a0cf2305c39d22011826212833a8bd3143428b844c80cf019c03584d722a5179e27a83848bcb07d40f345df8066452c291844c8bb706cc0d88e3a85a30b4401a83a9070108be114822f00d516761d782d080db019c51d806c8b231cc43d7457182de05cc033456f8f721742289c7a50a1301743d645078daa1cba0e2c2c1038914160c085910a071ed439545019442307a273d0b3185a07921c6c76f06750b461c682d089cb0e143cb8a1e89c713cc0ad44e180d20b1c03544c585de0582110c2210169130e0bf849189223cd225dc2f10d2d12e6265867e89671ee42e7449184663be2247c28d0c9105d60ba87b70e6206c45e082f51001121621182b688d712641c1445f8e5e05fa208c4c7099e0e0a207c1b30795103602380048797093c0cb873914550eee36b87c08623435c29690ef0eda0be619e839b17050bde0d88bc1032a0bd60f58a2e85bf129c35286cf07090b6e24480470d6d0b660238f0c85ab121c04442d383f62d7a168c39300690b3e259809284d3011413442b7863e1f42159c04510050abe009867284eb05a413a42ab86b22d2a153c1750d790a9616c849082970f4c0a542778b6e2ff2139c31b0f8909c63ea873c84db14e435341db840a2c920d2c31b034903ae2a180ea81d3150c07441d983b60c340ec425986ce1942128c53b167900c60b88030824f0b9c0934237858e1fe20d1c2f30345086e26a86b2837b1504196419f89b21d120cdc481083e100a0c1c2c909a21a120b1c54d0a69055615c82448297146428f83d502930cb4195853d083905161d2820117a1050e205808882672ee439b412d88ce154c318412b8a5e0e2c196812987aa0e02093c65f09e21a5a082c19302da05bc189830100de08041078a8e8207152c29a41018cd2199c2dc873e81ff16ec21f840281d714dc31a857681d314dc31a857881cf1f3c2ce409382da05bc08e80931ae902a6345866f13d9026e2d28b6a812705b40b780a901ce04240828835153e05c451e8515060203ac07f80930d32185c362861901c22a6c54980cf0b4a357a049c0ff0b8203ac074816f0152039c084817302da04144f98835153e0f4410d86a302e228f4443809b150a058c184851d0126139416a86851546169425c82ab0cf2387440388090a8e15143d383bb1b8a37ec22f846904ee09bc37840ff81d614cc074816f0152039c084817302da04144f98835153e0f4410d86a302e228f404d8523061e0c2428e868701fe2a8c334809309720aac16a85a50202387423585430c8a2a82075c0e902de) (ReplayFast.packedGroup 6 0x97432c8ce519f2098467481b501c60504891465982e605c446d809d1066208c012881688ab05cc0b78cb919d6343c584809d10361f82158c30f06261e1a025c00700950abe2a0912a82730a7c25680928097004c02540fb87d6113a04dc0410f39012e65f801104ba0c3c184852706260c046e5804b0b720abc07d8d4f0272077463f8353036a451c04d4139809616e430040fb8096372c65f81390b7203ea09cc04b0b720abc6e58cbf00220974187830102720ac412f8966856316e4157825d0a461454187816d02de0c0420f844d062a097c187831303ba05cc0b789a708aa237c88982b1036a3772158cd7119d600fc4cd4139809616e415782b112ce0c3c025825d0a2a148c22683e90d8a0c4c00881d50a860fac2dc841f055e372c18d85270a3a16b419d857f0ede04e439e800100090ac6008825d061e0c0412f42af8a46149c300836c81f70d4c3008ddc809732fc6e5801104ba148c28a845300961cec32180fb129a36a20cbc39b11d103ee3218011061e0c0412e82671bca05cc0b88429143a29bc6d4801f032d012e0088cbf0eda0abc32c833b0c860c6c187817302da05bc189817105621874010802314a6297c0ea86bd2226000402580fb134233a232cc64308523792321c25d1aa10abe3b68011061e0c0412e8267055e05cc0b88a1d14de008419d42af863614543218989055d190e12e864312c6356a1fcc25d1a9210a46c24107863e041a1c6c03f0d7909860b9816f19c2444c69b425d802e372c0048cbf0a46147412e835106a60fe46ee82610d8a180489885bb0839097600b8dcb0636196435890b302da05c41c6841f01c20984007824704ba2724689438d802e372c18d865907190fe629180170a2a0fe42258dcb001232fc28e835106a637743628539083a0cba1fcc41f001232fc00b8dcb0e42110c1fc8659133623a41a88353073637741c28bbf001e260c3eb46598e4205bc0b986c9001e1962130c30f02da0c040b88260927b004c56d472182e605bc6e9831d0e4233b40078d13008a005c6e5839f00d20e1c49e91668e431c844ce84811ba601040b68171002e372c1cf89af06f603843bb8247002a42cc4e4d0e11b5126764ce80151b5126766e980171b9626846ba83010612024c150829100820c7469e8273133a1dbc2448dd917f2107c3868720820b04144e2cd79137735040928cf091bf26ec46f8db893832d1c506802114b126ee0d881b51b3124ee0b9816d127525be18f896e93670cec6d749af883e005c2968dca92df25bc1f849ab955a290405e8aae933b43e438888fa92b7256c6f543f982da05bc18483010b7a0fe44ce8092934f148c187852706260db40ee8450934305b40b7811a933b046c150499b86360e32130c26101c125d60b6816f06120c040008093023610042de82a08faf05bc0b986c900a2107c28a830107e6129c898832b0d2a0df43eb897513270e94474498980021af24c1c54715a10216042911b032925fe89582ce92ef00fc35f47eb836206523ebc5270626451c18781dd0602083c3eb8d0f1952348c3f581b516d6164c5b6497599520d4c69141059b5e14540b9816f0a4e0c4c1808d17077e083c100810513ea01dc55a4261802a0982439c6bd10e525ce1ae913092df00143c542cf8a2a0b3a1c6c005071925ae18e838906ef24f41bb496782da05c44b38a6b149e034453c496792ce2fbc0668b0492cf033c0658b1c92c710942148e0e92bf145429383b902da24cc53e8bfb01962c9a4adc7611a2d255e5398a6f0bf229d24a6c24f1bc925263f188f292670e944998dea928f009401189ee9287307c002876e927b1de447d481d865a0d4440e493b9752284c03b8af8926f050436fc16d0dbe2c1a499c39d0742345a497c39f183d24ae28a816d02de147408d8119053e12ba494c31f063a37fa492c31b063a37aa16dc387063e0b6a02ec05d13fd22e602e88b8890b017424247e980ba1fa2083c05d020d0b5602e82d48e8701743a146b580ba1ad206bc05d01ad0c5e02e8316821f0174087431180ba0c42428c05d10a10b6e02e82da881b0174206414380ba050a2ebc05d0bad0ace02e82b28ec301743b0408980ba022219ac05d0669248e02e895a8d73017435c40f580ba03d248cc05d18f9244e02e8c8c91ff017459046b180ba1ac2356c05d0d5923ee02e90c891f3017464b47b780ba1eda479c05d21ad23be02e90b891d301745b847b180ba1ec20ccc05d0331051612784290289238e6768d3d218235d23f0c05d1a1e1f8467546fb80ba1bea373c05d0dcd237e0db81b51b19236e02e87e08faf05cc0b687d68d7b017435e47d795f61f5c50a808114051f5e0b9816d0fad235e240829101251fe629d87f891ab08940ee48cf85161c12464c47901e12316267841c918314e42be47bd8f721ef245fc47308f20ffa05bc22b016d22ee101853d2289169e29d8cd4814f119c01185590b4e029a26bc5b70be504f628c813c80c30f7c03084d70731136626c8686839307cc0e4818c85870b0c09e48b9863e1af2458c4c709e200d2088c043022122162088884915b0f5c64e48a989b204ea452c4d322a5226e2db83ff0a7a21ea44ac5b70801224623d8640911b14cc1c184010806133c442c46d09c921fe263846d09da00d243dc32f06621764200452b865e0cb4236852a90ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1454180807100961a54291825d0126114c321830f1b1235e41fc80d300a20044133871281a7024c3858d78809701c4049817302de0ac436482cf009635e41fc80d3032e1bc2069c2b100e2012c0498d7907f20c6c0b781730d920b3c35b8d7c8097012c0b7817305621b2416780710a46097428a809308a6190c0b684b10282183c06980d71376221a06bc0710a46097428a809308a60ac40b781730d920b3c258860f021a034e321814106de192c0b6817106360c44214810b0d621e2c474899b01ae294c37c839b049a1bc41c284810df6034c09280bb07da0442069c2a902da05cc503817114a60084234864301a61c043a782948c1f05bc0b982b10d920b3c03880931bee0c6c1a044b18c8605bc0b982b10d920b3c03880931a2e34ac18d8429000a23a41cd86f10d66347a1bac39f22cd0d0667f8d2b1a8e049408542b180e2148c12e85150126114c18783010096098c36f41498b7a0fea086c0931af227140858d1681f707a440a81e681270c24180810d01260a84158810d06020c2404982a106820c2418080930542012c3ed801901f6344a086c5150a3a052425a84b10b7a0c0c086430b86ea0c2a086c5150a3a052425a84b10b7a00341a0810d0a69052630c83410c32052433080130602183a0a4c6190a2a09742918071094e113c323837d0a4614741a181488c8f0d3c89083808c330c0418482a10026183e1898cdf03d1177e68187611a850dd61ba86428983237c6688cb7036632e2185c64302da05c4185437586ea0344067912286eb190c0b6817114be032c57742618602145434c864304c219c42ca8baa84c30c0428a869902da098457c859516210986291830f0c8e190c0b880cd04c2255c52d85551c310cee321816d02e20cec53886e88677190c0b681710dd203440678a568607151456842cf809601420efc6a90c1d0446187817302de0c2418983011bfe1b246344105890e0de2038c10500e2002c29c810d8a820c3c18981df0a4e451c3218171197e36446ee8d3d036e169430c4105861e01c429e852f0a72148c324853104ba0c0412f86250c42145434b810500e214f429c83010a2a148c18786490a6214bc12e825f0c421a5c0258d130c4a107c21f81111b9624cc474805112ea0c9c32a41058096344c189830104ba0c3c18480fb0bbd01c608280710fae0b3c0888dcb00bf05bc0b986c906120c0402582a10126079c240800103d633b46ba825d061e0c0412f805f024a34f202fc31b11f61c4436e864302da05bc0b8810d00be0e1c1c0839b11d2034429241118222372a167c5bb108904461898301041e1454184852706660efc0f48b490709041603882cf0b7205bc0b986c906021f5c28a8527062614d40258549077e0e04107838703ca07ac0828051063623ec36e88e280e3097418783010fae097c291851500e20b3c025912b0a92113436f40718fae145428e8071096a012c1f5854902220974187830104be0c0c36f41118fae01c428a851d096a0fac2a481110a4e0e6419841118002249447d8711000a1dfc18983010a2a147425a804b041e12043218655070e07a41488d13126604441ba8d7a80e316ec3eb817302de0c2418080930542012c1f586010a9201c488984010caa097419084c1003501c6293851d07320c0418480930542012c03880930fae16ec18083090542012c1f58549124a00143b78643065a0d44201841f1a2626cc19d89330dce35e236fc6df1a251f5e2a5861b12fd1e7625a87c48dbf24cc28a8527077a190c0b886df12be03440668a6c8f0f0d0c1c0892a898305cc0b884c100751c864b78dd88e271a2c338410b8c8623e4389810a862b05b40b783151255042e0a0810b11ae1c8239ec42712dd1c860a0880511f519660b6816f0902046a1bbc31d07420dda228c7310f6d0d1625489a0855f02ec431413986a207c207dc139055e03ec32142af86820aba07dc13906820d142a080fa868b36a44a6825d061e0c0412f85230c9205b40b88ddd1bc237943168b0f04c329cc0668c0a827336a412e8d51060204e41a080fb04c20c4c025820f0cb2079209cc30f0626075c12e830104be148c3248341068a253422881ff215a1cec390829f18e204e4049892913111c864a68523061e19240b6873d0f0e37743908d748f0f05b46d08d6f1b3218b40a08b0e8e7b05b470a8d9d1b021c860d9814115d5114612e830f0602097c228465986462082228c3410a460c3c3248345009614542938659077a07940b9816f06120c4c36481fc868b16e4312434184c2012c12e830f06260c042a6854906820d1412f820f174e344c6a88da908a235d232cc94d040224ea22accb91b6a0c7c3f0445182e605b44a68937028224ec03c8a0084c30984158c545179e148c28e853912e60fac20e42618032098207dc25d0a46145489580fa84c305cc0b882b1007632fc13084550c860ac446f825d0a460c3c180825f08a236a44a685b90a921f6c3248625087e3764100831f100111460b9817108a111560258d1288a31144507802114b509860b9816f222605c4158803b009609740b685270a3a0c4c2a081bd031a0e1c0f59147073204e422a8261196232a46688ca5195a32d40a08125153e2a2c2ab8a9684c305cc0b7911304ba05c41308d071a4633746818d0b036a038c0928a3e84c305cc0b7911302f2) (ReplayFast.packedGroup 6 0xf7462848e38b4a0d4452188fd0d711abe28485a50d5d237e2dd84028ecb13f404b86188cf7265c3d7403b80760a1c62a43378c560862156c47706a906ee2a2835d0a7215dc23b8972814b19ec1cc4029836a0d4c2128609066e1d9412582490da243543d180290fee05fc2af8215014a0ab40dd48d783ce199c26a87ec91a7121c0cc4091853e2e9c090809111770bbc4d248b1836206dc7b9489b836e0fb244ac019002e0992234ce4b08d239020c5cc6d0315054632e8150889b144428f844c911b0c7402086be910b0e2c01a487f91221904209832e8e7f2bf443b90c307aa1cfa43dc31f0a110cd6100833483bf0c7c0ef486f882e2252028c3a900a1218e017894e908b100c20088358872208e20a80348a27144c5a6475580d21d54035447b8a7e16dc20b87d303e217ac23d8110904314bc29985f0901f0cbc07583dd0555201633c83a517e91fc61d583808fcf14e43ab47e189fa025c26247d787ba0c523e4c53d082e0cba3e2c4a10bbd1ef626780348dff1bfc3f3479d89da12d23cac04510a11e1e02287f08ef707cc2cd80328eeb11ec32243618a8a15f41b085788ecf087c18682ff04851d5e27a83148e9f0d742a28539087e16ec1a78973078e100a2f6c5430bd91cfe155832109460e0a09cc40b0e7e0fba062c5410322063411881ab018a0a8c20281388e9b16ec20083ff092610c401a474189520e441c5838f082600d415e872189fa2efa15ec12102360af43e6469589520c0434a872106420d1c1fe472187160e3c1978413006a10e41d7834e8e27451401a4711845602ba384c62d18c61ef42b0470188b614aa280c3530a021fda37dc2b50ece2e9a374c795101d00ae5ec802a8dcf07ac32b46df83de141236dc11b0c32047a367c7830ac1037606e8120840b079c0f2829b052e081235bc39d19ce0c5a154c4ad11a503f615480fc8d2b14c425486950805081610280328d531a9c7e7844121051a9e21f84431f811a5629884a906261002113c227015d19c62538400877313bc3a0832b06620f5429883b90cc30ffc249810c8c1f0c741c485d685e70bcc307412f8012058207ec0fd025d05a60b484bf01761c2232cc4ef0779195615082e303c9190e12986808c4f011c24589228c3b10541fe832b067e0e0c31345af88de00d214ec2bb053a00ca2b9c22d0ae616ba1aac367226104b62a98355025911fe022892284a70b2412940b98172298c05d8b8e817302fc05c8a64851f0a3c23f911e8c330b940b0460f89fe0572025c3df00951836306860f14be034452d460f819603345aa460d95de292c0678aea8bc318345c345df8b7610ec20145d989fa0532120c2b905c600ca0c4c1f3048206222b5c413006914ae37584ad053e0402293c1db00660a6c14a45238702147608183828a2b0c6c3548c4889cb093c21480d4898f105c18544c187aa00d2258c6a7036206dc81e449f9eca06d47b544698366390a22ac1b31cf10fe618e86be87ef08cc75543ed9ef608cc83843c789de131c20982dd006a040c5de43ad8a660ffa073c5a501ce163a1bdd0c315fa101441a43459cf608cc722434187a60cee1b1832c82db14e4196839502d9000600083fe8633065469f833c8003000443d4315800214aa189c00111090c3e00084e48617000444d4309800222ea180c00111190bb600088b085bf000443f42dd80020eb2168c00105d90b3e00082de8563000416842ab80021f2214ac0010db50a4e000874c84cf00042ec426180021d5a12ec0010525093600086ce848700045a14241800221ba101c0010ef5065e000877482e700041e3417180020aaa0b7c00105b900b6000802c82db000424f415380020c62091c001048504460008240821b000410141038002054a069c00122b900d60008034806700040194093808a0012038c001098e14bc01a88b109de18a4069834f050615ac2f0405187160e02025c0630fa9000602580010cb201c2000c09300a2120400040d78a7a040a000c0010c86376421287208127012c1a28dd30002012c4d0848100e20c6c47d877906f6012c4d08481073a01c2000c16d02de012c000811a80e301c40498dca81a7152430f40938026034c025834502de05cc364800d083e190c12e830f02da149c18983010032046c08c825f0216077418584c10a8206348a381e103d60cec0498549069a09841c0894d070e1152049c25d061e0c0400c825f067605cc00683130216077418584c10a8206340f5809300960d140b786c90c860c2406b8787070e08fc22a8123129a0982085c5390a8a0d7406bcc1b069d034e025800d083e0974187816d02de0c2418080191256046c12f8277047e024c29c854512e60fdc29a4093861e0c4c0ee830b04ae1302039c541031901c60258071068a372c49e872080e3012c18a807312b601c418e8dd280e301c42ef8dd30096268400088fb0ef20034000837b073632fc000864301c623fc00c8d131b5229f421f894c80e3145428e84af00a32684025c51506121474180804b00a21e7202fc61d15750146038816f02e61b240288cff1b0a00fc0498df706360d04008805e80a305bc0b986c901a60144038852304ba145404984530c8605b40b78171138a215444380cd114d0146028809302de05cc36480d312ee33c2069c70b00960c2418080010f8901460b781730d92)) (q (ReplayFast.packedGroup 6 0xae421f842f0c8a054416583f30786110421b831d0b560d6413084bf0e0a1a0c35086a302d2154c4db89e311b225e44a580fd115d05a6350899110d62604463889d12aa13ac13d80cb02d11a8e8168eed1f2202e60f780b88d07276c46e897b13d226e44a788b3131a1a8c07ec4eb01f910de15c80fb0d0610dc2de8439087e129c36fcc3705ce303221bc6830572014443182b90d06004c21b8051126603ec462899d08de11b4239800d12ea16a418f80b10dbe16944c58879108e008474a862d1d251b7e18f90a51e9e3bcc748809d0e7d10de15c8683118a01444ce85a913b610dc01a84f509ee26b42c989e8886f0c7c15c80510d0623144ce85a913b624cc4d0841f08de11b421b81f1063e16947e990351e9e006400690511d2206c436f4933888a24ca4d0c5a5214d26762a2835d0a72209a462c05108e2218e01a84ed061d1cfe41e85c70b8620b4617884e8dbf2f4c1278c4e8d070e3c235467d8662099c197461786ca00d22f3c125110d130643684150d0613041964309863e0c6c82a42b985120c7c18d82cf20a9094e129868685130c7411dc31b20a5061e4b8897d0b8625ea07dc53d0b6a14d407d861709ee127a07dc0fb06120c7418d853d082e1cfc5188c23065e0e5423780350872414a07dc3090b6a03ec3318309082e14f42da80fb0bd617cc14484ed08f6061c15c823a81f7105c33e886f04c2054407d444b902a07a2184c31d063e0c6c431907d0a7a1cfc18d831f10c61f6c2da8ee30dbe179c2258863063a0c6c18f907d06120e021dac59912610c262da810d06120ed2225c5b510c60c7418d831f20fa1f6c77186df0a7a3e142f38791065223147ff841b08960aac092813707021b141eb90870b4a22ba2f3c31d06360c7c83e886d09da179a36fc31b063e14f4237847108da0ca42f5882103e20e1c33682310dbe409a431cc9110c613d4276831d063e0e1482f486390c621b44b3488983de06cc28148858a8a2f3a436c38f1109218e4b38499870212641c1472987020e0c1d487488a2b1a4428a46cf8d161544316864113d11aa649e899a816f0c747338e8d1d163a24119862d10c5016618e80591cce3a3474580b71d11016618e8059205e40b47d490310a0f18b4071887c80b30c7428380591f9a3f2c05bc6cf1a39016618e80e3054621b442c86d3016e1ca440b817d1a3a01647774507863a0c6c354909f0a0e0a8a10bcf91024a402200fce2f1d4a3b2c100801e814f0c6c444889d1166221c447821700ea029a4cdc0e3102d01564cd805500ae24424cdc89f00b2222a49ec31d063e3bac743809d1e89231627684f506fd04a60948328858726fc05e80bb12a60b0c45b46ff8d16049445b46cf8c5a1b3a06ac0d50dfe181228ac68b11050ade15b8b770a29226e34683a519cd1d2624e893c8e7314941c24607849e181c5d7470d849e31cc303c7390c0d19860da83ca868b226c1a245c58b8a2f8c5f285c317cd171633085c518c919862e385c918f517162e28c6688eb0cbc462832c810718245bb8082876f108c38642558a6208341db82070cc21002106c53104a9081e2088475006900b6103820d005a1d22454c047008a3a6a42ececb1d863aec7528ef10e1f093c38740e78d16039a2bec31d0af91c760cf879111511ace21186b28a171cbc39d82f6897f0e5419540d9833a0d3c0098545001a03640ee40fd897e03f20b3c4730a4903f60b38461017e142c38e80fc806f00dc42e406380c631024cbc2c9102925267348f210b4a3b1c058809d108e1afa301c62d1292180a4c4c39d034925fe208847512ef0ecc01a497587220caa306c60d12ea2e742e48ba292eb171c2e28b9e8c1b2e4c5c885c3171d085630681b7036639aa026c04d042a31724b7cf0b008e3ca23f7cd1d0fde2f6a4b3c31f063a417a049c0930e8518c61cb832a821f00fc08744d9a26e18c2165c2cb09b1258e2d2908692bf0f5c1c0495b840204ca3a4c24103cd194e329874892af102c15b494d863a1d743db482b808e0fe2087c1ef021d15f602286bc8aef15f44158576928f06d45e94827904e15da00fc9c1128e285400f8a6692870c3418281fd0caa079a49ec493006924ee23a82ec899b0f4c2668756896b132438d84b4900b0e648a384cf1799133627a8b22822b133408a4465836e05fa0b4c46502d11fd6265868680e314c4038477b8636250a048c4ab01210f3e18d880482730c7c09c43cd83ee1dea05cc0b9135506261868188825b0f3409640a7879e029a3f3c3410fcd19ee205867a8bdb16cc2f646718b7a19c21a0c5390681054615f815089ff13fc3fa47ad8c6a16cc29b85eb058a1eb21f1c3e3006e200a015c353036a00ac5ae40eb865a150c40780eb0c6a144440c88c0889b113416f493788e200d2233c1ef178104b6233812c926710d401a4717a0b21c5c80b43f79db60fdc762455d8f461572147c12317f1057e006828e822f13cc172811702bd0b9e27b82e69163128c1c2449f8b361a62234c4691162127a292c4c909da00d202fc05f0a4a03440678a3c8d6b0c7c35a449989de12641d480349257152421f834e8407128401a419782de0e2c1c78203032e0e12494c39d17322eda492c4890ec11a0e253837e8ba7135434185d315a11e7e2a485bb087e036c10c892509261e7a492c3af075200d423b874c91ff) (ReplayFast.packedGroup 6 0xb2e18e80a71d1e19bc74680ad05963a2221ac31d109e205c1e180e30cde3a3a1e1c66f1fa1067e18e83c280b3032c01c8439088210bc072823d063a0034388819f06ba0d6401a830b1122016426a88cf086a0f0e7458eef05ce0f0c40b443582ba0c7473a831d1daa0f0e18e809d1e5d05760ae883c86cb0c747cb8eaf1c923bf4115c66f045501660728039033e0d740658439085e0d6401a830b112208f40068351088206ac053831d0fa6233c34880591f2e3e447ca86cf1f250c2e29e85b70f42132c437419f833e00e2173cfcd1d16038c7c94285a13a19bc84c4225863a22044f2884f131e277c01085531d11067e0f8800d226210d201cc0e5019606ac18e831b210608940cf8bcd20fe0a141859081034602b43168351007226e443e8709017a3e0a142c31d0636029c842866d0cde420429e85b70f41067e112831d063608f47708f3b014e421407280cb1d021c4404e819f109e19bc840853d0b6e17cc2f586ef0aea0cba0cfc83d014e0c7418d819f10363e0c05f80bb105a205c1428c78844b0c7418d823d1dc23cec053908501ca032c20b8415210219fc33782251d021c44115c09d109d089618e831b014e42140658417210219bc20a867f0456068c29c822484570c7418d908121060dac44882e6844b0c7418d80a7210a032c20b90810cde3e0c0d1832d03a20e1c81281ef025b08cc28240e5847a032c053831d063617dc21f843b088610c435390851e763b841128417082a0d1c84080350cfe3e0c467801d0cde0d94440898f01ca04b419684cd07be26c4427807700f20f0c470412d83560c7418d85390a82123c81289e503de01f40968b190e55089618e831b047a032c21f8ee1014e421421885bb04562f3424a9081091e19bc25f85410802409425c81ef13ca26f448f85c7044a07f41608950897f16ec00044958b7614f4000427d8282179a115c31d063608f4065843f1dc23cec35384431d021c4404e822b1f0508f613e823c889300d413f840f0a720db21e1c8bb12710d1e18d831d1d024214840866f082a232433f82991f0509f6065843f051108f613e823d001a0a22173c2cb20fd08f6065831d06363a042178439068e103c11e8035072a06f211ec439047a10d213ec0cb003a09f4173842f08720f0c2078035072a10de0de843580320762207c4150c610f0e13e834705cf007406580a7063a0c6c842908320fe0f0c237836d0a320e5461180ad210219fc17343c38196131c0d1c31b063a41fc84180a7210a02b40d1908085cf19bc165c62d13c909f613e8288857319bc14cc0e3110109fe20a8a3084fb032c21c823c84f71f9437e87f284c70084429423d86ba05b2065c1ab014e0c7418f831b083e425c83e80cb001a0d7411e90950d221a2c009826302da111c00c8fc90e1a4122131c93d0e22214a11ec31f063a0c6c83e801301960c7418d831f20fa0d74222816d08920034743893d0e2208f2065c31d06360c7c83e83470195085e18f831d212a029c131909681970c7c18e80cb212a42440539097042e424c05681a38cde18b44f2867f09a2068a10bc0cb063a0c7c84881ab042e09ec467831f063a3e3c7438fc901c6425418d907d00324124127826510c909ee18e831f0636005c83e42178a7a0c7c18e9095063641f40539097083e00642b49049042e111c18a83dd04c71a442d2868b13c5085e18f831d212a3f24345870c81970c7418d831f20fa11242228435042e032a130c5b309aa17ac31585610f7e1b541518f8e847b0c7418f8fc91f1e08ae467899a842f14f418e831f1f920c6c83e800d068e004c0188315065a3a1c1ef83950d523e3a065c31d06360c7c83e84450892029c84b90930cde032c00c834b001a004c0ee8f45060e087c11586811272213c03c89b08347135419540cb863a0c7c84b90930cde3f2418d907d05fa0c1413f828b0d0225a444080cb11c2004c0b040a7886e029c4b3416982d2276c4c68557120105a60b488f10aa623f20b4c5590aaa262a053c2b9087e16f40538519092a05a4268815282d319a4173866282bb212c2e1884e82ab23742e188e082770504465881f00f222f207ec6db057a0b2c30c81a30ccd03ee1ac832e814f0ae421c843f0b7a03ec36f83f3014e1a6417d82fd01fa098411e40fd857216f418182b9014e10e421f8699003203ec17e85e105fe0bec2de86df0cb60fcc255842f006a110421b831d0b560d64130800d097e075c88f813b03fa098c351902f1dde07bc1e140a781f616f415c8439087e1b7c07e866506060a6415c842f0882107c07d8437087e0fcc13080ad087200d41ac84bf02d2003488f84ab02aa285c1488481063a04ec00c80130656076442e827d07be098c0ae873f04f6078410b80a684fb402c7e6909f1e921c3c826427b82760c74131815d0e7e07840fe82250c5a029c00c801f201a04947ca4169863a0c3418285ab03fa09ec131827d050a0064006840f1f96426c0b4904b049e242a207c31d0786103c81890131f521984733440f83de3aec778840f1d950f0e48d891d0aaa239a13dc305061a07f42d5831d213240bc77785a503de246a131c31d0c1a05740b4862d206207bc7784169a05a07bc776415d9372253c2e489e481fb03ec2de82b9087210fc36f84ab085e00d42208c2f0fda1a1c17d8307060a0574131830301f6))) (q (q (ReplayFast.packedGroup 6 0x3d0c7518f0f1e82049433788b484fb0c6c1f28ee71f16401413e8fc487cb0c6c1f283fb085e401c0549002885f0c6c0a08eb90dfe3f1a1fdcf5902823d8a1f2c31b11ca221c34583491f190ec620b85b707f50ea643c88830b2a217a1cbc1251f090d3618f831b036606dc823800b1d0509e607e826306fa21b413c830886970c6c7568f891c8e3bec04e815c86933ba4092900681fb0df413183af01fa09e443643478d160c044e785fd12d90c3e04e899a85870b0c44140fd80320ebc436851701fa192c1d883af063e0f4c1c88171055a13a400680b1054a07c422b8479083219fc187831506923d441a38e3886930c7c73b809d092a19bc77a4315908e20cc2a9884a861f0c7c7a78ef31d2208ac85242ad855a267207ec3b1075e0df41e98263072205c4436801904f203f40f8800d22620a961cd8003063e13a40ad8f4f1de6414474890350402021604e81b10109056e0ec8003063e25242d2861311f903f6131837d075e21b413c831f20de0c7c1e983af10da11dc4ce84e9002e0d3420c832704c60df413c8019071e0e441d880fd2256056c09b8265054a1694834430193d2271c2ff8964854b0c7c4e988d91386258415288ae85bf27a449a859513b50a6656087630ee109e620983fc84eb229c45b85f9116509b60a088e084cf14544ef426387160e3c030810d04ce0e1210bc391057902e6030826701720e3c086838482770c6c7e1900302763d0205cc28900c20c84191846f03ae029c18e8bc701720ea421c843f088200d426a830b10fe18cc0d182171d120a147e582991f21085e18e8217059606d4130c0192071085e18e8e8b036a006482641a3863a23dc481890110b2170c17340b980c20c841918bc708de0d440eb80a7063a0c7c05c8017088a24cc43684d51d0e424484b8fc902ce240c130866f2125059e0da80d58032412205cc061067e099c1c280b900c20e1c18e831f2122085c00c8c4504d902e618e831f072242442d4821680c3075c18e831f017211b4267803500c2059c1c880d5106a006449984472122412484a8fc9049e16a40b48ca712c225542ab88ec81ab0c7418f831b20fa1f2421d81a280c302e4267846d006a13dc193875705be0e1c0eb80a7083e018441a8019001a151403f8933088e23042d183e50c560e1418e831f212e412474390951f92093c06a86050a0a098c3ef864d0ced018605c84cf08da00d427c83270eae0b7c053831d063e0c6c0b3839120fa42143e4843d00b219fc8408fc1000e19bc79d89b111c201dc0a0884f1ffa018408d41678172133c193875705be0e141cc412d857e1a1205cd131017207c41c3812d0032059c3c6871b0ad209b618e831f2056424482484351dd5059e0968019017207c4053831d063e107c1cb832f126614c429e8017001a059c200902b2122412484a90931f92184c1e5416789da12bc2178524825b02e418e831f063641f419785310a7a10040d184310a4902e605c81f1070e075c0538391071e09b41d48301070a12a43a4816708e20cbc09b853d025a0c6c13a81e5148e05a481481ef1dc909d618d891511ce245c487891d10b6222c1e282790ab2009405d827486030c043a4830e8603075c238857f193a31440f2426da2620e3c1c880b903e20e1c39c81d7063e0c6c238826d062a409a136c47103ae029c18f80191266003434885a902d242a47489035214e414434581b1120902e60f8831f063602e4180826d0696409a136c4f510da11c41c8838703ae09b41a58315863e0c6c771908703de05a42d186f70a06243c2ac891c84db11c40eb80a7063e0c6c136857f0692150c47f908b1dc6422434881ef0d162482180c0b912cd0ae62d29090817313d405c83150a41090e12182af863a40cc7d48e67205e0ae47b44243863a418c18e8f770466224c1578944817313d401a842f086202e43f3832f0a7a068a05cc4f5006a10bc219847308e207c41c381d7014e0e441be886f060209b4017812d06fa0c6c0f381e50eca291c15e8169026e3b947c380b9205104b618d81eb0dee05a48478f87211a40a4337812c83af00e426681d709ea090c2758561071e0df4086856988020c5629883148ac313340eb84f5048613ac01c832b08de04343a4861c89d711b4411424383ae0f541e9832b03ae0f4c01c84cd07e60e0a0ebc0a700721334275846f08da0e142b08afd0a7212a40f889430486087c0ce81d68487090c0f280c305fe07f22b0c03909d611b433e838489d700e4275838b0e7114564f68593136114164218021130d098e131899089d70e0401c44d18b06246a1d4c42f087221b42688439085e21b41d4833f106a0caa268c0510e920dfa266c0390612065c0288819099a13441c083850032149416f81bb178e0762268c30900720144266833f0ead13361848039032e14e425fc019001a0762221c5e907222bf41c1810d089a0caa21ac5a511110fd62c988d887872fc45f9838086cb132c2f5415582aa23320cfc31d033d0d1e3378494807300e411ec0130511067e173831d213e029c28a90a081cb19bc85183cb209d032e1e18fcc80b30c7418d83471f8100e601c800d0072032c2178059106a0d6422088cf014e105c20a867f07ea039411e831d0e22067c1b28435088612541e180e3060602b4142887d0c5a19bc8514495910200844c744438606) (ReplayFast.packedGroup 6 0xf6c190835b04060ff2011c5c102aa00dc18e802300ce029c21f802107b60f7403f80ad00c1019e00f8037063a31c4833406182d24272011c5c102aa007c01b864b0cde008c0a3867f00be0c9c190806107a60f741ef86c31256003443f8225002e2322030c155006e007c02f8019063a071425085df2072005c83288951f6a093c4b4405f828e0ff41ff84a10a6203ec6478034804717040aa8037087e008428c83db07ba0f7c006867f131e01fc42780230595008605c835d00c1007e18e80370636414c00f802107b60d7405c4021827600dc00b801f147210fc0eb80a7063a018428c83dd00fe1f24056867f02d23d1c8048fcb050a09b200fc13b006e01dc1e9801f0cb203fa00fc03700ee0f4c09d8017063a008429c835d001a151400c8277028e19642ec913104b2034c12688c9112a267432282fd061a0c14146820f016a174c452857b11fe019c00f80f31dfa3c44781812500bd03ce18e822b201a3e541fd8ef0804300dc03b83d30276005c18e802102be0ef428780f101e60d7c186828b0f0205a48304021806e01dc09d8017063a0084781814d063a00dc09d8f4b1e8e143c27e84ef076219047a4862d02e10086006802081a30c747e780810601008603b8343004102fe18e809f017e02c631680b0817f05744e3409f9d12038c7c840819f9e3f2c3168fcc804301dc1e980370276005c18e827700320ef42ec850f09f6190413280211106219442b88750bfe03447e7402184ee00dc18e82e7010204ec01b831d1f9e3f2c7d68e55036a18b44c689010042200c4254077806e04ec00b831d00321b0c0a4827712560d3c05f800d0a5e14cc209887f080603c4271821b00ee0b9c0408fcf1f963eb472a81b50c5a080449a809f1201020618e808101633a340718f94810302044688265043d020618e8141019a397c7f39009130a00941e54077827621c442b80770102205c058885e843704ec01b831d1dfa38dc7a38f4b1e06141c7a441498d86006400b83db06460c841ad8149043508ae13282210456093c461895d019a2192115c31d2071088618e8fb4843f033c06688c2843700dc13b814707fe0ff458d85bb09e2099443f831d0cfe16a410d909f214619bc133421b863a0d1c83341c5899e15aa0c3c31d063e0c6c009907c82e3271c43e815d819a23720a4c123029104262998821021217aa0adc31d21323a2c376904c82ab0c7401b823a828f132426783fc827700dc11e41378026414a07ec16901f904b6071885881fb0a1411240238046240a06cc5990b2e278a05eca17070901de42b807710e102c61ef822081531694498409f843e036201bc0a904c60c7c1c8838b006e1b0c2d4809f06420d3c2a4800d00260e1405880f701fa21b417684f3094604dc09d89e3017a04b209dc31f1342038409d89b50d161694854413b8b2601dc47241379076211c2c9885281fb0d3c1c280f7001a004c05880170a921b0c287847908ee127c07e831f1fa63d3c7488ef3061e3e6207ec013001a1b0c2d4801902b605a40b981f301b216944d483b513c503de2098748817b26a446c8077108d02ee10d8685058a2b0204fc03704c602a405f835f017a143c26d838b063e1b0c2d48391070a02ec27884f30946027c138801301ee099c07e85f70a92191c2d981371eaa19bc7a84137826e051c09d883a828f1a7418f831b02d6051c4d4899f07a212f422c842a81fb0c7c07e812c828f01dc1fa41379082268c03b88d081fb04dc07e89a8826f04dc09dc593108d04de03b80fd11b104b67aa868b1ea503f618f89a10b26268c2ff85f912b2329c4d640f7863e26d44f188e510a601dc070c5a51e9d02fe1a7852f065d02f64368171069e14bc64740bb893a05c41d6834e806f0e3c1c583910152098c1c3831b06122efc37880f7026e0e1404f849d0e92104c01b829103ce05547ba80bb04d622dc16189ed137e11f409681f1028e254a05dc31b1eea000c34480bb116a193c8038ee9017a1b8c86040bb86363dd41a480bf0c9e071411f89bd050e02ec44040bf86360d2432789bd017e254201bc4130de22efc18d8037122e222c486891f0caa0714484812d0a7a135a01bc413070a12743788bbf02aa04ec0f082bb05420bf417f82e505c208fc0fe81f108ae095c1b4847d006e038404c80fc827704ec44c41558a7a11ec2db85f3028f250c3cc413b92e225f418d812d127e0714017823f08ae0a1c0c3886901763e22096c0bf0b923e22084c2c50d0903f61a5813b07ca05740aa80770b8903de0f58391063605cc769831b03de405a05ec8a10b2622da054c39104f20ecc27e84fb0a1e136c28680fd06fa098c18f831b057a04dc0548ee31e7a3e147ff8125110e22dc45388ab0282051c0848899025a192c21882bf0d0e08ac2fb82750bfe1c942ee88971126228c6538283017a2f3407b885484570c7c18d842c825b049444388ab0212226445b831f0636422c345812d07f502a6131837d01fa09e4286839109fa0af409b83b309f6143c1e9831b0762036c46f867f01520f9413e8009016210bc72e90071d8208ac801442f863610bc76940a986363e347c580a91f1110be1f2812507f622dc21788a6885b10b4374868e8863049445388b70cc60fec2dc85b5085f09d42ff87c7112d0fee092831d063e221c45b88ab116a051c24643e58636)) (q (ReplayFast.packedGroup 6 0xc7418f801f063641f46139091001a008c02b893d0072035202bc003063a0c7c00f831b20fa309c03c884680ab0c74001831f00aa3a1c18d907d003e309c001831d063e015c18d907d006e42442d58167044623aa02bc003063a0c7c18d907d00fe424403c80fa80ab000c18e831f0636003483e4039800600dc00f831d063e01ac0f581f919fa40aa011c187000700e401180a903c2043403a831b063e087400f8381070605bc277902703fa0bec16380551ffe0e6c0118075021a0c6c18f80a91dc600dc0018119012a13140978f3d002a3a0c042904680ab0154086807506360c7c011801f070222b401c821d015205bc0fe82c700ae0e5c7714057803e227c4578583116901560118039043a02a400f82c902de07f201cc075021a0c6c18f80a91dc600e402a8a330046007c02d88ad0701015600f80548073008c054801f011e0e02011c1e5003e008c38f8037015200e4414801f00ea0c6c18f810d015200dc771892700ae223c163813d18a224c42c1871d127100e602c87d4804701d4086831b063e02a47718037003e00e44988023204e07bc483895f0ded00e600f8037124e160c01c893881532bf408b810d00ea0c6c18f80a9006e0f5c1a089631261045e086807506360c7c0548037003e2bf40b7839b115a0d04813908702660d342d29047033a23f2054c01f070601d418d831f021a00dc00f8117065a14e457e90870b5213bc1df80950151045e0868117024a0efc57e4125803e13bc1c0411780ea0c6c18f810d003e004400390471d06045c1d98380822f0d4403a831b063e043401b86ed210e14e41b38712821b007c0c2801f0702003400f8051063e01d41d780190686309c2d481bd065607641528411056211dc0b49068821715544f44075803e02e403a40d9860e083a03bc5bb0e9a1274200407580ee01d2058c53d082e09dc086832880eb007c1c1838100ea0f5c3a488ad03ca1bdc29c836701ee0ca202dc01f00b602c42c28589132902c600f89990b0e277a03ac01f02de007c1c18493063600bc092405987b20e0201bc075003e308c08580b1006e01640ff83810706030c0f287bb092604b407b88a5024e0f64364811701b104b6195833107aa0952093c01f00ea308c058803706361c5a092c71701b101de00f853d082e01dc19441178582091418681fc81b3007c06c410b806e0a2206cc9411296160c1298950816300dc18e831b0162414a05bc3ab12ed02c600f816e80eb00dc184405b803e247c268891080730e0c0a881e8806f007c01c832d00b601d402c807f00320c7401b904b0402004c7a34037816e03642de85bb003e00e402c805b00fe07fc03a800d06b200dc02f82770062006400b80f104ca02c42ad869281b300e405b8359006e0ffc06c8402816301640ff831d07520b7c06880b105cd036601c801f016e00c402c83c705da03644da8595135100e600f805b00ea02dc006803100b201fc00c85310a8214f400b80f101c2042c1ac8325108a0ffc0a9843f0972224401c410b80b607fc00c805900fe01d400f80b7001a150400b803101e2038429e85310a5e05a43208649087e03fc1418629024e07a2070c31d20963e448168e891f9606c409640b780ea00340854075803e02e400f8185001a016402d807f03fe006418f80b711fa05bc1c0838303d2038402881e5054a045c0fa80b500e9042e02c805b00fe0c7418f807921223a1c07dc16711f903867958e39036a3d3a05bc05900b601fc00c801f063e01e40c280e1040216948284079863a0c7c15c405b803201e202ac055106e206c02d882480eb0164423807511b101e618e831f002602dc03c801f03ae003461381d9037a0d641a88013063a02dc0ff80c30fa6005c0d58059006209dc20a8687051e03cc1008f491e8e2f5c7a640f39cda3eb48258f6f17ba0eec15140b783ae007c05b40b980621ca205bc00d02de0e0c08581d880f341241008f4480b3007c05b801f00b20cb429c85ab045228ba02cc05906ba290a02cc0590ac6290a02cc01f01e60c9403c831d063e0c6c05c907d208a0fac02c871f1485016618e831b04023cec18f907d082e003c02c40b9803e03cc1f08079148620fc2d6871f00e608bc05c80f7070502e618f831b208e3b8c741902703de06c44734079803e01e405c80f3064a004429140b9865a14e4274838080f3006400f80b900f20caa05cc01f017203ce1988539148502e600c8079863a0c6c7c180110016005479d80df1d021d1c7e088c901c621c403c8816816f15cc11685ab0a720cb2056c50d0a1e107203bc01f00ce09dc086838080cf124c30e837e80c3104c33a405f84ee0d6401888910c9215242dd8283066218a417688de807303c415781a308d206dc05b4037803e10e427583308063104c1ad832a804731140de401f806e007c4b340218a8202ca00fc01f02aa00841ed835d01720182010c02302aa04ec01b831d0062075c21f8021072a0f741ef807f001a017c7a48eef015a00e202fc53d082e03ea018c023006e09dc0184039a1323a2c04e831480630c7483140238b82055400f8037063a008c01c8c71028e018402f841300ce0f4c1ee83df0d86003433f848f002e00c4112866f20cd019e01b801f02aa017c00c831d20723ddc0e284a10bbe41940068017112a39d44648fb501c6093c4324061828e) (ReplayFast.packedGroup 6 0x6c4240878701f5089617b80fa80bf14cc29784170f9221bc13b83630aca0d9402f4221873a088202ac05500323fc41178f0d008a0892117c01100a908b67f78f0d1fea04ec85e892f00160d4c72d422b8eda1df41344229883e120449442258e163fba111c4870ec108864748c131245086e20f80fc840f001c78b412f8fb204ea063c7950d190216103898880ab3f8c09780c71fe2088402a80850276053c85990d51fde087c00e821a80ab01547fa42219fae00340a790d5027642cc10fc2f71cb5031e2c080c6841b0aac2f540859fb202147ee412f9fe60154106812f1fad086e07d839d12b508563988150841b031c2dd8234840f42f409d41e1898e10fc2dd80ff07fe104c0f08c9e8407080402d41e189e2007a0a1c353073a15b202ac203018e3fc40f086c507ce3fec02a8ff702863d82101c0c70bf63fca0f0c5392255054e877815283bb09cc39341d7822e1cea0e3c13b05ea053a001c0030a25039e00180e6838b000c22f41bb8006180a0d3c0030669068e0018b64821f000c08740938006024a0cfc0030d5d067600187b0832b000c3d4418780060e3202ec00300b9061600187e882eb000c2eb417180061ae207ac00301e905a60018b0c82cf000c489415f80060a9a0aec0030d61056e00186ac82ab000c47d4153800623e20a8c0030f6d053e00185088293000c4774147800619e209dc0030b1d001600180048263000c46d412d8006069a092c7cf0b3d031e7f180c71ff102262028088818f031c7eb8131025a04bc7f88ffb02460492096c53d025a003472d80e1002e0432091c123179904c67eb8131027604be001812e82833fd47fb869f1ec104ee09d8ff2826304c40a0836b0249050600188f30f721edc3988539024a2f342028ff71ec208cc68e85cf027b06ac418413182623fca092ce5b000606c40928ff681171014000407f80fe022c0dd85f4827714f48b54133882e09dc437830b0f3904c62db8ad0818f000c0638fd70fb604be7fb8ff5036604963db86511ec1031e7fc85391fae0494063812d81aa3fba063c539001a453c7fb80c71cb5049e0018174818f06c40638f60824b071c7f94123880a0b5208cc04110a1045e00186bc821b093c7d1410b884603f6001862f0b1d03ee72d80f3800e3c32078c24f014d03960d980a681c306c405340d588460ada069c7d10ed5034613d8b74819f1c6434640cd8006175c3378387171a1742015c4250055032e0da80a6818f102c1198d1d0fde1b3439685fd096502fe213824f0fe6443c63940b1874a080418c40a98006114423340a78006053a015c0e30055027e07184e4812b000c439408f8a7e02ca042c00311e643bc0428bdb1eb902162128f9f0d6e0d4c0048e588103000c479407986d2185a03ac3d30f7901c6276893680bf13b42d7405b8006200202cc2cd0241015e1ea820680ab121c2458ff2807316ec200831311bd00de1a98753026100c600186be804722fc078401f8c3e1d143144003803e000c144401f8046000c00f831d0062015400680370e9e10fc00b827701e200e42888359002624ac0de801900ea192414182fd02c201e47da4039804600dc2dd843f003e00c401c80ff00e20ffa01cc023006e10fc3a7801f06620cb402f8056806f007c0118031006e00e441a8331003e008c0188037007220d43e98439006a029c348805b00060154006801701e20c74298853d0a7221140cf86410b52132c16581a3055e06dc1428266807300dc053841f003e008c018800300aa003400b80f1063a14641ac81bd0032016429e8539007101661ac801f065900e60cf867f0c82038416582af007206dc0728902806f016c00f803706b2289c1a74037803e008c0188277184e190400c8055001a005c07885a9006e01642a0807304ae0f0410e823f05fa004c1074059803e008c02a800d002e00c40788c2704ee190402d80190b52016201bc003006e0c7447589351262217c0408555013d016600180e104ca016403c84ff010a270c43c80cf12c102160428593135a155447a40858216241202dc01f0046016c13b8017000600c400680f1010a187426584150fa600bc28c80c70246090a02dc085003e008c28c8031082a1f4c0018055001a005c078833f065214f429c86410b52016a042c01f004600c40018055001a005c078831d016202140538439067e19fc01a83d907ae01fc32080fc810b007c01180b100620b7400b8c270c8201d401a80d3041a13f400c801f004600c4613864100060154006801701e200dc13280d100f2095c1e08c6d047e0bf4107892d10be033445e407980060c740708215203101d600f8c27004600c40018055001a03c41ac83d7037a016e00c816901c1015602a801f184e12fa02cc00304410156011801f0062075c6138277091e06f43e9835900ae0064006801706a2000c01b831d00aa3eb47e586ed1ca9015e2a485bb0c3e24ec46f40558006007c0de835103ae309c006802304ee006401b815b0fa60d640188415002e096c2a0848f0356015463885bd02461d9c0ee83050ec61a1c334866303c20bcc05f885e80ab19fc001831d04ca03cc02a89cb1102033c4b44055806e065439987a300060c745ee82848073000c18e808101962792011c02300aa015c2b983e30071015e00f8003063a0c7c18d907d184e003421b40398006)))) (q (q (q (ReplayFast.packedGroup 6 0x37403280fb00aa064c0d0833304262e9c15a828503fe087424084ab041e0bc40ea8f311df204e40858f351e6e16d412241d5890211fa0d0c0dd00ca03ec02a8193053e2e9c15a81a1050a08740fd8481041e0bf417881d51e5a084c23f41d58a8a003444287f503aa199429885b906c21dd45c3857b115a0d3a10dc21b18e10a1614f8ba7109a0ad206ec06501f601541428091895631c414f80dd01210a160328f2f050a019407d805520be2e9c15a821d03fe0a7c199864b0326083c10982ef05e204842408f7702722f0c2d8906320ca09162a18244850b14e4032828520bd0a1e5748e74850b019407d80550326414c2a28f77229e0a7c5d382b520c6087410781eb05de212433d427d873a248a139c27304f90a0e023800504fb1dfc1ce88068443011c11041d783ae31ca13dc5bd0605091631a85ed0ffe1882117c387179508ae1158146840f150c22e41f5808e0ce2092c3a504020492099c50b1ced03ee0a08065016b20ac797408d8e6a10144b9407b808e010c3c74065859e0192035c53906ce21da032c06500d6023403d80b5204e08bc81a800704da39a205ac01300f701ac0328193011a01ec07d8fda814302741a981b50142056a046c06500d609c47ed82431d8d019605a808d095a1e44375806504e102d605a813307221a92099c06b040e02d40c9807b1fe502d6138808d840e01ac1678ff280d704cc03587910dd612b40468065853e2e9c15a809700ca0472046c19300f71e441c984ad053e2e9c22d85e5041d01e63c882a900ca0ad2035c2451fae04cc0468245026602d40c9806b06662bf41c88383003612041cd8c1107ce0ccc221810302561f6c1c883830946120457e839b08d601e443b853103ea2bcc7d2406b848a04cc05a8afd07220e0c2518009020604ac3ed819300f60ccc1cd83bf07b201ac0f585011fe901ee1cd8383090230441998e630b7201ec0fa40b5811a0e441c1812b0fb6120408180b52002400c0d986531ec504ce13882451fae09c4122813304f616e430081c71fe909ee1168ff88267091409980131fdd04ce13882451d7e09c409982451e1a00f4002808b1fea14e435d86b31ff104ce09982718f220e3c2568ba7056a116c138413384f6091475f8f0d007a04cc0068e5a84f709147f74279807a00c213ac1b1040509c64cb852a84db0d4c0da8170848b0f9c07d41a183d206840f340b587220144122800d060e02d4270424585a20034122426b806200fc0218e9c81f703e407d808d040e090c762422d8d1a1e243b6842305f105de0d3901c81f7081c80d82071e3a08b407d8043040e407445c873b02ee251c7d3824d80123992116c0fb040e406c78e80430a721aec81082730d6503ee1038193045a3c7480b80fb09620034732422d840e405c11682550499081e135826d04d6081c1678f3101ea040c83441f58706128c1df851f07b2007c035859b0cbe07d4874420784d6081c136c0f90119081e13583e7040e0ccc1c8867315f902361c88afd011a0e0a135c24304d60b3c76b426b8486081c13581c71db109ae29c86bb01aa3b72133c25b1db1098e73e86c51cf5096e76e86c51db5069e1d281a684a7204c5bb8c48847b13dc61b4207847a004c10342458a3e145c1c891530a35081e10382450282071c0938e3a840f040c11e8013040e08f4116824c840f08f4122820704aa0504129803f038e3a9a12ac51f0559094e04588b90a1638ea126c86d09310916006823c81f7010c07d408986561204044423d847a001c11d423d847a415c07a8f2c811b02343aa423d847a040c117c3910a7208ba081c39115fa0e0c29c81030659090e01f8030845f1fc4117423d806200fc769422f870611ac19684a306ce00d20a9c15307dd068610e822e825704ac29781a10722147457e412b8a5e06848618afd025625fa11dc1271ce508be10782fb089508b61d788b0812b010c04a4207859e41540098f310283010c018412d83de04b2099c1b101f7075c5e940f58086022a079c1eb070e059a045c1170d95015600180551fe2022c0a080fb062e1db47f7821f1fe63f8c72d854b1ff20edc079408b80aa1534045400380aa000c2a5808b82823f8a001cff100aa017c00180fb1fae03d4103813b217a05243bc814f0f4a04cc116808b1fdd08b610f8fee81eb3f5c7f8805500be03d2112c2151a39000e02a81410006152c7f140039fe2015402f8fd701f60504103854f0a6614bc001421f86a61ada001cff91ec2087c0018ff6843f105c13b886f045a1e8432e86f2840f15347f1414181f63fc44a68fd681eb064c2a7852f0e861cc4883821f01ea050207dc05f1fe9022e299852f011600041348405040e001c77b879b1e29022e299852f1cc2398c71f80038466022c00140f5882e2f1a02fc05500be150c7fc85451fde3fc40a3876d176e108c7f9405f80aa15142a185471fe203ec11782251fd63f947f6839d02a203d439881ff00be3d7c7f487150f5d089611780551fe208ec09d90b3028e1df43b6814f21aa14cc5db841f080612043c38224847715147f7423584022b92117c0fb00aa15142a185471fe23f547f08fdf1fb20e740a380f50eda08044c48f09001e3e7a07dc0550a8e3f8c7f880551fae151407d8fee845309dc114886e81f7053c0a390d50eda1df45db841f04ee3d847fb8d1d17f2) (ReplayFast.packedGroup 6 0x3c78e80370f0e40743bb85390a86049215cc19d204640841d39018833b0ccc15d8425057206740bb86c5203e255c7b3419d81ae00440ce42bb86660ae40dc81770a863e9c8078539027604940078f1c857308b481042b78cd6235a150c0a7102a07f40f482ff054106760ef839b074a0e041c28f251e460e1c240819c85630d9c2a1863b0aed030e17d8307041e030a0cec19d0f6605d2106c53d0b6618dc10642af8086264a156c99311d20e7478f407980f209c2122c9830a8e09142df42a987020e14252886c827f00143934087827e021a143c423043909b61b184ea81a310a4068426b8b76248c0cd88e884d31cdc7d34261813a18540ae4253a2321b943b4877704d1091e20c841b055602dc45842458a7a147c1b3863f104d08d62a1853906d61c7c12285770c7611d210ec3a504022e0210cc3a5046907863c582528377061c7f841958a7a03520c2c38702e905de8079017203a05dc78e800704da399203bc4170a7a04a403b4037874a080401b416386a6226a09ec5a50cde067c0408149070e1ff43da86e70b19039621380e4825f0a5c6774117808a01047504111852607a204ac0130129043608b872f0fed034612780d081ff093c0c240f5911a38b2073c1b500b503960a89107049e31cc09e812e81b3059c81e40b982ce3b3a04ac0d9012a02e41438f0c8173036404a80b90722090c75040d98282025407f8019002e0a1c7fc8fe3021a0652053c1e503ce0b8c06c8654812b02540728f2e812b039400b8fb5012a07840729065012a078407284c703760444127906720c60aa4830409581ca029c2a085bd01220fac7f881630a92419404a9038814f039c07a82870172005c07f800d070e0e4400c81bb043208740538c151e6d08761358f08814f176c053421984323c6a07ac0e51e5e039e10e80e701ea005c07f902103f63e9a07ac0e52032039e10e8247050e005c07f81bb01ce3fe407a907281cf00a40fd8fbf1f7208040734247843a00a407281e120ca0874072801703f63ed210ecb57043a0444143801901fe05047f5421d8bee044405c8387072200640dd8219a07a3b240f78166822303941304095849e025207fc549087e16ec07f879f07fe12741c0834f192a04420fdc24f032907862a4874f03c2152421f84c70e9e16ec00b80ff07fe128420981fb003e0d64495869704320bf432441bb898e091a072c09301ca005c78040e58376024c072821d032600c40208ea103f200343a784c700e62b046368c46837706ec04983f9008e024478641bb843a024c26382471e723cdc79a8f330d16093c0dd40cb849e032a139c18f11aa0642072c4c701c9098e0068e3481cb0874072854502a21cc40498f331e3a06cc26140e581ca005c0498f00848f09cc03f825504c61b0a072c21d055a10fc2dd82af01ca091c312862b01263ccc78e814f036616942ae40e5843a024c79980e51e390abe3a782ad801a0ab410e82af049e40844a69072855f087415683f9008a029c2ed8f1c84c70f5c13142ad86ba09cc12a807f184e0d3c1ee8262854f0dbc153421d80320872154c68b03750a9e022896e854b1b640ad42998a820a62151c41309810a3e1ee8804851b154447140a1807a0282084c52f021101fe2a2807e82530e2c09440bb89aa02ea10bc4a9042d0626183818880cf0e3c033428b808222a2144c3f308990a1e34a87ba805305e401440eb8a6e03aa13dc539101d09ce3a78545098e01fc21c835d0a721f5c61342638a8a01fc4ce8bf1061a191210ec0931e4d081e546877d028d07ee01a849707fa134c36d41a186a605c2083c00f040d037631c85f0811b001c72340498f86159a013c0e3004d00a60fd81a100ca00a404680490d961b543088f76811b00a406e806500920872014c029011a0374032813720c20244083805483f7037400981fb00ca012482941fb811a415c00980dc834302340d08fb900ca01247da40298052019482f808d009241a20fac0071ce5022e0d9805a80930194045402981ba001c0fa808d00ca012401481fb0117022c37d804700a907ee03280dd011a07d401481370026415c2128bf70a1500a60378dd11baa00a48304049811a01241318041022e022c39784671cf104de0038e7880530874014813683eb071c0fd808d00ca41847dc81f500aa2e9c15a81ff03d62ba40048e7883f70374003801303f5098e046806520c23b541318e7483f70234032905720a639cc03286fb00aa011c0fd426380ca1bec02a803f03f5081e0038e5282671cd420282db066103a6103883f01d1023604680dd012201940038133000e0ad40f58ba703fe098c09381510b2239ea131c1a31c8904ce15a81eb174e07fc2e0888504760a1c0998ae91ced04ce574810b04c50236032805501ba001c046827b0266088429c86bb00ca03740038f7720ca39d428586fd001e027e04f8fb48267414c02381170a1639ca046c0dd000e0234032805520be011c08b8132820f011c08b850a811b06840328055020e011c1398489008e14e435d808d1f661cf482d42458a6e0dac07541078342019402a80dd1f6a14e435d9065020e1cec63981b1043b001c73a41fb9172142a0eac1b10ca5068600780dc827338c40068efa81f7120414240dd80ca03ec02a80dd0272019407d80550df60374032809320c104e637d8f3281bb)) (q (ReplayFast.packedGroup 6 0x1f3419840e98cde15bc040406383a203a42d3403b83a2169c3fc836b0e3e2f34031803a83bb01040ee40bd898e16f405e867083bb0e740ee8387103903ae31a80eb06a208145c68702840b02ec19085ea81a303447da407b80f60a2c7f8416b852605ac0f24137826e3cca0f7c00d1ce9078602280411d4d044614e811083970a741e684a3056d062e0f981cb031506e63458c4a836f143c1d982a8805b00b40f241a590123cba03cc03d00f1063e0ba816720e1020e09d808121de42f40414185a0b20a1c83b416d8a82020410187b9035603360c7818d046207ac066416b83d207cc14d8032822b150c08a41618a720ac2087c095021d052e287820c8253040480a410982f20092080c011004901360b5804c81f7121c002878b0efe08bc1bc40df852e2d12038c5b70a7a105c43785350252019c084807104ed036e2ef86da819f0bec0b040258372009400140c3845614c411040bd882a129c06d823d0545027602181b680f3001407d40258016027405e8079004a06e41b783330426037c10d84c71e723cd40a3866f0eda1df460f809b06a23a842078491005e19fc5f340bd804a3cc403c802503721cdc05e4079804a3cbc04e81b9066606940128f310372027471a80791e7221ec09d810121aa42f43ee839b01863cdc2a580cf06a63ccc29c81150551033e06780bc8187108c62480c316ba0d443158f330a8e14e44608877035601f4750410183be02f600a8f00804b06e40638025037205b401280bd037103ee3b781e0817b035c018803d017a417c07d9064817b0ccc05e8ed7045a3b72012c025018e06e2012c10102960274092906303720ccc10880df113605441a98024829702740928e748203024c080414186aa21b2080c1b9013a089c0808333029641ac82f906f02c602f444d90691dae0d4429c814103de0614122414b820206e404e82270666058c0a590630422037c44d8151004b1cc4017802482970ccc05e889b0d1a054407683510dc21cc40a585470a7205044c185bf045209141c385770c7a08140f58175101a3b6a122c3830652126c20e4229802a3efa0a5ced903de052a113ce77079e109400a8e50820302740dc822711360d4c080905f20c20f3c29c84231071089e0808e7484430e7c126419b81fa066c13e416d84ee107c1e7410f8a7205b2080c2710f220e4c37584ad05a60a7c22d8687020102760dc810f00aa0274110801f1fe5088604e810f03720154786853d01ae3fe421186b306f600140dbc03d1d7d027608781b900aa06dc7f98ff70372015472d8f0d06660b3c7fd80bd0c8600bc7b08ebf046619bc04e81ef1432089c5c941b79e1a1c2c01e8ebf15fa0e441cd8383002a12045798fa2821f06e4110810f036e3cbc023828304523cc20dbc10f0372007c798853d01ae3cdc21186b306f61eac002410f816a06e419980bd0922043c750402586a241847bb8547046634740d5802511821aac534401f859e007a0b8c353036e05c2110c26f0373006479681b90032085e79680bd04f23b4a10ac3910f7502f61c88afd017a0e0c3dd83b901ee0f643aa40bd87222bf41c184ef0179043601e81ef021906e60499052833b0e241bb4177842a11920aec0911e1d01a61ce8068829705f41a281808237129408d41418a72151c12281158a3e18ec1b388268187108c69d4087849e246203bc0030282045478e901b018601dc0a59019124a1d8402283a11fae12040ae829f174e1b940ff8086829701945ab4097812e0af203bc00300ee050604a9016824b02540d2407780ee04540a0407780ee00340614077818604940098076825f14f451888110f5a1a12092c0c3022a406c80c8e651e3a0064807808904023b1401e805d04c21cec1cd8bd305520954258408987222bf41c18343011104860978120822b004c061c003202d02f60a58afc80ef406c81182231e3901a6020896a806f030c150401f80ee01a2001c01f006e02f404882cf0442000a05ec037059e4062034c1250339007e05e8177006e007c1b78003008e0e74135401f806e007c2dd8269042d007e01b839d0666001c2dd81b9098e051c3b68bb7183e107c1a888df07fe1284209844901560e543008a2700d2007c08a84bb03d105b62dd8001082605b446f84a1089209b61ca833a82db10ec136816c83730e740dc826a82ef02f40bb83f904d3011478e4217873a0dbc10b82ac849b011415982178336248a0bbc39d0022003c0bb41b980823b120bbd00f204640840698fa6817b406405e8177006e00e40a0cf1d02823f5a0bbc0bd002200dc2dd83330c0205da01cc4a9007102f605e9019066600dc0d28f1d04de3f5a0cec3330a7a06720d2c4a9177e1eec3cb83bf0e42085a05ecb3f2032408c810868b001e3e9c06984290c0e0e6c0ff8afd03d21b1c05e8098833b105c2db886f04ee019c29a849d08a611c408441258a7a105c437827700ce04a424e8433006903ee21183ce806f406c092819d203209a4092819d2032069478e8015201e03ec81085b90c02407401b824c81f70e742118bad0a5a03ec02a41a5824a067480c800f04d1067603c8fd7033a3e9c21281a5055e3c720d2c065167d06760328015201d0496092901a81a710a412780d3034903fe21480fe824b067409290230c164062092c19d03720ae48118fa7201e406424380091cca) (ReplayFast.packedGroup 6 0x1a4251845a80d30004011817302de08dc0fb81f30056310c0198099015607ac1c3804b00d205b476940698002008c03a86c50a7e01a401f8ff31ff201e4786409987160aac0a040698002170412d8ea11dae0a1c76f404b82e607dc0f98c43006605bc1c7838b052601a40f4804b05ca02641d980b705560d5205dc3810706124c05b402b804605bc0b9838703d600ac0b390568057008c0b981eb02de0e1c0008075032600ac2a787db017602b4073803f017e02f4065c27902ce3cca05fc1951ff102f60b981f702de0e2c0db816b055621b411c84570bdd00ae011817303d605bc11b838b070e0004015802d017a0a7c37584ad10ce0472016c5b302de0e2c29f8247005a08e406e402b804605cc0fb81f303d605bc11b838b070e00040c980bb029621b4043802b0066001c05580bd815a00fc7fa81a71e1902b60b38ed8815712940ac829b0239021e0b7838b0176052c0b981f703e6065c29f80ab06da08e419783cd0066178c174862280eb02f4038402380463ddc06980ad0047008c00080750196008c04a8087000214fc06f82d70356005c0f7905f017e3ed206fc023010e032c04a81ef20be41840da80bf1f6a00c400781a480eb14fc05980748197021c0659064810f000429f80b30046021c0008075812a25cc1ae8017184e106438d827b089e01d436140cb81be008a043c0d3010e0fe40078116810f008c006809501be03d407180cb1db23ee48398041010d032e1fc80411d6e032c76e40e3a0d206d476b8fb720da01040eb40df90c20002055c5b30a7e0644055827280d3169c0e887f9179a0dac62880688047008c069c08f000102ae31c81828143310c01640698bc615fa016c02d03e61d9c0c6402d805a07dc088402d805a0642015c1cd17c1008e10680010a7e00ac01181c901a5008e000802b188601a405581930046417c73a8339034a003c7da80ef084a038c0509065050209941278a6e814314fc2d983e901d500ae034802b00460ce400381a4805701a4055888d20be418473a802b01423ed40078f2e81a707443fc871f179a0dac2f1828f0afd01a603480ab898e0002034ced301a63b52000c19300d200040fc852901560792000c06901be00040b78173001a0e1c47f81eb002601fc0b481670dba3ac4725880d1dfd037e01080de80d3008407b8068829b07240f281e70ea209040c840f7800203dc7be41199d660fa40b38eb081ef05bc1c3817303d605d41c787ed00023aac7c0811904863d8206fc0df00023dda06fc001015b2234755406980023ddc7ba80691d5502ae009820f18da0622000c021000202b406f814d015a02ac00080df8a76062c1e1807e81570004056816f02e6004c1c787ed03d60e1c07b80ab007e066a055c11904f2037a03fc53b012a02ac03f40e782ce41a2056c0ad20b200040b9816f071e1fb40f58387015a039c0ba905d023205b601f8fee81cf3b4c056c00101ce05b40b78173070e07ac0568edb007e05cc0b7838f0fda07ac1c383e70a76062c7fb811920f22fcc0dd8f35030a04c40c7c2351cf502b60b680e7031e02b20ddc17303ee05bc0db816b10da073c22b83670afd063e000816f070e05cc0f5803f081614ec0ba818f1ff61aec2428ff8831f00040b7838702e607ac0ba838f0fda0464076868d1f7e017400780de815b0004205817303d605bc1c3855102ea3b7c24280ac82db05b40a6c14d000205bc0b9838f070e07ac3f6803f1fee04640c7907882db00040b680f320ad05b6073814d000215040b78173071e0e1c0f587ed007e05b408c819b82ce3fd20b6c083028e017406f800f02ce3ee20a6c00101ef03cc76c40e781ee039c8354097812e0492073c0011db6065c0b78173070e039c0f5803f1fed025e25487bb012e2efa07bc0f700023b5c0b78173071e0e1c0f587ed02ea41bc0a3818702323fca07bc001017a00040cb816f02e60e1c07381eb02ea03dc0a34133870e05ba079c16f01e605ca08cc4ad0e0100fe01f82a52155039e254874107f9037e0ba8f38815b3b741f48ed88003008400080ad20a600c400981a480030004056854120be0ce40d2800f01063ed2056c0ad111a3b6a056c88d01be15040008ed31dae0034056840b1c5a3b6416a813301ce3b7c3608ebe81bf0004069c0310082045c76b800f0e6e3ada068c5410f4e1d2c06f823e8137011416c40918a6202ca000c021012a000482c8edb20c6008e2a081dc800302540009053012a0532000c0010122008c0dd8146804700040488147023205b419c4001812a0834000813b0f9e008c832906704323cbc003800f01a239d2011c1470efa025406180230426026c7504023801e223476e8edf1d6e0e7406940018a8216ec00084150cfe008a0b6c0471d7d008e2a085bb0002101409d86d302a2008c76a906701d205b41188f2f1582095c003800f03d606ac0028e751f6a05d40278026804716ec0a787a5028e066c00380230232150c108419b822e066a011c5bb000e003c01181191dbe38b475b80fd073a19bc071841f0b960cdc53f42119c5a087c76c41bb83763b52106d053029b223476941158532079a07bcedf030e3fea05ec541017902ae08a835d08e9019e8618413042a019c1c880b70e4603dc055875480770024003803a815b15142a0801306ba25cc6138475015a053464a42058f0a))) (q (q (ReplayFast.packedGroup 6 0x40e2031c5410166005481c806300263c9c038807f8ec2088c2408285208501c600a9039008a00143bf8a8d0712249475e40638042018c766801520720104009819d1e4d018e0108015207207e405680131e4e005c022815b1f5e1b4437a80c4807f00fc7934049840a047a010c095004240da01fc015012640e2010c021098e40fa010c095016a00842de9043012216ec01f80152072170408a800f03d6183c07e8eb508523b4201fc0152072030c793402b802a02da010c01520720e740a3876d0efa03f460f841f06a2100c2408373070e06f200ac015004200e200ac015005601247f18015005600fc167904300c640fc3dd838702ea07ac04b81e480c7131c01f4049828e005401581871d9100fe00a802b207500ee00f8128805704040728019020200ac044800b03b600ec01f8011059e0f0c0578125098e190c79a814f0f86037c0248ea30ebe3d0c337858d146e162a024c14f0f4602043dc80631c663c642d283530abe06ac055403f820201bc092809c807704040158089001600ec7488ef302de05cc1c381eb002204c47a7403b81e60402015c5410201005601581010a820052017c1bf0a8e034a00ac101005e022400a809d01d606fc5808031007a02043dc8edb01563b7a00ac101002a00440ed802f078605cc07181eb02de0e1c00c80bd0076035c79a80ed02ea3c1a01dc101002200640b7838703b60f0c0b980e303d602f400a803a805f040400c80c900220054017809d1e5a00ee11680ed1e0900ae01c802b0a8200ec81b8083009100ee01d8e6b005640dc2a080b31d9205cc0fb81eb02de0e1c1028f6d0262035401f8f2720823f8c0b080be805705bc0b9838703d601c401580d880e3004c793817303d605bc47f8541016601fc13c80f4809305cc0f5816f070e01240078116809305cc0f5816f070e15040598f270172045c098814f00120124738402d805a01c208bc1671f61029614f80b30b6a0294334411183621152065c0211d9a0104065410d87da04260b2814e8207071c83440f9824e39da07bc01f201d03d609980b881df08ac78040eb82e607dc29340e7838e008a072c1db0a820f0c06080e38a8e070c2bc825d0b420a5204ec5410166027401840df80c63c4a06ece65001a405a069c5a10af1033604a905281970e743bd815506a21de43ac81bc817f21b40ab811a817b059c79f40bb808e1f2a05bc88d2071028629e80a0816b007c0019010815b00040068e6e804b150401240ab8a820332053c059023e1284262404b8816012a031c0b500c602362638f3480c7029c0128077011a053c86a80f91df2018c3d740a7811a3ce40a787a500023c9c053813d1e65029e29d81c3019902660d782490d9902360468095059e3cec415815c811b02340128099059e0e742a0814701fa1db43be841f183e31c41a8832d070e320c059807a814700940d581c1038638dc0d08f4681330b3c797408d805a3c9a044c0b302010196000806480fb150c30d40798002000a03ac233025901c6011800d024e39fa030c06106ba003429c8545012a01c474b801701ca395a038c02300c2038412780171f7d018603486c520f500fe0b9816f03d60e1c01f4039803e01da017c791095a1bac14f8ba7056a1f843ad401f803e0044084401f807240e4017800d1cd601c400f8061207d01c60098c271e4e0e1c1034061a07a05dc1198f6c803f007c03c802e8073007c017800d1cd6025481d80131e4e0224764810d00ea40f2017c01f206e00e481c80611cd605e4017903b02f201c42a185392256410c111860b1e4e003c7d5402f873a01f40178ec880fb39ac038810f10563f8a038d03d0962050a030c01f206e00e481c807120760e740ef806080e30e740038f27008a09aa01cd037003e00e47358071207601f481f815102e203b4398903d1f56021c76487071ed9021e007810280fb05e42c086c5025640f42588ec906a62f743c1807c80e340dc2dd860102e240f201cd037007240ec076806180123eaa01cd037003e0b3c2dd80710072410c300903f1fc619bc81e8151033e0c441c38f2700c202ea03cc5490b0101d62a4858100d302541ae853904aa11d2017c04104d5007e0bc8101003e00bc81c81470afa004c793402f82f2040400f9039206e00bc7d5817902020214820402f82f2040400f9039206e05e4080868d0f2a003c793401f82f20404820801f012a40ec0448ec900d2005c7d5401f82f204048209037003e08b481d401f82f2040481b8f6d20820b3c00f9043207e00bc321868b046619bc4058bea80d3025481d81470d6a057c240803d01463c9a031c1eb014d01460468efa809708cc074402d8052008e03b80018002023c011402b80a201a2011c079005a008c0158001032602640b7817300ea0e1c0f581670002008c7ba8f7b1f023de47bf804b0846087477c402d805a008c000853f029a07ac031802b02de0e1c0b38f7a805b00ac0118001010e1b142fb8193005a05bc0b9838703d602ac08c816702623bfa055c1671c95021e01180010d8a064c043409982e607cc0b7853f229e153c62181cb013100b62d98601005a001c043402b805601e6000802300a201a40b7801302e607ac1c380cb00460144000816f02e60e1c0f580ad00d30c0c4b985d5133900ae0158023000205bc0b98c43071e07cc0fb80330132) (ReplayFast.packedGroup 6 0x11841e284df096e0d5a008c0230126004400d808c8023131c00d8011001e3eea00dc0250b76005c00d8011000a008c0a7801f0442435400e8009001e38d2012c017000a006c0088023029e435400e8009003e003c014814f21aa051c3be813b217a391465e8e7f198239f471a8d1d03320acc497837503661374241842107920d5a00ecf571a3a06cc0d88fb91ca214e400380ee8037005c04a80111f66002400d4011803a0014000814f21aa00440128017012a00ac0be81b320ae1b1438b402b800a007400b81eb02f628bc02d401d800a053c86a80810f72004401285f7002e00a404a809902fe06040d981ad003a092c82e8dcd1b92415c362905903da19bc07481130b9a118c26c401d829e435400b818103d60014273813a8023008c01880410022051c3be80250b7608841ce80fd083e237c1ff8481080a0dcc1c3802b003a1c7c09b402b800a0044000802306de05442068055098e009400b802b02220432015c005002e00a4000810f1db63b7c1fb80e8804b001400080230062011400b8095098e0054012824f00561c5c79686d703e900ae0428025a0ee3cdc1128007036239f2011c0030046054400280250eba4182012c023000a00a483384c71eee418c119822501d206c42028bcd1ce9008e01180790009008e00180cc8037007c739401780460012001c0030036085c0028001003601dc00b8127000a000403b813b2166098c0028bd3001a044200bc01b00d200140008077029e435409d90b305ee1b1400680171cfa38d40fd8e508037000c005c005000201dc009800a8033071c82b400b803e07d2001c00b098e006400280010006009400d8fb6804b131c002806520de03fc83686c50205006e002800901f1002e0028001000600540058075000a0ce4093803d1cf6001c79a400b800a0004001801b002a08cc0028065038e049c0a78149005643543fd866f01d2060420281eb03ca195c0ff839100162f34716401b800a000400181c7000a049c76d90710ee639ea00cc015000a0004001806507ce006400d822d038e049c015804b004a41da015cedf20ea1dcc73f4025831e41c200dc019002a0014000800301da049c0a790d50e0e3eec0048e7a803300140008003003200140008003000a071c054822d01da0ce401e81370d8a3ef40078f36803314f400c85c1000a071c1168266803321dc1c88afd2186148c1d98056802b006400a8011000a000403b801b1ef621ec09d90d521660bdc11a8e44803700140008077000a00a40a7813b21aa42cc17b800502d22ee47bf8f811c8a00140038ef9043200347ba40199ef2005600a8005012a000403b80290032006c00e80070e3e0e1c015802506d6150c29c871f000a00a40158bcd099e0e641ee857b03a606ac2bb863d0e3616ec26380950002064c017800900660a2401a82fb05361f340fe80a703c500d612f87928067036c09080cf0f0900be04a8029000201ec25a88df038a107c24880b10e2d00ae00280010326049401b4025805205243bc8bb9004a04e474c802b1df900965468f971f2a08647c1401b802a0064002800100ee001429c84c7012a00a40a48bb9003601f40128e4d1c8e393c10c8e30804b04ec859814f21aa06c45e984c28037003c09d90b3029e4354002802900360bdc727401b8a7204ec85980810fc6053c86a8095000a01f417b8e4d1c8e06e471e4019800a00440008077029e04ec86a90b30032001c17b8e4a803300440a38eb100ba3bfa00ac0111ef600942638005000201dc01480110032002438f8bcd0ee600541c38405040e3e4c0ba80e902f6080a00cc005004a0804037800100ee02540c9801b010e068c04a80191c8d009677c8005000201dc008809500523dec29c8007001e019c01080511c9e38f472480ff073a189c726810f00a90086002800100ee007e09380048033030c7244015840202540008f9b1f1a3d6c29c825904da1dcc1d2814504fe00d47cb8f9d0f8a094c34d805e8023039c002400b81163b62002c0310072002c00280150022026c7f880431e5d002e00281db0016151c0e1853b05ae00640fb825d003e00cc10481a905d6016200fc53b005e168441f825080330014060800b800a076c010820b001600640368135003e00cc012874a803f08242b84019800a002c00c80210416005400f803b007a3bb471781631dc100ee79d80a300e5007e005801e80430014008800503f2002c0ed85ab03ee07ac00a80af003e008401e8eed02ce0e1c0de801906a2226c77040219e8e3a942d2816700a6013c4fe85410409007e020804503c238a410f80191d45001607b801f011e008400f8063002a40e400280410f82001c0078e2b1d6a182c10f904301423b3a002c021003e00ec29f801520720014024877f080a1f4c0f8838707b604143c680a5208500ee00f8015207200c402380bb011e0152010c0212075007e010801f0076007c0318021002a032c81c402b808204fa00fc01f007e01c403f8063002a00ac81c407f802a40e42448063002a09f481c407180c6005481c8047054e00ae00787371f41007e015801e8093005481c854102a612042439043056a0a7c0fb8048803f3b2481f80710816007c00a903900ee07e415a82d5208501c600f8ea901a23d92031c039206e004c79380630042005481c8f71124a3d7c793801500fe)) (q (ReplayFast.packedGroup 4 0x3ed2004c009000a005c001800d1cea09d4797400d800a000400c8021004900060088017000200340174001801a005c009801b005600cc002800d0056005c08880130002064c0ec801b0a7a00b401182d51e661014146832e8067024c00285db09220422015c01b002600140058017005214e403086c5090e001400680fb008a3be479a81d51c69006e001802b002d002e00d8033006a002c00190650e6e003c7de403580363cdc049800320c900ce008906d00370044002801b00663cc401a80091f6e00340a28018806b00440028001005e406a019c011000a000480d8007005f007c73b401b8006005401780190846001409d8147067242f437c8789067a0fc41098371001e027c00d402f802e00ac0a3800d0afa00bc0098e34805f00140a487fb028e1e240a88731027642cc01481b101c21fac5e080f103fe07ac0f18291005e3ce40078fbe805f334c2438a7a8057007c0f740258056234c71a4023808a03ea00cc019002e00140018023005241748298123047500660028019002d008e00890548037004400d80071ced006e0018023004a00040038e811992331c7338147038e006a012c02302160092015c0011cca00a473f4025804600940038e850b3a041a012c00100520372011c0071cf9006e211876d0f12312419e881307e2) (q (ReplayFast.packedGroup 2 0x1400b80090006001c03780010032005409d8151006242f43698731001a39d46ea8fb503622f040ef882f0c12009c1e283a30812101c026400d800200640048007000a005c0a88731006200a40058737003a01047df8e511f763adc16a821f080a04bc7dc40098002006400480030426077c0188f01008a) (ReplayFast.packedGroup 1 0x880010032054400b80050006002c00f875d1cee41a400385390d8a0dac0188f31018e11d401e905f00d63b5a001c009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31488 : (runProg 6 (evenMask 217) (s31488,get4 s31488 0) p31488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 1 [57, 58, 60] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h54 h55 h57 h67 h69 h74 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have good : Claims4 f s31488 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3874,Z7455,(R u1 Z13 1)⟩,⟨(R u55 Z1167 55),Z4772,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5684,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6604,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z320,Z4115,Z7773,Z320⟩,⟨(R u96 Z1445 96),Z5043,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,Z5847,Z2295,Z2295⟩,⟨(R Z3206 u118 118),Z6848,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z626,Z4303,Z626,Z626⟩,⟨(R u96 Z1646 96),Z5231,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),Z6098,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3432,(R (R Z7057 u25 25) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4563,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5405,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2680,Z6338,Z2680,Z2680⟩,⟨Z3680,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z159,Z3985,(R (R Z7520 u25 25) u89 89),Z159⟩,⟨(R u96 Z1235 96),Z4848,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2197,Z5720,Z2197,Z2197⟩,⟨Z3047,Z6702,Z3047,Z3047⟩⟩,⟨⟨Z359,Z4159,Z7816,Z359⟩,⟨(R Z1515 u89 89),Z5070,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2334,(R Z5887 u74 74),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6890 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4367,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u98 Z1749 98),Z5274,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2482 112),Z6144,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,Z7088,Z3462,Z3462⟩⟩,⟨⟨(R u67 Z972 67),Z4625,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u55 Z1993 55),Z5505,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6394,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3759,Z7294,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4027,(R (R Z7586 u25 25) u89 89),(R u1 Z201 1)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4906,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2230,Z5765,Z2230,Z2230⟩,⟨Z3099,(R Z6750 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4205,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),Z5137,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R Z5987 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,Z6937,Z3327,Z3327⟩⟩,⟨⟨Z735,Z4435,Z735,Z735⟩,⟨Z1797,Z5308,Z1797,Z1797⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6198 u74 74),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3512,Z7142,Z3512,Z3512⟩⟩,⟨⟨Z1018,Z4677,Z1018,Z1018⟩,⟨(R Z2029 u119 119),Z5562,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2946,Z6442,Z2946,Z2946⟩,⟨Z3800,Z7362,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z288,Z4069,(R (R Z7706 u25 25) u89 89),Z288⟩,⟨(R Z1408 u89 89),Z4948,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2253 48),Z5815,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3150,Z6790,Z3150,Z3150⟩⟩,⟨⟨(R Z561 u73 73),Z4247,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1599 96),Z5184,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z6034 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,Z7001,Z3378,Z3378⟩⟩,⟨⟨Z775,Z4499,Z775,Z775⟩,⟨Z1850,Z5368,Z1850,Z1850⟩,⟨(R (R Z2652 u50 50) u51 51),Z6272,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3619,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R u85 Z1070 85),Z4717,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2073 112),Z5624,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2986,(R (R Z6522 u25 25) u89 89),Z2986,Z2986⟩,⟨Z3854,Z7410,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3879,Z7462,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u85 Z1185 85),Z4779,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2143,Z5694,Z2143,Z2143⟩,⟨Z3026,Z6628,Z3026,Z3026⟩⟩,⟨⟨(R u67 Z331 67),Z4127,Z7780,(R u67 Z331 67)⟩,⟨(R u96 Z1452 96),Z5056,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,Z5856,Z2313,Z2313⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩,⟨⟨Z634,Z4319,Z634,Z634⟩,⟨(R u96 Z1650 96),Z5252,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),Z6108,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,Z7068,Z3437,Z3437⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4573,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u54 Z1934 54),Z5414,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2754 54),Z6346,(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3704,(R Z7262 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3995,Z7533,(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z4862,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2209,Z5733,Z2209,Z2209⟩,⟨Z3051,Z6713,Z3051,Z3051⟩⟩,⟨⟨Z379,Z4169,Z7822,Z379⟩,⟨(R u32 Z1522 32),Z5078,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,Z5958,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6904 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z678,Z4389,Z678,Z678⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5288,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2487 112),Z6160,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,Z7099,Z3489,Z3489⟩⟩,⟨⟨(R Z984 u81 81),Z4635,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2004,Z5524,Z2004,Z2004⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6406 u25 25) u89 89),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3763,Z7312,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z247,Z4037,Z7605,Z247⟩,⟨Z1368,Z4916,Z1368,Z1368⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨Z3104,(R Z6756 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z512,Z4221,Z512,Z512⟩,⟨(R u96 Z1560 96),Z5143,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z5999,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R (R Z6960 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z739,Z4453,Z739,Z739⟩,⟨Z1808,Z5332,Z1808,Z1808⟩,⟨(R u113 Z2615 113),Z6234,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,Z7149,Z3566,Z3566⟩⟩,⟨⟨Z1027,Z4685,Z1027,Z1027⟩,⟨(R u48 Z2041 48),Z5573,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R (R Z6497 u25 25) u89 89),Z2965,Z2965⟩,⟨Z3814,Z7370,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4079,(R (R Z7712 u25 25) u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1412 u89 89),Z4983,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2260 48),Z5823,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),Z6799,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z588,Z4257,Z588,Z588⟩,⟨(R u96 Z1603 96),Z5189,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),Z6042,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3388,Z7008,Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4507,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1859 98),Z5376,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2664,Z6288,Z2664,Z2664⟩,⟨Z3645,(R Z7207 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4727,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2084,Z5649,Z2084,Z2084⟩,⟨Z2991,(R (R Z6532 u25 25) u89 89),Z2991,Z2991⟩,⟨Z3858,Z7420,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3885,Z7492,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1209 32),Z4793,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2162 u34 34),Z5699,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3035,Z6648,Z3035,Z3035⟩⟩,⟨⟨(R u67 Z343 67),Z4137,Z7797,(R u67 Z343 67)⟩,⟨Z1466,Z5060,Z1466,Z1466⟩,⟨Z2318,Z5862,Z2318,Z2318⟩,⟨(R Z3258 u119 119),Z6863,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z644 u9 9),Z4335,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1654 96),Z5257,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),Z6120,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,Z7074,Z3445,Z3445⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4587,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u98 Z1957 98),Z5440,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z6358 u25 25) u89 89),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,⟨Z3715,(R Z7266 u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4009,Z7544,(R u67 Z175 67)⟩,⟨Z1307,Z4879,Z1307,Z1307⟩,⟨Z2218,Z5743,Z2218,Z2218⟩,⟨Z3077,(R Z6731 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z401,Z4177,Z401,Z401⟩,⟨(R u32 Z1532 32),Z5097,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,Z5966,Z2343,Z2343⟩,⟨Z3319,(R Z6911 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z695,Z4407,Z695,Z695⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5298,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2508 113),Z6168,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R (R Z7121 u25 25) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z992,Z4643,Z992,Z992⟩,⟨Z2016,Z5537,Z2016,Z2016⟩,⟨Z2920,Z6416,Z2920,Z2920⟩,⟨Z3769,Z7326,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z255,Z4045,Z7612,Z255⟩,⟨(R Z1382 u25 25),Z4929,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2239,Z5788,Z2239,Z2239⟩,⟨Z3115,(R (R Z6768 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨(R u32 Z1574 32),Z5147,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),Z6006,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩,⟨⟨Z747,Z4463,Z747,Z747⟩,⟨Z1818,Z5353,Z1818,Z1818⟩,⟨Z2628,(R (R Z6250 u25 25) u89 89),Z2628,Z2628⟩,⟨Z3591,Z7155,Z3591,Z3591⟩⟩,⟨⟨Z1031,Z4693,Z1031,Z1031⟩,⟨(R u48 Z2050 48),Z5580,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6501 u25 25) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3821,Z7376,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z303,Z4091,(R (R Z7720 u25 25) u89 89),Z303⟩,⟨(R u32 Z1420 32),Z4998,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),Z5827,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u54 Z3166 54),Z6812,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R Z613 u74 74),Z4275,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1607 96),Z5203,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z6066,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,Z7014,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4527,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1886,Z5389,Z1886,Z1886⟩,⟨Z2672,Z6298,Z2672,Z2672⟩,⟨Z3656,(R Z7220 u74 74),Z3656,Z3656⟩⟩,⟨⟨(R Z1116 u21 21),Z4745,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5668,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2996,Z6576,Z2996,Z2996⟩,⟨Z3862,(R (R Z7436 u25 25) u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3977,(R (R Z7514 u25 25) u89 89),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1219 32),Z4836,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 Z2176 98),Z5706,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3043,Z6666,Z3043,Z3043⟩⟩,⟨⟨(R Z350 u69 69),Z4147,Z7805,(R Z350 u69 69)⟩,⟨(R u85 Z1501 85),Z5066,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨(R Z3262 u119 119),(R Z6884 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4345,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),Z5267,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),Z6136,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,Z7081,Z3454,Z3454⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4615,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1974 u118 118),Z5480,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u55 Z2807 55),Z6378,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3739,(R Z7272 u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z187,Z4017,(R (R Z7580 u25 25) u89 89),Z187⟩,⟨Z1348,Z4900,Z1348,Z1348⟩,⟨Z2226,Z5747,Z2226,Z2226⟩,⟨Z3082,Z6741,Z3082,Z3082⟩⟩,⟨⟨Z471,Z4189,Z471,Z471⟩,⟨(R u96 Z1546 96),Z5127,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),Z5978,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3323,Z6923,Z3323,Z3323⟩⟩,⟨⟨(R Z720 u74 74),Z4415,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5304,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6182 u74 74),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3503,(R (R Z7127 u25 25) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1010,Z4663,Z1010,Z1010⟩,⟨Z2025,Z5547,Z2025,Z2025⟩,⟨(R u113 Z2930 113),Z6426,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3793,(R (R Z7347 u25 25) u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z263,Z4059,(R (R Z7702 u25 25) u89 89),Z263⟩,⟨Z1403,Z4938,Z1403,Z1403⟩,⟨(R u48 Z2243 48),Z5805,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6779,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z543 67),Z4239,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1578 32),Z5160,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),Z6026,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R (R Z6986 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z766,Z4483,Z766,Z766⟩,⟨(R u98 Z1845 98),Z5360,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2648,Z6264,Z2648,Z2648⟩,⟨Z3615,(R Z7179 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z1038,Z4709,Z1038,Z1038⟩,⟨(R u112 Z2065 112),Z5585,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2982,(R (R Z6506 u25 25) u89 89),Z2982,Z2982⟩,⟨Z3842,Z7402,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z310,Z4107,(R (R Z7731 u25 25) u89 89),Z310⟩,⟨(R u32 Z1431 32),Z5015,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z5834,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,(R (R Z6833 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z618,Z4289,Z618,Z618⟩,⟨(R u32 Z1642 32),Z5223,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6078,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z883,Z4539,Z883,Z883⟩,⟨(R Z1896 u53 53),Z5395,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2676,Z6314,Z2676,Z2676⟩,⟨Z3665,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3665,Z3665⟩⟩,⟨⟨(R u85 Z1127 85),Z4758,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2121,Z5679,Z2121,Z2121⟩,⟨Z3005,Z6596,Z3005,Z3005⟩,⟨Z3868,(R (R Z7442 u25 25) u89 89),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3875,Z7458,(R u1 Z14 1)⟩,⟨(R u55 Z1168 55),Z4774,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5685,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6608,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z322 u3 3),Z4119,Z7774,(R Z322 u3 3)⟩,⟨(R u96 Z1446 96),Z5046,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2303,Z5849,Z2303,Z2303⟩,⟨Z3207,Z6849,Z3207,Z3207⟩⟩,⟨⟨Z627,Z4307,Z627,Z627⟩,⟨(R u96 Z1647 96),Z5242,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R Z6102 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,Z7060,Z3433,Z3433⟩⟩,⟨⟨Z920,Z4565,Z920,Z920⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5407,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2748 54),Z6340,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3699,(R Z7257 u74 74),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z160,Z3987,(R (R Z7521 u25 25) u89 89),Z160⟩,⟨(R u96 Z1236 96),Z4854,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,Z5726,Z2203,Z2203⟩,⟨Z3048,Z6704,Z3048,Z3048⟩⟩,⟨⟨Z374,Z4163,Z7817,Z374⟩,⟨Z1519,Z5071,Z1519,Z1519⟩,⟨Z2335,Z5942,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6892,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z4369,Z671,Z671⟩,⟨(R u98 Z1750 98),Z5280,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2483 112),Z6146,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,Z7092,Z3465,Z3465⟩⟩,⟨⟨(R u67 Z979 67),Z4627,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u55 Z1994 55),Z5506,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2840,Z6396,Z2840,Z2840⟩,⟨Z3760,(R (R Z7296 u25 25) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R (R Z7587 u25 25) u89 89),(R u1 Z205 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4909,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2231,Z5766,Z2231,Z2231⟩,⟨Z3100,(R Z6751 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4207,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),Z5138,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R (R Z5988 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,Z6938,Z3328,Z3328⟩⟩,⟨⟨Z736,Z4437,Z736,Z736⟩,⟨(R u67 Z1798 67),Z5309,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2603 113),(R Z6202 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3515,Z7144,Z3515,Z3515⟩⟩,⟨⟨Z1019,Z4679,Z1019,Z1019⟩,⟨Z2030,Z5563,Z2030,Z2030⟩,⟨Z2958,Z6444,Z2958,Z2958⟩,⟨Z3810,Z7367,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z289,Z4071,(R (R Z7709 u25 25) u89 89),Z289⟩,⟨(R Z1409 u89 89),Z4953,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2254 48),Z5816,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3152 u117 117),Z6791,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z567,Z4249,Z567,Z567⟩,⟨(R u96 Z1600 96),Z5185,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z6036 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3380,Z7002,Z3380,Z3380⟩⟩,⟨⟨Z777,Z4501,Z777,Z777⟩,⟨(R u98 Z1856 98),Z5369,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2660,Z6282,Z2660,Z2660⟩,⟨Z3620,(R Z7193 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4719,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2074 112),Z5625,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,(R (R Z6524 u25 25) u89 89),Z2988,Z2988⟩,⟨Z3855,(R (R Z7412 u25 25) u89 89),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3880,Z7465,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u85 Z1186 85),Z4780,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2146,Z5695,Z2146,Z2146⟩,⟨Z3028,Z6630,Z3028,Z3028⟩⟩,⟨⟨(R u67 Z332 67),Z4131,Z7781,(R u67 Z332 67)⟩,⟨(R u96 Z1456 96),Z5057,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,Z5857,Z2315,Z2315⟩,⟨(R u55 Z3222 55),Z6860,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z639 u9 9),Z4323,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1651 96),Z5253,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),Z6110,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,Z7069,Z3439,Z3439⟩⟩,⟨⟨(R Z931 u81 81),Z4575,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 Z1951 98),Z5416,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6348,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,⟨Z3706,(R Z7263 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3997,Z7539,(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z4865,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨Z3052,Z6718,Z3052,Z3052⟩⟩,⟨⟨Z383,Z4171,Z383,Z383⟩,⟨(R u32 Z1523 32),Z5083,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z5960,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z679,Z4397,Z679,Z679⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5289,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u49 Z2504 49),Z6162,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3491,Z7100,Z3491,Z3491⟩⟩,⟨⟨Z989,Z4637,Z989,Z989⟩,⟨Z2007,Z5526,Z2007,Z2007⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6407 u25 25) u89 89),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3764,(R (R Z7321 u25 25) u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z249,Z4039,Z7606,Z249⟩,⟨Z1377,Z4921,Z1377,Z1377⟩,⟨Z2236,Z5784,Z2236,Z2236⟩,⟨Z3105,(R Z6758 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z518,Z4223,Z518,Z518⟩,⟨(R u96 Z1561 96),Z5144,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),Z6000,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z6963,Z3337,Z3337⟩⟩,⟨⟨Z740,Z4455,Z740,Z740⟩,⟨(R u67 Z1809 67),Z5336,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2616 113),Z6238,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,Z7150,Z3572,Z3572⟩⟩,⟨⟨Z1028,Z4687,Z1028,Z1028⟩,⟨(R u48 Z2045 48),Z5574,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6498 u25 25) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3816,Z7371,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4083,(R (R Z7715 u25 25) u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨Z1413,Z4992,Z1413,Z1413⟩,⟨(R u48 Z2261 48),Z5824,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),(R (R Z6807 u25 25) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z590,Z4259,Z590,Z590⟩,⟨(R u96 Z1604 96),Z5196,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),Z6050,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,Z7009,Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4509,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1860 98),Z5378,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2668,Z6290,Z2668,Z2668⟩,⟨Z3647,(R Z7209 u74 74),Z3647,Z3647⟩⟩,⟨⟨Z1095,Z4729,Z1095,Z1095⟩,⟨(R Z2105 u9 9),Z5652,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2993,Z6570,Z2993,Z2993⟩,⟨Z3859,Z7421,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3886,Z7493,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1210 32),Z4814,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z2164 98),Z5701,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3037,Z6652,Z3037,Z3037⟩⟩,⟨⟨(R u67 Z344 67),Z4139,Z7800,(R u67 Z344 67)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5061,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2326,Z5863,Z2326,Z2326⟩,⟨(R Z3259 u119 119),Z6866,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z647,Z4337,Z647,Z647⟩,⟨(R u96 Z1655 96),Z5263,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,Z7076,Z3446,Z3446⟩⟩,⟨⟨Z936,Z4589,Z936,Z936⟩,⟨Z1959,Z5441,Z1959,Z1959⟩,⟨(R u55 Z2795 55),(R (R Z6359 u25 25) u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3716,(R Z7269 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4011,Z7545,(R u67 Z177 67)⟩,⟨Z1327,Z4880,Z1327,Z1327⟩,⟨Z2219,Z5744,Z2219,Z2219⟩,⟨Z3078,Z6733,Z3078,Z3078⟩⟩,⟨⟨Z403,Z4179,Z403,Z403⟩,⟨(R u32 Z1533 32),Z5104,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2344,Z5968,Z2344,Z2344⟩,⟨Z3320,(R Z6915 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z697,Z4409,Z697,Z697⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R Z6172 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R (R Z7122 u25 25) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z993,Z4645,Z993,Z993⟩,⟨Z2018,Z5540,Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z6420,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3771,(R (R Z7344 u25 25) u89 89),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z256,Z4047,(R (R Z7697 u25 25) u89 89),Z256⟩,⟨(R Z1384 u25 25),Z4931,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨Z2240,Z5794,Z2240,Z2240⟩,⟨Z3121,Z6770,Z3121,Z3121⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4233,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z5148,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z6008,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3352,(R (R Z6983 u25 25) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z748,Z4467,Z748,Z748⟩,⟨Z1828,Z5355,Z1828,Z1828⟩,⟨Z2645,(R (R Z6252 u25 25) u89 89),Z2645,Z2645⟩,⟨Z3596,Z7156,Z3596,Z3596⟩⟩,⟨⟨Z1034,Z4695,Z1034,Z1034⟩,⟨(R u112 Z2058 112),Z5581,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,(R (R Z6502 u25 25) u89 89),Z2973,Z2973⟩,⟨Z3823,Z7377,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z304,Z4097,(R (R Z7721 u25 25) u89 89),Z304⟩,⟨(R u32 Z1425 32),Z4999,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),Z5830,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u54 Z3167 54),(R (R Z6830 u25 25) u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z614 u74 74),Z4281,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1608 96),Z5211,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z6070,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,Z7016,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4529,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1892 u53 53),Z5391,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2673,Z6300,Z2673,Z2673⟩,⟨Z3660,(R Z7221 u74 74),Z3660,Z3660⟩⟩,⟨⟨(R u85 Z1122 85),Z4751,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2110,Z5669,Z2110,Z2110⟩,⟨Z2997,Z6580,Z2997,Z2997⟩,⟨Z3863,(R (R Z7437 u25 25) u89 89),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3979,(R (R Z7515 u25 25) u89 89),(R u67 Z139 67)⟩,⟨(R u32 Z1221 32),Z4839,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2179 98),Z5707,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3044,Z6668,Z3044,Z3044⟩⟩,⟨⟨Z353,Z4149,Z7806,Z353⟩,⟨(R u85 Z1506 85),Z5067,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2330,Z5870,Z2330,Z2330⟩,⟨Z3264,Z6886,Z3264,Z3264⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4355,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5269,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2479 112),Z6138,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7082,Z3456,Z3456⟩⟩,⟨⟨Z967,Z4617,Z967,Z967⟩,⟨Z1977,Z5482,Z1977,Z1977⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6380,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3741,(R Z7282 u74 74),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4019,(R (R Z7581 u25 25) u89 89),(R Z193 u66 66)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4903,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2227,Z5749,Z2227,Z2227⟩,⟨Z3086,Z6742,Z3086,Z3086⟩⟩,⟨⟨Z472,Z4197,Z472,Z472⟩,⟨(R u96 Z1547 96),Z5132,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z5980,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3324,Z6924,Z3324,Z3324⟩⟩,⟨⟨Z721,Z4417,Z721,Z721⟩,⟨(R (R Z1789 u3 3) u51 51),Z5305,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2552 113),(R Z6184 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,Z7137,Z3505,Z3505⟩⟩,⟨⟨Z1014,Z4665,Z1014,Z1014⟩,⟨(R Z2026 u119 119),Z5557,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2933 113),Z6428,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3794,(R (R Z7350 u25 25) u89 89),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z267,Z4063,(R (R Z7703 u25 25) u89 89),Z267⟩,⟨Z1404,Z4940,Z1404,Z1404⟩,⟨(R u48 Z2247 48),Z5811,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3134,(R (R Z6782 u25 25) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z548,Z4241,Z548,Z548⟩,⟨(R u32 Z1580 32),Z5164,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,⟨Z3373,(R (R Z6989 u25 25) u89 89),Z3373,Z3373⟩⟩,⟨⟨Z772,Z4489,Z772,Z772⟩,⟨(R u98 Z1846 98),Z5362,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6266,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3616,(R Z7187 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z1039,Z4711,Z1039,Z1039⟩,⟨(R u112 Z2067 112),Z5586,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2983,(R (R Z6508 u25 25) u89 89),Z2983,Z2983⟩,⟨Z3847,Z7404,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z314,Z4109,(R (R Z7732 u25 25) u89 89),Z314⟩,⟨(R u32 Z1432 32),Z5028,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),Z5835,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,(R (R Z6836 u25 25) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z620,Z4297,Z620,Z620⟩,⟨(R u96 Z1643 96),Z5225,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6080,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3427,(R Z7044 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z894,Z4543,Z894,Z894⟩,⟨(R Z1897 u53 53),Z5396,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2677,Z6318,Z2677,Z2677⟩,⟨Z3666,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3666,Z3666⟩⟩,⟨⟨(R u85 Z1129 85),Z4763,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2130 u97 97),Z5681,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3006,Z6598,Z3006,Z3006⟩,⟨Z3869,(R (R Z7443 u25 25) u89 89),Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3876,Z7459,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u85 Z1175 85),Z4776,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2136,Z5686,Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),Z6620,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4121,Z7775,(R Z323 u3 3)⟩,⟨(R u96 Z1450 96),Z5051,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2306,Z5853,Z2306,Z2306⟩,⟨(R Z3208 u118 118),Z6855,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z628,Z4311,Z628,Z628⟩,⟨(R u96 Z1648 96),Z5248,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R Z6104 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,Z7066,Z3434,Z3434⟩⟩,⟨⟨Z922,Z4567,Z922,Z922⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5412,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2749 54),Z6342,(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3701,(R Z7258 u74 74),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z161,Z3991,Z7531,Z161⟩,⟨(R u96 Z1238 96),Z4859,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,Z5727,Z2204,Z2204⟩,⟨Z3049,Z6710,Z3049,Z3049⟩⟩,⟨⟨Z377,Z4165,Z7820,Z377⟩,⟨(R u32 Z1520 32),Z5072,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,Z5954,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6893,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z676,Z4373,Z676,Z676⟩,⟨(R u98 Z1752 98),Z5283,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2484 112),Z6148,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3467,Z7094,Z3467,Z3467⟩⟩,⟨⟨Z980,Z4629,Z980,Z980⟩,⟨(R u55 Z1996 55),Z5508,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 (R u54 Z2841 54) 55),Z6400,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩,⟨Z3761,Z7305,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4033,Z7597,(R u1 Z207 1)⟩,⟨(R Z1359 u74 74),Z4910,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2232,Z5767,Z2232,Z2232⟩,⟨Z3101,(R (R (R Z6753 u25 25) u74 74) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4211,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z5141,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z5996,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R (R Z6948 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z737,Z4443,Z737,Z737⟩,⟨Z1799,Z5312,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z6212 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3528,Z7145,Z3528,Z3528⟩⟩,⟨⟨Z1024,Z4681,Z1024,Z1024⟩,⟨(R u48 Z2035 48),Z5564,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,Z6446,Z2959,Z2959⟩,⟨Z3811,Z7368,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z293,Z4075,(R (R Z7710 u25 25) u89 89),Z293⟩,⟨(R Z1410 u89 89),Z4959,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2255 48),Z5820,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u117 117),(R (R Z6795 u25 25) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z568,Z4251,Z568,Z568⟩,⟨(R u96 Z1601 96),Z5186,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),Z6038,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3384,Z7003,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4503,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1857 98),Z5370,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2662,Z6284,Z2662,Z2662⟩,⟨Z3642,(R Z7202 u74 74),Z3642,Z3642⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4723,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2076 112),Z5629,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2989,(R (R Z6526 u25 25) u89 89),Z2989,Z2989⟩,⟨Z3856,Z7414,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3881,Z7466,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u85 Z1188 85),Z4785,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2158 u34 34),Z5696,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3031,Z6632,Z3031,Z3031⟩⟩,⟨⟨(R u67 Z333 67),Z4133,Z7784,(R u67 Z333 67)⟩,⟨(R u96 Z1457 96),Z5058,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2316,Z5859,Z2316,Z2316⟩,⟨(R u55 Z3228 55),Z6861,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z640 u9 9),Z4327,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1652 96),Z5254,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),Z6116,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3441,(R (R Z7071 u25 25) u89 89),Z3441,Z3441⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4579,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1954,Z5417,Z1954,Z1954⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6350,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,⟨Z3708,(R Z7264 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3999,Z7540,(R u67 Z173 67)⟩,⟨(R u96 Z1245 96),Z4875,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨Z3054,(R (R Z6720 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z398,Z4173,Z398,Z398⟩,⟨(R u32 Z1530 32),Z5089,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2341,(R Z5962 u74 74),Z2341,Z2341⟩,⟨Z3317,(R Z6908 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z680,Z4399,Z680,Z680⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5291,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z6164,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3493,(R (R Z7119 u25 25) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z990,Z4639,Z990,Z990⟩,⟨Z2010,Z5529,Z2010,Z2010⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6408 u25 25) u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3765,Z7324,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z250,Z4041,Z7609,Z250⟩,⟨Z1379,Z4926,Z1379,Z1379⟩,⟨Z2237,Z5785,Z2237,Z2237⟩,⟨Z3108,(R Z6762 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z519,Z4227,Z519,Z519⟩,⟨Z1572,Z5145,Z1572,Z1572⟩,⟨(R u112 Z2378 112),Z6002,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,Z6964,Z3339,Z3339⟩⟩,⟨⟨Z741,Z4457,Z741,Z741⟩,⟨(R u67 Z1810 67),Z5339,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2617 113),Z6240,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,Z7151,Z3575,Z3575⟩⟩,⟨⟨Z1029,Z4689,Z1029,Z1029⟩,⟨(R u48 Z2047 48),Z5576,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6499 u25 25) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3817,Z7374,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4087,(R (R Z7716 u25 25) u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z4994,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),Z5825,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,Z6810,Z3158,Z3158⟩⟩,⟨⟨Z591,Z4267,Z591,Z591⟩,⟨(R u96 Z1605 96),Z5198,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,Z7010,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4511,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1869,Z5381,Z1869,Z1869⟩,⟨Z2669,Z6292,Z2669,Z2669⟩,⟨Z3649,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R u54 Z1113 54),Z4731,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5658,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2994,Z6572,Z2994,Z2994⟩,⟨Z3860,Z7422,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3973,Z7494,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1215 32),Z4816,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2167 98),Z5702,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3041,Z6662,Z3041,Z3041⟩⟩,⟨⟨(R u67 Z345 67),Z4141,Z7801,(R u67 Z345 67)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5062,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2327,Z5865,Z2327,Z2327⟩,⟨Z3260,Z6867,Z3260,Z3260⟩⟩,⟨⟨Z654,Z4339,Z654,Z654⟩,⟨(R u96 Z1656 96),Z5265,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),(R (R Z6128 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3451,Z7079,Z3451,Z3451⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4607,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u98 Z1963 98),Z5453,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u55 Z2796 55),(R (R Z6360 u25 25) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3719,(R Z7270 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z185,Z4013,Z7546,Z185⟩,⟨(R Z1329 u25 25),Z4882,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨Z3080,(R (R Z6737 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z404,Z4183,Z404,Z404⟩,⟨(R u32 Z1534 32),Z5107,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,Z5970,Z2345,Z2345⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨Z705,Z4411,Z705,Z705⟩,⟨Z1770,Z5302,Z1770,Z1770⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6176 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3500,(R (R Z7125 u25 25) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z999,Z4647,Z999,Z999⟩,⟨Z2021,Z5541,Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z6422,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3773,(R (R Z7345 u25 25) u89 89),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z261,Z4051,(R (R Z7698 u25 25) u89 89),Z261⟩,⟨Z1394,Z4932,Z1394,Z1394⟩,⟨Z2241,Z5795,Z2241,Z2241⟩,⟨(R (R Z3126 u53 53) u57 57),Z6771,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4235,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5151,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),Z6020,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3357,(R (R Z6984 u25 25) u89 89),Z3357,Z3357⟩⟩,⟨⟨Z749,Z4475,Z749,Z749⟩,⟨Z1843,Z5357,Z1843,Z1843⟩,⟨Z2646,Z6258,Z2646,Z2646⟩,⟨Z3613,Z7157,Z3613,Z3613⟩⟩,⟨⟨Z1036,Z4701,Z1036,Z1036⟩,⟨(R u112 Z2061 112),Z5582,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2975,(R (R Z6503 u25 25) u89 89),Z2975,Z2975⟩,⟨Z3824,Z7398,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z308,Z4099,(R (R Z7722 u25 25) u89 89),Z308⟩,⟨(R u32 Z1426 32),Z5001,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z5832,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u54 Z3175 54),(R (R Z6831 u25 25) u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z616,Z4283,Z616,Z616⟩,⟨(R u32 Z1628 32),Z5217,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),Z6074,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3412,Z7019,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1893,Z5393,Z1893,Z1893⟩,⟨Z2674,(R (R Z6306 u25 25) u89 89),Z2674,Z2674⟩,⟨Z3661,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3661,Z3661⟩⟩,⟨⟨(R u85 Z1124 85),Z4754,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2112,Z5671,Z2112,Z2112⟩,⟨Z2998,Z6592,Z2998,Z2998⟩,⟨Z3864,(R (R Z7438 u25 25) u89 89),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3981,(R (R Z7516 u25 25) u89 89),Z141⟩,⟨(R u96 Z1229 96),Z4843,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2185 u74 74),Z5712,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3045,Z6670,Z3045,Z3045⟩⟩,⟨⟨Z354,Z4151,Z7807,Z354⟩,⟨(R u85 Z1507 85),Z5068,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2332,Z5871,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6887,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z4359,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5271,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2480 112),Z6140,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3458,(R (R Z7084 u25 25) u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u67 Z968 67),Z4619,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u55 Z1989 55),Z5491,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6390,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3756,(R Z7292 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4023,(R (R Z7582 u25 25) u89 89),(R u1 Z195 1)⟩,⟨(R Z1355 u89 89),Z4904,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2228,Z5760,Z2228,Z2228⟩,⟨Z3087,(R Z6748 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z475,Z4199,Z475,Z475⟩,⟨(R u96 Z1548 96),Z5133,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R Z5985 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,Z6933,Z3325,Z3325⟩⟩,⟨⟨(R Z723 u74 74),Z4421,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5306,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3506,Z7138,Z3506,Z3506⟩⟩,⟨⟨Z1015,Z4667,Z1015,Z1015⟩,⟨(R Z2027 u119 119),Z5558,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2936 113),Z6438,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3797,(R (R Z7351 u25 25) u89 89),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4065,(R (R Z7704 u25 25) u89 89),(R Z270 u2 2)⟩,⟨Z1406,Z4942,Z1406,Z1406⟩,⟨(R u48 Z2248 48),Z5813,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,Z6784,Z3141,Z3141⟩⟩,⟨⟨(R u67 Z556 67),Z4243,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1581 32),Z5173,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),Z6030,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,(R (R Z6990 u25 25) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z773,Z4491,Z773,Z773⟩,⟨(R u98 Z1847 98),Z5363,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6268,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3617,(R Z7188 u74 74),Z3617,Z3617⟩⟩,⟨⟨Z1040,Z4713,Z1040,Z1040⟩,⟨(R u112 Z2070 112),Z5597,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,(R (R Z6510 u25 25) u89 89),Z2984,Z2984⟩,⟨Z3852,Z7408,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z315,Z4111,Z7769,Z315⟩,⟨(R u96 Z1440 96),Z5030,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),Z5836,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,(R (R Z6837 u25 25) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z621,Z4299,Z621,Z621⟩,⟨(R u96 Z1644 96),Z5227,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6092,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3428,(R Z7045 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4547,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1899,Z5399,Z1899,Z1899⟩,⟨Z2678,Z6322,Z2678,Z2678⟩,⟨Z3668,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3668,Z3668⟩⟩,⟨⟨(R Z1147 u118 118),Z4764,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5682,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3009,Z6600,Z3009,Z3009⟩,⟨Z3870,Z7453,Z3870,Z3870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3878,Z7460,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u85 Z1177 85),Z4778,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2140,Z5692,Z2140,Z2140⟩,⟨(R (R Z3025 u51 51) u57 57),Z6624,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4123,Z7776,(R Z326 u3 3)⟩,⟨(R u96 Z1451 96),Z5053,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2312,Z5855,Z2312,Z2312⟩,⟨(R Z3210 u118 118),Z6856,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z633,Z4315,Z633,Z633⟩,⟨(R u96 Z1649 96),Z5250,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),Z6106,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,Z7067,Z3436,Z3436⟩⟩,⟨⟨Z927,Z4571,Z927,Z927⟩,⟨Z1924,Z5413,Z1924,Z1924⟩,⟨(R u54 Z2750 54),Z6344,(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3703,(R Z7259 u74 74),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3993,Z7532,(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z4860,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,Z5729,Z2205,Z2205⟩,⟨Z3050,Z6712,Z3050,Z3050⟩⟩,⟨⟨Z378,Z4167,Z7821,Z378⟩,⟨(R u32 Z1521 32),Z5077,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,Z5956,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6895,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z677,Z4387,Z677,Z677⟩,⟨(R u98 Z1755 98),Z5286,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2485 112),Z6158,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,(R (R Z7096 u25 25) u89 89),Z3488,Z3488⟩⟩,⟨⟨(R u67 Z981 67),Z4633,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z1999,Z5513,Z1999,Z1999⟩,⟨(R u55 (R u54 Z2844 54) 55),(R (R Z6405 u25 25) u89 89),(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩,⟨Z3762,(R (R Z7309 u25 25) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4035,Z7598,(R u1 Z212 1)⟩,⟨Z1360,Z4915,Z1360,Z1360⟩,⟨Z2233,Z5775,Z2233,Z2233⟩,⟨Z3103,(R Z6755 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4215,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),Z5142,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z5997,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z6952,Z3333,Z3333⟩⟩,⟨⟨Z738,Z4445,Z738,Z738⟩,⟨(R u67 Z1800 67),Z5330,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2605 113),(R Z6226 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩,⟨⟨Z1025,Z4683,Z1025,Z1025⟩,⟨(R u48 Z2039 48),Z5565,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,Z6448,Z2962,Z2962⟩,⟨Z3813,Z7369,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4077,(R (R Z7711 u25 25) u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨Z1411,Z4969,Z1411,Z1411⟩,⟨(R u48 Z2259 48),Z5821,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3155 u117 117),Z6798,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z573,Z4255,Z573,Z573⟩,⟨(R u96 Z1602 96),Z5187,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z6040,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3385,Z7007,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4505,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1858 98),Z5374,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2663,Z6286,Z2663,Z2663⟩,⟨Z3644,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3644,Z3644⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4725,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨Z2990,(R (R Z6528 u25 25) u89 89),Z2990,Z2990⟩,⟨Z3857,Z7415,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3883,(R (R Z7490 u25 25) u89 89),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1199 u119 119),Z4787,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2159,Z5697,Z2159,Z2159⟩,⟨Z3032,Z6646,Z3032,Z3032⟩⟩,⟨⟨Z336,Z4135,Z7786,Z336⟩,⟨(R u96 Z1458 96),Z5059,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2317,Z5861,Z2317,Z2317⟩,⟨Z3234,Z6862,Z3234,Z3234⟩⟩,⟨⟨(R Z643 u9 9),Z4331,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1653 96),Z5255,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),Z6118,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3443,Z7073,Z3443,Z3443⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4583,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u98 Z1955 98),Z5436,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z6357 u25 25) u89 89),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,⟨Z3710,(R Z7265 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4001,Z7543,(R u67 Z174 67)⟩,⟨(R u96 Z1247 96),Z4877,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2217,Z5742,Z2217,Z2217⟩,⟨Z3075,Z6723,Z3075,Z3075⟩⟩,⟨⟨Z400,Z4175,Z400,Z400⟩,⟨(R u32 Z1531 32),Z5095,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2342,(R Z5964 u74 74),Z2342,Z2342⟩,⟨Z3318,(R Z6909 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z694,Z4405,Z694,Z694⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5293,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2506 113),Z6166,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R (R Z7120 u25 25) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z991,Z4641,Z991,Z991⟩,⟨Z2014,Z5531,Z2014,Z2014⟩,⟨(R Z2892 u118 118),Z6414,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3767,Z7325,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z251,Z4043,Z7611,Z251⟩,⟨Z1380,Z4927,Z1380,Z1380⟩,⟨Z2238,Z5787,Z2238,Z2238⟩,⟨Z3109,(R Z6763 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z522,Z4229,Z522,Z522⟩,⟨(R u32 Z1573 32),Z5146,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6004,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,Z6965,Z3341,Z3341⟩⟩,⟨⟨Z743,Z4459,Z743,Z743⟩,⟨(R Z1812 u97 97),Z5348,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2626 u119 119),Z6242,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3589,Z7152,Z3589,Z3589⟩⟩,⟨⟨Z1030,Z4691,Z1030,Z1030⟩,⟨(R u48 Z2048 48),Z5577,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6500 u25 25) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3820,Z7375,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z300,Z4089,(R (R Z7717 u25 25) u89 89),Z300⟩,⟨(R u32 Z1419 32),Z4996,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),Z5826,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u54 Z3163 54),Z6811,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z612 u74 74),Z4269,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1606 96),Z5202,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),(R (R Z6060 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,Z7013,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4521,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,Z5388,Z1871,Z1871⟩,⟨Z2671,Z6294,Z2671,Z2671⟩,⟨Z3651,(R Z7219 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R u54 Z1114 54),Z4737,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5666,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2995,Z6574,Z2995,Z2995⟩,⟨Z3861,(R (R Z7435 u25 25) u89 89),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3975,(R (R Z7513 u25 25) u89 89),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1218 32),Z4822,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z2170 98),Z5704,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3042,Z6664,Z3042,Z3042⟩⟩,⟨⟨Z346,Z4143,Z7802,Z346⟩,⟨(R u85 Z1500 85),Z5063,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2328,Z5867,Z2328,Z2328⟩,⟨(R Z3261 u119 119),Z6868,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z660,Z4343,Z660,Z660⟩,⟨(R u96 Z1657 96),Z5266,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),Z6134,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,Z7080,Z3452,Z3452⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4613,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u98 Z1968 98),Z5459,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u55 Z2797 55),Z6372,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3733,(R Z7271 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z186,Z4015,(R (R Z7579 u25 25) u89 89),Z186⟩,⟨Z1333,Z4899,Z1333,Z1333⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨Z3081,Z6740,Z3081,Z3081⟩⟩,⟨⟨Z405,Z4187,Z405,Z405⟩,⟨(R u32 Z1535 32),Z5122,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z5974,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R (R Z6921 u25 25) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z719 u74 74),Z4413,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1786 u51 51),Z5303,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2550 113),(R Z6178 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R (R Z7126 u25 25) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z1005,Z4659,Z1005,Z1005⟩,⟨(R Z2024 u119 119),Z5543,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2927 113),Z6424,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3774,(R (R Z7346 u25 25) u89 89),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z262,Z4055,(R (R Z7699 u25 25) u89 89),Z262⟩,⟨Z1395,Z4933,Z1395,Z1395⟩,⟨Z2242,Z5801,Z2242,Z2242⟩,⟨(R (R Z3130 u53 53) u57 57),Z6778,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4237,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5152,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),Z6024,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,(R (R Z6985 u25 25) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z765,Z4481,Z765,Z765⟩,⟨(R Z1844 u34 34),Z5359,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2647,Z6260,Z2647,Z2647⟩,⟨Z3614,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1037,Z4705,Z1037,Z1037⟩,⟨(R u112 Z2064 112),Z5583,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,(R (R Z6504 u25 25) u89 89),Z2978,Z2978⟩,⟨Z3830,(R (R Z7400 u25 25) u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z309,Z4105,(R (R Z7730 u25 25) u89 89),Z309⟩,⟨(R u32 Z1430 32),Z5007,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z5833,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u54 Z3176 54),(R (R Z6832 u25 25) u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z617 u74 74),Z4287,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1629 32),Z5221,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2433 112),Z6076,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3420,(R Z7038 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4537,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1894 u53 53),Z5394,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2675,(R (R Z6308 u25 25) u89 89),Z2675,Z2675⟩,⟨Z3663,(R (R (R Z7240 u25 25) u74 74) u89 89),Z3663,Z3663⟩⟩,⟨⟨(R u85 Z1126 85),Z4757,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2115,Z5674,Z2115,Z2115⟩,⟨Z2999,Z6594,Z2999,Z2999⟩,⟨Z3866,(R (R Z7441 u25 25) u89 89),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3983,(R (R Z7519 u25 25) u89 89),Z158⟩,⟨(R u96 Z1232 96),Z4846,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,Z5713,Z2189,Z2189⟩,⟨Z3046,Z6672,Z3046,Z3046⟩⟩,⟨⟨Z357,Z4155,Z7815,Z357⟩,⟨(R u85 Z1512 85),Z5069,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2333,Z5872,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6888,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4363,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5272,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2481 112),Z6142,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,Z7087,Z3460,Z3460⟩⟩,⟨⟨Z969,Z4623,Z969,Z969⟩,⟨Z1990,Z5492,Z1990,Z1990⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6392,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3758,Z7293,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4025,(R (R Z7585 u25 25) u89 89),(R u1 Z199 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4905,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2229,Z5764,Z2229,Z2229⟩,⟨Z3092,(R Z6749 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z478,Z4201,Z478,Z478⟩,⟨(R u96 Z1549 96),Z5135,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,(R (R Z6935 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z724,Z4427,Z724,Z724⟩,⟨Z1796,Z5307,Z1796,Z1796⟩,⟨(R u113 Z2557 113),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3510,Z7139,Z3510,Z3510⟩⟩,⟨⟨Z1017,Z4671,Z1017,Z1017⟩,⟨(R Z2028 u119 119),Z5560,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2942 u89 89),Z6440,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3799,(R (R Z7352 u25 25) u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4067,(R (R Z7705 u25 25) u89 89),(R Z272 u2 2)⟩,⟨(R Z1407 u89 89),Z4946,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2249 48),Z5814,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,Z6785,Z3147,Z3147⟩⟩,⟨⟨(R u67 Z558 67),Z4245,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1582 32),Z5183,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),Z6032,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3376,(R (R Z6991 u25 25) u89 89),Z3376,Z3376⟩⟩,⟨⟨Z774,Z4497,Z774,Z774⟩,⟨(R u98 Z1848 98),Z5365,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6270,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3618,(R Z7189 u74 74),Z3618,Z3618⟩⟩,⟨⟨Z1041,Z4715,Z1041,Z1041⟩,⟨(R u112 Z2071 112),Z5603,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R (R Z6512 u25 25) u89 89),Z2985,Z2985⟩,⟨Z3853,Z7409,Z3853,Z3853⟩⟩⟩,⟨⟨⟨Z316,Z4113,Z7770,Z316⟩,⟨(R u96 Z1444 96),Z5034,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),Z5837,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3205 u118 118),(R (R Z6838 u25 25) u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z622,Z4301,Z622,Z622⟩,⟨(R u96 Z1645 96),Z5230,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z6094,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3430,(R Z7047 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4557,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5404,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2679,Z6326,Z2679,Z2679⟩,⟨Z3670,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3670,Z3670⟩⟩,⟨⟨Z1148,Z4768,Z1148,Z1148⟩,⟨(R (R Z2133 u73 73) u97 97),Z5683,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3018,Z6602,Z3018,Z3018⟩,⟨Z3873,Z7454,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31488 ok31488)
