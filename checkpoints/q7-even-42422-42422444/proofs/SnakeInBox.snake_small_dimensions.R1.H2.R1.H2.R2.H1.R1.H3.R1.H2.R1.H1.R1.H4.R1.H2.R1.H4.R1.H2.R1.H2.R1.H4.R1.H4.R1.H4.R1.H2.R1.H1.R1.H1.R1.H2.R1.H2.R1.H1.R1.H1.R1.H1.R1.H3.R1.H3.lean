import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34568 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457357) (lf 1107976775717404698) (lf 548869)) (node (lf 16443220149) (lf 6641584554839210524696) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 7527172397661583638574) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 1126015366369067090) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670941) (lf 3424633) (lf 8707745999584586399782) (lf 14295670941)) (node (lf 4094074925) (lf 9371909843336049639448) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 9372026963314640552008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955257345633878072) (lf 9224119709167897591816) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 999903581619609750) (lf 1080950779504255006) (lf 9003074072938827055186) (lf 999903581619609750)) (node (lf 565315) (lf 9372080982320913285148) (lf 565315) (lf 565315)) (node (lf 8523604047) (lf 91270269943820) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388927) (lf 1071964470836232204) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3020201997) (lf 1135043453861691459) (lf 3020201997) (lf 3020201997)) (node (lf 15772377295) (lf 9372080983420424912926) (lf 15772377295) (lf 15772377295)) (node (lf 1958123) (lf 141303216979994) (lf 1958123) (lf 1958123)) (node (lf 3440925) (lf 1098987168514752526) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083120300036) (lf 3424599) (lf 1071986461069115418) (lf 9740205152083120300036)) (node (lf 12416639127) (lf 6641611576436974796824) (lf 12416639127) (lf 12416639127)) (node (lf 119311307530437) (lf 9372062977818008420398) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768820) (lf 1126030759531855982) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118209782161559) (lf 3506557) (lf 9224317884044176670758) (lf 118209782161559)) (node (lf 1564735) (lf 7895918118056491204636) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 9372081013107238862932) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140411) (lf 91262015356940) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 99517413531813) (lf 981879282807103532) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9371720695450234617886) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 141304022384652) (lf 761945) (lf 761945)) (node (lf 3195139) (lf 1108015258624950284) (lf 3195139) (lf 3195139))) (node (node (lf 7449468943) (lf 8855148803294062952464) (lf 7449468943) (lf 7449468943)) (node (lf 14832738501) (lf 7527172394363048755240) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091597) (lf 1157559255659610148) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309863) (lf 882787994900316182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217805837) (lf 3309923) (lf 9002893903664964468772) (lf 42334217805837)) (node (lf 3825639449) (lf 7896017195049270280216) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 9371900852629469298742) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 1071931485486940168) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 900799095143686160) (lf 9002956971651933814852) (lf 50029859676187)) (node (lf 12819292319) (lf 7527055294175667142684) (lf 12819292319) (lf 12819292319)) (node (lf 16846151899) (lf 141302814277665) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 1125982378402168844) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 918836583665786938) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 7527109338470707314718) (lf 57729796874249) (lf 57729796874249)) (node (lf 1810593) (lf 141303216979982) (lf 1810593) (lf 1810593)) (node (lf 3211529) (lf 134148203429902) (lf 3211529) (lf 3211529))) (node (node (lf 7583703085) (lf 8043681215233716191248) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 9372080988917983051816) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 891820483057057825) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3359023) (lf 7748380190965030502422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 26939175854089) (lf 3408241) (lf 8781695104366632828964) (lf 26939175854089)) (node (lf 4094124059) (lf 9371783742546483036184) (lf 4094124059) (lf 4094124059)) (node (lf 135804250415303) (lf 9150566947541339553850) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 945830694041632776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 783712101566103580) (lf 9002956972751445442630) (lf 1302559)) (node (lf 1564861) (lf 8855274910680699322396) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 1071945231127920648) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 1071946878649925644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104447402121) (lf 981897974504865859) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 8043699237328807100446) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 1157559254720086038) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3227927) (lf 1062940778772611086) (lf 3227927) (lf 3227927))) (node (node (lf 16308986037) (lf 6420178589958019465240) (lf 16308986037) (lf 16308986037)) (node (lf 14027448525) (lf 8855364991469339918380) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 945864782056669254) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 9003083047152732979222) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 4630585349) (lf 3457359) (lf 1062957271447273498) (lf 4630585349)) (node (lf 12416622757) (lf 7527028270378879615000) (lf 12416622757) (lf 12416622757)) (node (lf 119861130461395) (lf 8043681231726390607918) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846348531) (lf 1157559260223012968) (lf 16846348531) (lf 16846348531))) (node (node (lf 14228553884) (lf 3539321) (lf 9224254833649393369126) (lf 14228553884)) (node (lf 8389107757) (lf 9372062965723380514840) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 9298140910026889052236) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 7748524298456525225992) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270361) (lf 774711499381112872) (lf 9076870056433054236754) (lf 270361)) (node (lf 46734412161093) (lf 6715371534432717832222) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 108862456250380) (lf 14967070927) (lf 14967070927)) (node (lf 9445881518900173848766) (lf 1062958370958917644) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 90673421238059478307602444) (lf 6346382602065745772560) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128657491869900) (lf 7379508369780556333096) (lf 128657491869900) (lf 128657491869900)) (node (lf 68727060930605) (lf 141303753916442) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408159) (lf 1071972167417741326) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 7305658340891777351716) (lf 110512261177481)) (node (lf 12819292311) (lf 7527055291976643887128) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206611) (lf 8043618184630142189620) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 1126035157578367094) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117659959230615) (lf 3408255) (lf 9076897053841562697766) (lf 117659959230615)) (node (lf 8523341883) (lf 9297870667660967264284) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 9298239996915272777818) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 129749619949580) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12080971941) (lf 1144008871808360492) (lf 12080971941) (lf 12080971941)) (node (lf 1468220762355195970) (lf 8043564129339985739806) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 90170758299662) (lf 1056857) (lf 1056857)) (node (lf 3260675) (lf 738672804676943886) (lf 3260675) (lf 3260675))) (node (node (lf 131404458746023) (lf 7379472327789397770256) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 8043681228427855724584) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399416012) (lf 1157562554194542628) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506473) (lf 6125057705276382412822) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9887797121271134789636) (lf 3228009) (lf 8560181053094384680996) (lf 9887797121271134789636)) (node (lf 8120639513) (lf 7600878297068635340824) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 9372062982216054931510) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 74768535633928) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270064574955225115) (lf 963849490866397200) (lf 9224416979728653418564) (lf 1270064574955225115)) (node (lf 17114325151) (lf 9371729701549977747484) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 141296371073032) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019261) (lf 108856348983308) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26940786647049) (lf 1135009369000796218) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 8043618172535514284062) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 141303753916430) (lf 2105553) (lf 2105553)) (node (lf 3293453) (lf 891802890870751246) (lf 3293453) (lf 3293453))) (node (node (lf 11879702701) (lf 9371927853336512643088) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491847) (lf 9297942734051098345516) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735759) (lf 945863684692525124) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359031) (lf 7305793441184017317910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 44533509398537) (lf 3506545) (lf 9003074047650059616292) (lf 44533509398537)) (node (lf 8254906427) (lf 9371846792941266337816) (lf 8254906427) (lf 8254906427)) (node (lf 122609976631447) (lf 9372026955618059157562) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028513516011702) (lf 7748371176069194350600) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 34636696870927) (lf 927827290380328988) (lf 9224416980828165046342) (lf 34636696870927)) (node (lf 2105535) (lf 7527172387765978988572) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1107974028146950152) (lf 14832803997) (lf 14832803997)) (node (lf 69827243729007) (lf 882796790993436684) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 6789194545579406164104) (lf 1144027563506122819) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 9298086841542593069086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 141298250317850) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375385) (lf 1125991174495322126) (lf 3375385) (lf 3375385))) (node (node (lf 16241868980) (lf 7379409281792660979736) (lf 16241868980) (lf 16241868980)) (node (lf 14027432137) (lf 9298140892434703007788) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991730552880) (lf 1157554859894734918) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342661) (lf 882795691481792538) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1122313) (lf 3277139) (lf 1126007667169984538) (lf 1122313)) (node (lf 65424767508519) (lf 8043537104443686584344) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 9298077843139431333934) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 1157555961956515948) (lf 2056435) (lf 2056435))) (node (node (lf 47830836387863) (lf 3277179) (lf 9002902911963730853926) (lf 47830836387863)) (node (lf 12685107357) (lf 6420178592157042720796) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 9372062994310682837068) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 8707809033486695284744) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319065) (lf 1116985074618228776) (lf 1319065) (lf 1319065)) (node (lf 11953832472922519257092) (lf 7822176178857304195102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587351) (lf 129753177489420) (lf 17114587351) (lf 17114587351)) (node (lf 1056889) (lf 1044950569250865164) (lf 1056889) (lf 1056889))) (node (node (lf 1062952877965025444) (lf 7600761199080276983824) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551661581) (lf 7600878305864728363048) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441600868396) (lf 882795697723179044) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3195173) (lf 1062977062656868366) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109962438246537) (lf 3473761) (lf 8781397866791225835556) (lf 109962438246537)) (node (lf 105015642742935) (lf 8043564126041450856472) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416787) (lf 9372026952319524274228) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028021) (lf 74768535617544) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330428900450345598984) (lf 3539327) (lf 8707755023276515573828) (lf 10330428900450345598984)) (node (lf 4228243487) (lf 7379454319987958022172) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 9372081016405773746266) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578791611) (lf 738672804676943884) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 161631296618535) (lf 927837185984978990) (lf 161631296618535) (lf 161631296618535)) (node (lf 13826064583) (lf 6862999530218191224862) (lf 13826064583) (lf 13826064583)) (node (lf 1827037) (lf 141300398063630) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 1062931982679457806) (lf 3326211) (lf 3326211))) (node (node (lf 130854635831471) (lf 9371720687753653223440) (lf 130854635831471) (lf 130854635831471)) (node (lf 61029271330831) (lf 9371864816135868874792) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135039063399170220) (lf 945847186716147745) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3244331) (lf 8560027923010472411158) (lf 3244331) (lf 3244331)))) (node (node (node (lf 43433863667727) (lf 3309933) (lf 9076689887159191650340) (lf 43433863667727)) (node (lf 16711622839) (lf 9150404799263056248856) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 8043699252721969889338) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 945830694041534472) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 33537051025421) (lf 1134986279256612880) (lf 9003083072441500418116) (lf 33537051025421)) (node (lf 1056831) (lf 8043600157037493141532) (lf 1056831) (lf 1056831)) (node (lf 6241820749) (lf 1157507576733286408) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 134148203429900) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 89464347826477860678565896) (lf 1080973869248479299) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 9371783745845017919518) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 882794047717539862) (lf 1990891) (lf 1990891)) (node (lf 3293455) (lf 1071946878649925646) (lf 3293455) (lf 3293455))) (node (node (lf 11879686313) (lf 6198808653873847435288) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9297996777246626889772) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485231) (lf 1071964474259128388) (lf 140203773485231) (lf 140203773485231)) (node (lf 3350935) (lf 8781532967083465801750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 96767761850504) (lf 3162487) (lf 9076870031144286797860) (lf 96767761850504)) (node (lf 16845873339) (lf 8043708241229526974488) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068487) (lf 9371864833728054919240) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 9224110701968642834440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882882575) (lf 783713201077731358) (lf 9076870049835984470086) (lf 52228882882575)) (node (lf 2105533) (lf 8043708243428550230044) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 10804641804) (lf 1826911) (lf 1826911)) (node (lf 69827243663423) (lf 1062940778772611084) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8560118009301034123400) (lf 1080981565829988419) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 8855419026968287068190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355549880488) (lf 115459526115354) (lf 136355549880488) (lf 136355549880488)) (node (lf 3490073) (lf 1062957271447273486) (lf 3490073) (lf 3490073))) (node (node (lf 1387141674337476644) (lf 7895918115857467949080) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027399313) (lf 9372080991117006307372) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 1126008769299300422) (lf 132507192107185) (lf 132507192107185)) (node (lf 3293511) (lf 1062939679260966938) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 22541666230281) (lf 3424597) (lf 1126008766681628698) (lf 22541666230281)) (node (lf 11437260579666835849238) (lf 9371702677753190219800) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 102762974726248130400632900) (lf 8855419035764380090414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 1126029660020228204) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047977422454807) (lf 3391869) (lf 8707809049979369701414) (lf 1252047977422454807)) (node (lf 16980091061) (lf 7379409283991684235292) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 9298239990318203011150) (lf 14564384981) (lf 14564384981)) (node (lf 1702428837122097210) (lf 9076870015751124008968) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1315079681447624741) (lf 900814488306475052) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 116561924391109) (lf 6862963501421172195358) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 134151224066060) (lf 17114587295) (lf 17114587295)) (node (lf 2105593) (lf 1108000964973576204) (lf 2105593) (lf 2105593))) (node (node (lf 1062952877965025444) (lf 6862900443329807499280) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12249124504285802504204) (lf 9371765736944066543656) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057873069) (lf 1157554857613033508) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162407) (lf 1099009158747635726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740152582149) (lf 3162467) (lf 7305793448880598712356) (lf 24740152582149)) (node (lf 3825655861) (lf 9371729699350954491928) (lf 3825655861) (lf 3825655861)) (node (lf 14832804037) (lf 7822320307239519846454) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982863540) (lf 891787497707765768) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10268893321) (lf 774698305241579536) (lf 9224263857341322543172) (lf 10268893321)) (node (lf 12819325103) (lf 8043555121041219354652) (lf 12819325103) (lf 12819325103)) (node (lf 14832853203) (lf 9372081032898448162936) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034555501002938) (lf 945838390622994444) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 100067236446375) (lf 1116988373153112110) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729259987013) (lf 8043600158137004769310) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 141302814277646) (lf 1826977) (lf 1826977)) (node (lf 3482023) (lf 91262015455246) (lf 3482023) (lf 3482023))) (node (node (lf 3288719405) (lf 8043618164838932889616) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407095822) (lf 9150548923247225389096) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129856700463) (lf 1157559255793827878) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391789) (lf 9076536757075279380502) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1216014783430770703) (lf 3244399) (lf 8781596025174830497828) (lf 1216014783430770703)) (node (lf 12416524441) (lf 7600896311467144855576) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215052822) (lf 9371873833230728282170) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672183) (lf 1125974681820708872) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280076) (lf 1116976278525206552) (lf 9224480030123436720196) (lf 85837127663781805736280076)) (node (lf 466993) (lf 7600896313666168111132) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 1157533965012746248) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245805) (lf 891802890870751244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104447402149) (lf 1080976068271767619) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 8043681222930297585694) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 1157552657650221078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457297) (lf 882796790993436686) (lf 3457297) (lf 3457297))) (node (node (lf 16174686377) (lf 7600761203478323494936) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 8855355984270085161004) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374702) (lf 1157560357318737988) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3473729) (lf 7748524306153106620438) (lf 3473729) (lf 3473729)))) (node (node (node (lf 936845490254913672) (lf 3277175) (lf 9224480012531250675748) (lf 936845490254913672)) (node (lf 4094124085) (lf 9371873814539030609944) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 9150539933640156676168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 8560036922513145774088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 104464343359638) (lf 927828389891956766) (lf 9003056058540317540434) (lf 104464343359638)) (node (lf 1450145) (lf 9150566931048665137180) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 10804740108) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186097745982) (lf 1125991174495322124) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 19998818348) (lf 1144034160575987779) (lf 19998818348) (lf 19998818348)) (node (lf 1695949) (lf 9150666011339979096094) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 141302814277658) (lf 16040960235) (lf 16040960235)) (node (lf 3277083) (lf 1126007667169984526) (lf 3277083) (lf 3277083))) (node (node (lf 12416622757) (lf 9297870665461944008728) (lf 12416622757) (lf 12416622757)) (node (lf 12470404365078758056002) (lf 8043618181331607306286) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9445818464107210014896) (lf 1157555960211685458) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3457353) (lf 882796790993436698) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 17314627588) (lf 3490125) (lf 891820483057057818) (lf 17314627588)) (node (lf 1482917) (lf 6715371531134182948888) (lf 1482917) (lf 1482917)) (node (lf 133605092925651) (lf 7600959373956556062766) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 1157562557281550418) (lf 16846332147) (lf 16846332147))) (node (node (lf 12080873624) (lf 3449251) (lf 8781532975879558823974) (lf 12080873624)) (node (lf 4094074909) (lf 9298140881439586730008) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 9372081006510169096264) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 7305793433487435923464) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1318945) (lf 1116979577060089886) (lf 9076861049233799479378) (lf 1318945)) (node (lf 581699) (lf 6346436652957855711262) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 141298384551948) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099734106334) (lf 1107993268392067084) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7315234853) (lf 1144050653250650179) (lf 7315234853) (lf 7315234853)) (node (lf 1794255) (lf 6641611585233067819048) (lf 1794255) (lf 1794255)) (node (lf 2056427) (lf 134151224066074) (lf 2056427) (lf 2056427)) (node (lf 3473693) (lf 1126008766681628686) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152083657170948) (lf 3473751) (lf 1108015258624950298) (lf 9740205152083657170948)) (node (lf 16577405111) (lf 6715398552731947221016) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 9372080992216517935150) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675405039931916340) (lf 1157562559160598638) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782210711) (lf 3539325) (lf 9003074048749571244070) (lf 118209782210711)) (node (lf 4228341815) (lf 8043492070646436053020) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 9372026971011221946454) (lf 16711885013) (lf 16711885013)) (node (lf 139105067229403) (lf 107756703039500) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 98967590600869) (lf 1080958476085649452) (lf 98967590600869) (lf 98967590600869)) (node (lf 47834058006599) (lf 6862972508620426952734) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 141297310679054) (lf 761937) (lf 761937)) (node (lf 3219847) (lf 1126034055449444364) (lf 3219847) (lf 3219847))) (node (node (lf 61026049777679) (lf 9297870661063897497616) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 7600959370658021179432) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 1107975679092113444) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326247) (lf 1071939182068449302) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887652997286160605188) (lf 3342691) (lf 9076680879959936892964) (lf 9887652997286160605188)) (node (lf 8120639541) (lf 6863008534118911098904) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 9371909859828724056118) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511255) (lf 1098953083653816328) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 918813493921603600) (lf 9076743947946906239044) (lf 50031738724379)) (node (lf 17114325175) (lf 7600842270470639566876) (lf 17114325175) (lf 17114325175)) (node (lf 16846119123) (lf 141303082745889) (lf 16846119123) (lf 16846119123)) (node (lf 68727732084845) (lf 90162369609740) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 22542605918217) (lf 927843783054745658) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 7600896314765679738910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1777873) (lf 134151224066062) (lf 1777873) (lf 1777873)) (node (lf 3293449) (lf 135247849275406) (lf 3293449) (lf 3293449))) (node (node (lf 3288670225) (lf 7600977371862391160848) (lf 3288670225) (lf 3288670225)) (node (lf 14966972615) (lf 7527055302971760164908) (lf 14966972615) (lf 14966972615)) (node (lf 1648386740299874350) (lf 891820489163980868) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3506479) (lf 9002758787979561713686) (lf 3506479) (lf 3506479)))) (node (node (node (lf 44531361898505) (lf 3441009) (lf 9076843009546522525732) (lf 44531361898505)) (node (lf 8254890043) (lf 7600959361861928157208) (lf 8254890043) (lf 8254890043)) (node (lf 119311441649815) (lf 9298140900131284402234) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 6125057697579801018376) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17044242358287) (lf 837755297094647836) (lf 9076743949046417866822) (lf 17044242358287)) (node (lf 1564857) (lf 9150422815860589019164) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1157555955245629448) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 1098968476816801804) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 97318121808009) (lf 1080977167783411779) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 8043708244528061857822) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 1157560354231730198) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277079) (lf 1071947978161569806) (lf 3277079) (lf 3277079))) (node (node (lf 12483739828) (lf 6641539518842936737816) (lf 12483739828) (lf 12483739828)) (node (lf 14027448521) (lf 9298086849239174463532) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 1157540566243360838) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 9224443976037650251798) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 2483134469) (lf 3539279) (lf 1071964470836232218) (lf 2483134469)) (node (lf 16443187381) (lf 7600815246673852039192) (lf 16443187381) (lf 16443187381)) (node (lf 133055269994707) (lf 8855337970971087274030) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577880275) (lf 1157560359734657128) (lf 16577880275) (lf 16577880275))) (node (node (lf 116560313417880) (lf 3187075) (lf 7748524314949199642662) (lf 116560313417880)) (node (lf 8389107741) (lf 9372080980121890029592) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 9150666036628746534988) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 8781541966586139164680) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270353) (lf 783718698635870248) (lf 9224444009022999085138) (lf 270353)) (node (lf 46734143692805) (lf 6862945487022662680606) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587355) (lf 115459526115340) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 1071965570347876364) (lf 2105473) (lf 2105473))) (node (node (lf 130304007577765) (lf 6420169578360718196752) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 7600869298665473605672) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 137449758998554) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440927) (lf 1098993765584617486) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 7748380198661611896868) (lf 110512261243017)) (node (lf 12282290327) (lf 7600842268271616311320) (lf 12282290327) (lf 12282290327)) (node (lf 14832804051) (lf 7822320306140008218676) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576181) (lf 1157562559697469558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419859607) (lf 3441023) (lf 9224471006431507546150) (lf 963870386419859607)) (node (lf 4228309039) (lf 9371657643955939688476) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 9372026973210245202010) (lf 16711884953) (lf 16711884953)) (node (lf 140204578857179) (lf 130849265795084) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 12081004709) (lf 837765192699297838) (lf 12081004709) (lf 12081004709)) (node (lf 1468220762757849154) (lf 8855220868584682405918) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 729121) (lf 141298250317838) (lf 729121) (lf 729121)) (node (lf 3285391) (lf 747680004065902606) (lf 3285391) (lf 3285391))) (node (node (lf 104465417232550) (lf 7600833256674315042832) (lf 104465417232550) (lf 104465417232550)) (node (lf 1062970472298815684) (lf 9150485872852442087464) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1135039063399415980) (lf 1157532867514368038) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3522857) (lf 7231862349700968775702) (lf 3522857) (lf 3522857)))) (node (node (node (lf 25840603766799) (lf 3342697) (lf 8707755005684329529380) (lf 25840603766799)) (node (lf 12416639157) (lf 7822239225953552613400) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 9372080996614564446262) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537923154006) (lf 738665108095483912) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1270064576834273307) (lf 981863889644314640) (lf 8781713136357328388164) (lf 1270064576834273307)) (node (lf 516157) (lf 6862999529118679597084) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 88519812956168) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 115454224056332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338833158153) (lf 1144016568389754938) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485861384) (lf 8855274911780210950174) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 137449758998542) (lf 1712289) (lf 1712289)) (node (lf 3211535) (lf 945846087204503566) (lf 3211535) (lf 3211535))) (node (node (lf 11879702697) (lf 9372026932528314974224) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200838) (lf 9371729710346070769708) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203907735727) (lf 1157552660737228868) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424567) (lf 7748515298953851863062) (lf 3424567) (lf 3424567)))) (node (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 9076861023945032040484) (lf 82209907429036952849072140)) (node (lf 67624193450011) (lf 7600977376260437671960) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164807) (lf 9298276008120105762874) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 8781388844198808289288) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52228882915343) (lf 981870486714081308) (lf 8781713137456840015942) (lf 52228882915343)) (node (lf 1548473) (lf 8043681221830785957916) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1157560353292206088) (lf 16980353229) (lf 16980353229)) (node (lf 69827243728991) (lf 891803990382395404) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8560118009301034123428) (lf 1080980466318344259) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 8043735266125826129950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 91270269943834) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408153) (lf 891820483057057806) (lf 3408153) (lf 3408153))) (node (node (lf 16241868982) (lf 7526983234382605828120) (lf 16241868982) (lf 16241868982)) (node (lf 16174948557) (lf 9371927868729675431980) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279994892218925104) (lf 1157555959406379078) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162439) (lf 891802890870751258) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 13745036271621) (lf 3293523) (lf 945864778902454298) (lf 13745036271621)) (node (lf 65425170161703) (lf 8855193843688383250456) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327403610195) (lf 7822347324439237607470) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990867) (lf 1157559260491448428) (lf 1990867) (lf 1990867))) (node (node (lf 47832447000599) (lf 3309947) (lf 9076689888258703278118) (lf 47832447000599)) (node (lf 16980091067) (lf 6641539521041959993372) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 9372081008709192351820) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 8781596009781667708936) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 1144006672785104936) (lf 1319057) (lf 1319057)) (node (lf 11953868501719538221060) (lf 8043537107742221467678) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14967038111) (lf 141303082745868) (lf 14967038111) (lf 14967038111)) (node (lf 1056881) (lf 1062964968028782604) (lf 1056881) (lf 1056881))) (node (node (lf 129754184655012) (lf 8043483056850111528976) (lf 129754184655012) (lf 129754184655012)) (node (lf 59929625468941) (lf 7822239234749645635624) (lf 59929625468941) (lf 59929625468941)) (node (lf 1639371844329504812) (lf 891802890870751265) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3227941) (lf 1099005860212703246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109962438312073) (lf 3490145) (lf 9002758795676143108132) (lf 109962438312073)) (node (lf 135801968320663) (lf 8855220865286147522584) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 9372080995515052818484) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641074869) (lf 738665108095467528) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028833030774806) (lf 702640711203520528) (lf 8781541999571487998020) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 8043537106642709839900) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 9298276037806919712880) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578660539) (lf 747680004065902604) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 161631833489447) (lf 963865983540813870) (lf 161631833489447) (lf 161631833489447)) (node (lf 14362935495) (lf 7379508364282998194206) (lf 14362935495) (lf 14362935495)) (node (lf 1827033) (lf 108862456250382) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 1098960780235292686) (lf 3350935) (lf 3350935))) (node (node (lf 1071961176731410598) (lf 7527055287578597376016) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12322920488879407095878) (lf 9150512894450206359592) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1957999) (lf 1157552658723962918) (lf 1957999) (lf 1957999)) (node (lf 3260715) (lf 8707601875600417259542) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1215997190170869775) (lf 3342701) (lf 9224263839749136498724) (lf 1215997190170869775)) (node (lf 12416622761) (lf 9297978751853001097240) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 8043708259921224646714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538391) (lf 1044909887320080392) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 51129237069837) (lf 1143993478645571600) (lf 9076870048736472842308) (lf 51129237069837)) (node (lf 499769) (lf 9371765730346996776988) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 88519813054472) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 135247849275404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 97318121824421) (lf 1117002666804314179) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 7600959365160463040542) (lf 110514274869385) (lf 110514274869385)) (node (lf 1982698) (lf 945844442500841494) (lf 1982698) (lf 1982698)) (node (lf 3375377) (lf 1098968476816801806) (lf 3375377) (lf 3375377))) (node (node (lf 11879686289) (lf 6420169582758764707864) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 9371783753541599313964) (lf 5436465169) (lf 5436465169)) (node (lf 131407411798191) (lf 1157555959272161348) (lf 131407411798191) (lf 131407411798191)) (node (lf 3375425) (lf 9002893895968383074326) (lf 3375425) (lf 3375425)))) (node (node (node (lf 114359947894920) (lf 3211639) (lf 9224443983734231646244) (lf 114359947894920)) (node (lf 16845889723) (lf 8855364980474223640600) (lf 16845889723) (lf 16845889723)) (node (lf 122609976533143) (lf 8855365006862502707272) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393817) (lf 7231871349203642138632) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52231030431767) (lf 819741998096760862) (lf 9224444002425929318470) (lf 52231030431767)) (node (lf 1515697) (lf 8043735265026314502172) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 17247092748) (lf 6376087639) (lf 6376087639)) (node (lf 69826975227999) (lf 1071947978161569804) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8560118009301034107016) (lf 1144031961552699459) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 9150566932148176764958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957033337000) (lf 115457378631706) (lf 131957033337000) (lf 131957033337000)) (node (lf 3522841) (lf 1071964470836232206) (lf 3522841) (lf 3522841))) (node (node (lf 11363716799950966136868) (lf 8043492068447412797464) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 7379508373079091216430) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 1157562556476244038) (lf 132507191877809) (lf 132507191877809)) (node (lf 3342663) (lf 1071946878649925658) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 40133852274697) (lf 3473749) (lf 1044950569250865178) (lf 40133852274697)) (node (lf 11437512784544570728486) (lf 6420241640352802766872) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12544200349672429731908) (lf 9298140893534214635566) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528305913909) (lf 1157562559026380908) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033116695) (lf 3416479) (lf 8781596026274342125606) (lf 1252047979033116695)) (node (lf 12684992669) (lf 7526983236581629083676) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 9372026966613175435342) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936633724986) (lf 82464848592908) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1315075283132653572) (lf 918828887084392492) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 13691846853) (lf 7379472335485979164702) (lf 13691846853) (lf 13691846853)) (node (lf 778333) (lf 141303619682316) (lf 778333) (lf 778333)) (node (lf 2105585) (lf 1126015363751493644) (lf 2105585) (lf 2105585))) (node (node (lf 1433647) (lf 7526983229984559317008) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 7379535391378320605224) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 1071946882073083940) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211559) (lf 1126034055449444366) (lf 3211559) (lf 3211559)))) (node (node (node (lf 24740957921293) (lf 3195235) (lf 7748515306650433257508) (lf 24740957921293)) (node (lf 3825655833) (lf 6715425574329711493144) (lf 3825655833) (lf 3825655833)) (node (lf 16443416773) (lf 9150485880549023481910) (lf 16443416773) (lf 16443416773)) (node (lf 1117027414004367540) (lf 945830694041518088) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12416393353) (lf 783705504496336912) (lf 8560235113882099269700) (lf 12416393353)) (node (lf 12819325087) (lf 9297933718055750565916) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 10805583884) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034554964132026) (lf 1062931982679457804) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11678318759) (lf 1135002771931029550) (lf 11678318759) (lf 11678318759)) (node (lf 40136939708425) (lf 9297978755151535980574) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 129753177489422) (lf 1810649) (lf 1810649)) (node (lf 3514795) (lf 107756703137806) (lf 3514795) (lf 3514795))) (node (node (lf 3288719377) (lf 9297996761853464100880) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 9298239969427482083368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 1107976778603741222) (lf 69826438094895) (lf 69826438094895)) (node (lf 3440941) (lf 9224110709665224228886) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9346855575561) (lf 3285391) (lf 9002956954059747770404) (lf 9346855575561)) (node (lf 16711622825) (lf 7896044216647034552344) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 8043735281518988918842) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775308983) (lf 6051207670890045292552) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020239958028) (lf 1143997876692082712) (lf 8560235114981610897478) (lf 10478164998020239958028)) (node (lf 1056825) (lf 7822257242551085383708) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 1157540562082611208) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 945846087204503564) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104984289447) (lf 1135019264605519939) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125705) (lf 9150485867354883948574) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1062938032812687382) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490065) (lf 891803990382395406) (lf 3490065) (lf 3490065))) (node (node (lf 16174686353) (lf 8043483061248158040088) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 9150503889449974857772) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913600174) (lf 1126007669787672644) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3506497) (lf 8781541974282720559126) (lf 3506497) (lf 3506497)))) (node (node (node (lf 12147990681) (lf 3342711) (lf 7305793449980110340134) (lf 12147990681)) (node (lf 4094124077) (lf 7896161310237346398232) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571222) (lf 9298113886230101524552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 8781397851398063046664) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122056529404054) (lf 954849988058832926) (lf 9076843034835289964626) (lf 122056529404054)) (node (lf 2105521) (lf 9298140883638609985564) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 17247191052) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711701987074490430) (lf 891820483057057804) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 19998916652) (lf 1117024657037197379) (lf 19998916652) (lf 19998916652)) (node (lf 15772377293) (lf 9298239963929923944478) (lf 15772377293) (lf 15772377293)) (node (lf 16846266603) (lf 129753177489434) (lf 16846266603) (lf 16846266603)) (node (lf 3293467) (lf 945864778902454286) (lf 3293467) (lf 3293467))) (node (node (lf 1515701) (lf 9371657641756916432920) (lf 1515701) (lf 1515701)) (node (lf 1522263958689046594) (lf 8855274920576303972398) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445818464107209818288) (lf 1157559258746617938) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3490121) (lf 891803990382395418) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 872488965) (lf 3359055) (lf 945863679390810138) (lf 872488965)) (node (lf 16443154597) (lf 6862945483724127797272) (lf 16443154597) (lf 16443154597)) (node (lf 133605361377491) (lf 7822320302841473335342) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1157554862176436328) (lf 16443662547) (lf 16443662547))) (node (node (lf 14228357272) (lf 3473785) (lf 9002893904764476096550) (lf 14228357272)) (node (lf 8389107765) (lf 9371927857734559154200) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 9371900864724097204300) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 7748515291257270468616) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270367) (lf 1134993975838007326) (lf 9224435001823744327762) (lf 270367)) (node (lf 680003) (lf 6420223629252828135454) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 107762944606220) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 1126007667169984524) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7315234829) (lf 1144052852273938499) (lf 7315234829) (lf 7315234829)) (node (lf 1925327) (lf 9150368779262130241576) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 141303619682330) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 1044950569250865166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001391241) (lf 3539287) (lf 1126029657402867738) (lf 92919001391241)) (node (lf 101717107859607) (lf 6862972505321892069400) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368595) (lf 7379517383576880857140) (lf 14564368595) (lf 14564368595)) (node (lf 1675407238955171892) (lf 1157560360539963508) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100066162573463) (lf 3359103) (lf 9224434977634488516646) (lf 100066162573463)) (node (lf 4228341807) (lf 8855148809891132719132) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 9298276023513268551766) (lf 14564368537) (lf 14564368537)) (node (lf 139105067229371) (lf 108856348885004) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 98967590600869) (lf 1116987273641484332) (lf 98967590600869) (lf 98967590600869)) (node (lf 12027664488512367419458) (lf 7379481342685233922078) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056861) (lf 10804740110) (lf 1056861) (lf 1056861)) (node (lf 3227907) (lf 1126035154961088524) (lf 3227907) (lf 3227907))) (node (node (lf 91277957943850287122137102) (lf 6420241635954756255760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 7822320299542938452008) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 1157560355171254308) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424553) (lf 1107967979624284182) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887797112474236461060) (lf 3178857) (lf 9224254832549881741348) (lf 9887797112474236461060)) (node (lf 3825541145) (lf 7379517368183718068248) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 9298140897932261146678) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 1107960283042775048) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738740763) (lf 927820693310562320) (lf 9224317900536851087428) (lf 50031738740763)) (node (lf 12819226783) (lf 8043564128240474112028) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967399051474) (lf 134151224172660) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68727732084797) (lf 91262015455244) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112241189) (lf 981886979388497978) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 7822257243650597011486) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105561) (lf 141303619682318) (lf 2105561) (lf 2105561)) (node (lf 3326217) (lf 747687700647411726) (lf 3326217) (lf 3326217))) (node (node (lf 7583703081) (lf 9371864802941729341456) (lf 7583703081) (lf 7583703081)) (node (lf 16040714439) (lf 7600842279266732589100) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 891820487016497220) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391797) (lf 9076545764274534137878) (lf 3391797) (lf 3391797)))) (node (node (node (lf 26939175837705) (lf 3457393) (lf 9224416962136467374116) (lf 26939175837705)) (node (lf 67624059232283) (lf 9150485864056349065240) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631495) (lf 9371927876426256826426) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822294) (lf 7231862342004387381256) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 34636696870935) (lf 900805692213452828) (lf 9224317901636362715206) (lf 34636696870935)) (node (lf 1564849) (lf 9297996768450533867548) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1098966828892192776) (lf 14832804045) (lf 14832804045)) (node (lf 9445872510601273245884) (lf 1107975676205760524) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128105521160357) (lf 1117005965339246659) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 8855364983772758523934) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 1125988427595989014) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293463) (lf 1098969576328445966) (lf 3293463) (lf 3293463))) (node (node (lf 133053390700724) (lf 6715326495137909162008) (lf 133053390700724) (lf 133053390700724)) (node (lf 16174948559) (lf 9371873825534146887724) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946257) (lf 1157552660871446598) (lf 62129856946257) (lf 62129856946257)) (node (lf 3227973) (lf 9224470997635414523926) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 4630618117) (lf 3195219) (lf 1098986069003108378) (lf 4630618117)) (node (lf 16443154597) (lf 7822176175558769311768) (lf 16443154597) (lf 16443154597)) (node (lf 133055538430163) (lf 9150485876150976970798) (lf 133055538430163) (lf 133055538430163)) (node (lf 2023667) (lf 1126027460996972648) (lf 2023667) (lf 2023667))) (node (node (lf 1237015) (lf 3219847) (lf 8707755006783841157158) (lf 1237015)) (node (lf 12685107381) (lf 6198817663272125448220) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 9372026965513663807564) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 9224263824355973709832) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 900812289283219496) (lf 1319071) (lf 1319071)) (node (lf 11953868503918762827842) (lf 7379454321087469649950) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967070879) (lf 141301337702412) (lf 14967070879) (lf 14967070879)) (node (lf 1056895) (lf 1107994367903711244) (lf 1056895) (lf 1056895))) (node (node (lf 130304812884133) (lf 6862891436130552741904) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 7896017203845363302440) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 141304022384666) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490079) (lf 1108000964973576206) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92369178460297) (lf 3408225) (lf 8560036937906308562980) (lf 92369178460297)) (node (lf 16577388711) (lf 7822203197156533583896) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 7896107282434980642868) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 74767730311176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117659959279767) (lf 3473791) (lf 7748524331441874059332) (lf 117659959279767)) (node (lf 4228309023) (lf 6420223628153316507676) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 9298276025712291807322) (lf 1794139) (lf 1794139)) (node (lf 140204578857147) (lf 134148203331596) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1368103) (lf 900815587818102830) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9297942726354516951070) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056849) (lf 91270269943822) (lf 1056849) (lf 1056849)) (node (lf 3293443) (lf 882787994900283406) (lf 3293443) (lf 3293443))) (node (node (lf 1071961176731410598) (lf 8043555114444149587984) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 9298059825442386935848) (lf 1695823) (lf 1695823)) (node (lf 1080994218401956012) (lf 891803996489564198) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3162411) (lf 7305649325995941199894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 43432789811215) (lf 3178861) (lf 8781541981979301953572) (lf 43432789811215)) (node (lf 12416639145) (lf 7896026202248525037592) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 7896107285733515526202) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684412239320891446) (lf 747672307484442632) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1270064576834289691) (lf 1080943082922860560) (lf 9076861041537218084932) (lf 1270064576834289691)) (node (lf 516153) (lf 8043591149838238384156) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 141296371089416) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 129749620047884) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112224777) (lf 927851479636181059) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 9150422816960100646942) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 141304022384654) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244303) (lf 1044925280483049486) (lf 3244303) (lf 3244303))) (node (node (lf 11879702673) (lf 9372080975723843518480) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 9371765739143089799212) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 1062957275004371012) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506487) (lf 8560172038198548529174) (lf 3506487) (lf 3506487)))) (node (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 9224434976534976888868) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 7822347312344609701912) (lf 8254873627) (lf 8254873627)) (node (lf 118211661586583) (lf 9372062984415078187066) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280234678) (lf 9002749773083725561864) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 52231030431771) (lf 1080949679992627228) (lf 9224434995226674561094) (lf 52231030431771)) (node (lf 1548465) (lf 8043699236229295472668) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 1125988426656464904) (lf 14832738461) (lf 14832738461)) (node (lf 69827243728959) (lf 945847186716147724) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8560081976655523119240) (lf 1117009263874179139) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 8043744273325080887326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 107762944606234) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424537) (lf 945863679390810126) (lf 3424537) (lf 3424537))) (node (node (lf 1482805) (lf 7600770210677578252312) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9298239971626505338924) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107241) (lf 1157559257941311558) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211591) (lf 945846087204503578) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 22541129293829) (lf 3342675) (lf 1071965570347876378) (lf 22541129293829)) (node (lf 65425170161687) (lf 9150341748868272947224) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327672045651) (lf 9298086850338686091310) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 1108015261510713452) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 3342715) (lf 9224263840848648126502) (lf 47832447049751)) (node (lf 12685058221) (lf 6715326497336932417564) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 9298140911126400680014) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 9076743914961557405704) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351717) (lf 783720897659125804) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 9150341752166807830558) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17114587343) (lf 130852689133580) (lf 17114587343) (lf 17114587343)) (node (lf 2105599) (lf 1071972167417741324) (lf 2105599) (lf 2105599))) (node (node (lf 129754989985965) (lf 9371648630159615164432) (lf 129754989985965) (lf 129754989985965)) (node (lf 12249124504285802504260) (lf 8043600163634562908200) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1639378441399271468) (lf 891802894830452772) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3309861) (lf 1126027458379579406) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294652559497) (lf 3514795) (lf 9076545771971115532324) (lf 900812294652559497)) (node (lf 9076653869361651826838) (lf 9150368770466037219352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368581) (lf 7379535399074901999670) (lf 14564368581) (lf 14564368581)) (node (lf 139104664330421) (lf 747672307484426248) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210760) (lf 711647910458277904) (lf 9002902928456405270596) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 6862963500321660567580) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 9372063014101892137072) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501134042) (lf 882787994900283404) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 161631833538599) (lf 981880382318731310) (lf 161631833538599) (lf 161631833538599)) (node (lf 14362984647) (lf 8043591150937750011934) (lf 14362984647) (lf 14362984647)) (node (lf 1827025) (lf 115459526115342) (lf 1827025) (lf 1827025)) (node (lf 3416479) (lf 1125982378402168846) (lf 3416479) (lf 3416479))) (node (node (lf 130854635823270) (lf 9371765723749927010320) (lf 130854635823270) (lf 130854635823270)) (node (lf 12322848423588720590862) (lf 7896161319033439420456) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826572574799) (lf 1071947981584711718) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309867) (lf 8781388851895389683734) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1216014782356914191) (lf 3162479) (lf 8560235096289913225252) (lf 1216014782356914191)) (node (lf 12416622745) (lf 9371765728147973521432) (lf 12416622745) (lf 12416622745)) (node (lf 103366625961301253300994070) (lf 8855364999165921312826) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775538359) (lf 1062924286097997832) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478020867438799962124) (lf 783709902542848024) (lf 9224444001326417690692) (lf 10478020867438799962124)) (node (lf 499761) (lf 7379535384781250838556) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 1157516372826439688) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 747687700647411724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335525) (lf 1135017065582231619) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 7822320294045380313118) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1157540563022135318) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 1107975676205760526) (lf 3408145) (lf 3408145))) (node (node (lf 16174686381) (lf 6862891440528599253016) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 7527172396562072010796) (lf 5436448841) (lf 5436448841)) (node (lf 140203773255855) (lf 1157559257807093828) (lf 140203773255855) (lf 140203773255855)) (node (lf 3408193) (lf 9076680872263355498518) (lf 3408193) (lf 3408193)))) (node (node (node (lf 114361021759633) (lf 3228023) (lf 9076897052742051069988) (lf 114361021759633)) (node (lf 137451705696443) (lf 9150512885654113337368) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116066455) (lf 9371873840927309676616) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 7305658325498614562824) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550798350) (lf 837756396606275614) (lf 8707908153360427843666) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 8043744272225569259548) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 88520752545804) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186634747966) (lf 1098969576328445964) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3959808045) (lf 1080983764853276739) (lf 3959808045) (lf 3959808045)) (node (lf 14698537165) (lf 9298140884738121613342) (lf 14698537165) (lf 14698537165)) (node (lf 136355079848104) (lf 141301337702426) (lf 136355079848104) (lf 136355079848104)) (node (lf 3195163) (lf 1098986069003108366) (lf 3195163) (lf 3195163))) (node (node (lf 1387172460931514421) (lf 8855148807692109463576) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 7600896323561772761134) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 1157552661676752978) (lf 132507057856689) (lf 132507057856689)) (node (lf 3375433) (lf 1098968476816801818) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 40134926016521) (lf 3539285) (lf 1062964968028782618) (lf 40134926016521)) (node (lf 11437512784544570728470) (lf 7600833261072361553944) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12544308438262711230546) (lf 9371927869829187059758) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 1157559260625666158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 3441021) (lf 9002956955159259398182) (lf 100615985504407)) (node (lf 16980091053) (lf 7600770212876601507868) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 9372081009808703979598) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140467) (lf 1744945164) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1315079681179164676) (lf 927836086473351212) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14228717765) (lf 7527046288075924013086) (lf 14228717765) (lf 14228717765)) (node (lf 778329) (lf 135250735710220) (lf 778329) (lf 778329)) (node (lf 3162371) (lf 1062977062656868364) (lf 3162371) (lf 3162371))) (node (node (lf 3154436111) (lf 7600770206279531741200) (lf 3154436111) (lf 3154436111)) (node (lf 14027432133) (lf 7600896320263237877800) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639725) (lf 1157555957124677668) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227943) (lf 1126035154961088526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42333143965709) (lf 3228003) (lf 8707745998485074772004) (lf 42333143965709)) (node (lf 8120639543) (lf 7379508360984463310872) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 9371846809433940754486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 1044909887320064008) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7969822190145161576584) (lf 810727102260609040) (lf 8707809066472044118084) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 9371720694350722990108) (lf 17114325179) (lf 17114325179)) (node (lf 16846135515) (lf 10805583886) (lf 16846135515) (lf 16846135515)) (node (lf 9298289549712696230074) (lf 1071939182068416524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12215189671) (lf 1144009971319988270) (lf 12215189671) (lf 12215189671)) (node (lf 57729259986953) (lf 9371765731446508404766) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 141303082745870) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 108856348983310) (lf 3547567) (lf 3547567))) (node (node (lf 7583703087) (lf 9371783738148436525072) (lf 7583703087) (lf 7583703087)) (node (lf 14027448519) (lf 9372026945722454507560) (lf 14027448519) (lf 14027448519)) (node (lf 1648386740367253582) (lf 1125991177113255974) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3457325) (lf 7231871356900223533078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 26939175854093) (lf 3342703) (lf 9076743930354720194596) (lf 26939175854093)) (node (lf 16711622809) (lf 8043618169236979400728) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415315) (lf 8043744288718243676218) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 738665108095582216) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14832607389) (lf 711654507528044572) (lf 8707809067571555745862) (lf 14832607389)) (node (lf 1056817) (lf 7896044218846057807900) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 1157552656710696968) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345131228) (lf 1044925280483049484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101716168335497) (lf 1144026463994478659) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 9298059819944828796958) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1071945232067444758) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522833) (lf 945847186716147726) (lf 3522833) (lf 3522833))) (node (node (lf 12550856885) (lf 6198817661073102192664) (lf 12550856885) (lf 12550856885)) (node (lf 5436416017) (lf 9298077842039919706156) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788145326) (lf 1157562556342026308) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3522881) (lf 8707809041183276679190) (lf 3522881) (lf 3522881)))) (node (node (node (lf 14295474329) (lf 3375481) (lf 7748515307749944885286) (lf 14295474329)) (node (lf 4094124061) (lf 8043744270026546003992) (lf 4094124061) (lf 4094124061)) (node (lf 9076770979996205891734) (lf 9150548940839411433544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445950812216) (lf 9002758780282980319240) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581619609750) (lf 963857187447791646) (lf 9224416987425234813010) (lf 999903581619609750)) (node (lf 2105505) (lf 9371927859933582409756) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 90170758299660) (lf 8523604055) (lf 8523604055)) (node (lf 140204578889967) (lf 945863679390810124) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 19998916654) (lf 1135039055815114819) (lf 19998916654) (lf 19998916654)) (node (lf 1794253) (lf 9372026940224896368670) (lf 1794253) (lf 1794253)) (node (lf 1941739) (lf 141303082745882) (lf 1941739) (lf 1941739)) (node (lf 3375389) (lf 1062958370958917646) (lf 3375389) (lf 3375389))) (node (node (lf 16443187381) (lf 6346436649659320827928) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157712302146) (lf 9297996778346138517550) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445818464106941382832) (lf 1108000967859552338) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3539273) (lf 945847186716147738) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 2483101701) (lf 3440975) (lf 1044942872669356058) (lf 2483101701)) (node (lf 2007221) (lf 7379454317788934766616) (lf 2007221) (lf 2007221)) (node (lf 1089990970954121427) (lf 7896107279136445759534) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2007283) (lf 1157555961688080488) (lf 2007283) (lf 2007283))) (node (node (lf 14228553880) (lf 3506553) (lf 9076680881059448520742) (lf 14228553880)) (node (lf 4094009373) (lf 9372026936926361485336) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 8855419052257054507084) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 8707745983091911983112) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 1144001175226966046) (lf 9003083080138081812562) (lf 270365)) (node (lf 1613893) (lf 6641584558137745408030) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 141300398063628) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099197104318) (lf 945864778902454284) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 59926403915789) (lf 5829873768000938803216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 6715425583125804515368) (lf 1925339) (lf 1925339)) (node (lf 68727060930637) (lf 135250735710234) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359007) (lf 1062964968028782606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187435657) (lf 3359067) (lf 7231871364596804927524) (lf 110511187435657)) (node (lf 12819292327) (lf 7379481339386699038744) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 9371765743541136310324) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320629) (lf 1157562559563251828) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117658348617879) (lf 3383707) (lf 9003083055948826001446) (lf 117658348617879)) (node (lf 4228341791) (lf 9150296715071022415900) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 9372081014206750490710) (lf 16711885001) (lf 16711885001)) (node (lf 139105067163835) (lf 115454223958028) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 11544101029) (lf 1135001672419401772) (lf 11544101029) (lf 11544101029)) (node (lf 1468216364308684866) (lf 7600842271570151194654) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729169) (lf 17247191054) (lf 729169) (lf 729169)) (node (lf 3252619) (lf 82465117093902) (lf 3252619) (lf 3252619))) (node (node (lf 131403519221927) (lf 6862963493724590800912) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 7896107275837910876200) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1125990077601628196) (lf 139104127393965) (lf 139104127393965)) (node (lf 3457321) (lf 1125982378402201622) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9887797121270329483268) (lf 3211625) (lf 7748524313849688014884) (lf 9887797121270329483268)) (node (lf 8120639529) (lf 7527091320773662916632) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 9372026953419035902006) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 1125974681820692488) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1270046982769180699) (lf 954842291477438480) (lf 9076843027138708570180) (lf 1270046982769180699)) (node (lf 17114325167) (lf 8855220867485170778140) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 137449759055994) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 107756703137804) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 57727112241161) (lf 1080966172667043898) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754491495030974873608) (lf 7896044219945569435678) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1777825) (lf 135250735710222) (lf 1777825) (lf 1777825)) (node (lf 3244301) (lf 882795691481792526) (lf 3244301) (lf 3244301))) (node (node (lf 7583703057) (lf 9298140877041540218896) (lf 7583703057) (lf 7583703057)) (node (lf 16040845519) (lf 8855220876281263800364) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 1157533969039278148) (lf 132507192090799) (lf 132507192090799)) (node (lf 3424565) (lf 9224119716864478986262) (lf 3424565) (lf 3424565)))) (node (node (node (lf 44531361882121) (lf 3482023) (lf 8781713118765142343716) (lf 44531361882121)) (node (lf 4228341787) (lf 9298059816646293913624) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068499) (lf 9298239979323086733370) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371822262) (lf 7305649318299359805448) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52228882915351) (lf 918820090991370268) (lf 8781695123058330501190) (lf 52228882915351)) (node (lf 1564833) (lf 9371783744745506291740) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1157559253780561928) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 1125990074983677964) (lf 2089087) (lf 2089087))) (node (node (lf 128104447385737) (lf 1135020364117164099) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 9150512888952648220702) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803273) (lf 90170758299674) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326231) (lf 1107976775717404686) (lf 3326231) (lf 3326231))) (node (node (lf 16241836212) (lf 6862900447727854010392) (lf 16241836212) (lf 16241836212)) (node (lf 14027448465) (lf 8855419034664868462636) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 1062958374515998790) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293509) (lf 747687700647411738) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 4630814725) (lf 3227987) (lf 1107993268392067098) (lf 4630814725)) (node (lf 1499191) (lf 7895963151853741735960) (lf 1499191) (lf 1499191)) (node (lf 133055538446547) (lf 9371846805035894243374) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315731) (lf 1157562558757945448) (lf 16846315731) (lf 16846315731))) (node (node (lf 30238650343447) (lf 3244411) (lf 8781541983078813581350) (lf 30238650343447)) (node (lf 12685107373) (lf 6346391615862070296604) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 9298276018015710412876) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 8560235080896750436360) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 1080956277062393896) (lf 1319069) (lf 1319069)) (node (lf 97926090784102505085681668) (lf 7527028273677414498334) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 141302814277644) (lf 14967038159) (lf 14967038159)) (node (lf 1056893) (lf 1126008766681628684) (lf 1056893) (lf 1056893))) (node (node (lf 103365905588388) (lf 7379400270195359711248) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928820162573) (lf 7379517376979811090472) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639378441600868428) (lf 1157516374705487908) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178789) (lf 1126015363751493646) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109961364504713) (lf 3440993) (lf 8707610890496253411364) (lf 109961364504713)) (node (lf 16577388695) (lf 7895990173451506008088) (lf 16577388695) (lf 16577388695)) (node (lf 14295916741) (lf 9371864822732938641460) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028053) (lf 675614712372756488) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1253401) (lf 3506559) (lf 8560181070686570725444) (lf 1253401)) (node (lf 8523341879) (lf 6862945485923151052828) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278171) (lf 9372063002007264231514) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578791643) (lf 137447140868108) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1324087980348211239) (lf 918829986596020270) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661570236615) (lf 9371729702649489375262) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 107762944606222) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3318163) (lf 945838390622994446) (lf 3318163) (lf 3318163))) (node (node (lf 130853696299174) (lf 9297933711458680799248) (lf 130853696299174) (lf 130853696299174)) (node (lf 61028197523471) (lf 9371846801737359360040) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930401964) (lf 1157533967026012198) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3195179) (lf 7748371183765775745046) (lf 3195179) (lf 3195179)))) (node (node (node (lf 43433863553039) (lf 3244397) (lf 9002902910864219226148) (lf 43433863553039)) (node (lf 12416639129) (lf 8043600154838469885976) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 8043681238323460374586) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684415537855774774) (lf 882780298318823432) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1286173) (lf 1116971880478695440) (lf 9224434994127162933316) (lf 1286173)) (node (lf 516145) (lf 6863008536317934354460) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 725162012505718792) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419804) (lf 130849265893388) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 89464347826477860678582280) (lf 963880277192015939) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125765) (lf 9297996769550045495326) (lf 119310502125765) (lf 119310502125765)) (node (lf 2900034) (lf 738678859641421846) (lf 2900034) (lf 2900034)) (node (lf 3260687) (lf 1062939679260966926) (lf 3260687) (lf 3260687))) (node (node (lf 16174686383) (lf 5829873772398985314328) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 8043618180232095678508) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 1157554859760517188) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359035) (lf 8707745990788493377558) (lf 3359035) (lf 3359035)))) (node (node (node (lf 82209907429036952849055752) (lf 3277173) (lf 9003083054849314373668) (lf 82209907429036952849055752)) (node (lf 11585104751533025091610) (lf 7896134288639582126104) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804116164759) (lf 9372080998813587701818) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 9076536749378697986056) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 774706001822973982) (lf 9003083073541012045894) (lf 34636696838159)) (node (lf 1548449) (lf 9371864809538799108124) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 1157562552315494408) (lf 16980353181) (lf 16980353181)) (node (lf 69827243663455) (lf 1044926379994693644) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8560118005452542083208) (lf 1144030862041055299) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 9150548917749667250206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136355549880520) (lf 108862456250394) (lf 136355549880520) (lf 136355549880520)) (node (lf 3473689) (lf 1044942872669356046) (lf 3473689) (lf 3473689))) (node (node (lf 64325524299813) (lf 7822131139562495524888) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 9372026947921477763116) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 1157560357452955718) (lf 132507192107217) (lf 132507192107217)) (node (lf 3227975) (lf 1044925280483049498) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 40133315338245) (lf 3391829) (lf 1107994367903711258) (lf 40133315338245)) (node (lf 65424633159703) (lf 9297915701458217795608) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 9371900848231422787630) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 1157560360003092588) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252030385236410391) (lf 3375485) (lf 8560235097389424853030) (lf 1252030385236410391)) (node (lf 12685058205) (lf 6862900449926877265948) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 9371927887421373104206) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701104186) (lf 9224317867551502254088) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 24741763391493) (lf 837764093187670060) (lf 24741763391493) (lf 24741763391493)) (node (lf 117111747322053) (lf 9297915704756752678942) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 141303216979980) (lf 14966972575) (lf 14966972575)) (node (lf 2105597) (lf 1098993765584617484) (lf 2105597) (lf 2105597))) (node (node (lf 129754989961380) (lf 6346391609265000529936) (lf 129754989961380) (lf 129754989961380)) (node (lf 12249052440094493409292) (lf 9150404808059149271080) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507057873101) (lf 1157552658589745188) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326245) (lf 1099008059235991566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 15944059559941) (lf 3539297) (lf 9224119724561060380708) (lf 15944059559941)) (node (lf 1515577) (lf 9297942723055982067736) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 8043618185729653817398) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863572) (lf 882780298318807048) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330573028833030774792) (lf 756683906732064784) (lf 9076689904751377694788) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 7379472334386467536924) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844770185242) (lf 9372081028500401651824) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 9372081034555501134010) (lf 891795194289242124) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 100617059377319) (lf 1080959575597277230) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 6863008537417445982238) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 141301337702414) (lf 2105567) (lf 2105567)) (node (lf 3449251) (lf 90162369609742) (lf 3449251) (lf 3449251))) (node (node (lf 1450033) (lf 7896044212248988041232) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758518798) (lf 8043744278822639026216) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 69826572574767) (lf 1157555957258895398) (lf 69826572574767) (lf 69826572574767)) (node (lf 3326251) (lf 9002749780780306956310) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1216014783430656015) (lf 3211631) (lf 8707809048879858073636) (lf 1216014783430656015)) (node (lf 16711622837) (lf 7379535382582227583000) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 9298086856935755857978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672215) (lf 1107960283042791432) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958042) (lf 927825091357073432) (lf 9224471022924181962820) (lf 10478164998020239958042)) (node (lf 1056829) (lf 7527109337371195686940) (lf 1056829) (lf 1056829)) (node (lf 8389369933) (lf 1157532865501102088) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792886373586534460) (lf 882795691481792524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 92919941079177) (lf 1144024264971190339) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 7896107270340352737310) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 1044923634303172630) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 1125990074983677966) (lf 3440913) (lf 3440913))) (node (node (lf 11879653521) (lf 7379400274593406222360) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 8043699245025388494892) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374734) (lf 1107993271278157892) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3440961) (lf 9224254824853300346902) (lf 3440961) (lf 3440961)))) (node (node (node (lf 936845490254913672) (lf 3252619) (lf 9224471005331995918372) (lf 936845490254913672)) (node (lf 1548349) (lf 9298086838244058185752) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 8855392028460266979400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 7748380183268449107976) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86441664369572614550765582) (lf 900806791725080606) (lf 8781695129655400267858) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 8855419025868775440412) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 141297310679052) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711704186634616894) (lf 1107976775717404684) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 163831125229612) (lf 1117012562409111619) (lf 163831125229612) (lf 163831125229612)) (node (lf 15772278989) (lf 9371927861033094037534) (lf 15772278989) (lf 15772278989)) (node (lf 1117024664621220008) (lf 127554154201114) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3244315) (lf 1107993268392067086) (lf 3244315) (lf 3244315))) (node (node (lf 11363716799950966136868) (lf 9150296712871999160344) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 7896044228741662457902) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107210014928) (lf 1157554860700041298) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3424585) (lf 1107975676205760538) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 40134926082057) (lf 3359063) (lf 1071972167417741338) (lf 40134926082057)) (node (lf 12416639143) (lf 7895981166252251250712) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230532) (lf 9298239972726016966702) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675407239156768852) (lf 1157560360137310318) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118208171548823) (lf 3473789) (lf 9076743931454231822374) (lf 118208171548823)) (node (lf 16980091037) (lf 7822131141761518780444) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 9372026969911710318676) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140459) (lf 90162369511436) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1315079681447600132) (lf 963864884029186092) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14228750533) (lf 8043555122140730982430) (lf 14228750533) (lf 14228750533)) (node (lf 778321) (lf 137449758998540) (lf 778321) (lf 778321)) (node (lf 3187075) (lf 1126027458379579404) (lf 3187075) (lf 3187075))) (node (node (lf 7449468967) (lf 8043492064049366286352) (lf 7449468967) (lf 7449468967)) (node (lf 15906513101) (lf 8043618178033072422952) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 1098968479837356068) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260711) (lf 738672804676976662) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217707533) (lf 3260771) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 3825639465) (lf 7600869289869380583448) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 9371864823832450269238) (lf 1761367) (lf 1761367)) (node (lf 1135043461982617780) (lf 1062924286097981448) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 32437673631771) (lf 837748700024881168) (lf 8781596042767016542276) (lf 32437673631771)) (node (lf 12819292335) (lf 6862972507520915324956) (lf 12819292335) (lf 12819292335)) (node (lf 14967070931) (lf 10805583898) (lf 14967070931) (lf 14967070931)) (node (lf 9372076526007534436538) (lf 1107967979624251404) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12215238823) (lf 1144014369366499382) (lf 12215238823) (lf 12215238823)) (node (lf 57729259970569) (lf 7379535385880762466334) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 130852689133582) (lf 2105565) (lf 2105565)) (node (lf 3383707) (lf 127550328356878) (lf 3383707) (lf 3383707))) (node (node (lf 3288702993) (lf 7527172381168909221904) (lf 3288702993) (lf 3288702993)) (node (lf 16040730831) (lf 9298275998224501112872) (lf 16040730831) (lf 16040730831)) (node (lf 1648386740367253550) (lf 1157562554328760358) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3506477) (lf 7305658333195195957270) (lf 3506477) (lf 3506477)))) (node (node (node (lf 44531361898509) (lf 3375473) (lf 9224317882944665042980) (lf 44531361898509)) (node (lf 1531963) (lf 9297996766251510611992) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 8855419042361449857082) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 891787497707880456) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120958896832669) (lf 774704902311346204) (lf 8781596043866528170054) (lf 120958896832669)) (node (lf 96718788214909369626001440) (lf 8043618171436002656284) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 1157554855733985288) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131196) (lf 1062939679260966924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128105521160359) (lf 963883575726948419) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 7600977379558972555294) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 1098966829831716886) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211543) (lf 1044926379994693646) (lf 3211543) (lf 3211543))) (node (node (lf 16308953269) (lf 6346391613663047041048) (lf 16308953269) (lf 16308953269)) (node (lf 7583965201) (lf 9371864818334892130348) (lf 7583965201) (lf 7583965201)) (node (lf 1144045712696787118) (lf 945864778902454305) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3547567) (lf 8781713111068560949270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 14295670937) (lf 3408249) (lf 8560172046994641551398) (lf 14295670937)) (node (lf 8389107771) (lf 9150548914451132366872) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061472918) (lf 9298239987019668127816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 9076545756577952743432) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122058542678175) (lf 981871586225709086) (lf 8781713144053909782610) (lf 122058542678175)) (node (lf 9445588753034933305504) (lf 9372026939125384740892) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 141298250317836) (lf 6376054815) (lf 6376054815)) (node (lf 140204578824415) (lf 1062957271447273484) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1417261) (lf 1144046255204073539) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 9298275992726942973982) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 130852689133594) (lf 16846282987) (lf 16846282987)) (node (lf 3391773) (lf 1071965570347876366) (lf 3391773) (lf 3391773))) (node (node (lf 1548469) (lf 6420223625954293252120) (lf 1548469) (lf 1548469)) (node (lf 1522266157846519874) (lf 9371783754641110941742) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445818463007429755056) (lf 1157560358258262098) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3391821) (lf 1098969576328445978) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p34568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7c8ce91d98fa6475645388a4a3a7001c38587150e2e1c644fd89f913ee0a1430c824303ee1f1439a87d505be0aa415780c7012e1dd48e8c88d0ebd472e38587150e2e1c644fd89f913ee0acc8bfc28504862d7630c8cfe81f3004400380090216018c03080150026005c071867b1666023408680f901f60b0416282c923960a8428b8b5516ae1c340f889d916ba27fc0278a0a94c7289c0278a6296bb0b940088203027e05a2581c6450c9229fa0f8c27904720b7c58181f096b7226c3e24b579472013c53c4b559446013c52449d99442013c51f49d393a6013c4ec4b33811a04448d884830a6614ec25284a90956127c07d8b5716aa2d6c54c807b1666186c121844f09a62d74820c29f01bd33fe0fb82df16071f1444d87d4889f1c4420f88170e6a20b443f852f089e19f233dc0e3011a004c00a8061021600140038b030d1a19ec11b82e305d6473c67f89dd04a609344f189e50a4a09d48e34cff85d60b8c12c91d504ea2c2a58dc4a70d112c5e066880f0eef21dc3bb467b8022004c04691d101c6005c00380050012042c0318015160619ec4f489dd162e0b948f4820302e615b4101868d019e021458d89f704da279c15b82bd03c227944fd86670c8a410a58dc2e905ca0b8421c843b19fe1b8414589f8962f004400991d1019e020c58d828d162d2c6e3468275162f09b44f3467b8d1a033c04691b1090614ec2a284a5095212ac24f91d301122c345ab8b5516b60b8417284d50e22080c0b98555063a2c5c30a841f102e1cd4416887f0a5e113c33d4b178dc2410430b8b5c9607038c046801700260054030810b001200140038b1b05c6473c06791d905ee0bcc17580cf04aa096412e8b0d162a2c1c141808922fe048c5818ed708720c5c21d8b0f1dc6136430c80db162e1e0c37287390b0a1ef40c4517f8252063a67fc439062e10ec4f584d901b61e0c39c88010736161437289f90b0e27d41f7856b0bfd2c6e0088007000a00240858063002a004c00b917f011a474467f80cf01c62c6c04182031dce479c76a51e9819e020a8f3c273044e468630881ea9637033c04691b10906129425484ab093e02245868b5716aa2d6c26a871123ce2c6c14391a0a3cf048418e8ed699ff038c67f4edf8ada1a2a67fc0cf23a627744f491e70106277c042820303fe33fc67e8ed71dce0bfc18b81d913d627d42c58edf0af616b28f3c08323cb074414a812119fe33f417f51e383a20a54090818ea3a7033c04691b123a6120c25284a90956127c58d8b5716aa2d6c14384d50e22468606d877f0f021cd439b882d1032468420d4525850614928f0cda71b520bfa8efc1112362151417f51dd81b607dc3c088830f8d476e3048552a3a3043407c91cb018647428ecc9dd23af094c04151d584fa08dc12a8259049e2c1c5848525854614940f851d3822246c42a284a509520224586829503a20bfa8e8c2e701f60b14299850d0a2e46c4518804f14e1473e08680f8a39b15ec2a951cb85ce03ec15d82c50a66145c8d891c994b2013c51251c7961609644f351c58f0a0b7c39d87daa38713ac3724bad942e46cc5d651c18412055409451b9810646e404451bf964a46cc4f051bd8ef2216c3d951bb840607a28dcc4a5236146de1018082a36b15fc8b051b3822212a405e51b1822202f28d7c2b904e946b608682bb01f146ae02c91a9a3461fba8d3c28b2335469602c879d234721dc3a651a1888e110c297519f8afe154a37dc70d0a021bea8cec70d0df5466e38784db05be036c3ea919991361dfa8cbc7130bd2465616f886510ce1f628c9c70f0e2616428c8c42f0819463e407918d90ee223a8c5c60d0aa54626453881e900b229c40251878b2246163d6884d911621328c1d14702f14606106812aa2ff00540ce800122df1e6c098483b9076153a292c7c50f8e1cd439b87d50f020b7c29280daa2731e7c3b1c85b0ec5326638d87170e2a32742db8c9898231c5c89c8c10902b12d48b747f190521fc2392c72500051cce3d183ff0e6620528bec19d02f945ee39987b6a2f31ed4397c0030e5b1cbc39651778e661e8a8bac7330fe51d2e446874aa2e71fc441487a0a2df0c148b751718e361c542eb516f88920cac1ff916d8fda2234406516b8c221ad238fc3150fc21c7c38ec71d000545a6007811ea2cf002c08f47b18f62046c3938792a2cb0c1420b91548f2f1ccc3cb5163a23a05da8b0c6110aa5457e38d871722ad0ff618283fca2bb45343d65131800644c408f48139052204a8adc85b102145661a8856e907f20fc182854e8f37153c3cd888d1075455e1d185a8a2ab0ff4395c8110e56453a8a9c1a3026945463078552a29f20fc2a7514d91161e3a8a5c8770e494526217831ea2771c6438b82050c7144e638d8717227644e28a3c7af0e461e6c09851458e461e6c8a1c1eb041e04d28a0c88b0fc144fe38c871508d6199289ec20f03d544ee38d87170b16163460f51399792161c5e3513782fe44d6101812aa267081c31c51318f1e222c38e4d9d83063672897c54f065644b641d912b911a1fb2894c54f223605f2893c8770f6144963939123907a153a890c665045e11e288fc58b0b1a32a288ec54f22371ec488cc8771079445e3d79115911a1e6a889c19f02f944460cf8e0687f30c141fc510f87b607142ad85e8a21b0bec17b813702d5) (ReplayFast.packedGroup 6 0x19ec13c8c3b0c3633fa3e7cc35012a31323dfcc25012a30b23afc10b0f7e30146038bf3181a186c1218711089e03e42688c0906ea300216bc0cf16650aae06a80c7002e004c00a8061021600143e7823705560b5c5038b0d1562095412e80ef171248045d542d7846e094c12c825b147a27a44eb920314c90aae3e782f305c608dc06a80c700260054030810b000a475c15589dd13a2012c077804d13fe282c5c282d705062804125875e970b0f8c17b82f30e1a1c443898a19142a284c2ea8b838ace17f2155c23704aa093c12e82ab05e60b8c3af4b0585d60b8c13a8aad8c22079a155c10b0556012c0778b83155a48045c242ab951a2c1c58a8b09160a0a0c38882ab05ad480e077920185061c4416b49e1809e01344f051d78f9e09648eb51ff85720bfa8fec6030aa547ee0e48194a3f3080c09451f3862e0daa8f8c5090a992d5e5ab8a2aa3b30f8c2848b550a9a0dd48e7c4a1063d4726283854c8bff1c6c1f785fea237341468382fe98731c6c2ff4b57809e01348df4b5589ba137c18f4a57858e0ae415f8a56945727b40258a2a96a71f5416f4b258a9e446c0bc4a698b02175a511c2031fd1285e2f185c0940b025452447cf8f9e031c00280070106080c76149d393ca012c51147cf818e02340048007002246c425284a90d4a080c04447bf8f7e013c0268b248f7f2d4c0258c028d4b0c747f440d5811a1efc06a45258dee09be8ec82de81f704840b940d581aa30e4170810d239e14c406f40d598720b2416282c105760ba415086a5021a031c00b8013002a0184085800501f6281c4e88a19140a280c4ff870d04fa013c06a8a0b0efa1dfc28b83e30e7e1cd43e787d505be08f450a826f094e1a54348854d1422138450b40fb98721a9408680c7011a005c0098061000a004429289d30a2e03ea4e9c2c9058a0b0415d82e905ca0a844e94a6389ba02124e9c10b16aa298c5ab91c913a61c3413e80d50efe1cd43ea82df047a29a42b68173094e083476f4a6994ea013c51a452598720b1416082bb0d4a004c0308005000e149428b91ce94af295c53451cf811a471608680fa98f30f2c4ecc5810bb114960858b552392274c4ec82390a4930e604691ce985708d4588c60d03d1189e2b68edf0d12189c3364a898e1a1c445444b0f8e7a20da52bc70d148b291451e86a114ad1a9604680110d4a1efe17191ce8ebf04f40d547238e6e2202354c52f0efe226c41646a5821a02348d8853301f519ee63c8c2b18721c440f840f9899203e216bd1c501a9085626384e309d227cc4f780f989e647e2063c10b00c6018400a801301c619ec07c808d05c6473c10a89dd04b627dc003825313c609344f287110d42031c3ba87230ebe026424491c7139e0bdc175823705ae078430a861b0c3227bc4fc84e90dc21a940f346a1854607c216bc10b00c6018400a801301c619ec07c808d05c6473c10a89dd04a6278c4e782f505d60a143df421585d608dc004800704aa0964127825d151a2c245838b1500fa2c4430d848f03c209e406383970eea2c3c39184d10ebe113c04c41e18e2207dc3e287350faa21fc16f82150cf903e616b81e105d20b9417080e30026004400380050012042c0318061002a005c33d8b3301f2273c08789e913ba02044f786a913be47c44f586a105121efe4fc84ef01bd1a8626886a113ea0fbc2b585ff0b0a1efa8f8c0e300260044004810b00c6005c33d8b3301f2273c0f082e1072d1aa60408121072e0c7c76b4397821e1aa216bc0110012042c0318013002e038c33d8b3301f2278c0f082e101c6004c00880050012042c0318061002e19ec59980f9139e043c8f889ef01be131c27184ed09de27cc4f589f905ae1c3c30e91f30d261b4c44f873910020e5a8fcc48507ee14bc20d91f7905a47d644d8816a3e70a844f380c7056e0af43ba89e513f61c8c11c870d0ebe0b7c04c87db090a13f4419c73b106614ba8f6c2b923da279a16bc4d103c203e400880050012042c0318013002e038c33d8b3305ae09e44f380c7057a1dd44fd87230ebe026424284fd0a5e20b439a87ff072d47c60f082e101c6004c00880090216018c00b867b166603e44e791ef821e13a406f51ed85420afc16389e513f647ae38681f08f7b0a2440141e181c6004c0088007000a0024085806300c2005400b867b166603e44e787bd052e043c4ee808113de47944ef87bb05fe07644fa81e10d4227ac354c4ed01bd1a86268858b0f7d07860088013002e023400a89dd139e0a5c08782ff039646fc0ec89f5000e001404091e513be27bc13d828913ce031c4fc877509de1c8c3af8099087e081c10181e10dca1b84205857b0d521a844f989fb07ee16dc2ec90588f771c5c38c871b13f227dc4fa84d30512185c2478589083e062440c88830f751ef607180130022001c00280090216018c0308015002e19ec59980f913c627a44ee89cf0f7a09dc176829b053e277c4fc880313d647ac18b89ef025618740b98ee30ada18fa8f5c12b1dad474e241849b094e12844f889f713de090c30d84d3089d200e26b858d0f7f06241cd87bf106a200a3dec10b00c2004c071867b0022001c002800900c6005400b8b3301f2278c8e989cf021e277417f81d103b2277c4fa82810e26037c26384e909da13bc4f789eb13f218742c681890dae1ef4433889ea3d3)) (q (ReplayFast.packedGroup 6 0x73c09189fd14260a043138a150486190c24481888c4f3fa4217843b1fda1a2c22583511fd508e6503827705360a7c09189fd175a200c50483171fd10856046810b236246cc03d807d090612ac24f8b0d17122e945d58ba7009a186c388824301f22e8c2278ba909a20dd45d041f185560354063801700260184031810b0012001c00881f1042a27a402580ef144e08e404082030d4908e60e5810f147a295c11c82ff0e161c5c38c8a6722fe299211cca5703960a4414f8a670e1e2ccc52242158022001c002800900c60184009801701aa0aac0f880c7011a085414b82390542013407880ef02161ee44e8862693af123c4eb49d18a7e28ca452ca4b012a29ea313c1cb052e043c04682ff058e0ae415f86271512277c2e98a7914b2292453a8645047a0204536848f14a629c427185070a9a0fa41f78a6b14e61344297882b105a20bc39f87350e6e22943ff8881233a27441cd49df852e043c0e582ff058e023415c82bf0c4e2a2450283e30df602043af8a4d14fe2a0452d8a7b14fa123c5818a528ebf025452580f9149d189e2b68edf0c66189c34486150c62174c3208a7714f22964536870f0ebd1ee6078804b011a042c5ab8727145e020451684850f721c2c38b8719146e28d44ebc61709a61eee29791f7083d1ee61f186fb146203e43878711146e28d43188ede84730a5c08587bb04720a8629d84068473275c4f282a113da174c4f8823913ee191c51087b913e10a864eb89e503960a8438587150e2e1c6438d89fb13f227dc4fa8501055e08f432285b5233a229439f87d310be0b7c2f482890aaa03ec4ef42a193ae27940e58297021e0bfc15082c7057227ec4f385011472291c4fb8645010227bc24789eb14a627cc27191c894a71c342648695144b14bc51286f6948f1c342b68edf0c661a2430a863113de19044fc875f84fe1a44269875e94730a5c08781cb05fe0b1c4fd870d13e202044f780f913e6138c519c297080d27ae280870d07d20fbc4f589f509a216d4297919d144b475441547bb82162d5c3dd849b094e12844f889f713de1c4407c838313e51eee1f1872713e228944fb8711010227bc07c89f30df60ba43dd91e513bd28961f187191dbe18cc37d863113de27cc4fc870f01f1288638a866b1b111ee64fb871107c61bec4f980f9010227ba37dc10f147108e61f1810f0e3215b476f86270c660dcc28a831f09da153210ac011000e0014004806300c2004c00b80d5055607c4063810b042a03bc078804d0df61ee424185450936129c2508a21140a275c0e5810f144a293453f8a7b04721c4430d86a103c2296c13b91fe944b02545288a4b0e22090c30d80f9089e293c2688a1b86ea291a502ca6f13ae28123dcc1cb011a289450d83e30f72174c4eb810f1466293453f87110d42296c14882b905fe1c543358a810c8a3622519c09514a228cc529871514aa19ac3218d8894a7043c17f82c70572295452186430a4a293c51cc4e323e128ce121871104ee0a7c16f8a530faa186439a8a298f8a07da50dc1cb021e275c524823914522ac453a87110d42296414882ff0e2e286c53b4a29858e0ae453c91eb14b128960468a3f0ba6288652080951476275e15f8bf28ba70f8c287832d08f211fc1e5860b0ba6154a3dcc1cb0e3215b476f8ab10f9e1a2430082c7057e19b237dc04b011a042c5ab8a210df6120c24d84a7094228bc51a8a2d0e22090c30d80f9089e28c4268837514511bee1f1804b01e203bc08586fb146a1c441218727145e02544e989d70f721c5c51b8a1b850a2d723dcc10f0f7215324ebc4e309d228c407c8a2c8f73122412187110a1214545188a390c86149451289d703a2076450d8a330502062616f87d30faa1f5c39f87350e6e22943dc8881233a06244e8c5e30cfd149612187110a491c9e1f1850f065a1f3c1e587150e36276237dc3e3009603c4077810f02161c642b68edf0f9e1a241b98615145e190404a91d913a628c432c8a390e1a03e4516862f13a228da10ac011000e002403180610026005c06a82ab03e2031c08589e3042a066c0e591ed17e6279437d8ab113ed1bee155810f01aa004c030810b000e1c4412186a10df6279c02c82910e9a0bfc39387170ec227e404c82850c3212240f04bf383962cce09b81aa8df7090c388810f0d42279c14882ff0e2a1c5c38d89fb13f227d41578645050a16d413786fa9563043c38c856d05fe05cc14d812a842b02340858b57042a46fa4e8c285099a1a3c3afc6f70da622944538896842b278c08782150a76474c82089f885af13441cb89ea842b043c4f191cb05ae27dc38883e30f9e27c43af89d1042a15324e8c2430e2213c4284851513e627ec32182b313a2275c4f3852584f21a5429249d7821e0a4415b82fe93a30acc121871103a207644ef89f5050216dc8f447cf87c6043c287832d0a9a0dac27487bf89da0c7a3afc9e3021e472c16b89f70e22279435089e704860f8c4f884890cf627bc30d844f01f2131c8f889f28cf70a448f74407821e037a16bc3e3094e15b476f837306e21a2421d832d0c0247644f789f1080e27cc1fb8d7301f107c6046810b236246cc03d807d090612ac24f82d7009603bc3af81cb0cf61f3c3df81f10472090c61d47cf857e04dc61541f18f7e1f3c0f8871118fa025461d467b85220ae48ef41f183e2) (ReplayFast.packedGroup 6 0x1c5c625870b19be38141b2877307ae218c39b88810f461bec6208617091e1a0237dc7150e3231240f98cdf0f4638141ae83650e36311c3b983d710c61cdc3d28dcf1bd20cdc49f84110df6122424b8a5500562e640a8800f06520c4c8a087ea8f47091c1248b990056295237dc1f319be38141b287150e36311c3b983d710c61cdc440876d19861c64624871718961c2c340867f0c321bec61380b50f450f5e0f987150e36311c38585490a7e17ac1eb87c7875630fa3b9c1c5038e2e6401489b48df7023432081f30e2a151429b8e0506ba37a423f84511885149e0f987150e36311c38b8c4b062e30fc2c38cdf06ca3812268c68d04e907ce0f984d10b0a1c5438c8c490e36311c38b8c4b0e16151429f85370b521bec3e385210a4e12242478493092e310c6208c3d14aa0c5c21e861500fa01fc56986390516180436b847b113202e439a877310c226d40e385ea8f8f1bec38d871709a216a438a87191892312c2a2853f0f8e185430b8c41074610f23e3c1f30b0a1c5438c8c490e36311c38b8c4b0e16152417e82fb0f8e2b4c26d828b0f7e1b5c16c8247049222645cc8a550e6a21842f583db07be30f44da802b00f11f1e38d81f30b0a1c5438c8c49188e1c2c3e3868110fe220444387350e6e1cec44c88630ee21f8452a8109016e00443b989b51007071c1ef85ea8fc31c5c38a8c4b0e1601f403d8c41184e134c3e7c2850dad1f1e124824314aa01ec61347bf8516136c34086d710fe1ee644d88988f4701fc52a47738a920bf417d80788ebf1c6438d85708e4f20a43f346fb89a21a863098552883b18142a941f383e61c5438d8c470e3231242ac8b9909a2184c0f3871b0e2e478c2d541f38e2a1c6c62387191892155c61e85591732155426885850e2e312c38582fb05ee10742d585a90d420c5c620861709a61aa40b981150242309c142824303e61b5c3e3888311391aa638a871918921c6c6238557187a15645cc802b23c6021a350c7150e36311c38c8c490aae30f42ac8b990aaa15242a2853f05e210f41b9802b072e0212316c73d0ee5107638d84d10b0a1c5c2d4838b0d42154c38a871918921c6c6238557187a15645cc85490aaa15141b9802b14aa125c1248029136a042c00886150e2e312c385853f05fa0bc420e862d184e0a1405b876b0e6a226436b84db0d4b037c569441d8e2a1c64624849704921c6c62383df038e042c30a85570e2e312c49f870b1882134c05b876b0eda1dc439a87370e76205c3ab882f110e107c20e806f0a5e19f40068311088a193c3f0888b10e11a8638d871709a2455a313c0c30d263632268c5510af613422e9c3110a4b153c3f0888b1071134617882e904ea07aa227cd130302366216bc53f05fa0bc406f42ab8c0e44ea150c3ff0513000c408885b0e510a06893880e84731e6c09a42378f4645d4194421588da0cd20f8c4e301bd078615d80fe831315a43454123824609fc13d8aba82472ad41448ae481f30fa48f940d58d52036a063c5370e2a31e200bc2e90a6e03fa00ac01700260054030806302160024003801101aa0aac063823705ee048c0c489dd140e012c02689ff14162e140f08a0d0c4e120c24d84a7141e285404a80f9140628441258a010c361a920f0c3e305ee043c27484a10a9a143c507809514060bcc171821f03550626091810b04a6093412d8189047203bc078804d03c229943888b051489078612d824d04a608dc04681f105420b5c22788a5149a290453f848f0c3607841408a1f05e60bac1718214889f126c2e942d784b6093412982f305d60b8c11b8a3f149229d4536848f0c360784140821514390a8621f8095114a292451d8a51091e186c227871109a2286c3af41f184b60934129808d09420a8416b85d3149a290453f87110d4207c452d42d784b609341298a3f149229d438886a103e22962150c4a109d2096c126825305ee043c04a8a49147629441f186fb0a9a293c28a8a550c8614940f88a428473096c12682530216278c4f289f70e221a840f891c6842b06ac0aa818e83e309341298b048313093409189e113a628ac0c4804b012a289c517849b0e4d062609189e11456096c12982f705d608dc08589e913c627dc388818913de123c30d81f1093627c416b844e83e30f8c3e786fb13e203e44f9418989d20bac20341238216095412c824f04ba048c078804d03122e245c78bab0e221a845828b9a83130974127825904aa0bdc11b84a900fa06241f186fb03e208e45c68bb9176a2edc388848f0c3613243dd41f1812a2e545c38b93172e1324247861b089d06265d98b8b17221c443508b051739048e12e824f04b209545838b09162a1c443508b05238d031e15580d5018e023400b8013002a0184031810b00120014003801103e208544ee8a07009603bc078804d13fe282c09181890e161c5c38c8bad142a02044eb8a0c83130a5c0c480810542189a091c08d1402048c38587170e322eb48bf8a148247280450381890246283431384830936129c5078a1501f2090c30d8a110d4b113c26883751411189e50683e30df608e450880f9141d048e50384a1024506263888189142908e61f1810f0a1e0cb42a687bf06d506261f1870d0e26286450985d5039e2e0a091ca01140e0f8c087808d09d2153428a850f1432283c386809514060afc11c82ff0392))) (q (q (ReplayFast.packedGroup 6 0x220428e84890926328c6408a2f013e02845be80f3055a0b7c03a89cb14321c6c38a854505ee0b3c0e1805d177a03dc0158b7d013e46c250cc7150e361c6465a8881092632042448ca30a3a1dac5168a8704861f543c48717196e0a2c083870b19ee027c0508b7d01e60ab416f80f7038601845de802b1991220638a87190e3632d41218717196e1864385887f0d021dac5168a8711021c5c38a871b196e1c6465a8619143228be3ae8d6094331c5438d854905fa0bec05c8079139600f450c83089103155438a87190e3632d41218717196e186414584db05f60bdc67b8881017204546648173029a2ef2516c243020e125c0594a2b8e321c541168a298c1a199a513c76f0f4f219c3d349fb821227ea3ebc2df016a1f5c510c8830ed9287e3eb82de818f1c6c38a8549018e177237dc1090df528763b688830ead286e38b87150e3632dc38c8cb50c2e186464f807f18611f2645387c894331c6c38a85490a7e0bf417d82f106fa0de4655807501be005c64d89cb15fe2df402680c11a4d285605b8887142720d43b84a119416283419c8a0fa22236ca506cdaf033e37aa505cdd3033e36aa4f7c55b13dd28262bc85d6940f02848d847cf8516036a19fc6190f9d07ce19f81f31b8e0cf46e54a058e7604243b880b681f70bec17b80fa938b15644e24a038f0e20aa500c0df010927fe29787598eda220c41747398e721d623c3c8a70f0d27f62bc85d893f702dc3e380da90e7223443949f785fa005c05249e385fa005c05345258a4a0c4a144c28907f51ca63948002815302e4054433f83e60cfc4f149e59bd237dc2248e1693c31c6c38b871513c2279465b475d8e321c5c3ae49f180f2272a4f7c01d19b927ae38b87150e3232e438d8cb70a9215141b98c830aae006c66e49e98e321c5c38a8cb90c8e329a4f2c58b17e1278638d871513c1278e19d8de493c3161c2c68bee93bf10ec18f49dd846619aa4ebc3650635218e38d871902c215c23aec60722651cf639e875c86130bec184871510c61c5c649871b191a0bc40cc8bdf0b12113a4e9c1431b65271600c8cdc864b0c944dad12d0a9d220608391dc8613218c17d82f1032a0c223f5c497016d0c2618487150e363234431871719262f7c2c491811c250c2638a871919221c6c64688810aae31c42ac8bb11136271443187171926186430b8c2f190a04845ef83090fd5226e2a482fd05f600a403c488190c61c6438a8c910e2e324c38d8c8d110230bc4da89d30242226c5ef8aef0b12384c04086171909274e43182fb05e227460ca8126936b1c54440820d185d226e38a8881185e226c431871719261c6c646854905fa0bec090816717be01e418489c4914b1c6c38c81590ae1220643187190e2a324438b8c930c3222041558e1291031c5438b8c9310c61c6c64682fb05e2220244dc2f110c60bec38a871b191a1c5c6498e05110316240ca8bde90e320e42a748638e2e1c6c408c57d0b511fae0408aee8f8f1dfc44d876a8d4b1ce443243d785f60bc40c843098b1200ec68941f399b2335c19c8cdc8383219c3fc40f38e2a1c6c62383d7187a0f6c38c8c490aae1c5c62586a5179a162438581c10bd6219439c88310fb2218c39b876d0f8e07cc7098619184e1fac52a824902120c242498081016603cc56947eb86121c5438d8c470e3231241eb8c3d0aae124c0f9871718961c2c17d82f110221fac03f8c27050a090c340887f03321cd408a8a288fd70c2438a871918921c5c3f58c4a90231f1c18487150e36311c38c8c4903e61c5c6258bcd0b12384c3f5c6190fd51f1e38d871907ae15bc38a871b188e1c6462483d7187a155c0f987171896152429f8e050b0e30fc3e383aa8fd701fc61347c788760c261eb831d0e2a310429f854903e61c5438b8c4b0e36311c1eb8c3d06121f1a354c71b0e3215ba184c5870612373a1ebc7150fd630fc1eb80110a920bf417d80790d5226d23f5c7eb03e6204470985490a7e1ffc38c8717102f181c31b481183e61c5438c8c490e2e312c2a4853f0c2e31043ffc31707551fae38b871518961c6c6238589179a1a960f982fb05e206521ebc1f30e2a1c64624871b188e1c5c62585490a8a0bec17b83d70aaa15645cc86a519be0dcc0b985890b0e2f3461f8121062e309c31f861919cd1a9638a871b188e1c6462483d70ab22e6401489b50d4a1aa461f47e18e6a1ffc1cc46a98e2a1c6c62387171896161c0f982fb05e2344c01f819517991a9638a871b188e1c6462483d70ab22e6401489b503e6152429f82fd05e20eac18b87e10d522f3401d86a48fc31c5c38a8c4b0e323124620861703e61c6c62382fb05e2344c68d85890c7e1e8c5e646fb80de149e3ab87370eda02da079c08d0e2e1c54625870b0a6e0bf417484db051614bc16f80f301fa2cf21ebc1f30e2a1c6c62387171896152429f83d70b0e30fc3f086fb0a4e0eaa3f0c7150e36311c38b8c4b0b122f340f9871918920bec178824704862e6461387a38242066237dc7150e32312462087171896185c38d8c4707ae16245e681f305f60bc437d8cdd19ce18fc3b9c199024215c237dc7150e323124620848f0e2e312c30b870b0d02221439c87a70e36311c1eb8587187e16245e681f30a9214fc17d82f10ee60eac0cc8365022a38240a8863f02422e621ebc1f30e2a1c64624871b188e) (ReplayFast.packedGroup 6 0xba45008371114a1d6c0d580c694031c5438b854905f60bf40128077139a1c6465c805d1906155c3548d3919ba220602d8d0e90331c5438b8549004a1c6c38c854506d6320c2b781f2802f0bf400b40258e2e1c5438c8cb900ba004401285570ab2320c5e083d7005600a454589cd0492125c1ef86fb0e2a1c5c02e8719197200942ab8c830ab22f0401489cd005615242a2855506d20f5c008881902ae1d6c2d9878580ba0f7c38b87150e3232e454584970492042438580b70ee220d443485e705ae2c043c2803d17e2324c09083171101206602e87150e2e1c6465c80250aae320c2ac8bc10052273401585490a8a15541b482fd0a7e0bc440c8a0091030b5c04548198e2e1c5417d82f1062e324c01f818f17e1009638b87150e3232e40128881004a206438a871713e227340858011143220d43b887191972286c5e0802b0fd62a2a50dc1410ebd286638a871713e227340128819132a0f5c00887191972017438587a910d217a42d9875b025a05845e08247029d27c617e854905f601d24f7c4d513f5265638b871500ba0bf42a482fb1329206601283d700ba1c5c38a870b05fa152417d8d391bca27bc40c85e9132b0f7c03a89cc9033004438b871510ca219c40c8a8b0172286240cc76f110a33046f287170e2a1c6465c870b0a8a14dc12484970cfe02d43208451011a26521ebc05d0e2e1c540e281c7178200a44e640258e2e1c5401283d7103127be38b87150a9214dc2d983af079632723adc5490a6e0bec17489ee87af02bc17e854905f601d401740258e2e1c54641801105fa14dc17481011702009454586a913e23562012c7170e2a14dc17482fd02022e04082805d19060f6c008871b0e321c2c50c857702c2059c01289cd038e286c036875b106a21a41eb858510050f5e69587170e2a0f5c5f881831a79286e38b871505f60ba402581ab1845286638b87150a6e0ba417e8101170234e46ac8a1581c635e24f8c1050e2e1c5438c8cb9092601742ab870b0a8a14dc1248091194e11fc3208a150cfd27be1e581b3139527860d98c2293971c5c38a8c9d00ba308c2dc87170e2a327438d8c230bba013c6a049c5906a1d6a4d8c1c707be01aa4cac47f194d226e38c87150cc922664e689c5178122061238249178221fe0158a8a903302e45454817989619ac39b47d580ba1c5c38a85490a8a0bec17b817306e22f044f78c828f9f060c6b4477d89b61f3c3be86d68f8b11b405340798e361c5c03c83088f0b017438b87150b1200ec580477f86a60c6a39bc7170e2a27a439b8ca68efb228439fc8350f091cee30085528e6f024c6b144d189a22bf457380c5155513462688b510182319239ac607040e07a2330d1950bd5189e1a9803089a3030c05f8b76889f1c542278ac8891309b40bd444f8e2e1c546118c1d0c4e2ffa1c6c0c31b1903ce0798995008226c2079c03d007e2af202ec71b0e2a14fc17e82f100ba037c57f409d86a600ba03cc5b113c2344a033c107096e209c39f877d01ad017602e808d0e361c5429b82fd05d203f45be80791956030427c8cfb013a2a1c38a87190e3632d412484970e2e32dc14584db020e1c2c2a482fd05f6035c3bf87350ed620b405b852f0022019c4f8409d8e2a1c6c174853700ba023417e80fd16fa030407940798e2a1c6c03c809d150e03ce50d875d1b09027603c87150e360ba429b805d011a0bf407e8b7d0e2e32dc38c8cb50a8a14fc048808f194603cc04e838d193e1004262847b0b06198435b438d8e321c5c208838c813b1c5438d8719196a01e438b8cb701f6027464f838d8c2e205c6c240798e2a1c6c174853700ba023417e80fd16fa0bc407380bf18d20e3464f84d100f10e3638a871b05d214dc02e808d05fa03f45be80bf18d203ec04e8a8701c6286c3ae8d44813b1c5438d82e90a6e017404682fd01fa2df42a28091011e328c0798401013a11ea03cc7170e2a1c6c65b828b09b6041c38c8cb50e16152417e82fb0c2e123c3698899113a228439a87370e761dac41688190f0a14bc20f87cf071a0c241ba8c9b07a60f3c4e58c8100f2226c0138011177a2a1c12380b683ef0bc417d818f0e361c5c18485b113c2113a07dc2f105d2160c13a409d8cc2154a02ec7150e360bec178809d00ba063c5f7405d8e2e1c5438d8cb709b6041c02e87350efe1f3c2a482fd05f600ec03a89ca813b045402e87350f8a1c5c38a871b196e0a2c38c8cb5013a080c618409d8c32090c0fb4063820e036a02ec7150e36041c38c8cb50ed601745438497049202ca02ec7150e36017461880631436081c6b040638e2a1c6c2a482fd05f6018c4e580b900f1018e38a87190e3632d44408ca3091220b43c48717196e136c083870b01f60b3411e80f3013a02e45be84ff0a5e03dc031805f199103ee43f87150e3601746188719196a2204651848901f61f5438b8cb70516041c38582df143619f432380f3013a2df415381dd18d103ee38d871505b2070c0df8bbd17de1c5438c871b196a1c2c50d80b901f61a02440c7150e360174618887f0faa1c5c65b828b020e1c6465a870b0a920bf417d809f01422df4079823d055a0b7c50d80b900fe01e464f89cb091e070c0df8681177a2fbc07dc55501f501763ea87890ed61c5c38a871b196e0a2c0838719196a1c2c2a482fd05f618641218a2d150e)) (q (ReplayFast.packedGroup 6 0x941a987150e2e00a44e683d7132a004438c8cb900562a2c24b82490df60b5c385810b016e1dc441a88690bce16cc0b582e901de44344e5832d13c503be0d8813e80f701e401387170e2a0bf42a282fb05ee365c03d8a8b01de337405e817301e2274c5e0407b8e2e1c5438c8cb9092e01ea078c0270eba382438b87150e3232e417d82f7145608ac705813d0ce605cc03d887e81df1c5c38a82fd0a6e0ba405c81011ab228545c0407b81de00444ca807a81df009c38b87150e3232e402e82fd0a920bec17b807702e6226203dc7170e2a1c6465c8249004e365c6608337004a261402e870b19ba02dc1eb83530ee2372c41a800f0f5221a42f585e90b6607dc2a7812d108220e40a7882911161f9c3c783110b16046a03cc02506421c5c38a87191972017464183db0aae124c03c83490ff2219c3b786a9198201ec5458249016d01ee38a871701de30cc02e87191972320c2ab80790d52330466e83db0926009419083490fee220c417870b05fa14dc17480b900fe01ec0808d5919422c045c080f109aa14ba077c07900ba1c5c38a87191972320c2ab86a919ba009c660875d1c12365c1ed8493004a0c841a487f910ce1dbc3fd88350fb61c2c17e85490a6e0bec174824303de02dc54580b9020235645c080ef00ea0b7c0e389cc80f31c5c38a8c83004e1c6438d82fd0a920bec17b801100ee273400e8bc10ade05ca013c7170e2a1c6465c805d05fa152417d802700ee273411e807919061aa42ab824680f31164057823d004a1d7438b87150e3232e44c2871b066e08cc1a88571028201e46a28d310012008c3a287d10fd20c4c30d8203186501e638d82330e3200942b88351066e116405787170e2a08f42a482fb05fa009c03b89cd022a016c0a0875d0e2e1c5438c8cb9130a0bdc1748d071a36002401187450fa21fa418883130716186c03c91e5186508ce11987170e2a08f42a482fb05fa009c03b89cd0e3232e402e82f702e22f042ac8247910234e2119c2fd004a14dc17487ab065a03fc45287170e2a091c11e854905f60bf40138077139a1d7438c8cb900ba2e0405682330eda016c0258c23026e2f042ac8d0e8f5722940128459048e1c5438b854905f60bf40138077139a1d7438c8cb9193a0cd404f8475170201343b6cd451a7219c46a444598e2e1c54123823d0a920bec17e802700ee27340128a8b003600646418bc108b2278c19689cb026e27da22cc7150e2e152417d82fd004e01dc4e6810b048e023438c8cb9092e0924059876d11061d5c3b8883510d208f400c8bc10036320c02e83df038e009438582f705d205c42aa83510bd617a416b85b3136206cc61181a31a05091e11e87150e2e152417d82fd004e01dc4e6810b004a0c842a2853705ee0ba405e810115162e0400d801919062f04123832d193a272c0268d23011e2ccc62542478e2e1c5438c8cb9092e09243ae82f705d2329c04884ff1ac202cc3b488a7103e1164320867113d2356462588a5046908f601380250e2e1c5438c8cb905fa151417b8247017a2a2c24b82490479091e12388a50f561fae1a886a88f57091c33b846d0cee1c6c38c85710282335438b8715130a19e467589e90f0b1e6c099475b9086153a33cc60b113519de66b875d19ce1c5c38a85450a7e336c20dc43d082e3282123c75d19ce1c5c38a87191972017417d82f719ba15643388bc119d605c423a89dc847b017438a87170a920bec17e802700ee27341ef81c702161c6465c82e9015e02dc37d8771106a21a411e85550aae15644f58c8317821e142d981b1199a1c5438b87aa847b017438a87170a920bec17e802700ee27341ef81c7004a1c2c66e85eb0d520d4416b4027822a1c5c38a871919720174008841b07ae08f4014802717822a2c2ac82470faa042424b8a27016d08f620d802506a626541eb80110eba1c5c38a87191972017438582fb05d22734085875b0ab22f040158157151619dc6dc8249092e02dc37d8d450ee20b5c41a8869047a179a33bc7150e2e106c38c8cb900ba1d6c2ac8bc100562a2c0ab89cd021600941a9899507ae004438582fb05d219e433b80b70df61dc43b68835110621a43ab806d05ae179c2d981b30f57068461142d78e2e1c542a4853f0b0a0b5c1d58b01007a324a3adc7150e2e2734085841b132a0f5c00881150e3232e402e870b0eb616cc2f4886510d6219c3ef876f0f561f545e0802b151609243f547d5848e05423adc02508360d7417d82e903ee055c0d8813a83ef381c69c87170e2a0bec17481f71b65106e008802506421c5c38a87191972017438582fb05d2320c1ed855709260d243fd883510d21aa469c89f1139a00c40e381570bd236cc11ec5b303ef068c4f040c78c1644fa012c7150e2e152417d82fd004a01dc4e6871b0e321d6c3ea81f7018e15ba0fbc2fb05d21c5438b854905fa009403b89cd0a6e0f2c0d889ca818f1c6c38a87170a920bec17e802500ee27343ad87d510321c6450085710aaa0c1c02e83df038e042c65c870b0a8a14dc17885b3018e17a409b818f10ca312c5f88867047a07dc442876f103603e4650848f0cfe1a0432089e90c3611fc23b8c33011a0fd4059841b1516135403d8b0094031c5438b854905f60bf40128077139a1f5438d871905ee05a42b8475b8e2a1c5c2a482fb05fa009403b89cd0a8a) (q (ReplayFast.packedGroup 6 0x1c3c3df4847820e466a41ac49113dd20a608391a68c53124431441698e1e05a219fc711067d062638c81888ff71c6476f430d86020c3218ac30106291a0638886808cff1c4433f40d9820e036206bc10701ad1bde38686f68df31c3437c46f58e1a1bd2187c301061d0c4e180831286230c04188467d8e2219f2368c70f0da10ca6181832880df042c037406b821601aa2f5c7130bd502de08480b68167042405940b1821202c205ac10901691b4e38786d28daf1c3c36b46cf8e1e1b3a36ac70f0da9179e38985e68fa320d43fd478d906a1e32001c7d100051d9e3e887668ef720a43bd476590521d923a4c8290e911d0e41487429013219c404480190ce2002410c88310411fde44187f68f97220c3e54827914e209a422c85b10dd1de642d8778908321dc427474790ee1d1a41bc88d108d1d0644687409063222c436482f911621122a7c8410a9d14be41b852e905b20c4297482b905e14ba3edc82d0a5d1f66415852e85bf1f6c16f47318fb20b7a001c73100051c86390800287f70c141fd43ff860a0ffa07ac10501e901b6085806c86570c0c19540f7820a03da22cc3db08b10f5e38a83d6846f1c5c11b4a418e322c6a17ec71705f9106e089841a847b044c11e4a3f851e47ea4d8c10b1361200e389880281f3128407c41f1821e07c20f0c10d03c128f638b91c294771dc464c4073822601ca038c11300e101de089807680eb044c03a40fd821a03f22fec71b0bf917ee38d85fa8bf31c6c2fc45f78e3617da51cc713221d28de2be915e8dcb1c5c372468b8e321a2a384c7150e111a2638c86888d0f1c6434346858e321a1207fc10d01fd1c1e38a87068e0b1c5438247038e2a1c0a371c7170dc51b8638b86e08dbf1c5c36f46dd8e2e1b721b7c11306dd28d614d83968f4b220c3d247dd85be14bc58787dc90b317842ed478f8f1e1e623e9c7d305bd1f7e16f87df0fb906d62a7911910b106be0d782e50369009e18180268f83229c3e04a278e321c542a28537144d207e1818a35103e0caa51ac3031369207e3b882389033206441c881e94671b0c704481f8e2e1c5440f4a31a34a04d2517c0e323551d464148750945b11441954a278c1a44843334a1b86060c146f1474d90ee038c3a68058943319c43264a158c2e305a43cc85b10f1224642d88909407379470584491be92806181832b22561eba3f6c88d0fda0c9e181832693ef0c0c1808dc693e312d463249eb8dd213424f4c71b0e2e0174654869118bd278e4f087ee907b1b0c2a78699231a20f233cc71b0e2a19e24f0c87710b11e3e445878f02352776224912e911f1a6c892888e8e5b000c39687a093a7153c001872d108126ce4d9844908a235524e5c22b0159270e225889890871c6c38c8717108526ce6ff844b1ac5265634d918f07fd226e1d68814912b1dc438d871518aa16dc62c47b78f6e1a6c3e8889491330c0c195888180061fb444687208e571cac1ff487f8dd2170a432d17902f9215e4468856908732cc5dd855d18fd20e634a8693002d207e40c8c970d22325240cc7170e2a314c62c868f18ad205e5e385b517891fe62da8c188fcf0c0488e47ab979e1a445f4438d871a1dc62dd85b900b90e3638d844f0b6a2fec563869507191d7e6c0826d1c451d664d989c300a2266a3a2cdb702ae338a39bc04d009e2ca2385cc89190e16245eb46a98a9e44b41934679980631d42db8c728cef038c02c800322961d32314c107048a02da2f4c01b037e00ec37d45278c52154a22cc713038a156c2f5441b83a601d21ebc50b0e1102ee05d808686df0fcc0ed807686db0db42a1836e85fb0a7c37142d787d2137c2a642478e2617a211ec3f100e908de31a84e70dc108ce38b82570c621a1a0fbc60d081d05a614586d48203126c28783e30a9903c62bc85de81df14bc50180f681bf169c18f40db821600f426c80da817b041c143803b01b501ee3028431081901e612484970a5e1d640594027846e04ca012c10b0492125c293806c802f1c5c38a87191972017417d82f7004a009c03c80170fd634e42ab855919062f041a98172802f01e4012875d0e2e1c5438c8cb905fa152417d807b018e1db400b89cd00ee0d74354407b80f234c43ae8d450e2e1c542a2853f083634da00bc7170e2a005c5c0807919e61c5c38a82fd0a7e0bc406f8d271602030401e8cb106fa324a03cc2fd0a6e0ba407f802500f201ec1ae82fd0e2a1c5c2a482fb00ee27341748b810096308c0d587170e2a2e0403c80250a920bec17e807b06ba01dc4e6804d193a0cb417b854501de02f4056804b184604dc3af40ef8e2a1c5c2a482fb05fa009403c807b06ba01dc4e68351004e151429b82f705d22a2c077867700322f040b48a2b01e2040423d8b810e6e012c6258137184503c601382f705f6009403c807b06ba1c5438b8a8b0a920bf403b89cd06a203bc33b8019178205a429b82e9045603fc05240ef8e2e1c54545802505fa14dc17480ef08da03fc05340ef8e2a1c5c2a482fb05fa009403c807b06ba01dc4e6853705ee0ba40808b81009601346118c9d065a329c33c80910e6e33446258019046a04dc5e0407b80f2009c01287170e2a1c6465c805d05fa14dc17d82f705d201ec2ac8bc102e600a401589cd151603bc0808b81009601346118c9d221a0cb440b40ef80ba009c17d82f702e6) (ReplayFast.packedGroup 6 0x192e338864a9827038c02c4bfb83e615f45fa82fb05d206c25fac71b0e2a0f142eb46a986721aa23dbc7b702f92c9644887b283e715f40f98552942b067c0984a0b8f721f6a4fec3050473067c11c438d8b6a307a0f9c1f30e361c5c2a2853705f60bdc17885510b5216ac4fe813f02760e340c791e302ae1834309822b08f646c41998317010d0e3650a838d186a15242a2853f0a6e068462549fd942a0e344fe8a0b0e2e1c6c2a89156942b2c941c687170e3615442d483a30e321c5461080170a8a14fc30386131baa10f450a4b258c220e3438b871b0aa216a459283a31bb92c9661a860d071a1c5c38d85510b521ba41d18dd893d72fe43488c1a90332fd438d871517f62ffa3fcc00f0235113e6ff86e91c050e361c687170e3615442d483750c22183461a85ab02fe14fc17882e9080e09d422781a105d214dc07f87151a9a35244f58d26889f0c04592438d8a7e0c1c2a286070c2610f430887170e3615442d48c3505e20ba41be840704ea0e3440c8e031c4e353420b81a118250e3638d8771071a1fe42274bfb8b6a2fea642ce0f0dd2382a18ac3150e4e0c042a74c3593fa1c5c38d85510b52345c51b8dd3001a0c041c586070c2638746fc84170e3d303e338883b106e1592605c181229a292a3a2c71b0e2a1d125f2c0050e5d2f860cf8b2497971a944564a1186e20c6a507c757141b288405b4a05940a0b7a4fbc2f105d209d240bc6711bdd1f8e6f98ddd0672383a3a2c679102e2f2a33cc7710e361c545f085b717c907ce6488c870a8a152451b83690afa27f438d87170b5616a40bf838b03e61d1433c813b1422324a3a2c9f7191107ce17882fb031e05fc2a2854906d227dc3a281f30fc619e46428dd28cf31c6c38a86790ee2302c2da8c0e8fc70bec17b82f105d2332488d80090ba51d160a089f702ae1d1468b8c351a051d1600881410e321c545068dd31bd6381c3a28339001a0c443f1912b222a20dc19481330aca10fc10786470cd6387a506c157028228346d98a0f230528360ab8141141a1dc4649c9f71649324651b857d0e361c6438b85490a8a0bec178856f0b5615c41b58167031d32360c0875b0f2e292a644cdd31bd6381c68b83391909321e29b854913fa0f2a506c9f7190e28345924c8793ee1aa45088339230636aa642c00d0ba527f638d871513f9320e2ea8708990309443444c7f821620b44158739144201b416c80b698fb01d403981d700650a5e2038297010d31e630891ba98eb0a6c0ca4c7386b20ccc24e856e98e3073c2fd4c69835e06c40e5813c98b30b1407f4c55894212641974c4d8bc62e442c94c4b9a5e34c42a64c4991020c9a623c6710ac1310e19b85729883204c1ff4a598336296261fc449065530f6094829523f530ee6ac8d5705fd30d60cf916e98671b4c618c7b916a530be8bc817a985b056409e4c2b842e04ca613c43f0822102a544c17f151130960ab813a98330a540e482fe982f055c09346218d821882606cd0d1a160bfa604cd751ae20bfa603d17902f1301620b86248c4319c43104c039772076418d8c0187d630e25f9c1d50bf52fc6101816702511e7e43c879e97df1b3426687dc979b02e40174bc788920ca25e2c5fb17830f941984bbd82b204ea137c26f0df12eee10281e6977317fc0ec81d5024d2ede1f6841a8d4f1a9c31e4bb5a2f621725d9c33716f92ec6217840a975b0d9418e46b78d7a1adc16183d697571afc35a82930dc92ea62648314974f0a643724ba584a21a1a1e0c3c106aa0cc25d1c13b0ad6176a5d0cb0f0f292e761a98332973715fc8a84b99887e0ca2533c19b14cd2e5e0a38132885710ac20649ef8ce227ba5cac60f08192e4e1a8831a972321344384b8fa0fa06747b64b8d885a0c7a5c5c60f081d2e262bf91fc970f1fc4195415f82be089409e4b8587d617ea5c1c7f106512df62f1856296bb1d443da4b5786a60c7259ec2490fb92cce1a683308d770d4419846b98d76154435c4b1b8286296a58ac1a102f12c3e003872e961b067410b813496131e3416f4b07833a04d2582c80910592c0e1a8833295ff20ec2a7912b10260fec397830b06512bf64da832895df0c7418d849909ca1532573c25b15a712743434ac9866e2b1e208831c957b097c89e4abb833a05e2558c0b900652aae14c8a3c951305040934a878ce2188a446c88d0a9d2a0618d831f066e1044194916d07f529fe004872e94fb12ac0434a7b87be465a53cc69d0aa529de37f85d694eb069c0a9813a94e710e418f4a7180b6011a537c18314c929b672d80091f5529ae224844d1f59299e37385de94cb053452dc00702352966107813e932b10fc4ca48678e4a1c74893914d02f6047c12f886694af050409d4a53827e04f40cd814114a529561d6833094a71ec40bc4859833621623a3c05b000a1c943a3804694a308ac09f4a4f8c2208ac0f54a4d82f205040cd813a9497002c08d464d8ce220ec439864c94930a3c0ca4a47882e0fea522c0b90109290e41988ae93df192c2af86e70bc2175a4cac3ad0669229e338861f0b0e157a446c81307f5222e19b838b0635220e390912b065121de2ed85e10b2521be373864a90db18440f4486783da07a242dc5e7109f1a944164733860a1cca2f4c30513290e36256838c81ab041c06a410987ba17a203cc10900f11df6083877c8f7f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ffa07dc2ab002e0e341fa82f70d8603ea155c0c70c1a0e3417b853f1c3e177415585488bbb14fc06385dd0c0e38722eec5dd0a7e07cc70882f70e321c5c17882e90d8609d463545dd8a7e1d7a2a4c3050c861caa29fc2f70dd20e341fa89e91b110e3606386130a7e031c306838c8a7f005c17b81f3018e14fc6fb86c30c0e37ea29fc613018d113e3618e1c871b113c6fc4381999a2dd21bdc0c115c9031e06381778b02154a07dc1f31afa0bdc38a853f0a6e37dc26289f0818f07cc06382f71992154c0bb81f3018e384417d82e9036203ec40c430997fa2ffc3478bf882ef0e142a940c785ee031c2a9858102ee1b0c3ae8e1c82ef05dc063855303e60bec178830903221c2c38b80fb17a10c260f982fb05e2065489a42ab896a36020bbc0c70aa616043af40c78aa60bdc063883902ee1a3c02e858906120ddc1bd81f30e2a0bec178838d05560e021c6c2f703e61c5417d82f1146622941c0c191125219e48b1437b8b6607cc17d82f105d206b40ca874482ef0bdc06388390b661c5c17d82e9070205dc0d6838d12760ddc608817f22c505de1c082f7018e20e438d871714560dec17b80170dd207cc38b82fb05e2178c64288a50322328c0bb892722390e0617b8017018e20e438d87170b6e0dee4fb8c66818f16cc17b871b0e321c5c38a82fb05d2154c1bd87710cca199c515843f041e06b42a482ab018e0e341c08c1b0b6e32a21c6ca3b0719031e17b86c31b72067c09a87331bf6031c40f8dec8a9316cc17d82e90ee228ac0d687190e2a199c1078665087e0bdc2a9837b03e60bc40c885490e8a060c6c7819f026a0e3436186910e6617723b8c2f70aa60dec37481f305f60bc43b88191194615243f186c30eba38923f1c71717da2f8a3b8c2f706f61ba438d8717055638943618771070e32a23b8c5b30e2e0bec17485e30b6e16d464288a5035a30541c08c1a86f716cc0f9871505f60bc4174805d002e0c242c4837706f6325c5f587710322307415581ad114a28ca2eec55305e20bec0f981910e321c5c2a485dd0e1620640ee863919863682385c5811b3917762a985810e321c5c3a28df91c3a18dc31c840103ba2f3a2a4c37707021c2a17bc71b0e321fac6f983030eb6153c3cb91770fe21f8c17b8e0f0ae215bc1b28141066e33bc19383ad0a9236fc4528da91926296a2a4c71b0e2a04c40cf819b0bb90bde3f187eb1be60c0c0f98e1b107620dc2a787f12246210417d82f705e20ba44ec831b066e229c8f0854913a2178c711858122e20eb419349d18ac62a242c9454985f60bdc17882e9114e47843f58df3060607cc3f189d906360cdc41d88370a92158c0a089d08a930bec17b82f105d2229c8f089d90fc615543f58df3060607cc70d875d1c4e0c6c18f84110a9215141b8914f108a1c6c38a85e30b0e388c312858103da17640948157146d229e4ec87e30fd637cc18181f31c361d74713875b0f2e0c6c18f8411066e20ec41b914f108a0bec17881150306064421789fd114e289c71549fd8e361c5c6458bd917ba156430c811893b31fac6f9830303e6386c3ad917b0e361c541c58d21030a05e4626819b13b2388a3f1c1f31c361fac6f983030eba389c2a787270eb61e5c38d87170a92151429f8ddd1452383c1b487e313fa380c21e8417061a31ec2c38c769453377438d87190a9215142b8856f02820dac0b38da919261fe24fecddd0fd637cc181875d1c4e20ec41b854f0fe20ce40f98e1b0e321c5430985530b02388c2f1855f0ce22e6471547eb83e6386c38d871913fa383c2b787eb06ba0cdc6ee8cef060200242a7872706220e4469049fd99b616047118a550eba389c3388e2b018e28ac5148e031b7e083c4fe4a5583e6386c66d85811c46178c38d871912f6295266dc1f31c362fd471185e30aa6181c30686131c4e38ac7018671060a2956891883b13c220dc2af833714aa285c0d08d4c99b3184c2074c8b8e361c646454c9d830a05e2512c505056a28925f4c2b50df12f9e41d883716f92c7e5768b61017e314258cca8f163e030c58c4bd78e7e035a184cc9d06111c2e38d87170e162f5c5f4858717cd1c2e0bf871b0e2e447c3854cd7828e04c266ac26d02f9328e0f98ca299a345ec0bd4ccd98c602fc57d4cc984da35f2645cbdb19151c2e38d87170e15323e11580a497b71c6438b8c8f0b122f6a661c1f30306384a660c00f062132d6391882a97db1c6c38b80170b6a2fb20dac1b510fd329e20b83129947385c0c18da499430eb450b438d802e1c6c38b838d1829327e4208592907f456c41f4c9d80ba161c00b4a3380ba005c2f18a328f371e6c8a94c9b8dd217a2632c44d0e5527a618287150a7e14dc17882e90d1a12d413684c504ea31944f485b722512d765ae805881272d1c59b809313cd22563478b508f9f07cc649826d0f9e35f240cc8951031326636687dc9763184c5d849e583e6289c4f24b9997321992192c643064917762ee8e2294531c6438a8a28992707cc17d82f705e20ba470d818323c1324632086f6902f205c6f64c8982ae00ca5c8cb910b29321e4188870977f05140984843866e1c6438b88430ab6155c5df4c4b8fde0c9a61ac57b22c130862bc8552983f1c6438b8bfb995a1a446304bcb9796179a51bc2fb05d206aa0f9ca3717f615f40f9819b0e361c5c2d5817f1925) (ReplayFast.packedGroup 6 0x136c145810d1692141415a811114ba044c4dc870d0206152c17c848505be1f7c4588889233a19046958c5f187215541928c610ace313c1ee84950fb90c960878adf0a820bbc34686e318c6136c0868b490a0a044452e81131372251438681030c86125c62e88330d020f741e986c3189e0c94629832d1bcd34ae08187df10d6044452e81131372151c17a83df143a1f742aa84970d123182242c10d1692141415a811114ba044c4dc870d0a8e0bd40818245047609241208b9f186e31846148d2718be0f7c695868919d6190432d8c5b233a31742428a429a5715542b68247189e21a424a88329a4f152c17c85691871348e2a082ef0d1a1b8c086810f09a2344c687854b05f216cc2fd8c5f0b6e0c24690c2f905ce06c268dc06d0e721cc268bc08f04762c2407b4d13821a043c34a86910701343e086810f0d1e0dee1bd8b4e9a1b18348cf4d07845a340e30681ea99ff2f4c07d47778302046a064c77701912bf6181833915f933ee083810b008533de0d085c099e7123c30b867c99df1c145c4870899d7095c319868a886f074c03b4433886610dc07d4ce786660f8c19a4ce382f6457408f4cdf853a07240c74cdd8c12336e2bd86be96bb2d740be4b1797ea12d458b4cc98af6180c36c86bc99870f942fe49f789be0c741f489f6994b0814303863c9757160c5d547fb856e04ac3fd812887fb0ff48c786989947139c275831e9937448c4f08a16992f0c148aa4c9386a215ca647c1871495322e2268c9a99131bf42eb4c85840a04a2641c113022200ba63dc6070aa531de21f80a6989b45cc19347c5821a04443e24c338d862e421c6c0b31442287a165c2cb059a0e340314c1f85161b4a60cc60703cd3056208808a98231ac43834bff87ce28da125c253049604f25fec551052a0a642d74bf5896a0ffa0cbc35d0661064e0c982ed032d2fb6019802d09360fc407d4beb875e0ce41934a1d838e0f7c12344818492125c05a8a1d00d911f6240853308f92f8e24d847697bb012c15880f697b7092433e45198a3203f2160c613058207ac15dd1ad057603fc2348bda8583184c16080a301fe2f6e286840e97b312d41fe4bd3894212641994bd1831a062c0634bc185861444331870897330a6411b4b95865a27a418d84e5063917fe2ff8bc1187118fe198833509360dca06fc0df0c7d08c6118813e9717112c1fd4a8982ae305c6128a75025206a4544801695df0fac6384ab7827a0afc125801695132a24127813c951300b411e8c8894b71b7c372853109c21c2435f4a558592146407f4a3b89c21b8a51bc1cd00e928ce28586b30e0928ae163884294531ae435f86030dc9289e28a8a1b85861c12501c5d70bbe27f60e78c3893ef141c07d89f18936126418e49e98202143c18e849901f52796198833505af141c16b49dd8bc6164a4ecc51318b1274650586d2808b0e2c02249b38256094c09349a9893211fa4cac05b0041263e1f785fc914f055c452c127052a04a2431c5150e0d210e28a8c829073130c5c5481f82c204ea16bc49b05ad206664086550aa5205e1d0834f01f51fee12687ea81470b04051851301f91fae0e8828f018d1f3e08981110f9d1f8e0868111191d1f3e0ab802c8f8f043c08891b68ee3460421e476d82260444016475f8c26102a2d5c5ab0b5a0a6427586e08ebb0f942e681cf0bf91d161f585fc86c710bc18f831d081610341b1850705ad1cae28991c48e371acc0f54719a22a44ac194864702651c5e5d2865523991c5624e86888a571484294852b0d220aa4619470b88de182c205467984b61fea332c4db0f72466436a826d01b1090e12186190cf9177628882c30cc61c122e3c29d0b4e1b8a2a6c54d007a01044d4454d956e00fc4c745498b32171c2fd45458bf614fe37185378afe113e8fe86e4871b1f1c05941e18a26078217fc62b0532154c2bf86e285f7130c5ca42f78bda176a178c74b23a201644ca809a802f005c60c42e9802e2bba16bc01705ad040600b810083e7005c8ec40fb802e1532063c2ff002f005c02ec58322c1005e0f980c70aa21c6c38a805d0bb228dc00b88a50f9e03ea0f9c0c70aa21c6c38a805d0bb2066c0bc912717ea184c50d9122802f031c2a8805d17ea184c50d860d0c0e45c41d680171bda37ec4ee8e24802f031c2a8805d17ea184c50d860d0c0e07cc17b80fb1072097c38d87150bb2066c8b887190e2e1b0c00b883b224644ac89382e905e2205c6598c1f02f2162c1ba817f17b50bc6063855100ba2fd43098a1b05ee07cc41d912b05d21d2c36185370a8a183423b86070e321c5c178876d1a9234dc2248ca485e314dc06386130a8a154402e8bf50c1a11dc38d87150bb228dc0cd9171075a0164193832b01c2210c4d9813701590ba6063860d0c2601742a89171075a2fd46f28a03065507ce063855100ba45c41d68bf503e637a4181861313ca44ba07dc0c70aa21c6c38a805d0bb2066c07d91288557449c0be40fb818e154402e8bf50c26286a02ec0c70c0e0bc4174827505ee0aac00b82fb00ba0e3418281f30e361c6407d8e130b1228cc2b8814122461d6c893879702f2067c6dc88a510c6368452d8ce681f70bdc155801705f603ec0f986c319910bee0f9844f1c2103ee155801700ba0bdc0f9871505f60bc417480fb1c2616245198bd3032222940d68db9033e)) (q (ReplayFast.packedGroup 6 0x150416f873f01b62c7c3e08b6b061e0c5c6ed85830aa647f4307843c8f83043c0888c148773112c1ff4095821e0bbc2a08111012a2bec37283b90d9318c4317808a8cff00640e18a0487731504177810f012a2bec372810d15460a9c442854b05f22be41248497077230e457b867f0d9209ec13c8ab9159a08140cc46c9821e044c4c983df038e125c12487110c2a14e408182e70fbe1f4c16f888910d61e1c3e089c50d022f6c2ab85590c822bac38485b30bce1b2408781131326043455185470a96140c27f80eb15e22bd4036832d0ee700441b846c9821e23ac3ad853905ce190438485b3021e044c4c981c7021a2a8c8bb917b0d922b140bc8843030a2bc402689b08d932f740258c2b034919fe087809515f6150417786e30dca180c2c186be8773043c57c87110a820bbc37186e50c2a043455182a70226264c081854b05f215545c486810bf6222457b81c70fbe09ec13c8ab90ee62b32192c53905ce1a7c39d8cee812b04340878aa3054e044c4c988850a961b0413f809515f2092424b83250d721b242aa83b9037e06ec0e38ab9158a2bdc2e58bf287731b0435c849704921c3c087811313260434551853902060b9c3ef8889101621ac33f86410e1216cc63f919715ee17245788503009a0ee2364c6c10492125c19286b90e1e043c08989930a72040c2a582f905ce30e457b81c707be1f7c16f888914261b2433f91970c8216cc38446c991461b0403486c90da219c470a88218c121f262c186bc8d93043c17c854b18722bdc2ab8aeb0226264c1ef849704921c3c0868aa30206161c58f86c90a5e1bd607380b28d93043c2a5854109a61ffc57943258e1e043c0898993021a2a8c03485390206152c17c82e71c320c9438284d10a0a1b242aa8c3915ee071c2f1826e8d9304340878aa30a0a1c3c089899302061b2457b81c707be1f7c3ee88890d961a02364c10d021e2a8c282870f0226264c081854b05f217ec2d986f9115622bc45887230fbe1a040dd86cb158a20cc2e683d315e10c96387810f0226264c034810d0206152c32083250aaa19fc43e888923aa1f7c0df81bb038e2ae45628af717e6172c2d986f509a10c9632080691c321c3c08781131326151c08681030a96150417c8c391c1a2bdc2f181c70aae161c3ef8aeb163e22c444486f50cfa33cc268861515e60c5c21e81f78c1a07ac33181f6812b09fc38786c1021a043c55182a70226264c44280690a8e0bd4081854b05f2025435c84d11c320c9461c86890d16383457b86410c2a178c0e386f5115222c43dc87df0da609042698acd08af18cc579432580d2043c089899304d633b400d801915d615b4559426b82260444641856d0059087601a801919d9025636085470a720bd417380950e121c14343857f0c061af204ac27f0e1e04340878aa3054e044c4c9888500d2040c2a582f90222190432c865715a202ac047823b1aca1bf42fd8af7038e1f4c3e4821c80d314e4173868d064a1c1413586590cae01a4136810d022202ac2a082ef0d1a1b8c0898103021e152c17c8b491372318c56f8a5d18ba30dc38784db0516025424584ff04760ab46ad86c31abe1a0c61c8c5f038e0f7c3ee40698d1a14e417387050c821c1c2a082ef0dc604340818111096212d425982d1090a0dec3878069018227540498b47091620ac410845680d31c3c08681110156044c081810f152e26345678add011e08ec156848b08ae356c41291890d9218b43e987d900d202d2168c10d021e34da135c3250a820bbc34686e3021a043c13582d11a6f0314061869315510b46346853905ce1c1432087070226043c69582d11a6e2754060898d07be0f4c57085c915b134de242849704921504177868d0dc60dec38784b30962044c081810f0a960be43d588330aaa221c61c867d0d8a1f7469180c1131a071c5704d23822604344cc81c716950b462a082ef0d1a1b8c1bd84850a720b9c38385b30e0a190469182d09a5704340878b4d01822b8a1bdc10d021e0dea691c113021e275406082b1131a2afc1ef85cb15c12756089810d13320f7c1e98b4b0b922d0a242c10d021e04444ea80c113cd0b4616782cd05a212cc258810d0206043c2a582f9092e1eac4198555110e21a461c867d0d86179c5a580c115c109ae346853905ce0c9438385b30e0a19042a082ef0dc6044c08681030a960be40888485187234c41358b491372318c52e8c6118be1c3c1458249092e071c1ef8d230c5a1f7c07280b284d7044c086810304ca09ac44280bf16e62dd44cf8d2b16e134c60898103021e044456f8afb15f2264c4ed8af704ca09ac695c70f0492125c0e383df0fbe348e444886b0cfa1b0c2f344858d1a14e417383250e0a1904383854105de1b8c2aa826d090932d657c80bf16e531fe2d98113021e264c50e83d315ee172457849f3817e136c5ba4885821a043c08889f3017e276a3d5c7110492125c65a867e890b16cc089810d0206043c0888b491372318c56f8a5d18c21c3c26d8249092e19fc44288870d4a287462f85c918a6140c1e98832864b1504177868d0dc6044c086810f0a960be408884d10e1a344c6878b491372318c56f8a5d0a0a136c6918325037e071c0e181bb0f56317c5cf830917e630e42b4856b0b9a31846278c53092e006c1ee804d18fd0c960878adf0a820bbc34686e318c6) (ReplayFast.packedGroup 6 0x23c6b286fd0fa906962d98113021e03044c68abf00960f7c0e3871311c613e42428103092e113c41987d90a5e1f0c43487870e7a06941238bdd00da1564047813300261cb2227c10f05de15042668ae50c321b8a097c0950182043c074853905ce04ba077c0e9012a030429c810f05ce03bc097c7090e0e19040978d2b089e133457286198d3e0e32227c095090a125c1248113021e03044c683df038e1c4c07484f902060bbc2a082f90f561f744198559110e2abc33e86150dca0dec09182850f462b2a097c53905ce1c24089810f018226341ef81c70e2613e424282f5021a040c177854105f2044432c8657159e02ac56e808f0476356c2458d5d0bc630ec34186e51abe2fbc1bd40ef8226043c060898d07be1c4c27c8485020616cc2e885d515b201341c6812f1a56196432b8acf15ba023c24580ee825f125c097438d821e0bbc2a084cd09922b9456d830f8a4e1b92097c113021e26341ef81c70e26151c081854b10661f642978869100a1cf412383bb00da15542ab832100220dc456a40e98226043c04a80c1131a238c2428069021a0b3c15a80e901ca0ac415684d1157e2b3c280865915c234ac1ef84810032004c3978aaf0f42186409b812f148636f42e886fd15f50256086810f012a2d241c68c5f061e0ad415884d10a022fe2187c10f012a2b7c0868b490a960be41c68c5f0bf614fc666828b09b616cc0888a5d061e318424b8249089e044c4dc806902061bd426885050df222bc45888330fbe0f4c0dd8c530b9a2fe237ac54b05f217ec08989b9021a2d2408185010b922fe462981bb0a060f4c3ee46298a0a2fa229fc2ef0a8214fa1c6c111012a29741878c61092e0924227810f15be044c4dc810d1692040c177854105f2071c1ef8079199a1b8c372838d01da0a0c14380d118522f3c37d80190f462e7a1c6c10d1692043c15a832509a103b607683df038e1f7416f80d3138a284c4d880e3016503b60e380ec80f3071c24b8249051601e4076c0ed01ce0e3203cc28b09b60f7c0e3849704921f740728078861f113c04a811114ba043c56f8113137204345a480690a8e0bd408182ef0a822f6c1878245047609045cf8c371852349c32c8c5f09a20f7c28286290dca1a1c33c8ccd0c82313c26d8495144918a60888a5d021e2b7c0868b4902061854319863118b6333426a849113a1113e04a810d169201a408782ef0a821c343878cc709a2333434f844e861f025462e8bdb061e044452e810f15be044c4dc810d169201a42a382f502060bbc2a082f905be2d4c50f8a1316e61ee43d28c4f0dea2e7c00c862918b61f04372868b199a15542b384db02d2054462f81150b1206645e746f5812a31745ed830f022626e40348d270dea0f7c62f4c5d821a2d2408782b5055a134432c8c3697b7043c04a8adf021a2d24177854105060a2c6148bdb19991bd60888a5d021e2b7c08989b9021a2d242a3810305be2d4c50987b916e6313c33c87c118b6135424886f50fb92dce509849510f91f0630a862f199a136c369430f822626e40e181c7173e349c62f409580d2044c0868103021e221404a80bf04fa267c187851d0a521484248848b092a125c5b58b6d16b22dcc3e0865709a2207460a87df0386071c5898a0516e130562a3810d048a09045898b350c6619e240ec54705ea043445888a30dee190434386150c5e207232bc5470a720bd417386570fab33bc34347c1821a043c15182a916721e9e32c84d0861f043404a80bf0226267c13e88850206043c1878b130032070c12287c109a230545b8871307be19fc1518b390cb22dcc2ac86fb048a070c00c810d021e0bbc17c803b163202dc0cc876f022a1e9c3ea467f848a19fa60ac113021a267c081854b05f217ec2e4850116c62ca41e98737054a32f468d47c1910a0914089810d017e267c13e81030e1a0aa433f430f821a025405f8113133e22140348103021e0bbc2a087c1061e0b3411d824904822ce45b98b351a4e2dc41ef865909a21bcc320865b16da13f437b88af106627cc5edc6310dc91bce086810f017e19642688113133e0f7c13e854705ea040c1198689174a27cc5ba86b90aaa185471486d3113e228435288330de6287232cc5470a720b9c32c8cef17490c3e133830e95f714e4173870515f3184435e4a4385f20b9c0d6461985de15043718549864a1b92280c54b05f2172c2fd430f812a02fc3e08113021a267c0348103021e0bbc2a5854105f20c3c0df81bb038e2c645948b710a9217ec50285b30b9a172c5ac8b6309a228a41ee85010dc61be44f98a42861f025405f87c1022604344cf827d110a01a42a381030fbe287c4518a2110fa2d641878b350c322dcc33c86150c6227cc40ec6d316e9186604a80bf021a0c3c59a88850226267c08187c104fa287c51082df10fa2d645028b710e7e1f7c40e88a311fe0bbc2a086190dca185431a8b6b09aa107a187c103012a02fc3e0827d143e2884442830f016d107e05b80db083e004c2e94619812a09f405f8069021a043c17782f913e62dd40b486d30c32162459a87a3163128162a582f90ad630e243ec01b016d1f0608687130e222dc46938b72861f043404a80bf05de152c2a082f9061e1c4c3878b710a8a2dd2187c095021a02fc47f88850226267c00980030fd2006c5ac81ed04fa01a42a38103021e))) (q (q (ReplayFast.packedGroup 6 0x9fc2c487db105620cc58c87b90e461b4c30a868b154e09242ac824305be2a3454982a302422a54116816a84df1554087810d0222273c2a3853905ea0bbc2a082e70e0a1a242bf8aa7049209bc1bb84cd09922aa41878a9e86ef09ac0878113021a261c1ef87130222273c0818285941a20aa137c10f022604344c38111139e237422741a582a2043c04a80e9018a044c08680c3130e03bc55283df038e1c4c08889cf00d2151c17a82ef0a8206943728aa9099a09fc13784d10d720aa470c8e210b0e16d454d8a9d050a122c24b8aa1154e1a1c32983770aa50a160868111021e273c2a381030fb21f748ea823b04921bdc54a8aa70c822e92137c54105de1b9429c82e70e122084383426b821e043408889cf0916125c5508657154d06960a8810f012a03a40628113021a030c4c380ef154a0f7c0e387130222273c03481030c2a069455484cd04fe1b4c45088330922122c24b8a9f15422a9c319865715261344120852a834b0544087809501d20314089810d0186261c0778aa507be071c3898111139e040c17785410dc6180c0d286310c6a2a9c54f85530492125c264869f10661344154826105bd06962a082ef0dc604bc087854105de1b8c088869f0117149c0454151812a03a4062810f021a030c29c82e709e613dc55084d1034a043c04a80e90186031408682ef0a82054413f827915522a4c17f86e482a303a404a80c50186043408784f709a213d454e85d515220a942d98111139e13cc5508657154e092428e8113130e03bc55283df038e1c4c2a381030a96465c16f85550aae284c54c832d06e2004405b40ef812a03a406180c5021a043c2a582f90bf603bc27b84f509a2172454e40ef812a03a406280c304d603bc086810f0a960be42fd853f155209fc266870f0226261c08889cf00d2151c17a8103106614bc450862d0da618540a88a99003609bc5538d270d0e00d467686fd0d7109be0868111021e273c12480b682a309ac086810f0226261c08889cf02a228145538a8d0492006405b426b821a044408789cf092a125c54c8151154d03be074810d012a0314061810f0a960be42fd853f155209fc38785b30226261c08889cf00d2040c28f83d307ba2a7454c81990b9a05442688a91154e0aa40dd824904dd03a604a806902260434081810f05de152c2a082f9090a03a454b899904d603bc6958249050a147c1ef83d316962d0c2fd81990b9a15142d984d116460dec15981bb051609ba142c10d022603a44cc8095090a043c54b80ef1a56092424b826b099e040c14284d109ee1864297428584d6025424280ef1a56125c086810f01d22a5c2678103050a14bc12481131332186647a838d089f004c4e9438d8c5a02da142c095021a03a429c82e709e613d45a38b43050a173c1e2838d0e0a107e32e8552871b1bf42a3853905de150423b860f0d7a0c3c20642858a720b9c0d2c7090e0e19742c185528333152c17c85c90bf503be135810d01d202540878199034a03bc27984f7168e195c268426b821a03a4034810f05de1504386870f198e13442a48b4e834b0434074810f152e0254242854705ea12442458495168a2d1c59f865709a2054469181a504d61a243458ceb0cb618bc5988b3706f60a1412082af108d09ae0a88d23021a2d2c0cc811313320be417385550ada2c2c00c824500de1d5c4e287a510d2053c123812d0b6616dc0d68b22834b04340898999021e2a5c2a58541007a1ffc5a041518a960be40a84199821a044c4cc854b05f20f7c1ee8b4b167e05462b38c3881df0254086810f01d22a5c267811313321214081854b05f220cc3ed852f11421ea48cc91f50c5a03bc5a58c391a4e159c5858b3f048a21f2077c095021a043c0748a97099e044c4cc848500d2151c17a82ef0a9615042f081c701de1854372868b06f615540b485870b122d0458c8151168a0664598824110fa1ffc59f419985de152c2a082f903320eac09083170ae50546086811313320bbc17c861d1662066408a812116160064122815081df04340898999021e2a5c47a82ef0a82307c5a786e50c5e18c45a28b3104820a0c43e841e81d3150417780e90dc603bc097c583145103a60d28113021e0254060898d025e2b841ef81c7021a03bc268870d01d213e4242806902060dec35c84cd1c3238842f18e0d04d634ac12484970fba20cc36688870d0109ae089810f131a09ac676801b00322b542b68aae834b044c0878095018226340978ae107be071c08680ef09a21c3407484f9090a01a42a382f502060bbc2a085b30df222b445786a5048e155410e86e306f6133441984971a560694345421d85de15042bf8a28834b185445487b9115e040c08784cd0da620cc1428491159618cc56d412f821a043c07784d10e1a03a408980950182263427c848500d2152c17c81110bf630e42d985550a7e1be41bd86b9115622bc45884cd1c321c8c0978d2b1a4e159c10e8aae825f044c087898d0206092424b868110661b341e987df15b206ec2e68abe81df03a4089810f012a03044c684f900d2151c17a81030a960be40778ae10bf614042e485c50a7e2afc56c838d06f606ec02583d31a76352c38786fd1712351c3438d431a5619cc33a8c9881df03a408780950182121403485470a720bd408682e7022203bc09781a51a56196432b8acf0156) (ReplayFast.packedGroup 6 0x6641848b4914ba318c0dd819f0d8a345c6b5822d186d06666bf86911836067c6838d6a812b0be417381b105de15040d287350dc206646c5805f046e1a5434880370a8e0bd42bc8095195a462c34340958b660bbc2a081a50e6a1b840cc8d8b00be08dc34a81110d222a0c1318269197e00dc2c281030492025465481c707be46540a84095821a0bbc2a081a50e6a1b840cc8d8b00be08dc34a869116ea360c01b85cd0bda32546bb804d0ce202546c3423784c609a46c180370a8e0bd40818111046e361c343826f0d262a146578671049235dc69085b30bda32ac0e38a7a84df04340878d87197e00dc08182f905ce04446588a8b16022e0465c84cf09f219c424b8d77036216142d985ed01de32da10dcc21035906660d2819b0436362c0d2873505de1504370805f197e151c17a82371b0e1a1c3748d7f03323492121c10f1afe32fc01b8585020604446318ae514be31ac2678671092e35dc07785ed18cd08de01b82f905ce087468381ac843b1834610421b929644a20ccc6eb0dd2066c01b8585021a040c087811103321a3c5728a5f169e31ac267804d092e315c07785cd18cd069629c82f905ce1c1468381aa812b19040868d8b05de150417c82e702221cd4370809504d21a445418b750a0a03d43c5878d0f9622bc8ce85b3035a04b41168c450476086a04ac10d021e360c5a48adf18c60ad428284db0d8a02520ccc945225105460e385e6825f08b40f540ef838e0f7c42d40d7892e2cf204ec607006e022e2be855280d31ba4327405f9b16044c177854100d2017c370860703d20bbc2a08d8b022601a402f82070dc101a66c5811305de15044dc89c90d22271c39a86e080cf07a411b840c80bf017c349868f1379017e4dd8695139900de0878069006e0be417781951af633e40c28113134e26b402f868d131209f4267808b09f2019a02fc11305de15043718d8b0d2626ba01bc069011635ec0898111006e017c67c8d2519a606141c8804b009a00bc6b68179066e02743d787ed1add017e67c805b1a4900de0348d7b006e061467c403785de0be40ca810f00d2022c67c80d700be245c0bd8ab50f6a00dc39740d799f2043c55c8037124234940258c0680bf01a4692806919f2022c27c8d7b0096017c0bc87b50f5a204c42685950d26035c2c18d8a81b3059c09340d79b1632fc17a810305de0be417386c1099a1af425b86030c1e18244138d831812361c3ec841308820fea04ac0f501ae1e22045c08b01b202542a082ef0a91025606c808b0a720b9c0d2809501150366097808b80d2043429c82e71b16022c06c870701d303a4349869116ed03a644a8b4881b304340348d8b1af6022c3618d830a720b9c06c80ef16922c8c34780e916a103be29c810d05ce1a4c3488b2916ee03a638285d10e75036608680691b1635ec04586c31b0614e408982e701d21a4c348899f16ee03bc38280d916c503a608680691b1635ec04586c31b0614e408982e71692266434780ef16a22d0c38280d98b9e1cea045c10d00d235ec6c5854105de1b8c04580e9197e2dd45a784cf0d2a09f45c0815104d2043408989a3038e241408182df0e7e036401d803d17210546088810d13f208ec1248b3b0cb22dfa045c069021a044c177854b0a820be404586e31b1605442fd819916ea2d3c4d186951702140415180ef1659066617c854b021a1504177808b0dc601a46c581510bf635ec29c82e70d86360c10e8b490d1e06645a8421d8a72043417386930d222ddc0ccc7050b8a1cea0a8cb4b16e21a4c5bd408b81d2043403482e702a204bc045850116ca175410e8842811704bc0a8810d01162c9c0cc8b2a811704bc0a880e900d2043408782ef0a820444121857f04de0a8c5bd808b0dc90a8e08685c90a7e2da2137c57f0dfa043465f854705ea044c08181110d82136c14586bd0c061a1c15185c9168627b44ce826f16cd0a8e14584db02260434081811113ea2d2c4d08b7904df0a940dd8249048f2f5c16f4243825e054407480690a720b9c384821d8c12087436087c8843b35ec6bf810d0226152c17c85fb13421b9c2de8855109a163c01e8cf8825f0bbc2a0812e82a301a4177854102a204bc089810d0a960be410e85fb0a02349412189a3009e2cb2121c2ef0a8214da10ec113021a26845bd869f043a03bc595421d8a820bbc0868b7b0dca04443738d7b021e066c10e808b1afd08761d685bf10aa21342c7838b0711054629c82e70d821ae40d286c10129035e8cc80d681d304340878aa3152e01a429c82e701d2054455486931b161ae40d2c8210e11054617785410dc61b94192812e81d3043c08680e90a7e2aa2077c04f1a49022e17f808a81d304340878aa3152e01a436086931b1602562bf8af880d3151c17a8113021a040c08782ef0a820444034809501d2031406189cf130e03bc5528713038e0f7c0a881a50b66090c268821d05521b8c37c8aa9115222b48ea84cd04fe1ee435287d90da6091c24b86150aaa1a2c5534243834a16cc0a8810f012a03a40628113021a030c4c380ef154a0f7c389810305de15041358243143a21a441984cd09922aa454f86e30dca1a7c2934243812a03a406280c304d606940a8810f022604344c380ef154a0f7c0e387130222273c034854705ea040c177854105f2155413786410dfa1b8c70c8aa9099a)) (q (ReplayFast.packedGroup 6 0x1e60888a5d0212090c24b871101aa034408989b9021a2d2402f80370206043c17785410506317c03c80ed18c60ad43708377812a1342141c10d1692017c01b8539021e0b9c14182b5056213445fc85cb05b71c1c0d287088507044452e81090486125c06a806301a2044c4dc80370206152c17c82cb0aaa17f416d8283179e00ec68c42db822229740848243092e1c4403180d1022626e40868b4900be00dc2c28103021e06fc0dd8bcf17f20e642d285cb04d2314426884db0dae0f642828a0a85971c442c287bf0d02318c44485a30fbe06fc5e7410981aa018c06881131372044452e805f006e16142a382f5020631740848cc50d1615542c78c5f0312159c5cf803500323392084c05f18ba035403180d1022626e40888a5d021a2d2401b85850206043c66482ff09a21c340848c5f038e03b43ef85210922228c62d86d70c5e318a084c10d021e017c01b8cc905fe0ddc26840d580c6034408989b9022229740868b4900be00dc2c28103021e0b6c11d8249048208dc1218c290cb2134428280d50c6218cc1348c5b09b6124436b877d114200ec01e8833179e2c7c1ef85a518bd03560888a5d0492090c11d8237048a2e7c16c80370a8e0bd4177854103121c5c62f86e1070209a2031c11114ba00dc2a382ef0a82185406a8c630dc2018c11d8249046e1c5c1214063822626e40318bcf037e03440888a5d00be040c08485290a42125c05e82430e7e317416f4109806e0bbc2a0861501aa318c370857b022626e40318bcf0222297402f8547021a043c0848c4f0596136426a8b1f18b60c5c8a8843c8597044c4dc811114ba018c5e78109189e00ec0df861501a204345a4805f0a8e040c05e89fb0f021cfc00c8a21173e02cc33c80e504861c4416f40d5822626e40318bcf007606fc0888a5d021a2d2402f84db01aa090c24b82491052039416540d58c2a044c4dc8063179e06fc1c08c5f0e1e03440888a5d00be151c17a81030d1631740c48567173e313c1228b7305bd018e30a80d1022626e40888a5d021a2d2402f80370a8e0bd41cc82690e1e136c14182d90386071c5cf8c5f031216941218c51092e0f6401e806301aa1e040738a2101650a0e1cc826909b6044c4dc80370b0a0e0462f85a518a20f6401e8283022626e401b839904d20e0462f85a518a203443c180da8703136c38780d1022626e40888a5d021a2d2402f80370b0a151c17a8103021e01e41ef82430d1631742aa880310d221ac35289c50fbe0e0411d8b9f046e19e432c8c4f09a21254282882c8733034408989b9006e168c2d38c5f18a200f426c83990f06018a1ccc11313720f7c01b8585050720041cc40d180be00dc177854105a60b5414380d105060a2c5e78c2918c6168c2ce8c5f0ba2171430a91610dc1174608989b907be044452e80370b0a151c03786fb138a124424b886918b6090c2f5855519d517165e780370b3a30a408989b9022229744a2801900262e7c39781210f2a04642a9862b1b3d16f636b83d91415163e0e383df0cc11526087811313262b7c02f8037037e071c55c85a3096d15162d08d0e8a7f0f7c42788028a6f0f6401e87e10fb50c9602f852b006e332430a8585021a043c08882ff09a21b24086810f152e0ad427c8113131a12142a382f502220dec68784cd0d9e225c44f91d50d4a1bdc37c86410b661a242aa880315c215a42b38325155d14ae01b8cc90c2a017c2c2854705ea044c086810f0222030c0628987139e0bfc268869509ee0aa42808aa904fe1b4444b889f23aa1a9437b86f90c8216cc344855510062a942b48567064a2a32280c111021e1b220fac10d021e017c01b8cc905fe134455182a7110a185408182651a2618c4566824116a62d6c0fa44b7821a043c57b80bf16e10c3e086810f00be14e4173870509a2151c17a8689110a00dc08981110bda15a42b3803508820c3c00c801f13811106086810f156602fc589437786120dda1c0c019048a01bc06887de86ef151c17a8689022626e40888a5d006e17b42b48567173e0c9601a8019061f33b467486e919c10c262a582f90c021a0c61085fc85ff14e417387070e0a0a8e2bc873a8487017c1218c6084d3017c086810f0701098e15486f6848704340878cb4846f017c086810f186e2cdc0608ace834b18248e6419988922a0202fc037186a017a04ec0370af61af435f80958af629e202fc735012a017c0cc8d8b006e151c29c82f505de150417386e11b0602746c387050d0e03d46bb867117f632ba07ac579048502760d2819880bf0bbc2a0809d0dc2066429c82e701ea017c0d2870481eb066404a8d8b006e14e417380f5043a1c120d2c60d184200da07ac5b3034a360c01b8579197e151c17a823701ea1a2c121c5ed0bb103d60dd810d02060444151826904c61a4c5458b81197213e4025824301e90a8e0dd810d020604445a88a6118de31b427c804b056203d4362824384922c220d2c10d1b06151c17a86e70d2a13dc3478309169e0acc02580f50f1a22bc8ce86410d0e090a0ccc0951b1614e4177854105ce1c1c02f87350dc206640d283090d2a08da137c60b08d6103a11bc3090d26308a0d2c1a51afd06666bf81991b0e1ba460e81a5834234920cccd831afe18340cc8c1d033e07ac1168d6a833335fc0cc81a113d506660868d7f0dde1bc465f81030222) (q (ReplayFast.packedGroup 6 0x17c13d8ab90b4612dc26881f501d602fc15385850ed21dbc8ea86a5046617ac2ac844081af0434087805f00c602740768aa30226264c0258ac5009a2bc412084d10e1a07d407580e315be0a9c08889db0a8e0bd4081810904fa090c06b87d3143e475451086f7016a190424886870c5e2bca13ec49704921f5a120c2f905ce17540d84109821e018c0898993022204244ed4233821e0be417386f70df219142d980db15a107d6087811300c6264c0868aa301da017c071809d15be0a9c08889db11d600dc08182ef0a821a3413286e105fe134438681f50486125c1248a1f144206b622780b481db027405f810f00c62b7c02f810d15460a9c08889db0226264c475803702060bbc2a080ed0d1a099437082ff09a21c340fa824304921cc439c844f00d903b6088810f00c6276c089899301da042647580130e5e043c03188eb0a9d03b604e80bf021e018c56f810d15460a9c0898993006e151c17a810300da2714076810904861a1c06b823319922b34663827905bd0426087811300c6264c05f806d138a027456f810d15460a9c08889db006e040c388824909020b7c047827b04f22b4455c8acd0b3a03de0ef855281db043c0898063132602fc036875323aa271456f810d15460a9c08889db00be190407682430902023c04880e715a22bd437b866309a103b604e810f00c62b7c0868aa3054e00dc08180d701da0b7c13d827915722b342ce810900f103b6087805f006e04343868377198d035e088810f00c6276c11d824115a22b3432c8078813b02fc087806315be017c0868aa3054e044c4c9826901ae146c26b84d3163e2bcc076809d09a21ae407b827d00da1d4c0d691d5192109f6088810f13b6044c4c988eb0036004c57585d3062e376a0d6c0ed021e018c56f826904fe1c3c0868aa3054e04444ed80370b0a151c17a81030eaa27143dc82df0da2092430a8687048503de086810f00c62a8c089899305f20b9c0258ac50362018c087810d1546044c4c9804d15e2012c562805f013a134407680bf15be00dc2c285b30b9a18a45e584b6813b043c08680631546044c4c9853905ce06b457880f700962b142ea88430e0e182404e40f780c6043c0d68af104d2035c2698af3021a017c26b8b1f0a362b7c13f870f017e2a8c153811113b6044c4c981031a2e2b4432c824304921cc416f87390f1a01b407b8011003602445758af5065a03e20d6c10f00c609a406b84d315e6043402f84d7163e146c56f827f0e1e02fc55182a70222276c08989930206013468b8ad10cb2090c12487310e722024036801100362bac07c8321076903b6087806315be09b402f40d7821e018c56f826904fe1c3c05f810d15460a9c08889db0226264c02f810301da1a4426880bd15e201342818d1701ae2b4432c8242817b1a3429c82e7021a043c02f826900c62b7c34884d10e0a190438385b3017a173c69881098ca2154a076c10f00c62b7c13f870f017e043455182a70222276c02f80370b0a151c17a81030daa225c45088a323aa1f7c11d824904822b441218acd0cb2134428286f71066190424884570d0d02fe087806315be043455182a70222276c089899300be00dc2c28547020614b429183d907be0f4c58f84b715e216942cb85a104d2048c05e86d511461f7c122823b04922acc56882430ad2206205ec05f0a72043408782e70d1a1a44035c4d10b921c1a031c05f00c602f405f826700d5036e09b81ac817f044c086805f00c602fc4cf80370e261c3c25b8b750b422d8401e8cba817b044c086805f00c602fc4cf80370a72043c17381bf0376071c58c8b29096e16642d180bd0b961c1c38480d58c121af205ec113021a017c03180bf133e071c25b8037021e06fc58c85a516c2168c4f9826904fa1614074816911421cfc06d406b821a017c03180bf04fa2214081810f05de1504035851d0a42122c2488497092a2db45b5824316b2195c60a84d10fbe20743468d130c5e1b82035c10d00be018c05f8885006e1614087806b047609241208b3904862cd432c84d100f209a44f986b91a2605a4450889723aa02f427e8b6d0cb60c3c37984b6817b044c086805f00c602fc4cf810310660f7c37b84b70c820c3a03cc0370a8e0bbc2a082330c623374370406b8226043402f8063017e267c13e8885006e16142a38103021e152c39887df16a60b7c35288a32332284c5b98b5900f219fc03580bd0fba27cc26c84d5163e02dc5b585a100220c5c25b83730aaa163a05ec05f00c602fc0868b1316b2044c4cf827d006e16142a582f90a3603542f384b70ad617f405e82690daa03a42e485cb0e6e2d8a05ec113021a017c03180bf133e00dc08785a3017a2c6206ac10d00be018c05f80370a72043c2a582e70b660ec45b183cb0afa0cb45b684fd09a21c1c384860901a3025435e406b8206018c13e8b5300f21f7c45187310d4a1ce4089810d00be02fc4cf80370b0a14e408782e7050601ac28d803b007a2c6458f85a70b4a09a425b86d502a21a3407485b30e0d01e6089810d00be018c05f899f04fa00dc2c2810f07b20f7c58f84b70b4216941348b1900761992031c05f006e044c0868103021e152c17c8111169229744dc80d100c6035408482430e22125c03c8cc905fe134415a80ed18be0b2c2aa85fd070315e463d42838e621f7439c80d300d5) (ReplayFast.packedGroup 6 0x2f41ec83df16822d2c049c5a516320a1c01d89fa80c7043403c8b0b0226266401a806100be00dc29c82e700c60f641ef89d516822d2c38487070b2e168406a4063890a043408989990032043c54b84cf0492125c388858502060bbc2a0838d114614bc259806280f30434089899900be00dc087854b05f201e469181bf03762c6459185a516820f6405e809d0b9617f203cc061021a043c54b84cf0226266401a805f090a092424b8711006e1614081807909a213dc0498b3f016202cc05e83d907be0f4c5a08b4b168616942d0875d16320dec59182870daa0acc61840bd80be0184086810f09a202cc27b8a97099e00d424284970e2200dc2c2810305de150441988a102d20dec370857b0c221afa059c2ef0a821a343708d0e816304340898999020615542b580b08127006c1ee828480f30184086810f152e133c0898999006a017c2428249092e1c4401b8585020601e40498555013a02c629f8b4a813b14e417385ed05b5024e08681131332151c081854b05f2024c5a585fd011e16cc4ea85cb16861f642978b23100a18b41c6804f077621f4008832106e22cfa049c5850a72040c17380ef0b660b6a03cc10d00be01842428035006e161429c82e70a3e13d42798b43168e01e40478b4b01261c24383865d0af60342049c10d0226266412484970a8e152c2d983c502a221a44358b73071a1dcc59f408f8a960be42e485fc80f304342798b470a3e161429c82e70aaa01e42f58b4b0bda1c24383865d239901e608684b3021e2a5c267858505de150443087b900c705a41bd80950dc100d6030805f006e16142a382f502260434081810f022200d406084cf018626644f38b4d00f2023c33c868b03122cfc2aa806316961254389880310d22dcc419823b09ee1e9c11b408f80f2018402f8035018204340618b4d099e00dc2c2810f0a960be430a8cc905fe1404268837b09ee343c14586d7112e475404782cf1a461be42b485b30bf9023e30a803500be018406180c1021a2d34280837b0516133c01b85850dae227c352889723aa043c66482ff09a2343c27b8079022626642a382f5011e0b3437b86410d1215542b480630bd62d2a047c615006a017c03080c3018204345a6850106f60a2c26780370b0a1b5c45188a1021e332417f84d10e1a01e408187df011e0abc11b408f8e1a043408889e7022626642a382f502060be41738b730fbe2cfc159856d16461a2409b8601043501e6030805f006a030408680c3169a04444f38113133200dc0878b0b003201e466482ff0a021344687876d19d901e602f8061006a030c088810d0182279c08989990032070c5a680370b0a151c17a810f0d0e1a2c031807900de00ec01e8b191682169c2cf855306f6194432a86530c1203a404980ab1ac901e6086811313320bd42a3868b00c6155408889e70032070c1228757138a288443485eb1696159c0598b3e80c70f7c1ee8b4b0ace2cfa01ac06100be00dc2c2854705ea044c087808f064a01e43458063013a12144c6803501620f7c1ee8ae10ace2b52058c113021e26345578019038602f403640358226043c4c68aaf003209140868a9705ea151c34585550b0a038c0268ad9006a2b844018869142602c201ac5390226152c08885670bda00d41e58ccf08ea0cca05ec113021e263455780190386091417a85470d1615543ab89c5144221a42f58ae10ace2b54059c495016d027617a854700c20c94345855500f2190402f8037022604340878111018a261c4e7809d151a09140e1801901662a942b385ed006a2a64670849507ba02f43d4814f017e283c03640bf825a043408782f905ce068c0d98a90817b043c089810d130e0f7408889cf092a14e42a589c50fa201b41a48321075e0f2c54e40b3821a0444087805f00c203144e78113130e006401b85851006217c43491d5016609ac268869504c502ce5098245016d018e02f8061011e0bd42a383250d16155401b858500c619e40598113021a040c0878485131a238c54b8ae115aa13e438981c707be200c24a801b10d227143e8883300de0d2c26584c9001a1c7a059c2f50a8e0184192868b0aaa017c01b858502260434081810f022203144c388dd139e2a9454c8713038e0f7c4018495003621a435289c50fa201bc1a5800d00061fa404e882d09962ea204ec06100be043408784f709e6134432b8aa0811f04340878d2b018a2a9a03cc0610a8e0bd4192868680c701842a382f5021e018c57183250311018e030805f0a8e0bd4086810f018a2a9c295818880c3017c01b854705ea044c087806315be264c03c81c3038e2acc25b8061048606242b483090d11018601b806300f2017c0878adf0226264c0e384b700c2152413481bf1572169457684d707b2166416c82dd021a2a8c08889db0b0a040c24b809d016a023c0738ad11066228419f80f71599027603180790a9209a40878113132606fc55c803700be2b7c0e384b70b4a2bb426b83d905aa0b740868aa30b0a040c3b58a210f7220ac36a8503017a2bc2032c0e301d627fc05a4061821e044c4c9806500c233c203cc10d021e018c551811113b6044c4c98adf00be027407680e3009601345628af10482035c1698279159a01e41218497016600dc0878063013a03b40868aa30226264c0258ac5009a2bc41208adf01ae09e456680790486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f20fac111021e020a0f0c1cd00ed070e1638706837f1b9c34b41bb845a079a0d9c25b0d1506b61369112834f0adc13a418986b2118c199416f878a0cd20b6c45f084a102a0b4c35d0665039e073875a82a3112c57e414fa36246cc091c49f065d048620b81028213042c29b4103860a223207bc3010ba503be3e78a8881db0d3440b40e980161dda073c303000503960028a7081af0c0c51640d588760c72068c16f05e605b2061c57f191102fe2bc82f6817b184c8dd401b857a006a05bc4a319d502ce16485188163129c33c409d857a28ca04ac4eb0b8d024e30981ea811f184c0f4407989de0bf2037c7190ac901ae1f3807480cf0a74032c4e70dc5018e0d3813e80c302e405481e10149017e2288328806f183411781e6806b181c31d4025839206aa00dc6b30a161c1a009c539021a043c17380370b0a017c03080130186031400d84d100c6009428d851f09ea2a7401a8aa904fe1b5444f86a500ca1c1c384857b01a901960878113021a261c2d985c902a22a9201ac10d021e017c00d84d1006e025417785410069018e17785410d1a0b4401ac2ff0dc1009602f801304ce0434087805f0036134401a80610026030c08880c5139e125c08989870e2200dc2c2853905ce018c4358065163209ec0df80250a4613342658aa91536168455285e70b6602543834025914616140868103021e14bc36a8025155101960878113021a261c08180650a5e0f641ef8a9b0b4a2a92032c10d021e019a031c03500be018400980c3021a044408780c5139e092408989870e2200dc08180651632018c033c4cd09962aa42d38a9a80c7017c087810d00c2004c0628103006a1c440618113130e04444e7824900ca2c6400d84d1092e00dc2c2853905ce018c554859d0b462a9407785b314f21c1a032c27b037e1f7a031c03500be018400980c3021a044408780c5139e092424b8113130e1c4401b8585020609fc36a87df1142071c0df8833154a2c641ec85a51535006e01a805f00c2004c061810d0222043c06289cf0492125c08989870e2200dc2c281030d2a13dc154801b1552133413f86d51142228c41987df07b20f7c0df8a9b154a169458c401b80260aa403084f70d2a00d402f80c3021a044408780c5139e092408989870e2200dc2c285470206152c00d84cb09922a6c54f85a10b4e2a9458c81c704f6163c3ef85550aae22c454c86f90dee0c5c2da864306d22a741968aa0803700dc02f80610026030c0628025055213dc34a86e7006a0434088810f139e092424b871102060bbc3ec852f23aa18b437b86410c862a8400d810d0222043c4e788dd0226261c2a3853908f602340d64025821e044c086898707b20f7c54d85a11549006e3098cdb00cd004e030810d021e017c01b801b1992004c06082ff09a213dc0898999099e00d424284970e221614081853700c2017c00980c1021a043c01b801b19920bfc26884f7022626642678035090a092424b871116820094049810d022626640818b4b07be0a12012c10d11ea044c22789988027018402f810f0226263424280250026238c4e94025821a043c02f80370036332417f84d100c22a5c27c8113131a185401a84850492125c3888585020600940318ae100ca0b540df8ab50b4a168c56b85bd06f501960878103090a044c4c6810d152e13e40318ae1056a02741ec80790a8a2b5a031c1c707be0272012c05f006e006c6648061096212bc03d8e00803700d402f8061090a092424b8711006e044c081810f00c613e4060898d00d62b840e383df00362ad4012809d099a132c1bd85a715ad0096087806100be018c0608113131a238c22784848037043c030805f00c60304242803705de150403284cd09961324257837b15ae2b6c370859b0036017c03080630182043c089898d00d62b841ef81c711c600d42428249092e009407180b50ede1ce4037803913a5006e0878ad711c6044c4c6801b00262b542e98553062e183c6e440258226043c4c683df038e0092032c113021e018402f8063018226340358ae107be071c47184f9006a121412484970e22040c297873d089e0194036406b8226043c030805f00c603044c684f9006a121412484970e2200dc2c28539021a040c17380bd00d62abc047852f105a20cc39e862d1002228405b8ab5037e02cc56b85a101620dec091868d0d1e1f7426882b10e0e172c55f40b7817a044c087898d090a092424b858505ea0be42d1837b067e2b2c09080b70022006c0b9856b15a902ce089810f131a151c2a581bf007e01bc1cd801100360c1c56a856b06e502c605e8585021e16942d081230daa0dea047c06100be018c060810f00d62abc089898d006a12141248711006e04341ec83d307ba2b5c56c8ad50b4a15ac55a808f037e134415a80b300f101ae01b805f00c2030405e8113021e263427c8035090a092424b87110a72043408182e701620f641e98ad715b216841bd80bf0d1a1a3c03540bf8182043c089898d0206121427c80bd01620f6456b85a106f6169409180190386161403c86d501ca227451080b4817b043c26684cb06f6168456b40b18032070c04ec0650a5e1cf403640798226043c4c685850206148c1ec8ad70b4a1684091837b0fbe228c36a4063806a017c03084850492125c01b8113021a043c4cc8a97099e01e4585801900c6) (ReplayFast.packedGroup 6 0x7740fa41ab8fc60e1c3e284c30c260b9c177827503d6083c39987570ed206ac2828781199514163e387871a52194469741ab870e1d5c3f184c30c260b9c177827503d6083c17c81ab06fa0e0c0ce8b070f3a449c282875902fe2aea3abc769070e1f8c26182e705de09d417c81ab1a5a35ac6de826d0eae044c0868bf7168e012c4db4769821a044463b47339ade34cc6f8826d0f1914162618cf919aa347a1c3c10d022231dc08681110f161db417c82ef0e7e0be417387e303560e1c6968d0107060df43ac43878a0a0be417387e3035612b41be838707061ccc69a83ff101a4454439864f0dce04d40cf85df1a7d1cce3ac87331a151d66089810d021e1da43ac878f178600ec560478f8096013c5af45058fc637f46dd8d470a0a2c1a399c733160d1e366d6876b8ed645f23c5c20f01491e2618188828a9b044c087854d15d226fc01d8bd48f0f043c088842f01091e0e1d1831a8f03044c088802d005e050419b80268edb0434088876c8efb06748b74757821e04443ab4769822604343b4877d0f0201044cb805113491e06089810d021e262c02889868efb0434087803f009a00f454747698efa00f43b4477d8226043c4d5804113211dde116813e8ee706840da476f8c1a34723b6c22f01491dae88b8b068ed304340878ac300962a721c6c19d07191d5e20080848eab0ebc1954753833a04c23a1c2f905de1cfe3e3818e8e7310d421c80fa8e6f18340f3473183a205c2396c2bd04e91ca63038bba8e47143c23d4719894629f201ac43b00691c5e37b813f058a031a13dc22d04f618d2285c50b19b11bee66c86c90932143c23f46e5845a1bda36fc6df0dca12ec27386c88df31a2438a84a308151bde09e81cb027d1a2e149827487af1c241eb851119b1129624f84a508150a2e24e828a837718340dd4567863e0da2151c2e505c6159c1f786890d1617f41518c388deb126427380fa84e309c443646f381fe14c420346778536063a0e9c1d3031d076e1f981da82c7058c09342058c0e081433b46f183a231d2369c4290cc9093e12786d28d530c0c35446eb860a1cba111c22303f6079a118c1a90461132e26581788daf020c8f780868dab181c0f442218cfa023c094812b044208a43f546d3893e281a368c4dd0a1603ea367ccff07951b36309842a8d93184c20643e587ca173463841f983f2088c33e46c5845e19b2055c70b08de08bc01b807f01551ace2d28bf28d4b1834116866c8d3f215c43f468396aa1312340c47d08f619fe24d83308cfb184c0f344ef89de101a053c0b9014d076e0ed80748cef1fec0f446658c0a10321e4c3c914ed198e2f686618b5a16a432dc29d0cb3139c370465789ba126428380fa8cab0c7418f82d70819194e0ce81a12135194619d8143004d0a8618282a08c770c0c624463793ee0c7a31ac60b0375048e25481228c6728d4044463183b217fa317c1d1053a0652315c6d90d6918a61e283308b3b167404c461f875a0e2230cc33b0881167605780848ad3160c8fe435d832e0d740b0859c8a7f14fc2b445eb8bda15ba2b4d12b222a0c9c2b481308a5f180c297430f81c6068c187430b8602153c3f8844906520c2c08145e78a22070a2eac1410ae515d62ba85d183b217ea2e4c44907f5171e2c0873a8b8b0c0400680028b8312d48b245bd8c021a0c31b45a78afa16042fd459f81c62c5a2cec13b17fe00c22cdc1d700ed166628887028b2f19c430f458f8dd21eda2b4c141188513f618084fc8a9306747c445458342335229fc5e10b8114de0bf85ac8a5f1b6431e452d87860cd2292c5250f690bc607182f08a570c0453f452981c60332292c81317b1148e0d0817c8a4316ac095451f990218ea133c2670235094612887148a3709b48be45198a221c1a282c7a1095a310227cc0e309f21ca224ac0e3092a1ca2281c581214d1406426859089fb003439744f98ec6026a27bd14f10f201a226dc7cf09b513d62c191da89e705fc0a0918289b7229c6128157182e04f409481c9057e092c06344d9977a05640948ab7024d005e125801684af18f431b82570e29135e2c1915089ab45e488944d3858e175443144d1a29a2992267c00d1db5132e8c28592896f060c0bc44af834219da084c4d902110d261808348892f068460344958ef20332245c2bf03551216226810289032c141d942dd86020b7222bc8011059113e0e0881a88830c0c44082ca87bb1fc416543bb830a05ea17fc0e305fd0ec6005839b830244c21ccc14501d10e360a2878f177d0dee20b8b8a86ef003417e434b859645b45c5434987221c7a035c1d700d50cfe0ea8c38864b0c0c2a740558e960152187d1ab064d0c26181800f01cd0bfe228809a85fb0c0c4e942f781c62d7216fca4d0ff10b7600789d285b70c0c39742d988922bf216ac44b06062bfa169c13b027e09340b9426784ce164a168cc9f0fc90b3e225832a859b296c35b42cb88960ca2164c21f027d0ad6298853b08f10ace05c80a913b20292157c1450286394a154c3010a490a9e14a81908517095c3454285830644c2141c255093e46c213fc0cf019509f60c18a5284f70a34049426b8e861e5209cc22d027109a6361869884cf21043c9426384da1a62121c30113a509067c981511e6508ee0b0813c846f0adc119c2b9027d05760ae813c843714348e240fd858a)) (q (ReplayFast.packedGroup 6 0x1fae0ce912884d709ac01047e587463f2a3f1c31b063a0f842a647e189da02121b4cbfd025500b605c8033005a0fc41b447db8bb60b1c2eb47d7990e188a14bc29701091f5616080aa8f4f0a4c27742c38f4e0e22139c2730d7e0b0c0f547d38a86127419983ca8f9f0b8417681b08f9747ec0e482e1036110ce1a9833083130d4435d8b030312143c1de843301f60e8418c42c7858e1c123e4c427063d1f1e2d48cdf0b591f1617287048f870f145998427084203ec232816e8f834564649825b0f7f2b4c5814729893603ea17ac2b705e9081610287288f731814218840a8f6f07642b5898e8f630c8c1da47ab87c60c6a3d4c7070b8e1c123d3c50d01fd071e0e38ec3030a3fc204ec22d01391e8e27284ab87d203ea21bc3ed086d0976255825d0d0d01b61ef806c8d131a2482581851db11a260c181811e1115b62b680b10d12180431e46538ca63d723c7c28d0572031a119c12b0252078c11982f48f1b178c5be85931082212200bc13b027a04a409382bf002d1e1e2f68a088eef0c0c4da8bc68edf00240068e3281e31a6c0be86e7033603c23b6c3e301f51d86342837108e20cd23acc51308ed1d0e7df8fc508923f0239fc513014a11f239cc1810016301a392c7b50ef6032a38fc1811de1071e0c081831d9901b60e3806c8c1310bc304471b8172020c14d86d685570aac3b04135826a44e404d471784da1eda097c60b025d1bd61f0835f06351b46287831b07c20ba2367c605085a182232bc7b102f5195617582530dad18de24c8476861b0ce418646098c12102a110c3e307de030a009c0130441081600982048c13004c32a40178026005a2a6c0130e71152e00986f48a8f004c36845418026195a29cc0130d9d14de009871689b3004c26c4433802610ca223c01313c9110e0098bd08737004c5f642d780260b5a1b5c0130c6d0d8e00987fa85f3004c5ca42f780260d8a17ac0130fd50bbe00989e881db004c07642e980260ba2080c013020107ce00981f281f7004c07d40c78026031a142c01307860f1407d84e705090b9e1d1831e850b16a42d781d5131d09865638102848b08bc68141f5824e0c6c2d285728357062c0ec812681e7278489383af034233dc0bc85e10a6d004e02e82ef05ce004c079417587462042009c787002504262c0918a8027004c2be85530c260422009c0130a9615041d5411d8afa462a089c19d05ed044630791cc821f184c21882070c7904360a080e7833a451c55d4053860a274a009c743002635b40fa805301c634ba029c013021a3412009c013001a1ea2009c01305f20bbc02981f501ce038c39f810c81cf014c07381090c1e0bec2088349239a35ea084c10f02220422009c0e7021e04440098109810a151c1778541022210f410386d68027160c0d5853905ea044c087854b05f20b9c08884c31072004c1c4843f04be042408e81b1079604fc19681dd005e46e208ec4c3078a343437d4109875a0c0469684d51a7e0f1444c8d32819313540cf872104be451204bc6090d4a08b438d405381ce33c404b80530f1d025e009825f0c221e9a029c30119f207d439091d10e961c748a680e319760bd417782f905ce12b4261836b01921254606861104be098443681eb03da083c142811d226213e404b824502ea110c223883500a6042438f436b860233e40fa872123a21d2c38e914d01c612b424a861104be21b40f581ed041e0474898809702ea0064029410d86d6044c086810f07362a6c01d899a8737044c086810f008200fc4c340f384ea1db2073c0e701e634121b5c113021a043c58e8a8f007a265a079c0e7073607d408682ef05ce34bc07982751ada038c47a40f381ce0e6c697854d10ca066c0d080f31ba20eb41e2836b1b851536005878c86d707d43928003224e1fcc0bd80d7030a375c10e8dcc81cf0e6c3b787ab03361dbc00683010736039c079872f0f6a05ec3e381811a5103ce3d1875881cf066c3b7800d06020eb407983c501ce06743dc839b06021dbc0068581078a1e8c177854100061cbc3f987b502f606040c2836b1bce30842d786070dc10dae1d681f501ae0dac3bb8da286d7151c2a587cf06d6153419d85530c1a33a23dcc1f50b0236b400187f301ae462c6dd40e78ede003418080e71a6503ce0cd876f073614e417387070f7206840cf8d4b1a5a04fc1168d470dd21f1c089810f05de0be40c78d2901e606045ef47b983360c0469f819d1b6a04ec0a087b919c21f3c6468d9a8f73044c17782f905ce016c3e3818f1b36060413a89a68f57003418088648edf1ea43b78cf08f53003c3c7476f8602000c1cd87f30edd1e8e0bf8c2e8edf07d4180872f0f6a05f40d08d150b021e8c1d683c51a121e9c06b876e8f4f0c0439787b502f61e9c68881830f1d1e9e1808c211a2a1e960d088648f4707d41c484ad092a33e23c7c7c719f91e363e38d908737097c3b6808f03da1f1c3c6878f0602003c3d1839b19f11e8e13683b11a3d1e3e6b6826d1bb51e366d3826d1acd1e2e07187818dd2241a064c0e301921c923b6c0130a72150426247698afa16ba3abc05b11751cce2bd91fc83eb06ac67a81f503da06ac3b48d510eae1cca3b4c1f503da06ac3c38d53060a1f1c1d88d4e8eaf0c041d847338f8e353a328c4b505411416208875e870f181420541ab8356004c0868111014a) (ReplayFast.packedGroup 6 0x721c6c301023642840c08be1221509ae08d90a10302002c1c68f8e803b046c8508181022a065c74b801d02862c6c88288b10f2a15f488587490bda02fc7c787c70716039208dc26b02364312135cf8f030209ac314833122162c543d6914d0e1e050409d813d057e2ffc0d88627039e3a5c6498a6521f91c3e7c7818104d618a48858b1518161eb2135c00b066e0d4c1a88e9721fa016c532814d04d500760c087130f6a1eb48a6884d14de292c87e81410efa00742c990c50bc2324c387477d8e261eb48a68a6f21fa1ed43d7874b072243147c7805b0efa442c16f870e8efb068402b83ad075e1aec8724713822a16140c9818102f2066c389830321ca3e3c02d8b151172442c0ed8581078a176a389cba1030205e40cd89991496295c850470f9156439236dd1fb032a07542ed42df878a1aea0aac15302aa031a08dc3011e361d6c0c0879722f60b7a00ec00b0f6a1eb43a48727229a011c660801d02351abe35785528c731c4c38787111965180e30186db0c710b2e1658ac9171504d6071819d026904660c1811885170a2c333462383da188a36fc42b01f51a9624f829685130fbc198427b828a1df207fc417089a0a2204bc27b08021a9404b872c806702e45e6803303ae05ac17180fe8aff0a7c27742998c2207ac35e86b90afe2f02138c6df053209c23d1c2070f4527468be8abd160d273e224832510262fd24d6c5dd144e0cd235bc3af1402148a0b6c0e30fb100b60b6802c8c4307b431086b68deb26b40f3432389f60c8c24386f484a70934129867c939b0fb403948518bc615541c5839d13ba17dc42889230e5d272600482428da30cc4368833285e3068429182f10f5d271e1d780d6938b09b434f4819889a20624e0c26d09122c9434b49bf878e03ea456c3ad1159145e39591c50a2e0cd2169c7cf05a526f62f180e3120126ee8c48452937309b45ae49b780163a8a2bac07f041246cc18e456f8aea15ba23cc9b508f23d624dac19d0342420a4d8c4b901f526be1078736935b21540f5406f867a051c41b806e935712842a349a79d4e06047a5420b8646121c1a240bb841602ea186c339061a309c1944349801a0d221abc53506ad210e18188428fa7129c3e94055800a01523d8c4fb0f61198e2bc86629343268409548ab86062f923d3c4fb11551b1630686c484e7184413947a388761e9a151c4a705450f262bf83c8806b081c01a42f5849a0bd22cdc4a10f4500a61f880290b3526963ad917b1629268e48e88ef009a014445c8a3712292686093831f06362e642d885af0af21eda052c1e700fe0292144c3050511267e63e802e933b0fc4039499b833633524ccc1871635265e16282bf014926264c4818103063aa24c9c50f0a22177a03ac075005d1fee28785110bad0fce1f987fa88f3067c7b9439b88c203ea1abc54301720d5c23c407581f6127c03a807303ae0e6a3a1c1831db51c663a187192126112c84f4719889a114484546878e321a1a4c8c1d50bf9137e26f850701f514be103852e931b0c14632498b830a03923b9c303075e1dca332c46b065d173e5c18324803708bc122846f0036173a31ac635045a19922e7c6130cd90806117860d048a173c2a941fd83fa080406348cb8b06130c1c447f9926a1fe446549899d3e06147a749878746473c3c146b387d61aca34fc52303421a7c3d74725891209b439248eb863e0c6c1f1854c904f0d4c41348a38a6a160445148dd86722df206dc1cb057e036a0fac16706ca07d2458ca15222e1bf20b0c16110fd22be1e183bd0a9a1f8c076831e81e70ebc2be878307460cdc0798c4a915b068458a8bb5142d22ae19183cf076522a62628388835306a42ef48a3878e280a450c1d902d5227e181830120712276813902d067240a244cc613045619940f34897893612742f548958a6a150c23c488d873a03ea1b1cc7904060d8c5564889860a21c2443c1a3193518ae301857b0c5522161c485410669220e33e866590aa024a216c42d0cc922061de8b3280bf0ce402f487d86721e22041c24f010521ee3348667057a146242ac28d046e1bdc42a486383fe09c2430c46510bf109c07d485b990e2a1a401c2031005215612580c6909f130c03d484787ae1ad2421c54f075e2e1a391c3330e460cc241ac6130c1120ce3078608905702e405240138406004a414c0a90172088c39f8be30639209e5ce86d1066102668e880989043081c60c481d84061834401820316211dae0f3876b03d11b5610386d503ce1dae12f820f0ed5206e23a816e88871dbc119d1c10406005c095823302a6089c115844318ea46e240cc0e3102f286404d876710f52046309820303d2200e1b181e68edf003c3b74801a382080c11582328fff0ce45e347fb87da16b23ecc217026905864f1832a8063058401847218a1a316202ac05b00aa1c82022c3ad009a01141c442238c1a088c0dd822d0dca07ac3c7813e8a1311ac205c40f08160cd4673850909ba2f4c07d45cf8aa20cd43368515057a173c60846f58fb2462422a42e98a1e0ba20b4c169175a1dfc0cb849909ca143c37a80fa806304ec1b289d700621fe61f68a368fe72c0c35d83510da11fb6071844b162d1e9e303863d0daa1e9c04446fd833e05e235bc1dd03be1ada2f9c129006601fc18e407183ae01c2061c6fd0afe030c50185f31801))) (q (q (ReplayFast.packedGroup 6 0xfa41fa83ab0a620f22135cfd705a23e82076c3c502de0cc42c08389074603b204cc4ad01ee03c41fa80c3078a16040b7843f0a0e0fec26280af09c6137424a8433013212ac044409984d60ffc7bc8fd7101a038c04c44ab83da0c1476383b11445125606180f107ea05bc28384c509ba138c1e2808487f703c41fa80c30a0e13142718a628247197c50d40858112048c0424291801a002471640f781ee03c40b7843f05420f142c084ad07120f140788331071603dc19b83050ba503de07b8581078a03c40b7843f001e00347618291148e0ffc1fd8ed1095a10448c0820d0c660e22148c83f01e103de1e280c30b0203c40b78331066e10fc07b829105a312d41354291801200340078ee71d823abc72380e3032e3c7c10282031e46291c40691d10522026c4d78f24858f080c39b40f781e20f1407b816f0b020e24256843f054109ae1368bf50bd2203c37391271336177a07bc3c505a103c605980f10602030c16380f7001a3c6c7538ecb1dda09b43f540f7878a16041358389066203dc05942d1866203de19b838b01ed0b1e1e2826b066205bc24d858107120fa419b838b016603c418382c706e6136c1ac80f6858f0f141358331066e16041c4838b016603c40cb84d9044203da135c0b301e20c1c06183c5066205bc283849b098a14f427184dd058e05a41b9810904d50b1e16383c506621604168838d083f15ac318438d824e229436d42d182de0f142c085d7083e046a163c0c3016603c40b78507098a137427183c506620cdc2c0832106220e3416385e10bae046c2ee865d0e0207ac1468274858f0d641638495003a0604255901d09121eb48a6808903da45a2163c35920ae3b6c1688185058d12ae1c882c6892b3c6c78b8f131d961b0c0c1918709110e3607880c302de141c26284e106fa16041c685a90b5e17c40c743c9a3161a021c6c0c301e205bc28384c509c20df42c0838d0b5d0a360f5828d03cd0e3607880c302de141c26284dd09c60a540444359801e133a188c58118f50b4682b83911db50b1e1688310829f335c42c814e8237030c1e285810bb6175c08d82c6816702cc078c38d078a03c4198853501860f142c083ef0bb6175c19a846b058d03c607886c886af12fc4d840f1878a12fc25c80fb08b60cd2059c0b301860f142c080f107120cc40b7849b0a0e22a429e84e309ba0d5c0b482e706e629147e54357878a16040788389018605bc28388a909ba138c256831f217a431477e9005030a09b40bd87b3112209a4860816d840e0222078c16f01e202cc1e2816d1f9603b4198416d81e20e2c06183c50b020cc440d847307d203b485e8f6d218a3bf4802818504da05ec3da87ad0e9221344c583591d0903c605983c50b0a0e941ab833508c610f2059c16f01660f2407883a31eda0f1477e839f02d202342c0843f092a111c4c987fb0a2611c40cd85a5066205b41b984db207606044d18738892b0f1433f40f181660f2406183c50b020e24256816f0a0e22a426e82e7200a3db486280e304da03343bc877b0f66224c07843c981860f142c0833102de126c2358465088e0e2425c83c901f5111e1d2839f01f50e361e28581066205bc23284010b360e22059c0b3071a1f0c1e2833102de03b418f438d81860f142c0838d071212fc25c833102de126c235829907930fbc3ed438d82de0f14198846505ae166c3644359832e280c16388768167030c1e280b306b20cc40b783e9087e03b48028f6d218a0eac77e80e304da13b4272818502f61ebc8e8859c81db0b7c076851111450d6605980c3078a16041c484ad06b240147b690c51dfa038c1368185019a46f40bd4359878a16041c480c302de141c34140b3811a030c1e28581220a42f47c3888105be280c78980b306b20e2421984ad1d2201cc80e800500b609b407188b509290d661e28581217a220416f8a03066205bc28880ec86af1f947ee429f842e30ac3cf864e853303ec1d5850707110a46439883713dd0a0e0c2818120d1030e1e2858101860e2426084bd066205bc24d835884ab095400580051cc9095676b80071c6d05b67e58f6d2186401483e8b8f02d9088600780091cd1053e0a38562824709540a740c38442030c09183c502de0d5c14187e1052d08861e28581066a118c21e844709d645ac19a82990d5a154a061c123078a16040cb833102de111c24d83e906a60d5c17d822101f60e9427680c304d7021405c847a844314c41e489930a220a5c1d585f10b421ae412a878e82470f141358221010e02240918291053e03741c68331088e0fa435c86ff01f510f6198833508e612aa1c6c3c5024616041c484c106620d6607d83ef0bae1aac357422185d60f142c08c55066205bc1ac835711960e2444284dd069a088421e8a410c050d5e1988317071909ae13583c50b020cc41ab8881062e22121abc26b078a05bc19886d70b020e34465888506ae093c556462982f20f060c281831dad0e361988c5507d2111c2cd84e508ca14441d5862b08790d661e2858105be05a41e0888509ca0eaa135c3c50b02022420381f109da0e220b4c3c50b0202fc3c385ed023605a4163919f0d3a16a41cf83a506620d6407d4169878a1e1c0b7865d1841046e2c087fb02dd00760c090e50236428413590fd003a43140b48e97028622c416f910a803b09ac87e838d078a) (ReplayFast.packedGroup 6 0x231c30d8617117a2e9c468404586020c147b690051f96044c83e401380260dcc0224013808a183c009856901062eac261804484ff09fc044404586060c142c18301215a0114298853b0a7a0e8425e8477071234341e54045810615a400980450c222eaa022c303060a141c2c18301215a0dac8ed86368027144427a80130c6e2f8c181830506020c74856401389ea1444373808306020c0c17d849914aa11fc06290b11df6061402288ef0026064a022c303060242c477d81850089031604f842711961db418d404589860c041818efb1ed6400c022892106060c047b58b9b21661f2c0d08934808b130c2c183010606000406280c102f61ebc3da88570e92010c022804b1736170c859425d818a030448b867b11bd086e000818319c5065e0c2918702f502861a6831a813f0e84446409981c623c2041c05d0132020c050857d08ca111c04f8197071107ee18086e904360e9c7e9409f8132020c050846508da111c39580c308d6166404f855503f6161418083ad077a0cb41c180fb098e1b4c342825d07560aac8698fd11ee60e3486843ab8602436486b8fd71ef20e3633880e312050aae18082ab0dd23ddc7ea81a105bf038c4dc42ab86022574483895712f2260c1ea810509661c44249838c84bb0c04807901120160aac80640a183f60c0418290c5014209742be8c7a81430c140fd83010106030c85f857d01320284861844708ea3f2c7b681a1200a09b407182ad16ba12b430f42ad84da33548de852884bb0c140fd83012182431404180c3217e027c04c864105bd027e2be8c7b0afa1a8404f4219a1923dbc4e29006832f10142a9409f8432027c0578083018619042cc81fb06020c1485f90c5032e1ba41e28a510456265c63442198afa462c2be81fb06020c1486185530806101436440a183f6020c180830508e21194861409f8106030c2be81fb01320c0418286410b320eac1ca90bf218a42ec86081970dd211cc46d825d088e028404f86730cea257449f8907055a0f140968a51027a30b410c87cd0fa20f244ab856b0f8d0f26180830307aa0d0a1e2c30506023db406190bf20fa068c0d7893c84bb236c12e8982875702341ca8196874f0c0480690d121ae1e2c7ba41978106030c32085990afa07ec04c8301060a42fc86290bb08f61ba41e1851302d2241c0cb8969139a3db402688d2872b15f4350438d88ae0e521b9c60f097610aa16fc59905571ba410dc5550ce21a144c141fb82de020a01dc1fb007600f448d41fb91ce00fc46f416f8afa0b9c1d188810a820e2419687828107020c1818305060242b41d1857d02d2026423b816f0712476c341416f81060c041818305215a0e8c2be88eb02d3141c287838881070c04181816f01063daa09ac941117e00f44714083860205bc181808320060e7c2be81351f9205a412f826d2172183c26188cb0d7e46841df8bc082d305bc180830308de42dc04185350a7a07ec0b48efb075a0f8c1f383bf2166068429187af0e96015c5e6805b1d0507ee181816f0602020c80184ad080a130c85c81fb075a0efc4e290b283f715f4180830303f61ecc448869b0dce1ba485985ef0bad07ee18083030a4630848594135860205bc1818083200614d429e857d01320234071847f0c1604d40fb8169095a14a431a87750ef241ec88a87b313a107de1808303075a0efc5ae81a1216504d630583010606097c13690b9098607dc35f408382de15f404c830106060d5c10d844708ce144428984691f92400c7b580e311fe241c36484030106097c34a86bf2171020e1818301216e400c071840311ea19ec21890b50106083c32281e7120607ec569408381c623d41818301087e23cc09a809b102e077483d82ab215e020c135c19b103d086e04c83570afa0e2428786cd01f505be2be8099074605bc1ab83890a1e1f2407d416f874614f429a831f080205a4080878281fb0e9c1b0831a8133126c24c831d0132086c0b7845b08c6126424e85330a7613143958305060214bc860857d11f6240c30b89050d46154a04cc21b060a0c040b7845b08c6026485f8fcb08c2430c24e85330a7610fc0b483ad1eda03f4481900503420eb460988f10e9e28ac3b189070c8a026a07ec30506023db404c8fcb01fa028c09f907d08f2085c518421b860a0c040b7845b08c63f2c7b680e3200905be1818301060a42b4299853b02de05a426190b92006117485b845f1f92086c7b580e304d642cc2cc878084d714cc29d816f02d20c041818305215a1014610416f8a660c0c1809003060a42b422f8fc908ba42dc24e85431ed60f2c8e280e3112e240c8578671216a181461041698afa0e2422384990d49046e0818ac90eed03de8bb80eda2f62742061c581078a030c07880990662206c19a847302360fbc076841f01ee065c1c682df02d21dbc0294169832e0c1412a89d281ef17fc3e28a0281db0f1404c833508c611cc198881b02360fbc07d858102d20e941c4888509c60b9c5228372813303c418280c3078a160407b809907120cc40b78517066e126c1f4843f01da09ac1d58169074a111c1b9851108e2264c3fd819b0bc216941e490d91e0a40447bc90c901c61f6484484db208a002c0c0800309f22c8442586450abd0f261fa830505a23b1c39c8fe90ee2049c0158296875703c42c083c5013205bc07683890662)) (q (ReplayFast.packedGroup 6 0xa7c82b90990256077442a42ef82f6461418289231252248448e868f0b6a165487f42b5860a25144a38943129616d434790ff1e2a25240c28095122d09f61818305010643740358153112a0ad41778f07030a3f6402e90e51ef61cac80980e3134609b447a821983a229220c4c4892025054e182830303123dec10c81532115086618183051e0e020c86e8141030a039a0a9c18906060c147838f7b010643740358153006213647448071208e016c0c381931171054e0c48303060a3c1c7bd808321ba0174872806b21b608648238c0302ae054c7448071030a016c46688b90bc6065431790df05c20a3c46885810ff622fc361869121c21ea4469421983120c0c182808321ba08ac13e418981060174035846308ea11cc04f830501e2056c0c4859904320e9c78a830501e2020c02e806b08c611d4239809f02b606242cc8219074e0bd41e2877f07570c1487f80710756230c2c5858711722344033831e874f0bd418280f102b608dc37483a6878b0c143bf807106aa233437483ab9f12016c74942f5860a03c40ad8f8d06e63c643bf82f51d290e9e18290fd0bc61dfc1aac3051e363e3c74b82f580e2016c4664237a2061ba48824219860a03c40ad895d12fe08647c3877f1d2201c4789805b11a5062623a915903122b9a10cc58b0b0e24a44c2829d19461b8a035c05d01060c04182806b046e03c41aa83a7075608647e584750b32430c3748f6d034224f40e580db035e09f481d8159217617fc17a421980d608dc1d583a7060a03c41aa805d060211ac23685991faa0864374897f0bc63f341808f2d034224f406d81af185a09f47d543ab81060c0418290bd08da3f3a1d3c05d06020c14862846d1fad0d561808305217e11b47e842f58bc625fa11bc3010606017404190b1046e3bec0c283030602050485890b9200609b416f90391df6055c74181531ed601c402d88bf149222e216fc001075508de180830300ba42e40a0907b05be08dc80142df86020c0c0ce8f6a846f0f9c098412f86060c041d68f6b2006067416f406b80d60c041818305046e42b4305812f02ee42ca097c303060208dc1aa907b00d601740418303060242c409781851df504be1818301025e16cc18290ad0c1642c40a0800102f6195c3d79039106e05640a990af0bf2178c2b08947124619bc17a887a825f0c041818305215a097c0974355828208dc1818301010642c477d8301060606140738f6a846f020c182823700d60c0423590bd02820d5483e8301060a3bf407890bf1eda06140a08301060a2c543d6914d191e40ec0ab8159217622b431f435586020c1477e80f1217e0f1485e4237877a0c14078830100d611ac85f8083217a050477e818506620cdc20f835507e20e9c85d406b81060c04182830300d642dc07890d3046e0ef418090cd060642dc0a08f03030a0cc419b841f06aa0fc486383a78bc61e344668923007a074463a88ec854f0ef41f48330846f0c040358083219a0c141808303216e03c486982371e060c0418190b70282061464e88b10f5e1eb48438857229a323c821815702b218fc65090c6846f06847bb406b80ba020c1808305060601ac85c90cf01e2166486a8237074e0a9c0d08f78854f0c0402e81410106433c18190b9060a03c4153908921aa3c1464e87af0f5a215c8a68c8f208a055c0ac863f19424322153c301060a0c0c85c80f121aa30ac0cf82a70f390e9e1808303217205041de833106060c0485c83bd060a03c486a833706aa43242f18b7d12fe258c42485bb054f449c64e8f04846f0c0c18090b902b707640ad406b811a020c03581d9043208dc23f85310a6a143c2d38298846f0234035821908fa07642a185a70d4108660ec8083060a03c40adc7b7178901ae046814100ba0c04182843f07a616640ad806b217e1ba414f907d06020c1404190bd12fe178c85d8159207631cc23d827d0a1e04dc4b481fb8b7224f2035c3d302b6119422d805d0b320a9c1d683bd00d608dc1ab80fb0da601742cc808d01060c0439583a707fe1ba40fd890711a624f410c8479009605644c4819312510ffe046872b01060c04865900b1ee61b0c07186c90a962412153c08d0e5608dc1538029066108de0e580db036206bc11b8092854f0a9c1ff86e912fe16e44b443ff8602402c1cd8f72854f0c0449888bb127a23c4374804d1ee5056e02e83d30b3202340a0808306020c0c21f847d216242cc374829f12fe41ec2f190af02b2056c44f8303060242c400081830cae24a412f82a7011d0f4e046805d018611f41e985dd0a221c141fdc2bd01250f4e18183010106030c858808d08fa16040a0805d087e29a4287847f1ed614ec24e83fb20f6176409b827d207210740ac86dd216a0f4c85743fb818630ac10b87a10eca026c071900287cf1e748938cd487ab0c0c240408589da02121e9c6c3079719c44c0427d800209f21e4c2f906610f160c288b0876b0ed44bd89530ab624421dac3b5121a155c48743b58aba15644a843ab8306195a1cdc0e311f222d402788f08227248c49285591211042e388830506060d4c4ce831702260e6c4b588cd12ea258c480848f021613241e9804d105a20241da4113860a43e47c28f111d1e016c089439b86e60e6c2f1867122010e6e883867121ed0e36238839a86e7440c88485e321f50aae1a8856e8227) (q (ReplayFast.packedGroup 6 0x4be09d907a8227160403d86e706f2175a085c3b50aee42ba03dc0850216054c0c4858106020c0c18290ad00ba42e408985e10a22177407880e50202072c382846f1f9204f483d812f0bb6400c0cd89c10e2e1b0c256807b2169072e1808303060a0fec856418986020c0c18290ad00ba17741fd851882a7144402e85dd01ca0214080808306020c14059813d0a32070c2cc82e105ca11ac85f907d032a067c48a411381ca01740418301060a044c059851905c20b945c281951245044e042805d01e203941c58301060642e42c9885322f61224801410b81e20394042805d06020c141818929012a2614085897f07d6075435985a7016642e485686c3083a42d2085c05d01ca24a404a898501e2021418083050606042c85c90ad0d8642d403d805d01ca24a404a898501e202141808303021642e436386c3060a42b4080891306ea0b5c200896912ae25bc1e8855b091a0d0c2278418821703944948101010a020c182830101661f2c09d8479127903c6180808300ba02148678305060642c405990cb217a11ac86686e90b32039449486b312fe040448980f10022042c4ab832d12d21f2c0ad410b86020c0c2ad845907b621a43e8834681e303941828301010a020c18190b10166017485e846b0b32433c86590cd0dd224a477f8e87086e234c02d8f7081cb021418080e502fe040409383c081cb0c040bf80850202020c77f8181024e40f2042c39d02a60b5c078839d02a602141a8836502020174041838b060a0c0c74490e51e0e095c80984890f6a1d240728f7a810b054c24d838b0202017404183050606021404f810b21ca095c089885322f60622089c303060a020c86e90db0a22277445190de8217054c16b80f1862e1b22042c153062e126c5ab832d01e21194236808501f503c60a9849b01e211c404f40f182a60cb424d810100ba020c182809f01e214442fb810b1e2243f487a90fb21ee0614374897f12d224a40ad8c3d0325042e0ec8083060a03c42fb81530936027c289851109e20cb41d0843d05ae0c5c5ab810100ba097431c81cb04ae044c0c981290aea042c4c0890312ca25ec4bb896d11b2260c26685b507a2124408283d484bb0c1404a8127056a044a0e5c3170395095e0bf81fb824e0ad20ecc1530936027c19683a1062e2d5c02e80830ec2290417586e30397181c12b4153863a10bc1e4831d09ca020c0e5849901f60e2c08081d906060c1486d8153076a0cfc09341d986060c1404190dd1e0e061486d85110202000405b81291146064c42890de83970ba435d831d09ca126407d85110a8201740418305060610bc87290dd1e0e06140e58193124224a43478695124e245c14986e28397040404188a5024e06540ea857283670c0c0c98689124223bc493892904ba1a3c80c4153860a0c0c86e9047060a0c0c0008f0721b6061c1da85e1067e099c48c855d1249040603581530a1e06cc1d081010fc506ce035801d02a6143c0d981d903961f2408041d98932217a0e5c31900d506ce035815307c21eaa0a9c06b13e2007403586cf02a505664c285b512cd054e035801d02a6027c0ec85e103f6020c02e83a10dba11a4289851100e20c0c0ac898512ce24142da8fdb1efe038c80a415981060174035801d00e2054c1ce84df013e119c28883a10dba07642f081fb0366144c18181cb02b225a42db82f5126243b47c187cb0b12268a0e5c2ef21e50566035801d00e2020c181815b035e1f2c0ac8689046d06ce18181b304fa0a7c17782f512d225e40ad8693039606c415c894a85eb1a3c2da896085df43ac36190ee853f0c0c4c28967130216d487890ef0ce2439a13ed0ed21e6178c87441fb8b021fea0ecc08300ba01ac0a983a10dba007404f8511073a137c1c5807103f616043fd81d91872154c2b58403063907ee18185d112c625d44be897f0d1e43b478790f3030a16ec265415380d600740a985510c11056e2da81fa82a70e24200836a8143161c491407180e2119422d809f077a0cb4430831880e32ccc232845b013e218418f401d80ba0c1418180a100e23c6c00e905e80e3020c0508193060a0ad4038815304fa01ac136830501e2056c3f98923053e178c80e42df833e194a15ac1571e26060482b4157830a1d0a0a9c30504fa03c402e8156814301c4182827d01e201740a980a102af442c136901e82a701740418305220a09b480e40a1a26e09f4035888105f2020c18280f10ba20284038805d02a609b40ab85e30d760a7e182901a82af248c4ba862f0d2625f20a9c141060a22c4850815702b243f42f1835480e30c1413e80f10282017404180712216441478d82df030a054c82f817b11621ebc850883702b20cc45d990fc846f01742da85b91252179c48a40a18a0e02841b5407182a601c4283827d00d608dc050c4990a82027c050423786d601aa0a9c27d00d60ef417c4071860a09f4078815300d60174041823708660cc40ad86bb0a2e01c419b829f1fba3c4c7488f87203a038c02d88b4853f050414f818502f61ebc3a08837056a2df41d58562856b0c140008f85132a3a3a14fc3051d723c547538ecb137a3c4211bc30504fa03c40a9806b02820174041843f07160e841ce838d0ba2166415a821905de08dc16f81851d723c6478a8edb0dd204ac14f81dd10aa3bb211bd0ff22063f7478982370302) (ReplayFast.packedGroup 6 0x1b400e8090810b016c45c401d80220c7c00e8581002210ec04280130842198c33085ef1421021621d801d03360c141818f7b033a422c181830521c23a240088f7b00023c1c02d808506360cdc09d81410162008446787410f2203a482384d921b619c410e90e2810b26743c1401d8876066c1828303085e10e47bd90dd21c246d487286dd0d86021421c8435085e1604008801d06360d7c4df8ba2803b02d430681bb027208b405b801d0cd102d6182830321b6438487186850795024602580908027004c41c406d809601b4048c30300220c148a490de80db01b41b080110b02066c18f809107120f1c4754091935607cc2ef4085833a422a03dc42706ae03ec0b4840e8097012c038c8af0669012e008877f0336040409d804b009a01c40418301060a02cc078407186020c1405990f6809b10bc026406d80220c6a028c071063e10842138333069a14b407d404d80220c7a025c0111725011e18083030215004603d804706f20c0418180d3002201ec1bc81590582336425f875f0b36184c1828303009a257c47c894d09fe0414158804b090e23141f68bb706ae247425284a30372235c4b280910e22092422a88250fbe09dc143839711d10136008807b02b20b0466c84bf0ebe166c072805107da23f447b83570946240c02681db120101361e7848706020c0c2dc85570f4e02141a1401180f60de40ac82c119b212fc3af859b0c2601b441c804706020c141818931126623c449684ff090e0f3c075804d11760fb41ab84a50946235449c80910492115441288230c5a070405a83430022155c1b7893681d70c0418283031ed63de405986651ee61c0c7bb86e912790396028804f1169034e19a8f6a80db01ec03681cb02b2034c07c875e81a701ec0ac80d3097e3362069c06d01d6011c18081cb06063dac741807b06f231640728efb01a6016c24388c081d70fb40f040d380f60de4023830103960c0c7b580e500da3a0c0ac88392172400c6e28dc103360c1477d805b1182231445a83cf09f6038c22a8323104612c406988090ff222cc3d381f10b661f3a036c06d07d201ec0ac823700f6056403684a10ebd01b603d815900da095a042c7f7100d01b618080850606011c03d8379065e056441c90b9200637146e08011079a14d41f583ed073e3bec85880eb038614741d9880b0e7a07642438951118201b40268c5911ed07664b888c903b201b20e1c3010606070c4a783450fea20141db81d998b203920e1c301060613ec1ea83b30d8e034c40387f704ce255403c88e481d70c04182830312be25344b188c5090e0d143fa87fd23121cf40368c5911f203ac0718454810b00441bc807b02b220e40238301060616cc0ec832f200642e412e83cd0a6a0fac1cf81c32162082c4af894d090e0212105c301060a0c0c13e829f090e082c27d87f5100a46243d88455052a038c3748c59120d0a7e4b985b512e10a56182830309f6114a13ec9570b6a2542133c3cf041502161808305060625a44af894d12c61bbc37485e50109097603d815904af095c212875e810b02141a2425780f6056411bc35719b107661bc807b02b2011c1808303066a076485883a519b205641f484bf06ae166c254829683b301ec1bc815907d20cd402383010606161411b835706ce07642f190ae846f01ec66c815883b316cc57783e900f6056441c804706020c0c66c84bf06ae1c842cd81c306b624044bf900321723dac07186e91f921c2c85b41cb86f201ec19a41598602011c182837900f60c0c19a90ac82a7178c87e41138b6a013448340f1860a43fc78a8f891d26426c0c2814701cd011e03d8379066a011a072c8c912be013447e409f9f123e3c3748f8c80930a540ca404780f6011c1be80e4808f0e8c182830321ba3c1c0c287a306060c14870838b06f20e741d190dd01e2012412f807b202609b487284c1013e011c4318c79147a064c493404790da0c0c18290dd0d96120c0f68c7906060c147838de11bbe437400090470326047c48e891f0f2a1e4c27d8749224e21040238c9d0b260f7c2dc83d480930c0c1828f07000205ec3da87ad0e9221340248595019e1e8c87086c321ca13042a6808903da080c10d904681e30c0c182901307460c0c18290dd1e0e06141c580f121ca12243d6884d0b2a1b0c3d190e081e30e2c1bc83a306060c1486e8f07030a0e742c18f7b01e205ec3d6884d0b2a1b0430886bd0d6a200c52a8193134503c618283031ef64374783818504be184443686bf0d7a295455589a3040a064a072c42f081102164dd87f480f70de40a983050602044c059808500f6072c85f407b82a60c141808113016601ec37380e5010a017407885e1046e076486286e92186118404a84df04ae05620ecc11302a6072e232845b01f6137c27286c881e30c141808113016601ec07280f10b762474359896281e30394078838b0995054e153811380f61c3437380f101ca021402e8301060a0c0c6e090b9215a044c85986e90dde42dc233860b08ba054c0e583cd07c20fa411b809503b21b0c3638257216a10042de90af0bc625444b5848d0f7508de49182371239095e34782f512e907660ac897c83970c041818305215a137c36f415387d61acc26f80fb124213ac347892682270214180830301e20394080838b022617842c984cb10a6066c8bd8f6b1576))))) (q (q (q (ReplayFast.packedGroup 6 0xc1418080b3035e006600c806a803f02c4034805b1dda051c78840198052017418283010166004c00e81010bba093c485893d11aa014400c801f1176267449640519d261ba474a4029860a0c040598013003a08b4014806500ce01ac04181af03260142035c071008901a673b8e8f028a39a2033c0450c4e0c1418080b300260074008831f024e22040948b93035e264405b807f121622ec49b893911aa156400c8e8e80cb011402e8305060202cc00e80110202036c1268b9d125e22ec1ec8b9302e203440db81d1022a0c7c0958915173200fc3de893a80530114008804d00520c6a026c0451102004c0268a370836020c00e830500a307ec48a404d86662e744ce40458602004c182805d01660114080804d08ea01440d78301060a3f2c7b6801d200a1cac04c4051845a04f2026c101087e0c0418290c51eda42fc00e859921861ba449e81af027a083c05182bf00d206c443a81cf039a27844bf88d3022621fa022c30100260c1402e90c51eda02cc85f8335075a0f0c022804d21862714802404d866608b409f813d09a619b433586010fa619e2022c01306020c1402e833507860eb405981af06020c148628f6d217e007480289c504da430c022892b00ce1b12009c05d002601945cc808f0cfa0a4c0d34013803a01ac0098305060202cc008805100ca24ec02683bd078602741c18cd8813b0074180846b08da10043958703126a14e4478893d09d21a3c47080c12021013600e806b12760194008801300a20c1418080b312620274065846b08ca11b4200872b0e0602ac49a893d126e013434781db1ef20e6c80840cb866a004a055c011003a24bc1808587219e4024865815b04da019c495409d8026020c19a406b802601ac041833500d615f40418065060a0c0400980b300220ef40d787cf06662f4c14285af0b5217d426c818e80d702741f280ab00260c1418080b300d502ae00983bd075a00440288301219e0c04008801300a23dc418280b32196402403289c517a643341ab826e813b00440098051060a0c0405981af066a0854080813d041e0afc3e581b1039e01dc867900921963f3c7b8826d05e1019600886c9002612b417d8051060a0c04059801d00ca0cd4041846d013a02ac0358a3b0f9e0a7449789150b1624da035c01d002201dc3e5806a8157004c36484b9097e019419a845b051203ea04ec01d0602433c8048fcf055a3dc2032c6c900260ef41ab845b0ebd01367e88fd70dd23f52009c065013a004c00e83010606013405590b92162400c66a826d0f6622440658551081a12b434c82690d8242d431e81ed0436329481c40cb803a33543d988910f6a1dec136801106020c0c1c484ad019609a4067816d216902ae0088065063d01360089149075a004c00e8301060642e48018cd50f5e1d2c0268fc918263daa026c01306020c0c85c801d200633543d9889104da0274858804d00ca02ac256835704d2117c1c390b481570194364404d875a0194009830106060efc02690b9200642cc7b5826d138a07dc85b80e30e163f22032c42f00c9019e15e870680cb004c180830321720194136900280cb0c0c180809d2162004c85c801d02fa1ecc4488065095a09a421890b480cb0c0c1808613013a42c400990b90022019c03280ab0d8642d42148423016a103c15d8189040a06ca05ac58107120efc4df40ab8602027418190b1003a004449d80ab216616041c483e5147e01da055c01d12760ae4181830102fa1ecc448801321721a5c04e90b10dd242dc05585e100ee0a3c0e4819103f2031a032c29300c902ae18083030169019e00e817d0f5e215c1808303216242e44a280ab0b0242cc03385bf0d1e02d60cb8efa80cf00444a0858b0b0e245c03389488157251400e892b06020c0c85c80110712134c5ff8efb129604d43478079129102761808303009a027485a8013016a104485c801d200633543d688310f6a1dec3d7911504da020c3098cd9095a1c5c06680e11ed60ab47e489cb015641ec85b8b070ed6191431140b581061d7a050c3ef0f05027604187b880ef004404e80770b1216344ac40778022256c2c5897c80d724bc49d8587126d007603b801c809715f4330401d80960c0c182806b0039027600889270142246a048c31b063e136c26c84a106e1012e008804b2292066c04e813b003a0c1404840b19eba39440a38f84813b012c0808070808300ec46188b3008222e2048c5b305bd01de026804a80db1e0c2fc406b83423dea025c01d0b66066c1808479009604ec0358047003a0c0418281a11ed9012e00e8301060606847b540478c26102a00ec301003a0c0c02390b3060a42fc0368077077a0d5c22d804b066501de023819b060211e409d806b066901b6180801d008e3dcc00e804706020c1485f819b136a04ec0358cd8808f011c182830101660c0c8569003002642e47b5819b0582184c0ce826d20f6207c44c813b059204fc31a86f91f9201ac85b80e319b223f447a8903013a190c483404b8942126c3af4047860a0c0405983031ed6066c025806d008e067483d404786020c0c18280b3215a336416090031ed6272c7e4804707060e6a023c581060a0c04059836f0bb617641df89ab0a8e01dc25181d7008d01b6025830106060c14059875f2159012e1808303060a02cc7b5819b02020674097401d8096) (ReplayFast.packedGroup 6 0x6140e041f18c2203b60598083222a03b2035c06b157a00ba0f3c19d029e0ebc3a88c1283cb10441fb827e83c3067401741db833e04120a7c7b50f42067c0a79112826b0ebc09a4081810217220e7c6110b06130c062842d039d07663d087b513a1075e107803283ab3e141cc8ea683a708bc0308244839f09c41398846822f045c0e041cd830607020e5c19f004103162618cd90d9212642c183a302d203120e4c1450271070e21380b48383054c55d41bf813240020ddc25f005d06e60d1887e836f02c43da41b583020332034c7f300d106ce22482a08363104400041ab8ce205342b241898c2206248fe41a78302459a0cbc00b0099064652c802e805318441158029149d01161d683370089063e0f681e2831705ec5928268804b10ec01a82070e6a0094345863c831310ec10386a70e69028e051831882fb097c0df4171834600820b6c663063d056e0c1815999a2020a0a9d17b0105053e12f91428277060c06640018002216a09cc001191904de000827a826b0004443413180021932097c0011349048e000883c80ab000402a411b8002303a089c001111d042e000879a820b000439c410180022192064c001019103ee00084f681f3000426a40f5800213e2078c001095d03be000849681d700041d840e9800230ca073c001172103960008c9a81bf00045f340db800206d2069c001161d033600088668197000438e40c1800221c205fc001224502de000854e8167000441d40b180021cba001c001000502be0008746815b00dc117828b0d8901fe42b853e806720ac054803309361d62019c07f105602a428980328157184c61040a3866e173a00ec0f5003a02fa04fc20d230210ec06f409d866e0982034c22d0c1a04f43728827231605cc175824b04b601a40f240998892046a04bc3dd0649024612f8244810b11d4100408380021d6a040cac9178d01fe5e68ab103ae09340b5407d817208d203bc0010f0901ce1168097012501ae000823880d3199c358872c80cf083c4104065828247e202dc60b0a11013600089d2809300045f040458bd61e1c337886e80830004224864c807f0eb40a7403d8002453a01dc1a1005f0004894402990aa079a012c2e3004a0adc39b8c190d0d00961718b110e6a1a1a011c5070e510086000916e803f0cf46268cd6803b1454091401980021e92009c18101cd004600084170fad0006000801306020c0c1828019215a008c0ba80a10106007c01481c902fe007400881790f5e44547bd8021031e0c6c048908b035e009424585cb058a0a8c056866b1fb22c34871402180520a6c1478013060a0c0c00c8001060242b40118175014215f400f8f070022076c3e781350b9a0e245aa8987202603ec13684c121c9000600f80290392004c00c8303060a3c1c18090ad003a004400090dd23f6064c0248c9d063604a43d7833702821d0488a81312116229c744802100b63dea011c01f0052072414e81950032004c1818305005e1b648708029053a1b040bf801f060242b400e80110002337c0bc831b063e1ebc3d6833708221d04418862503da04a436b8141015e00ac0118e88805f00a42d1801306020c0c1828019215a15f4008831f0a4e1982014c01300320c0c1828f07005200ec0088f7b0afe1da486e802f030a0214744403b80220102017c01306020c0c1828019215a00444eb8029003e3c1c86e8185117200ec2bf807713fa0fbc18c807d005d00a600f801306020c0c1828019215a00440e6823d0635007e00c83050606004c18090ad0022007c4eb8e891e0e007418d8f7b133a1d5a00fc03f00260c041818305003242b400f90dd002215f401485ad02ea0a7400e892f1e0e13bc0e9803c807f004c1808303060a0064856801f21ba00442be80290b5a05d414e801d125e3c1c18d831f0316139c11e8407007b22ec01e88e08053004c1808303060a0064856801f21ba004400e892f1e0e0284014831b063e06ac4c383710bfa08f47bd80ef1176422c01e803f01ce23840a08081025100a6009801906060c1478390470302006400983050606004400e892f1e0e24540ea81db117600f433b88e0803f004c00c8303060a3c1c18090ad003a00442c2801f126e00a4823818703262452014cbb90635007e2c2801900260c1418190db002200744978301215a162c2c38915127618bc0c9890b02520c7c2ac80b7127100660228881005201cc026801902020cd200cc04d005200640228305060202cc009801d027a019c0d788bb12161aec00f405182e60b8c634404d808a0f0c00888810a9a0c7a014c045173a0404026862680330044022877f00ba0c1400980191d2e3e3c440801d1e3601cc02d88bb005204dc0324029802201143bf805d060a004c00c8e971f1e3c6c02d888100e60c040598029116e020c58190fd028e0534850801720bd00a61828e971f1e3c6c02d91052216007403988bb18e2324c0a988cc803300a4022805d060a0c04059801300d222044d68073003204dc00b807f010631c4649806b04a20142035c30500d6233446988b706e61ba487b814d20b101fe09b8017135a0c14199833516060d3c3ae8c8100a201ac46488cf119a234c45b85590c8643ea028c30500a23a3c489897f0ab2260a035c30500fe016c7c2809f00d63d2a03fc3051e323c547888edb0dd201ae0a6891280d3)) (q (ReplayFast.packedGroup 6 0x10442098415087e111401c8e670172029c0548a45052e08a406e86f28073020c8bb8147172e335c08d8c47042608443248341037a044c13287dc806f20d4019d0390106171476c402d803e00b4816803f0066227481380b702a21fc47d48777065240d421f860d006e08bc33481ed040e19bc0089032806700cc01c90348067160401e8891016e204c3f8860d0e763084817803305963ea2019c033206500e62c080bf224e00f443c80b70fe240b42248c3f0eee0eb419b878301aa3b548179033193a299c32540339a1a40dc361806a805b00fc01980fb010645dc019805d007200b40379065139e3fba037c0b70fe201743ff9045139e3fa201cc039010500b6821906302a23ee41fa819d160e075c016403381020fd406d84490eee0cdc06a8641007a21e47a68f5300de28640198e4a81b704247aa40d180ba3b0c773851b05022fd2065c4b50365020604180bf224e02dc40987f100ba03dc8be860d010202b683c826d1fed01ae122817d015900fe01f9055205a0a4c7a6403f807e40ac035889d204e2bf421f875f08220b4c154406b816e07440358e62807f00fc06582931e8e0ce457e843f0ebe104410d82a8807f00fc03580cb9fda3d2c02e82bb20bd01ae30982f6807f017401f905f1fda39a4136814700d63d2a01fc2930b02392c19e80c1016e020c41787f1007d028e05185291f66048c7dd40a39fea14a47db403fa2ee00fc193406ba2fa445c3a9401f81ca017400f8fef20c20b848324027875e18ea00fc0e5003e3fcc02e907304da07847a8401f81ca017400f8feb05c2414a00fc0e5003e009c02e806b1eae04d4079906c80d701ac1d180f3063e3cdc2088525035901ae0cf802f009209b40e340398c1a03da016c02d06721ddc01081471cdd00b6732806f2085009e02e806b0c1a009c7a382d91ea9009e1d786a9208a1dcc821401f81ca007c82382931e91007e072801f20b2017482f90551e963b6c0d183af01b64174306814f00720b6a00fc0e5003e184c21791910ebe0df421f80a2803f007c81f906106723b8400680ca803f017400f8fef20ca3d341d781a3004e3ec43ea80db20c5009e30981e6803f017400f904505be0ce4065401f803e03440138fe902d63d1c3ea83af04da09ea013c613004e00b40b88f2881a3184c046816b0672034479b817197d61fc40ec40d181f20c3c10d401f81a20db402e817103d21f540b5801f06720c3c10d80ca83d30b241828e4b075e1aa4732401f9e52007c72d41719cba3cdc0a3817083a30cf43f881f9065105ae3098fe91f56079c7a340278672184c02e814104a605ac45082e505da074413a81e903d6083c09980270f421e6421f87f10e4e20bc3af830d17d623745cc838b0b623d3a187c3af061d0c1619e8147175e0c14838806f80de02ca182c305003f0ebc0d1801e860b3d5c3748f548197032c3c49141087e1414189401b8c2611bc00d840e81cb03947a242b1859e0ac43f740e5a05240c481683af0d52409c07981a101ca40ba03ac353008e2e7403a83308607083414d40758a1e1c8c2a180748603060409742f9830205ea03ac49f0a7601d217ac35900990b4e00782d285e33b740a38e3285df17842df42e983061222171c18500910b860418289a2f606b2143c25f0179011e408804683f310fc5d84047906a011c07dc21b0099016e0d68e9c808f0a4c14380830006030c309832100b6095410a82d7008e1bd426b835d087e083c14482df01f607e4098906e85bf41140068ee685af0b4c813428785ba0a1a164c5990a161c0a143c28705920132143c4d705ba226431a82d7201e3f54143800b1e050b5e30986f5041e011c21f889901860b5c7e880fb1fad0b5e30986f5041e011c21f80c305ae0a1c80580fb20210b5e0058f0101f63c1207cc26d01f10b4e0068ed48593045c13742c584da0402028c6f700a204f204dc0e30135085e10b8130857f09b409142bd9faa003c7dc42bb84da078215cd03f001239aa158c1a10e9909be813800b1dd1026e137809a853f0a7c73980051dd10a461488ea3000a393a10dc21b001e26da153c2a71c96003c72742a7800e00247a342a38546001c0058e2c8547392c0028e9e85433a040028ef8853f002400684431c690a76094873102550a6e044829582521bc40954209841204a2149c61301d90a3e0988fe101f63f92145c2ed05a506c60f681b0851310c43dc845b0c262084103851e850f011c441843f041e03d203dc42100f5062630386d4804b062401240ad8c1a02b2142c3a30095096612c865480db263c036427f87461da212ac76f04a909f61f1828484b7096c2b64247845620a2083c107048d09ee81f869f2085027600581b4812f112c04e809684ef001c02942738892112c7ea4271801e002c77e426f8ec600f208bc19d022d099e15781391c59045e08b802084bb42cc4eb8e8a80ff0ebc0d1807e84af060c06642519d8600344198fe8849b0ad40e04249801a21f211ece3b03b63a4a11cc1c7038108de1d78b8703b108d61b280b913ae0e744cf40cd8c220332116c18101dd086e7a3800d1d3d0856821800d1dc9082e7a480c31ea108060028ee483f7001402641f9a092030c83041f7801a0132035c19f00d500ce107821700663ca201cc3af033a1fc43a8832700ae00e445886fd0ab61ebc42b8cf683e7) (ReplayFast.packedGroup 6 0x261c18f8f191e223b2c21c854d01521e8c07981691d723c5c3428f1508a2038c33880b50a1a2dba034c05d1e263c6c07c8eca8047015c026815d0016008c190806907461e0c18f8337082202a41a58e9a8047015c026815d001600c403483a30afa1e0c8c5831f066e10441a5816b0046026475f416b864202a40798ebc80d3088c02e808322f6026476980691e4905760a3800702ba02641118e5682bb088c0ae8007001646d47228449016e204c7238bf51c610576003800b1c8a11244218e40803b0e042bc801d07460c6c18f898706e20284330414f845605aa011c579045608c4011813e81b702dc40985c91f3a2f647a14045816e011401e40a3889203a444585ce80d309b424480e101b500762c09161003a154a02bc04d00ae01a40be4075889a167a034c22300163c1c005814f00ba3c3c7868ec9015212d44c68eb680af030c02b804d00d20d7412a40698446009402b804d04e201740058f030016054475a8ec701463c0202bc04d000e002c4138e2d018601343f9806900ae009403a814680af01343f98069000e002c012807500a2083c0ae80691c8e38bc72280571c61057600580070fe615a471e8e2f1c8a38c440c8e42803b0e8c00e402387461f1c050875d07121e0c1618b550046272a012c02514a208ac0ae87cf0a6e20aa089c1750142044a00ec579035e00720dbc81508920eb416841b388962fd2062c0fd018a1e0c4c383a30ace0d5c0e140c5818a00b43c189870746044c2b384e70dc20a14176806c808b1fc443c8449187e01145e3418b84da12d40c541ab867a06aa00ec01d027d06be2f687c6832707945fa41718af622043f983a305ce0c6c5e9817082d705ac09e417d801e002c77d417384aa0132028c051027d05c613e888482d71bdc12c817282c3003c0058eb482a706040c18eba82a3003c0058f04829f002c0038e38828f002c0038e3a826b03940ad412383023c72089c27f132205d207cc26d02b503de5ec80f185021222070c15305f103760c0848881b7060c79040d1896a09b42c740a3896a09b46454073896a0ab202bc4b5131900e67dd8f291f3e3ee413681a1096a163a012c22b00a2294200ac0150071006e004833b016644ac1948c270551005600d8057002a009406e800d00e620e4128821b1d6210fc07183af034246ac19540738c26086c0d080a305be034421f845119b21d7c25682ad1fee01cc30980ed1fcd034635b826d01b5028e3098fbb1f3e0344035826d0a8a10fc15e87b519b21ee43bd84ad01450376121805681b706841d7823702c23f9c1118ff68147047405140d19f763ca41d781a1046e058406d8fa881931b244d48cd88037015c026800d002a009400d805d1d86086c772806b1dcd024e11589cb012610fc06e4057802a009402b8fab1e8e0684064816b204d03267a383af0446410c7f48a2f138d01661d780f080af009400a801b20862264813805d208a01647a34015802a00e6012903f06ee3b8200ac025002a40ec1ac82fc802b0054012803905aa07dc75840399f563d1c02b8fe8802b009400a903b007240ac0cf8fed00ba0d64162905e8073005401c40bb85ea40ea00ac01503a6009405d8015004a0324026800d042a0b4c74f844901a10326115823b05fa003410a82d91db9009e0fe8c18802b009400a82b9009900560128027002a032473482211f5e3fb419d878908a24174111902b00ba03e482f40c98192002453682a700ae3972064c0c901c2110402b833b1c95032672e86191f3d005600a903a804f009405d80c91cd23d2c1108026819302ec0648e4b1cba044c731805d1ce212d48b281891cd9032619d800901ee18ec3c483af08923d147aa860d019102ee02e80ba822708ac1118e6f089204844108e6c81ef0cec115822301ee112400187e9194e208483a40f786761e22070ca6d1cb63ca4013c33b004d00567328f471f560ebc00a40bba08a3d1c1d781a101c202ec12240e584be1cd2070c0e102c2410a070d03b0892410a06ec25f0d6d02a611582230172091c054873f0c6d036e1118fb88177097c01d40a7840239ba00ac0151385015e1d782b0802b0ebc0d08015059e46a402b4091875e06840b04087915602da040c153077501fe1dd8005036d01f61d19148806f03043618500804b00dc11180370c1a00942a9860900ba15f403e8ff320b241bc8399067096a0afa03ec0370c1a0c8400f85530afa0174304802506fe01f418f84390db901f604081af00fa064c04880b3010e01fc81b40918c1a40bc11b807f08961ebc7d980910a45021e0d0808701661b0c03f8bc9030a3b52043c1a120663b8c03f87af1939020682c902b20ae055c0244037906a020401b809920e100de3d1805d01323fdc83c9075015a12d4091803720d5020682c8fed20ba017482f806b1e9501f67a28989009101be0db848880d70ebc4e240598c2603dc42e83af037100fe4e78f36807341647f68f4b017e0c941d781a123461fc41958059182610fc07089cb1f5d00de0798f54805b0e8c5c6401f803e00b4084902900ba414c01b9047209200e481c803d0106456c8bb803f0822105c82787351042081c15b820f172e399c05d807d010d00fe5ec8fea80734144823904900721e8c827403980723eb453582168073017482980b7102622244178d951b263fac5ec84b517ea))) (q (q (ReplayFast.packedGroup 6 0x9c014801b089200cc0909033010645ec00a858120ee41a40ce81b7193a3b0a019c01b010645ec813903d033a18a2013c027205500b600d8321003e009400e802d206a0674056802e805b005402280ba8053410c83a906b082e0d2477240258036005400e8029206e40ac8199035004a008c76a902f030a028a014c01b002a0c8400e801f0046009c04c906b03e63b92013d05702ae0702012c321003d007601a804700360072011c3a302d9007614990288037006c01182230039008e41a801b8046009c0128f4b008e3d2400a801b17363d5a00dc023004a088c0138f4b008e3d2479b8f5511323ca422886131e8e09b457e8f4d003600bc1358e4a804b088c0138023005a00cc0148039004a29448da819b0062417a01cc023004e00b40198899005100ce01180270066088c012802d0186411a019c02d0446008c023808d01de3fac07180a10046011c7f582c1209a414482982c9020900b61118027004600b481d801511323eac30990431fd216045cd8083064a1d9c3f88032805b008c00a8027005a00d47d782310456018c09f819b005e097c0f1824b03fe031a016c023005a00d607780148067035c17f83ad041e07ac146872d035209d2016c0230446009c82e84511fda0d643c480f506760ce41078e6904764152014cfaf008e3eb2013c22307ea008c01280271eaa3d1c79b8029005a3ca2014c023005208ac7ab86f50b82181c7a9402d889a008c09083111ea5009e1fa8025004600b40198ff7004e3ee402e907904da1fb2019c0c320a1009e118802904561bdc0138050805b0fd400e802500ba00b401981730b02008c01a8039001a0164758403988923fa407c9044806b112401a80390ca23e7c57e822b04763fba01ccfbb1dce08ac124823b20c900d67f48651208900ce016805d003a008c16a8fe900ae4112016c025018600740118032803b008c00e8f4b1eaa00942d9820b236a00fc7ab401d804600d482e802d004a46d482f801d1f5e08ac09f819b006300bc1368fec803b008c7f68023208e11448da905f0622416c136801d006241540c88130803b008c00e8e6920ae01fc76d4035806a008c7fb802d20a200948da9079015a1fb47dc822b027e066c05480a7020100d601a8025007246d4018802d00460154115823100c6057c09f80c7033607fc0dd81e280ab29ac7cf8fbb1cb63ac40028650807300b40128035236a015401180a900710156012802d006a46d4011814f00733eb47cf89cf1f7500d60168035004602647f5805720a500d68da8024805b030c012c02501f6008c01280151e92209c151804c804b008c00a802d006a00948239051209a40e47f580231db200340d080d120a601547d6822b00c2293a012c02d004602ec01a802d0046019c7f9907106ba008c81f8ee1001a009401c8fb480cf008c0168067042a0132033c023005a017402982df034203447f4800d1d850166115807480ab03fc00c80e5209d014682190791fee170483a4039889a03fc07a806720dd00d60b9802d804600d4413802c806b00548238feb20a241340d080d100ba414a016c023005a39740fd8ec2805b01643f98051043e089c012828b004601c419a8333075a0f0c8d98709005a1b5c1c2838303ba1afc01a8fb500723eba01ac05520e202b40538018805b087c1998a41006a0ccc107802d043e46cc113817100d501c63f98051043e1c5401a843f0fe601441078025004600b43f98051049e05bc02c8227051601ae2c182cd03ba1b5a02cc7f300a20a2c03881df049e1b5a02ac44d01c63b6c02a8e68805b026c7d8828f1f71008e011805901f5008e01180ef0059016641a8022805b008c31a802305820164058807b00d622643098fe31f4609b40ad8fdf005a3f4400781b51d7901ae160809305ba01ac7d287731f4d01ae0488fd700d63f52048c613005a054c097407b8c26011c8f384c305f6160c41c81cf07ae104424c86bf087e029423f825f02c205a435b838b062a3f4202cc0230c6a02c418480b1004601ec21f84510ebe024402c883521a50246217900e80b3068421f8cd9095a20e42288059055a002c792407b8c26032403d8091201600b4767902101c3002c09d4091906a435413680e11e0101ee1d781a10eaa1fbc8d19127182612dc03d8091204a03cc80840c9811a028608880c880f7403c811802d805a15f41d1831f0096028403d40c9808e130c17d85831072073c06486fb093214c429a829881fb184c09d40b1804602c4077c61302ed02c616e80b0814b08ac05240b18162008c02388991fb60c0475b40b1804603f407780230162002c11180471e1902c605880470446405a077c02301fa03ba082c26d02a103be32082c9008e0b04077800b1d92038c082826d1e1605460d086e9165e2d443e791ae820b011c78740ef808e02c480a81a1020a3b22058c04701621ed40a8818101de12248794151808e3c2c05887b50a8a3c3a07ec0fd0446011c0e790b681fb190402381cf1df605f411690b280eb0acc528402385ba008a02bc26d00e9008e011805704e2013202bc02300ae03ea034cf79139e3cea02bc22300ae008c026800b1e061124034858100ba054476380f991360b42034c023009a002c78180570892002c4218f008083083c020402380ae01340ae800b00463a9c1118031064201a407e83a30afa) (ReplayFast.packedGroup 6 0x5c7cb83a300a600ba00bcf4104da0204756401380be005c00d80131ec9005e34680171f02025c02f401780123d9402f80170da2030c01a835102820cdc7cc8f9701be3e4a02fcf7500b600247b284db0886013202dc01b00423d9202ac05500b3204400840578172393202ac05d1ed20e547b0808322f60ba479c405380a630840c6836880a729d411880c7044a08c40aa813c80a302e45e68ab1133e0fcc8f1871a805b0e8c4eb802c80971f0415585fb05e61efa01fceeb03f639d201cc30b009900060008ac9023500ce58a908e804300cc16e80330042004c01c818103b607040618f728073004c0248ea28043008416e803380120042010c01300660024008805d1ed600847b680391ee200fc7b981db1d4500fe08e8f770afa3de40db8f3a80730024008805d00723de2010c05d1ef204b4309803f1e7609b46108020807f0024008805d1ef23dc401cc183010645ec2448f3a806700240248010805f0e8c089831f0cb62682015c26d0101008623c802e803f05fc0ac4009801202f4101801f0cf9002600480210186004c0968479040647e4279812a804300241018013004200cc7b640218012080c009802100663daa010c0090026008410180331eee0d8c00980688043080c58882c7003f083c041917b0166445412f8133028204940bf817a80130024061802b00ca007c01040098056080c0048bf10052207401c803f00663dea01fc0b3006644ac7c2805f1f1900e60198f2e805700ac061820306c602dc041917b006613f4755805b1d5d00ae0048bf1005200ac102820306c600cc05b8f831f02204c20b8bd91e7900ae1018363040a00cc05b88130482105c1bd8f3517b23c9a004c02b00120132015c203002600cc14882fc8053080c38d812a801300340048e38803f067c2a4401380ba20d40098039003e04b4101812b02521e0c0c6803f00561b5a009c01300721e8c008802907461e0c18f804b00a2044c4c782ed0dc101464c383a3063e00a405a84ad0822325c02b8181134e04dc788401380720e8c18f84110f4604743c1833713ae008c01a801100a2004c02980f301b5014e029877702863a62028c9d7060e01440418e8d04ba0a2472f4053810645dc0e581390ea63aaa009c013028608f2009c1cb1f12004c78a4051828604e4010819d1d4900e601c805100220164029805480b3060c0e6808322f601840a28f9509123cfa028c05100220164031824d1f0d018e033818301061e5c8bd8b1b1d2e1224730405980c601ac11a8059012e3cc40a981c080d7018c13b8e550382060471f406380c6019e1b289d70716060c060884d0b2601842f085d480c7060c06081cd229a2c6c72c808322f6060c24480c1229a2c6c0e68e4880c3030403b914d02b6083c08c825f031d016634481c11ef9014600887f300a20d4c5ab8411115e0cbc21f8103056a015e06081c1229a075202acea903923e42028c05100a60abc09c8ea880a7070409b812280a303048a68183039a2c6c1334049822e013200fc04903ea007c0148203025646e40c6840680930124101812b00a2080c38d4051840604b401f40158876460406a8c8513be083404f8095002901260148203040a47e4095818d0dc21e0c2b58174808b0e8c4ef8034807f04a412c829c8077059c1b285f28073080c8fc812b028201dc107821903c500ce095812902fe0432016c0470189009e169826e804b006c815401f82ca082200ec6410c410056253825a802301740088f57003a3d2c0238f49002a02ac041917b00223cdc4c48488803b01740088f57003e00747a483110029007e008801f1e8e3d4c05b841710262f6479b401f80ba004400e8f49002a0c44008801d1e9200542c08f531eae006c00f80230aa63d3c306898901463d5200ec05d00223d5c00d8f4501863d4405f9127035a3cda008c05d003a004482f8011003a006c013902a802300b42b48011003600b40129029018640c40d08031018640cc3f9902d010603048bd88311daa327481781a502260b9c81a86c10822165a016c0110036009481480c32062068481b8033005a3ea2019c01b0022009481480c3206206840398fe6805b030c8188085206a03447f34011831207c40084029875229ca008c029004a004401680c320de068c83b80b302160704017803901da215c107817f04be15f430681e3006641d2016c02d05be014a016c0250022030c016803b082e00f48ad8bd903ee3b0a01dc0b310ae15f400d903f08f2012401d810b01da05fc12f820f0c1a078c82180338b561ba4177402d8186020c01e917b22b600b420b8032805b006c76b903d08f23272008d04f20a640e40ce841701da020c01e802f0c1a45dc8ad884504be4144583820f03c607b40088c050c8e1a4c1fc4029805200d4061802d20e641b41718ee6806b030c173816f050a2c0c036811305da1962016c02d06a2098421f8b02805b020c8bd802d006900e68378ee30506012201ac0c320ce01240d681c6805b209c016403397b208e2016c08322f6067464e82f1004100a600d801f004a06748298029209a00b408e8feb01a24142016c689009100a601186890381009600e801b004a00a40c4902a8053006c0148025005a40d404c803185ae0132016c5c7002900a60c48025804a46d400a4027833a00c2012c0150212007400d8025005a)) (q (ReplayFast.packedGroup 6 0x30489388310026006c00c80c32316420c7fc90870a46151412f908910da00748d0401b802e002400d907d040a00340598873016e204c83f83630406207401490890256421c1398fbd02fe192c1dc869502b1006e004802a801f002c0038009210200bc026400b800e00f4003800b002e02fc89380091ffa44dc244400b800e002405b8813040a003420b8bd903ee002476240078036008401840038106000c01380190046001c08a800f001600ec778878300260cdc07987771de6087477b4027832e045401a8033004e008c0cb8037001a02dc01a80330afa03048a08ee92316105c6538ef7090a0cdc759805101a638d201bc607032e001c0458ef0806b001c778403382e20112011c0170066005c7768023001a181c04e4023802e3bb40c0811502b203ac12f81ed162221b40114007800e161401c8034800f004c00380190186060c05f9127162a065c7794007802e060c003860d0c0e1844006802d01d20e2c01b8eed03323bda01bc1830c2200b4303800d006e02fc89382e901d221048c980830f2e02dc3a487f1001633ec09c817905f2069c1c9823f038a0a9413c81070fbe010c4358013162a013c51c8326800f038409d80171dda00fc0c180070f46056471a800d04be08d40e981eb1dde010477b403f80c600fc04b81971d6500fe00b81151dda002c09d860d0c22008e011909e8073045402e803904ae00b201cc183017e449c01c84891d8900e608a805d00b6018201ac01720fa00e47fc4033822a019c83e40198042006400d80331cea00d4025403d801201aa00cc0190066397c0fd8ec8803300640198009016e00f44e48e7508861baa01ec0170a563a2200cc03f0032005c004805321150066019803d22b6011c00483630406006402c841110022f6402b403f806600fc74181fb1df500fe2be803300120e8c3c18987063e104402a8c97095a0e241f1837109b200fa02ac01700663a240fd8f068067008402a801700d240a4032907b1ff60814006908b002602dc04180bf102645ec8c6806d211a00cc02b86c3096a098a019d1b51dd60614019406d87460c7c2088bd900d70d8c0164069809a002c775406780ba0132032c0830b8a3baa031c7a3001901860068607027500ee01d8ff8802b10ec00a830280b30a548dc40538036012626d8232802f014c02c8049002e0e5402c883500c20b748404061802e016441a80fd001e00ba02ec00f0021016e00780c1229a061c1c88349023e1874073402d9df20174850805b0026422403e90a5030a45241c580af1d022044016405d80ae3be402e80871d01017602d908900ae025c7e38ef9009a002c014903680af425402b908900b707dc77c4057904e0a84026404b803640a200ac7330029011e17982eb032a26ca01dcee9004e409c0c0803b00de422201dc0271dd2409c0c080cc807300e4840402f8b0a00bc102803b008e41f2017c02f20fa011c7fc802f20fa00341b1908904061b0c13684b504d20ff4449877b1026064a023d02700723fe201dc84f0862043c1038079011100e601c8135001900e60c180390316095c8444039822a009a01ac007009900be408802680570a7c026402583f63bca00cc2030535003600690a7018642442818025210a006484e918b007242a2012cfff005e003485380c30056424477a8025213a00d48da90aa806b12d424480f70e4a1ed420880cf102622ac0d98e7d148a3f0a017c00d214e46d4017909d003300644089032805f42ac0179091001a429c10e90a90af206dc7ff402f801a030c853400d801a40cc00cc04d00163bd2006c3630026068400c909d005642141438101001a3bd200cc047003242144e48e7d07ea16cc017817f0fce2c52017c57d01b2058c29087450bfa330c29e853511510066855802f1cfa00d400c826d1ffd00be01d85b3005e011e012812e806b001477a402b906601f485590a31dea00ac7ff40259dea06148514023806a00b430a8db121423bb4012908b028e39dc04180c10f2e20bc42681ab212e012c84d80232132061c36180e9191e011c08f8591071e05240a586ed03de465a025d0a10dd2011c84c80f30025011e05f918d0182213404187970c8218540c386c301d2323c08f85910d2e0e2c0a081ed0bc2097c18d831f03c612845d28570806b00b43208615008e030c44080351dda009473b9099009603040c384d1212d00b601690a11dda0094041917b05f209b47fe402d802200b4041917b00ae002c77c8ef105d23b1202bc613005a020c8bd879700ae047c09d871e80af184c01681ed011e097c17c813b1de1015626d801a802701547ae805d1ed2004c7ac805700223ce425a916500b5015e05f912700ba3da479c80dd1d41004e0098f5b00aa3d7402e8f69012e3cac01e915b016e3ce45ec8411063e3a841d088ab00ae0a5a02ec3631d42065c0084013915e004c2198e4c80271e8c00980b700ba3d9c40e80d300210176320805d1ece18540618f6300be3d7c33880c1105e209c7268061066e046c2af814d0bc600447b08171005d0186060882f0f063d842f18c4702820534008831d036204a202fc88101860d443c1804a80bb3d9c7ad805501323d7202dc2050025014e0108055002f204400d401380be004c7c5807d1f2e017400b8f9a8027004c02e8f9a8027017c34680131e66016c0048f6509b2) (q (ReplayFast.packedGroup 3 0x4440e8011000a006400380530012209c00a800d00be003c0008e7903f63bba000c00900a6004c097817f0256049c0f681410002002a007c0c3004a39ea002c0070022001400b800900a6006c00b800900a60c841018363025600b40bf871b0e32003c0788bf4800b001c0268011002e008402980050037080c1b18ffd025600b4136801e800b026401080531cfe001477b400f8012014c0df400b9cfe07ec77b400780160124003400b800e002c0078017001241f408e9087003600640618c35210611e484480d11ff1006e00d8bf1002e002408e908720fa0a7c1b1908901963fe200dc009040a00342be907f017e) (ReplayFast.packedGroup 0 0x1080530006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34568 : (runProg 6 (evenMask 217) (s34568,get4 s34568 0) p34568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h85 h89 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have good : Claims4 f s34568 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R Z7421 u77 77),(R u1 Z7 1)⟩,⟨(R u89 Z1340 89),Z4939,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2110,Z5542,Z2110,Z2110⟩,⟨(R u113 Z2921 113),Z6650,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3860,Z7592,(R u74 Z504 74)⟩,⟨(R u32 Z1530 32),Z5046,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2241,Z5785,Z2241,Z2241⟩,⟨Z3078,Z6817,Z3078,Z3078⟩⟩,⟨⟨(R Z775 u71 71),Z4239,Z7824,(R Z775 u71 71)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2409 48),(R Z6050 u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3255,(R Z6997 u70 70),Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1101 21),Z4723,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1911 101),Z5312,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R u113 (R u101 Z2719 101) 113),(R Z6336 u77 77),(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩,⟨Z3454,(R Z7142 u71 71),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3719,(R Z7479 u77 77),(R Z164 u3 3)⟩,⟨(R u89 Z1389 89),Z4966,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2164,Z5585,Z2164,Z2164⟩,⟨(R (R Z2968 u50 50) u57 57),Z6698,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z3878,Z7617,Z548⟩,⟨Z1572,Z5067,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z5852,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3135,(R (R Z6888 u70 70) u71 71),Z3135,Z3135⟩⟩,⟨⟨Z920,Z4351,Z920,Z920⟩,⟨Z1765,Z5221,Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R Z6100 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3319,(R Z7029 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u21 Z1164 21),Z4780,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1955 101),Z5373,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2774,Z6392,Z2774,Z2774⟩,⟨Z3505,(R Z7297 u77 77),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z267,Z3773,Z7528,Z267⟩,⟨(R u32 Z1425 32),Z4985,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,Z5692,Z2192,Z2192⟩,⟨Z2999,(R Z6727 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z622,Z4011,Z7751,Z622⟩,⟨(R u96 Z1604 96),Z5106,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u101 Z2335 101),Z5930,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3158,(R Z6931 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z989,Z4519,Z989,Z989⟩,⟨Z1837,Z5259,Z1837,Z1837⟩,⟨(R u112 Z2480 112),(R Z6156 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3352,(R (R Z7079 u71 71) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u32 Z1216 32),Z4863,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2009,Z5417,Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),Z6533,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3536,Z7325,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z359,Z3827,Z7553,Z359⟩,⟨(R u21 Z1474 21),Z5011,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2223,Z5744,Z2223,Z2223⟩,⟨Z3041,(R Z6786 u77 77),Z3041,Z3041⟩⟩,⟨⟨Z724,Z4135,Z7779,Z724⟩,⟨(R u96 Z1643 96),Z5144,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6014,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,(R Z6955 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z1025,Z4631,Z1025,Z1025⟩,⟨Z1857,Z5280,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),Z6284,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3425,(R Z7102 u71 71),Z3425,Z3425⟩⟩,⟨⟨(R u89 Z1287 89),Z4923,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2058 112),Z5484,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z6575,Z2840,Z2840⟩,⟨Z3632,Z7392,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3684,(R Z7448 u77 77),(R u1 Z39 1)⟩,⟨(R u74 Z1347 74),Z4943,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5546,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),Z6664,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3864,Z7596,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5055,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z5809,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,Z6849,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4255,Z7828,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z5196,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R Z6066 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3262,(R Z7004 u70 70),Z3262,Z3262⟩⟩,⟨⟨Z1121,Z4753,Z1121,Z1121⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5342,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2749,(R Z6344 u77 77),Z2749,Z2749⟩,⟨Z3462,(R Z7154 u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z186,Z3756,Z7492,Z186⟩,⟨(R u89 Z1398 89),Z4970,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2168,Z5603,Z2168,Z2168⟩,⟨Z2978,Z6710,Z2978,Z2978⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3882,Z7630,(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),Z5071,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z5864,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,(R (R Z6896 u70 70) u71 71),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4367,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5230,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6114 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3323,(R Z7054 u71 71),Z3323,Z3323⟩⟩,⟨⟨Z1192,Z4803,Z1192,Z1192⟩,⟨Z1967,Z5377,Z1967,Z1967⟩,⟨(R Z2781 u114 114),Z6400,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3514,Z7307,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3795,Z7533,(R Z272 u5 5)⟩,⟨(R u32 Z1432 32),Z4994,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z5706,Z2203,Z2203⟩,⟨Z3018,(R (R Z6733 u71 71) u77 77),Z3018,Z3018⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4027,Z7758,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z5114,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),(R Z5956 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3167,(R (R Z6937 u70 70) u77 77),Z3167,Z3167⟩⟩,⟨⟨Z1001,Z4547,Z1001,Z1001⟩,⟨Z1843,Z5263,Z1843,Z1843⟩,⟨(R u112 Z2484 112),(R Z6164 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3378,(R Z7086 u71 71),Z3378,Z3378⟩⟩,⟨⟨(R u96 Z1229 96),Z4897,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2020,Z5429,Z2020,Z2020⟩,⟨Z2821,Z6542,Z2821,Z2821⟩,⟨Z3572,Z7353,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z372,Z3831,Z7558,Z372⟩,⟨(R u21 Z1481 21),Z5020,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2228,Z5749,Z2228,Z2228⟩,⟨(R Z3049 u115 115),Z6799,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z738,Z4159,Z7786,Z738⟩,⟨(R u96 Z1647 96),Z5148,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z6022,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3222,(R Z6961 u70 70),Z3222,Z3222⟩⟩,⟨⟨Z1036,Z4647,Z1036,Z1036⟩,⟨Z1865,Z5290,Z1865,Z1865⟩,⟨Z2672,(R Z6296 u77 77),Z2672,Z2672⟩,⟨Z3432,(R Z7106 u71 71),Z3432,Z3432⟩⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4927,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z5501,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2865,Z6584,Z2865,Z2865⟩,⟨Z3641,(R Z7401 u77 77),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3703,(R Z7452 u77 77),Z141⟩,⟨Z1369,Z4947,Z1369,Z1369⟩,⟨Z2136,Z5557,Z2136,Z2136⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6676,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z519,Z3870,Z7602,Z519⟩,⟨(R u96 Z1548 96),Z5059,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z5815,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,Z6864,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4303,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1735 u50 50),Z5201,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2433 112),(R Z6082 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7016 u70 70),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1143 u85 85),Z4760,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1943,Z5355,Z1943,Z1943⟩,⟨(R (R Z2756 u50 50) u53 53),Z6362,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3489,(R Z7158 u71 71),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3761,Z7497,(R (R Z190 u66 66) u67 67)⟩,⟨Z1403,Z4974,Z1403,Z1403⟩,⟨(R u74 Z2172 74),Z5649,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2985,(R (R Z6716 u70 70) u77 77),Z2985,Z2985⟩⟩,⟨⟨(R Z586 u10 10),Z3886,Z7736,(R Z586 u10 10)⟩,⟨(R u32 Z1580 32),Z5078,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,Z5868,Z2305,Z2305⟩,⟨Z3146,(R Z6918 u70 70),Z3146,Z3146⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4391,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5236,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6132 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3327,(R Z7063 u71 71),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4812,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1997,Z5389,Z1997,Z1997⟩,⟨(R Z2786 u114 114),Z6421,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3521,Z7314,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z320,Z3816,Z7537,Z320⟩,⟨(R u96 Z1446 96),Z4999,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z5720,Z2209,Z2209⟩,⟨Z3026,(R Z6741 u71 71),Z3026,Z3026⟩⟩,⟨⟨Z679,Z4043,Z7763,Z679⟩,⟨(R u32 Z1631 32),Z5133,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2359 48),Z5968,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3180,(R (R Z6943 u70 70) u77 77),Z3180,Z3180⟩⟩,⟨⟨Z1015,Z4575,Z1015,Z1015⟩,⟨Z1847,Z5267,Z1847,Z1847⟩,⟨(R u113 Z2515 113),Z6254,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3388,(R Z7091 u71 71),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z1238 96),Z4905,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5462,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2828,Z6554,Z2828,Z2828⟩,⟨Z3613,Z7358,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3850,Z7562,(R (R Z400 u70 70) u71 71)⟩,⟨(R u89 Z1499 89),Z5031,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2232,Z5760,Z2232,Z2232⟩,⟨Z3054,Z6805,Z3054,Z3054⟩⟩,⟨⟨Z742,Z4199,Z7792,Z742⟩,⟨(R u96 Z1651 96),Z5167,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,(R (R Z6030 u70 70) u71 71),Z2401,Z2401⟩,⟨Z3226,(R Z6966 u70 70),Z3226,Z3226⟩⟩,⟨⟨Z1040,Z4679,Z1040,Z1040⟩,⟨Z1869,Z5303,Z1869,Z1869⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6322 u77 77),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3437,(R Z7132 u71 71),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1328 u10 10) u25 25),Z4931,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2074 112),Z5508,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2870,Z6598,Z2870,Z2870⟩,⟨Z3649,(R Z7406 u77 77),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3710,(R Z7460 u77 77),Z158⟩,⟨(R Z1381 u25 25),Z4951,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2157,Z5577,Z2157,Z2157⟩,⟨Z2959,Z6686,Z2959,Z2959⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3874,Z7613,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5063,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z5833,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6879,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4331,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5211,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2437 112),(R Z6090 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7020 u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1147 u70 70),Z4773,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1948 u37 37),Z5362,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2764,Z6384,Z2764,Z2764⟩,⟨Z3498,(R Z7167 u71 71),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z259,Z3765,Z7522,Z259⟩,⟨(R u32 Z1414 32),Z4978,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2180 74),Z5665,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2994 u114 114),(R Z6722 u70 70),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z593 74),Z3991,Z7740,(R u74 Z593 74)⟩,⟨(R u96 Z1600 96),Z5097,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u101 Z2326 101),Z5872,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3154,(R Z6925 u70 70),Z3154,Z3154⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4411,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1821,Z5253,Z1821,Z1821⟩,⟨(R u112 Z2476 112),(R Z6148 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3335,(R (R Z7069 u71 71) u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1203 32),Z4854,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2001 u37 37),Z5405,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2797,Z6440,Z2797,Z2797⟩,⟨Z3528,Z7318,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3821,Z7548,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5004,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2214,Z5731,Z2214,Z2214⟩,⟨Z3032,(R Z6747 u71 71),Z3032,Z3032⟩⟩,⟨⟨Z695,Z4111,Z7768,Z695⟩,⟨(R u32 Z1636 32),Z5140,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),Z5996,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3189,(R Z6950 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z1019,Z4607,Z1019,Z1019⟩,⟨Z1852,Z5272,Z1852,Z1852⟩,⟨Z2646,Z6272,Z2646,Z2646⟩,⟨Z3395,(R Z7097 u71 71),Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1245 96),Z4913,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z5477,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2835 u115 115),Z6564,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3617,Z7363,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3855,Z7566,(R Z405 u70 70)⟩,⟨(R u32 Z1520 32),Z5035,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,Z5771,Z2237,Z2237⟩,⟨Z3067,Z6812,Z3067,Z3067⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4223,Z7820,(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1655 96),Z5184,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6042 u70 70) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3235,(R Z6970 u70 70),Z3235,Z3235⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4707,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 (R u69 Z1901 69) 101),Z5307,(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,⟨(R u113 Z2708 113),(R Z6328 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3446,(R Z7136 u71 71),Z3446,Z3446⟩⟩,⟨⟨(R u89 Z1335 89),Z4935,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2105 u9 9),Z5537,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2888,Z6640,Z2888,Z2888⟩,⟨Z3656,(R Z7413 u77 77),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3677,(R Z7444 u77 77),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z4940,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2112,Z5543,Z2112,Z2112⟩,⟨(R u113 Z2924 113),Z6652,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3861,Z7593,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5049,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z5788,Z2242,Z2242⟩,⟨Z3080,Z6839,Z3080,Z3080⟩⟩,⟨⟨Z777,Z4243,Z7825,Z777⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5193,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),(R Z6052 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3258,(R Z6999 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1102 21),Z4727,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 (R u69 Z1912 69) 101),Z5327,(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z6338 u77 77),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3455,(R Z7144 u71 71),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3721,(R Z7481 u77 77),(R Z165 u3 3)⟩,⟨(R u89 Z1390 89),Z4967,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2165,Z5586,Z2165,Z2165⟩,⟨(R (R Z2970 u50 50) u57 57),Z6700,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z3879,Z7624,Z557⟩,⟨(R u32 Z1573 32),Z5068,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z5859,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3137,(R (R Z6891 u70 70) u71 71),Z3137,Z3137⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4355,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1770,Z5224,Z1770,Z1770⟩,⟨(R u48 Z2462 48),(R Z6108 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3320,(R Z7035 u70 70),Z3320,Z3320⟩⟩,⟨⟨Z1167,Z4782,Z1167,Z1167⟩,⟨(R u101 Z1956 101),Z5374,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2775,Z6394,Z2775,Z2775⟩,⟨Z3506,(R Z7303 u77 77),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3774,Z7529,(R Z268 u5 5)⟩,⟨(R u32 Z1426 32),Z4991,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,Z5697,Z2193,Z2193⟩,⟨Z3005,(R Z6728 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z628,Z4015,Z7752,Z628⟩,⟨(R u96 Z1605 96),Z5107,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u101 Z2338 101),Z5934,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3163,(R (R Z6932 u70 70) u77 77),Z3163,Z3163⟩⟩,⟨⟨Z992,Z4523,Z992,Z992⟩,⟨Z1839,Z5260,Z1839,Z1839⟩,⟨(R u112 Z2481 112),(R Z6158 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3357,(R (R Z7080 u71 71) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u32 Z1218 32),Z4868,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z2014 101),Z5422,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6534,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3542,Z7329,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z360,Z3828,Z7555,Z360⟩,⟨(R u21 Z1475 21),Z5013,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨Z3044,Z6793,Z3044,Z3044⟩⟩,⟨⟨Z735,Z4147,Z7780,Z735⟩,⟨(R u96 Z1644 96),Z5145,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6016,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3208,(R Z6956 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z1027,Z4635,Z1027,Z1027⟩,⟨Z1859,Z5287,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),Z6288,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3427,(R Z7103 u71 71),Z3427,Z3427⟩⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4924,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),Z5486,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2841,Z6576,Z2841,Z2841⟩,⟨Z3633,Z7394,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3688,(R Z7449 u77 77),(R u1 Z41 1)⟩,⟨(R u74 Z1349 74),Z4944,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5547,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3866,Z7598,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1535 32),Z5056,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z5811,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z6852,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4259,Z7829,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1727,Z5197,Z1727,Z1727⟩,⟨(R u112 Z2430 112),(R Z6074 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3264,(R Z7005 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z1134,Z4754,Z1134,Z1134⟩,⟨Z1924,Z5344,Z1924,Z1924⟩,⟨Z2750,(R Z6346 u77 77),Z2750,Z2750⟩,⟨Z3463,(R Z7155 u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z187,Z3758,Z7494,Z187⟩,⟨(R u89 Z1400 89),Z4971,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u74 Z2169 74),Z5610,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2979,Z6712,Z2979,Z2979⟩⟩,⟨⟨(R Z563 u67 67),Z3883,Z7631,(R Z563 u67 67)⟩,⟨(R u32 Z1577 32),Z5072,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z5865,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3143,(R (R Z6897 u70 70) u71 71),Z3143,Z3143⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4379,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5231,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),(R Z6116 u71 71),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3324,(R Z7055 u71 71),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z4805,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R Z1976 u70 70),Z5379,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2782 u114 114),Z6412,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3515,Z7310,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z308,Z3800,Z7534,Z308⟩,⟨(R u96 Z1440 96),Z4995,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,Z5707,Z2204,Z2204⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6734 u71 71),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4031,Z7759,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),Z5116,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),(R Z5958 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3175,(R (R Z6939 u70 70) u77 77),Z3175,Z3175⟩⟩,⟨⟨Z1003,Z4551,Z1003,Z1003⟩,⟨Z1844,Z5264,Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R Z6166 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3384,(R Z7088 u71 71),Z3384,Z3384⟩⟩,⟨⟨(R u96 Z1232 96),Z4900,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2028 u71 71),Z5430,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2822,Z6548,Z2822,Z2822⟩,⟨Z3575,Z7355,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z377,Z3832,Z7559,Z377⟩,⟨Z1482,Z5021,Z1482,Z1482⟩,⟨Z2229,Z5750,Z2229,Z2229⟩,⟨(R Z3050 u115 115),Z6802,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z739,Z4171,Z7787,Z739⟩,⟨(R u96 Z1648 96),Z5152,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z6024,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3223,(R Z6962 u70 70),Z3223,Z3223⟩⟩,⟨⟨Z1037,Z4659,Z1037,Z1037⟩,⟨Z1866,Z5293,Z1866,Z1866⟩,⟨Z2673,(R Z6298 u77 77),Z2673,Z2673⟩,⟨Z3433,(R Z7128 u71 71),Z3433,Z3433⟩⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4928,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z5502,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2866,Z6588,Z2866,Z2866⟩,⟨Z3642,(R Z7402 u77 77),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3704,(R Z7454 u77 77),Z152⟩,⟨Z1378,Z4948,Z1378,Z1378⟩,⟨Z2139,Z5559,Z2139,Z2139⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6680,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z522,Z3871,Z7603,Z522⟩,⟨(R u96 Z1549 96),Z5060,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z5816,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,Z6865,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4311,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1736 u50 50),Z5203,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2434 112),(R Z6084 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7017 u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4763,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1944,Z5356,Z1944,Z1944⟩,⟨(R (R Z2757 u50 50) u53 53),Z6365,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3491,(R Z7160 u71 71),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3762,Z7498,(R (R Z191 u66 66) u67 67)⟩,⟨Z1406,Z4975,Z1406,Z1406⟩,⟨Z2176,Z5652,Z2176,Z2176⟩,⟨Z2988,(R Z6717 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R Z588 u10 10),Z3979,Z7737,(R Z588 u10 10)⟩,⟨(R u32 Z1581 32),Z5083,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,Z5869,Z2311,Z2311⟩,⟨Z3147,(R Z6919 u70 70),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4399,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5237,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6134 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3328,(R Z7065 u71 71),Z3328,Z3328⟩⟩,⟨⟨(R Z1199 u71 71),Z4817,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z1998 u37 37),Z5394,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2787,Z6428,Z2787,Z2787⟩,⟨Z3522,Z7315,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3817,Z7538,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5000,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2210,Z5727,Z2210,Z2210⟩,⟨Z3028,(R Z6742 u71 71),Z3028,Z3028⟩⟩,⟨⟨Z680,Z4047,Z7764,Z680⟩,⟨(R u32 Z1632 32),Z5137,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),(R Z5970 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3181,(R (R Z6944 u70 70) u77 77),Z3181,Z3181⟩⟩,⟨⟨Z1016,Z4579,Z1016,Z1016⟩,⟨Z1848,Z5269,Z1848,Z1848⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6266,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3392,(R Z7092 u71 71),Z3392,Z3392⟩⟩,⟨⟨(R u96 Z1241 96),Z4907,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5463,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2829,Z6556,Z2829,Z2829⟩,⟨Z3614,Z7359,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3852,Z7563,(R (R Z401 u70 70) u71 71)⟩,⟨(R u89 Z1505 89),Z5032,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2233,Z5764,Z2233,Z2233⟩,⟨Z3055,Z6808,Z3055,Z3055⟩⟩,⟨⟨Z743,Z4207,Z7793,Z743⟩,⟨(R u96 Z1652 96),Z5173,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R (R Z6032 u70 70) u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3228,(R Z6967 u70 70),Z3228,Z3228⟩⟩,⟨⟨Z1041,Z4691,Z1041,Z1041⟩,⟨Z1870,Z5304,Z1870,Z1870⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6323 u77 77),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3439,(R Z7133 u71 71),Z3439,Z3439⟩⟩,⟨⟨(R Z1329 u25 25),Z4932,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),Z5511,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2876,Z6600,Z2876,Z2876⟩,⟨Z3651,(R Z7407 u77 77),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3712,(R Z7468 u77 77),Z159⟩,⟨(R Z1382 u25 25),Z4952,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2158 u10 10),Z5579,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2962,Z6688,Z2962,Z2962⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3875,Z7614,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z5064,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z5834,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6885 u70 70) u71 71),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4335,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5212,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),(R Z6092 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7021 u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1148,Z4775,Z1148,Z1148⟩,⟨Z1950,Z5363,Z1950,Z1950⟩,⟨Z2768,Z6386,Z2768,Z2768⟩,⟨Z3500,(R Z7171 u71 71),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z261,Z3767,Z7524,Z261⟩,⟨(R u32 Z1419 32),Z4979,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2182 74),Z5669,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2996 u114 114),(R Z6724 u70 70),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z605 74),Z3995,Z7748,(R u74 Z605 74)⟩,⟨(R u96 Z1601 96),Z5100,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R Z5879 u70 70),Z2327,Z2327⟩,⟨Z3155,(R Z6927 u70 70),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4415,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1822,Z5256,Z1822,Z1822⟩,⟨(R u112 Z2477 112),(R Z6150 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3337,(R (R Z7072 u71 71) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1209 32),Z4857,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,Z5413,Z2002,Z2002⟩,⟨Z2807,Z6442,Z2807,Z2807⟩,⟨Z3530,Z7319,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z354,Z3823,Z7549,Z354⟩,⟨(R u96 Z1457 96),Z5006,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2217,Z5733,Z2217,Z2217⟩,⟨Z3035,Z6765,Z3035,Z3035⟩⟩,⟨⟨(R Z697 u10 10),Z4119,Z7776,(R Z697 u10 10)⟩,⟨(R u32 Z1638 32),Z5141,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z6004,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3191,(R Z6952 u70 70),Z3191,Z3191⟩⟩,⟨⟨Z1022,Z4615,Z1022,Z1022⟩,⟨Z1853,Z5274,Z1853,Z1853⟩,⟨Z2647,Z6274,Z2647,Z2647⟩,⟨Z3397,(R Z7098 u71 71),Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1247 96),Z4916,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5478,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2836 u115 115),Z6566,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3618,Z7366,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3857,Z7588,(R u74 Z497 74)⟩,⟨(R u32 Z1521 32),Z5036,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2238,Z5772,Z2238,Z2238⟩,⟨Z3073,Z6814,Z3073,Z3073⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4227,Z7821,(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1656 96),Z5185,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R (R Z6044 u70 70) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3236,(R Z6992 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4711,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1905 101),Z5308,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u113 Z2712 113),(R Z6330 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3447,(R Z7138 u71 71),Z3447,Z3447⟩⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),Z4936,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5538,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2890,Z6644,Z2890,Z2890⟩,⟨Z3658,(R Z7414 u77 77),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7446 u77 77),(R u1 Z36 1)⟩,⟨(R u89 Z1342 89),Z4941,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2121,Z5544,Z2121,Z2121⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3862,Z7594,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5050,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z5801,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3099,Z6841,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4247,Z7826,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5194,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2411 48),(R Z6062 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3260,(R Z7000 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1105 21),Z4731,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 (R u69 Z1913 69) 101),Z5337,(R u101 (R u69 Z1913 69) 101),(R u101 (R u69 Z1913 69) 101)⟩,⟨Z2734,(R Z6340 u77 77),Z2734,Z2734⟩,⟨Z3456,(R Z7152 u71 71),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z184,Z3724,(R Z7482 u77 77),Z184⟩,⟨Z1394,Z4968,Z1394,Z1394⟩,⟨(R u74 Z2166 74),Z5588,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6704,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3880,Z7626,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z5069,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z5860,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3138,(R (R Z6892 u70 70) u71 71),Z3138,Z3138⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4359,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1786 u51 51),Z5225,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2463 48),(R (R Z6110 u71 71) u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3321,(R Z7036 u70 70),Z3321,Z3321⟩⟩,⟨⟨Z1173,Z4799,Z1173,Z1173⟩,⟨(R u101 Z1958 101),Z5375,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2776,Z6396,Z2776,Z2776⟩,⟨Z3510,(R Z7305 u77 77),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3793,Z7530,(R Z269 u5 5)⟩,⟨(R u32 Z1430 32),Z4992,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,Z5700,Z2201,Z2201⟩,⟨Z3006,(R Z6729 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z634,Z4019,Z7753,Z634⟩,⟨(R u96 Z1606 96),Z5110,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2344 u77 77),Z5943,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3165,(R (R Z6933 u70 70) u77 77),Z3165,Z3165⟩⟩,⟨⟨Z993,Z4535,Z993,Z993⟩,⟨Z1840,Z5261,Z1840,Z1840⟩,⟨(R u112 Z2482 112),(R Z6160 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3359,(R Z7082 u71 71),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z1219 32),Z4875,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u101 Z2015 101),Z5423,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2815,Z6535,Z2815,Z2815⟩,⟨Z3564,Z7330,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z365,Z3829,Z7556,Z365⟩,⟨Z1476,Z5018,Z1476,Z1476⟩,⟨Z2226,Z5746,Z2226,Z2226⟩,⟨(R Z3046 u115 115),Z6796,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z736,Z4151,Z7781,Z736⟩,⟨(R u96 Z1645 96),Z5146,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6018,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3210,(R Z6957 u70 70),Z3210,Z3210⟩⟩,⟨⟨Z1030,Z4639,Z1030,Z1030⟩,⟨Z1860,Z5288,Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),Z6290,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3428,(R Z7104 u71 71),Z3428,Z3428⟩⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z4925,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2064 112),Z5487,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2843,Z6580,Z2843,Z2843⟩,⟨Z3635,Z7396,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3699,(R Z7450 u77 77),(R u1 Z42 1)⟩,⟨(R u74 Z1353 74),Z4945,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5548,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6670,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z512,Z3868,Z7600,Z512⟩,⟨(R u96 Z1546 96),Z5057,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z5813,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,Z6855,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4275,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1733 u50 50),Z5198,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2431 112),(R Z6076 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7007 u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1139,Z4757,Z1139,Z1139⟩,⟨Z1937,Z5346,Z1937,Z1937⟩,⟨Z2754,(R Z6348 u77 77),Z2754,Z2754⟩,⟨Z3465,(R Z7156 u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3759,Z7495,(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 Z1401 89),Z4972,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2170,Z5611,Z2170,Z2170⟩,⟨Z2982,(R (R Z6713 u70 70) u71 71),Z2982,Z2982⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3884,Z7734,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z5074,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3144,(R (R Z6898 u70 70) u71 71),Z3144,Z3144⟩⟩,⟨⟨Z936,Z4383,Z936,Z936⟩,⟨Z1796,Z5233,Z1796,Z1796⟩,⟨(R u48 Z2468 48),(R Z6118 u71 71),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3325,(R Z7058 u71 71),Z3325,Z3325⟩⟩,⟨⟨(R Z1196 u85 85),Z4808,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1977,Z5380,Z1977,Z1977⟩,⟨(R Z2783 u114 114),Z6414,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3517,Z7311,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z309,Z3810,Z7535,Z309⟩,⟨(R u96 Z1444 96),Z4996,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,Z5711,Z2205,Z2205⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6735 u71 71),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4035,Z7761,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),Z5122,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),(R Z5960 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3176,(R (R Z6941 u70 70) u77 77),Z3176,Z3176⟩⟩,⟨⟨Z1005,Z4559,Z1005,Z1005⟩,⟨Z1845,Z5265,Z1845,Z1845⟩,⟨(R u112 Z2487 112),(R Z6168 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3385,(R Z7089 u71 71),Z3385,Z3385⟩⟩,⟨⟨(R u96 Z1235 96),Z4903,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,Z5453,Z2030,Z2030⟩,⟨Z2823,Z6550,Z2823,Z2823⟩,⟨Z3578,Z7356,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z378,Z3842,Z7560,Z378⟩,⟨(R u21 Z1486 21),Z5029,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2230,Z5751,Z2230,Z2230⟩,⟨(R Z3051 u115 115),Z6803,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z740,Z4175,Z7790,Z740⟩,⟨(R u96 Z1649 96),Z5160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z6026,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3224,(R Z6964 u70 70),Z3224,Z3224⟩⟩,⟨⟨Z1038,Z4663,Z1038,Z1038⟩,⟨Z1867,Z5298,Z1867,Z1867⟩,⟨Z2674,(R Z6310 u77 77),Z2674,Z2674⟩,⟨Z3434,(R Z7130 u71 71),Z3434,Z3434⟩⟩,⟨⟨Z1307,Z4929,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5504,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2867,Z6592,Z2867,Z2867⟩,⟨Z3644,(R Z7404 u77 77),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3706,(R Z7457 u77 77),Z153⟩,⟨Z1379,Z4949,Z1379,Z1379⟩,⟨Z2142,Z5564,Z2142,Z2142⟩,⟨Z2946,Z6682,Z2946,Z2946⟩⟩,⟨⟨Z531,Z3872,Z7604,Z531⟩,⟨(R u96 Z1556 96),Z5061,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z5830,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,Z6867,Z3121,Z3121⟩⟩,⟨⟨Z883,Z4315,Z883,Z883⟩,⟨(R Z1737 u50 50),Z5205,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2435 112),(R Z6086 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7018 u70 70),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4767,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1945 u37 37),Z5358,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6367,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3495,(R Z7162 u71 71),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3763,Z7499,(R Z192 u67 67)⟩,⟨Z1411,Z4976,Z1411,Z1411⟩,⟨(R u74 Z2177 74),Z5653,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2991,(R Z6718 u70 70),Z2991,Z2991⟩⟩,⟨⟨Z590,Z3983,Z7738,Z590⟩,⟨(R u32 Z1582 32),Z5091,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,Z5870,Z2314,Z2314⟩,⟨Z3152,(R Z6922 u70 70),Z3152,Z3152⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4403,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5242,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R Z6142 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3331,(R Z7067 u71 71),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z4848,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z1999 u37 37),Z5397,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2795,Z6434,Z2795,Z2795⟩,⟨Z3524,Z7316,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3818,Z7546,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5001,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2211,Z5728,Z2211,Z2211⟩,⟨Z3029,(R Z6743 u71 71),Z3029,Z3029⟩⟩,⟨⟨(R Z692 u10 10),Z4067,Z7765,(R Z692 u10 10)⟩,⟨(R u32 Z1633 32),Z5138,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),Z5980,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3182,(R Z6946 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z1017,Z4583,Z1017,Z1017⟩,⟨Z1850,Z5270,Z1850,Z1850⟩,⟨Z2628,Z6268,Z2628,Z2628⟩,⟨Z3393,(R Z7093 u71 71),Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1242 96),Z4910,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5464,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2833,Z6560,Z2833,Z2833⟩,⟨Z3615,Z7360,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3853,Z7564,(R (R Z403 u70 70) u71 71)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5033,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2235,Z5767,Z2235,Z2235⟩,⟨Z3056,Z6809,Z3056,Z3056⟩⟩,⟨⟨Z748,Z4211,Z7818,Z748⟩,⟨(R u96 Z1653 96),Z5178,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z6038 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3233,(R Z6968 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1044 21),Z4695,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1899 101),Z5305,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6324 u77 77),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3443,(R Z7134 u71 71),Z3443,Z3443⟩⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z4933,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨Z2879,Z6632,Z2879,Z2879⟩,⟨Z3652,(R Z7408 u77 77),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3715,(R Z7469 u77 77),Z160⟩,⟨(R Z1383 u25 25),Z4958,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2159 u10 10),Z5580,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2965,Z6692,Z2965,Z2965⟩⟩,⟨⟨Z544,Z3876,Z7615,Z544⟩,⟨(R u96 Z1560 96),Z5065,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z5837,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3132,(R (R (R Z6886 u70 70) u71 71) u77 77),Z3132,Z3132⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4339,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5213,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2457 48),(R Z6094 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3317,(R Z7022 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1160 21),Z4776,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1951 101),Z5365,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2769,Z6388,Z2769,Z2769⟩,⟨Z3501,(R Z7172 u71 71),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z262,Z3769,Z7526,Z262⟩,⟨(R u32 Z1420 32),Z4981,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z5671,Z2183,Z2183⟩,⟨(R Z2997 u114 114),(R Z6725 u70 70),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z616,Z3999,Z7749,Z616⟩,⟨(R u96 Z1602 96),Z5101,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2329 101),(R Z5883 u71 71),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3156,(R Z6928 u70 70),Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4419,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1828,Z5257,Z1828,Z1828⟩,⟨(R u112 Z2478 112),(R Z6152 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3339,(R (R Z7073 u71 71) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1210 32),Z4858,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u101 Z2004 101),Z5414,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6446,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3531,Z7322,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z356,Z3825,Z7550,Z356⟩,⟨(R u96 Z1458 96),Z5007,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨Z3037,(R Z6779 u77 77),Z3037,Z3037⟩⟩,⟨⟨(R u74 Z716 74),Z4123,Z7777,(R u74 Z716 74)⟩,⟨(R u32 Z1640 32),Z5142,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),Z6008,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3205,(R Z6953 u70 70),Z3205,Z3205⟩⟩,⟨⟨Z1023,Z4619,Z1023,Z1023⟩,⟨Z1854,Z5275,Z1854,Z1854⟩,⟨Z2648,Z6278,Z2648,Z2648⟩,⟨Z3399,(R Z7100 u71 71),Z3399,Z3399⟩⟩,⟨⟨(R u89 Z1281 89),Z4921,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2048 48),Z5479,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2838 u115 115),Z6568,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3619,Z7378,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3858,Z7590,(R u74 Z498 74)⟩,⟨(R u32 Z1522 32),Z5042,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2239,Z5776,Z2239,Z2239⟩,⟨Z3075,Z6815,Z3075,Z3075⟩⟩,⟨⟨(R Z773 u77 77),Z4231,Z7822,(R Z773 u77 77)⟩,⟨(R u96 Z1657 96),Z5186,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R Z6046 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3248,(R Z6994 u70 70),Z3248,Z3248⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4715,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 (R u69 Z1906 69) 101),Z5309,(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,⟨(R u113 (R u101 Z2713 101) 113),(R Z6332 u77 77),(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩,⟨Z3451,(R Z7140 u71 71),Z3451,Z3451⟩⟩,⟨⟨(R u89 Z1337 89),Z4937,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5540,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2891,Z6646,Z2891,Z2891⟩,⟨Z3660,(R Z7416 u77 77),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3683,(R Z7447 u77 77),(R u1 Z38 1)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z4942,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2130 u97 97),Z5545,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6660,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3863,Z7595,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1533 32),Z5053,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z5807,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,Z6843,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4251,Z7827,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z5195,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R Z6064 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3261,(R Z7002 u70 70),Z3261,Z3261⟩⟩,⟨⟨Z1114,Z4751,Z1114,Z1114⟩,⟨(R u101 (R u69 Z1917 69) 101),Z5340,(R u101 (R u69 Z1917 69) 101),(R u101 (R u69 Z1917 69) 101)⟩,⟨Z2748,(R Z6342 u77 77),Z2748,Z2748⟩,⟨Z3460,(R Z7153 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z185,Z3733,Z7491,Z185⟩,⟨(R u89 Z1397 89),Z4969,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2167,Z5597,Z2167,Z2167⟩,⟨Z2976,Z6708,Z2976,Z2976⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3881,Z7627,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z5070,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z5862,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3140,(R (R Z6894 u70 70) u71 71),Z3140,Z3140⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4363,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5227,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2465 48),(R (R Z6112 u71 71) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3322,(R (R Z7053 u71 71) u77 77),Z3322,Z3322⟩⟩,⟨⟨Z1181,Z4802,Z1181,Z1181⟩,⟨Z1962,Z5376,Z1962,Z1962⟩,⟨Z2780,Z6398,Z2780,Z2780⟩,⟨Z3512,(R Z7306 u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3794,Z7532,(R Z270 u5 5)⟩,⟨(R u32 Z1431 32),Z4993,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,Z5704,Z2202,Z2202⟩,⟨Z3009,(R Z6730 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4023,Z7757,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z5111,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,Z5951,Z2348,Z2348⟩,⟨Z3166,(R (R Z6936 u70 70) u77 77),Z3166,Z3166⟩⟩,⟨⟨Z999,Z4539,Z999,Z999⟩,⟨Z1841,Z5262,Z1841,Z1841⟩,⟨(R u112 Z2483 112),(R Z6162 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3375,(R Z7085 u71 71),Z3375,Z3375⟩⟩,⟨⟨(R u32 Z1221 32),Z4896,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u101 Z2017 101),Z5427,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2817,Z6536,Z2817,Z2817⟩,⟨Z3566,Z7331,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z366,Z3830,Z7557,Z366⟩,⟨(R u21 Z1480 21),Z5019,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2227,Z5748,Z2227,Z2227⟩,⟨(R Z3047 u115 115),Z6797,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z737,Z4155,Z7783,Z737⟩,⟨(R u96 Z1646 96),Z5147,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6020,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3211,(R Z6958 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z1031,Z4643,Z1031,Z1031⟩,⟨Z1864,Z5289,Z1864,Z1864⟩,⟨Z2671,(R Z6294 u77 77),Z2671,Z2671⟩,⟨Z3430,(R Z7105 u71 71),Z3430,Z3430⟩⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4926,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),Z5499,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,Z6582,Z2864,Z2864⟩,⟨Z3639,(R Z7398 u77 77),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3701,(R Z7451 u77 77),(R u1 Z45 1)⟩,⟨Z1360,Z4946,Z1360,Z1360⟩,⟨(R (R Z2135 u73 73) u97 97),Z5550,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),Z6672,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z518,Z3869,Z7601,Z518⟩,⟨(R u96 Z1547 96),Z5058,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z5814,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,Z6863,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4299,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1734,Z5199,Z1734,Z1734⟩,⟨(R u112 Z2432 112),(R Z6080 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7008 u70 70),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4758,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1940,Z5353,Z1940,Z1940⟩,⟨(R (R Z2755 u50 50) u53 53),Z6352,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3488,(R Z7157 u71 71),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3760,Z7496,(R (R Z189 u66 66) u67 67)⟩,⟨(R u89 Z1402 89),Z4973,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u74 Z2171 74),Z5624,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2984,(R Z6715 u70 70),Z2984,Z2984⟩⟩,⟨⟨Z565,Z3885,Z7735,Z565⟩,⟨(R u32 Z1579 32),Z5077,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2302,Z5867,Z2302,Z2302⟩,⟨Z3145,(R (R Z6900 u70 70) u71 71),Z3145,Z3145⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4387,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5234,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6130 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3326,(R Z7061 u71 71),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z4811,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z1996,Z5381,Z1996,Z1996⟩,⟨(R Z2785 u114 114),Z6416,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3519,Z7313,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z310,Z3813,Z7536,Z310⟩,⟨(R u96 Z1445 96),Z4997,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,Z5712,Z2208,Z2208⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6738 u71 71),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4039,Z7762,Z671⟩,⟨(R u32 Z1629 32),Z5127,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z5966,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3179,(R (R Z6942 u70 70) u77 77),Z3179,Z3179⟩⟩,⟨⟨Z1014,Z4567,Z1014,Z1014⟩,⟨Z1846,Z5266,Z1846,Z1846⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6238,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3386,(R Z7090 u71 71),Z3386,Z3386⟩⟩,⟨⟨(R u96 Z1236 96),Z4904,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5459,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2827,Z6552,Z2827,Z2827⟩,⟨Z3589,Z7357,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z379,Z3847,Z7561,Z379⟩,⟨(R Z1489 u25 25),Z5030,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2231,Z5752,Z2231,Z2231⟩,⟨Z3052,Z6804,Z3052,Z3052⟩⟩,⟨⟨Z741,Z4195,Z7791,Z741⟩,⟨(R u96 Z1650 96),Z5164,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z6028,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3225,(R Z6965 u70 70),Z3225,Z3225⟩⟩,⟨⟨Z1039,Z4671,Z1039,Z1039⟩,⟨Z1868,Z5300,Z1868,Z1868⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6314 u77 77),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3436,(R Z7131 u71 71),Z3436,Z3436⟩⟩,⟨⟨Z1325,Z4930,Z1325,Z1325⟩,⟨(R u112 Z2073 112),Z5505,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2869,Z6596,Z2869,Z2869⟩,⟨Z3645,(R Z7405 u77 77),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3708,(R Z7459 u77 77),Z154⟩,⟨Z1380,Z4950,Z1380,Z1380⟩,⟨Z2144,Z5571,Z2144,Z2144⟩,⟨Z2958,Z6684,Z2958,Z2958⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3873,Z7612,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5062,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z5831,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6868,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z895,Z4327,Z895,Z895⟩,⟨Z1749,Z5206,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R Z6088 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7019 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4769,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1946 u37 37),Z5360,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2763,Z6380,Z2763,Z2763⟩,⟨Z3496,(R Z7164 u71 71),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z258,Z3764,Z7500,Z258⟩,⟨Z1413,Z4977,Z1413,Z1413⟩,⟨Z2179,Z5658,Z2179,Z2179⟩,⟨(R Z2993 u114 114),(R Z6721 u70 70),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z591 u10 10),Z3987,Z7739,(R Z591 u10 10)⟩,⟨(R u96 Z1599 96),Z5092,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2319 u37 37),Z5871,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3153,(R Z6923 u70 70),Z3153,Z3153⟩⟩,⟨⟨Z967,Z4407,Z967,Z967⟩,⟨Z1818,Z5247,Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R Z6144 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3333,(R (R Z7068 u71 71) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z1201,Z4853,Z1201,Z1201⟩,⟨(R Z2000 u37 37),Z5403,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2796,Z6436,Z2796,Z2796⟩,⟨Z3525,Z7317,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3820,Z7547,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5002,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2212,Z5730,Z2212,Z2212⟩,⟨Z3031,(R Z6746 u71 71),Z3031,Z3031⟩⟩,⟨⟨(R Z694 u10 10),Z4091,Z7767,(R Z694 u10 10)⟩,⟨(R u32 Z1635 32),Z5139,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2362 48),Z5992,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,(R Z6949 u70 70),Z3184,Z3184⟩⟩,⟨⟨Z1018,Z4587,Z1018,Z1018⟩,⟨Z1851,Z5271,Z1851,Z1851⟩,⟨Z2645,Z6270,Z2645,Z2645⟩,⟨Z3394,(R Z7094 u71 71),Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1244 96),Z4911,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5476,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2834 u115 115),Z6562,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3616,Z7361,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3854,Z7565,(R Z404 u71 71)⟩,⟨Z1519,Z5034,Z1519,Z1519⟩,⟨Z2236,Z5770,Z2236,Z2236⟩,⟨Z3066,Z6811,Z3066,Z3066⟩⟩,⟨⟨Z749,Z4215,Z7819,Z749⟩,⟨(R u96 Z1654 96),Z5183,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6040 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3234,(R Z6969 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4699,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u101 Z1900 101),Z5306,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R Z2679 u115 115),(R Z6326 u77 77),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3445,(R Z7135 u71 71),Z3445,Z3445⟩⟩,⟨⟨(R Z1333 u10 10),Z4934,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z5536,Z2084,Z2084⟩,⟨Z2887,Z6636,Z2887,Z2887⟩,⟨Z3654,(R Z7409 u77 77),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3716,(R Z7470 u77 77),Z161⟩,⟨(R u89 Z1388 89),Z4960,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2162 u10 10),Z5582,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6696,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z3877,Z7616,Z545⟩,⟨(R u96 Z1561 96),Z5066,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z5849,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3133,(R (R Z6887 u70 70) u71 71),Z3133,Z3133⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4347,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5217,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2458 48),(R Z6098 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3318,(R Z7026 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u21 Z1161 21),Z4779,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1953 101),Z5368,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2770,Z6390,Z2770,Z2770⟩,⟨Z3503,(R Z7293 u77 77),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z263,Z3771,Z7527,Z263⟩,⟨(R u32 Z1424 32),Z4983,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z5679,Z2189,Z2189⟩,⟨(R Z2998 u114 114),(R Z6726 u70 70),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z621,Z4007,Z7750,Z621⟩,⟨(R u96 Z1603 96),Z5104,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2332 101),(R Z5895 u77 77),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3157,(R Z6930 u70 70),Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4511,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1834,Z5258,Z1834,Z1834⟩,⟨(R u112 Z2479 112),(R Z6154 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3341,(R (R Z7076 u71 71) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1215 32),Z4859,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2006 101),Z5415,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6448,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3533,Z7323,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z357,Z3826,Z7551,Z357⟩,⟨Z1466,Z5010,Z1466,Z1466⟩,⟨Z2219,Z5743,Z2219,Z2219⟩,⟨Z3038,(R Z6784 u77 77),Z3038,Z3038⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4131,Z7778,(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1642 32),Z5143,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6012,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3206,(R Z6954 u70 70),Z3206,Z3206⟩⟩,⟨⟨Z1024,Z4627,Z1024,Z1024⟩,⟨Z1856,Z5277,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),Z6282,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3424,(R Z7101 u71 71),Z3424,Z3424⟩⟩,⟨⟨(R u89 Z1284 89),Z4922,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2050 48),Z5480,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2839 u115 115),Z6573,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3620,Z7388,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3859,Z7591,(R u74 Z501 74)⟩,⟨(R u32 Z1523 32),Z5044,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2240,Z5784,Z2240,Z2240⟩,⟨Z3077,Z6816,Z3077,Z3077⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4235,Z7823,(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1658 96),Z5189,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6048 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3251,(R Z6996 u70 70),Z3251,Z3251⟩⟩,⟨⟨Z1095,Z4719,Z1095,Z1095⟩,⟨(R u101 (R u69 Z1907 69) 101),Z5310,(R u101 (R u69 Z1907 69) 101),(R u101 (R u69 Z1907 69) 101)⟩,⟨(R u113 Z2718 113),(R Z6334 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3452,(R Z7141 u71 71),Z3452,Z3452⟩⟩,⟨⟨(R u89 (R u74 Z1339 74) 89),Z4938,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5541,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2892,Z6648,Z2892,Z2892⟩,⟨Z3672,(R Z7420 u77 77),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34568 ok34568)
