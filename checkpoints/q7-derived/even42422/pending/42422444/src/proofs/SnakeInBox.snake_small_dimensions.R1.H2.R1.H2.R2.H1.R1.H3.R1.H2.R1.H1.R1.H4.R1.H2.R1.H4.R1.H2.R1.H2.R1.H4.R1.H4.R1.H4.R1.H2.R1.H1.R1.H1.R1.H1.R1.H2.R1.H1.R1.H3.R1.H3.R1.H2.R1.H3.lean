import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s16390 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9076545764274534137878) (lf 1106053) (lf 1106053)) (lf 125908377215173) (lf 136904835670185) (lf 725162012774154252)) (node (node (lf 14161207443) (lf 8707908122574102265882) (lf 14161207443) (lf 14161207443)) (lf 130306155323589) (lf 9445881521099733975230) (lf 909835981346619425)) (node (node (lf 1319057) (lf 9076743931454231822374) (lf 1319057) (lf 1319057)) (lf 119311441649815) (lf 3457353) (lf 9395404812)) (node (lf 7986405415) (lf 6376087631) (lf 7895909108658213191704) (lf 1107970178647539732))) (node (node (node (lf 1237127) (lf 115458787917846) (lf 1237127) (lf 1237127)) (lf 1646665) (lf 1135039063399366860) (lf 738678859641421846)) (node (node (lf 87421443301523) (lf 9224119724561060380708) (lf 87421443301523) (lf 87421443301523)) (lf 5436465229) (lf 3293449) (lf 14094180434)) (node (node (lf 22542605918217) (lf 129755526299716) (lf 22542605918217) (lf 22542605918217)) (lf 8120901719) (lf 3473761) (lf 7305649320498383061004)) (node (lf 8120639513) (lf 1827037) (lf 7895918118056491204636) (lf 1125991174495322132))) (node (node (node (lf 110511187370117) (lf 8707601877799440515098) (lf 110511187370117) (lf 110511187370117)) (lf 128106595131529) (lf 9445818463007429755056) (lf 747686059164614682)) (node (node (lf 972865490711134344) (lf 111061680865316) (lf 972865490711134344) (lf 972865490711134344)) (lf 50033618231379) (lf 3522847) (lf 747672307484491784)) (node (node (lf 8560118009301034123400) (lf 137452242026566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 52232909905947) (lf 3506545) (lf 8707754992490189996044)) (node (lf 8523341855) (lf 1892581) (lf 9297969753449839362088) (lf 1044950569250865172))) (node (node (node (lf 9731940485) (lf 107762474844186) (lf 9731940485) (lf 9731940485)) (lf 12175328519692063703115) (lf 1153058410315055288) (lf 945846092506480676)) (node (node (lf 120957017759884) (lf 7748515307749944885286) (lf 120957017759884) (lf 120957017759884)) (lf 119311307530437) (lf 3309875) (lf 9224119709167897591816)) (node (node (lf 1974449) (lf 9224480037820018114642) (lf 1974449) (lf 1974449)) (lf 8191345281055680184474) (lf 116561319460910) (lf 747680004065902612)) (node (lf 2105529) (lf 15638257863) (lf 9371909859828724056118) (lf 9076491721079005593622)))) (node (node (node (node (lf 1597587) (lf 9076680872263355498518) (lf 1597587) (lf 1597587)) (lf 8412670170696942895236) (lf 9150634525732254580904) (lf 909815644810723340)) (node (node (lf 46731190542357) (lf 129752707727386) (lf 46731190542357) (lf 46731190542357)) (lf 8707854109071898132620) (lf 2105597) (lf 1157540566243360838)) (node (node (lf 19596214309) (lf 9224416963235979001894) (lf 19596214309) (lf 19596214309)) (lf 118211661586583) (lf 3457357) (lf 7305586270103599759372)) (node (lf 135802102669463) (lf 14967070935) (lf 6715326495137909162008) (lf 909817289648668692))) (node (node (node (lf 13355901063) (lf 127553416003606) (lf 13355901063) (lf 13355901063)) (lf 57729259986953) (lf 16108011726) (lf 1157533965952270358)) (node (node (lf 7895918115861830975622) (lf 9076680879959936892964) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7583965201) (lf 3457297) (lf 15570575464)) (node (node (lf 92919941079177) (lf 111063962566726) (lf 92919941079177) (lf 92919941079177)) (lf 14564384981) (lf 3195235) (lf 90169349013516)) (node (lf 12416622761) (lf 1826977) (lf 7822230220953321111580) (lf 1107993268392067092))) (node (node (node (lf 7379382255801213173892) (lf 7231871359099246788634) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560262138234951729288) (lf 137455464243410) (lf 909815645750247450)) (node (node (lf 2080612379) (lf 8707809048879858073636) (lf 2080612379) (lf 2080612379)) (lf 118211795902611) (lf 3309861) (lf 7305586267904576503816)) (node (node (lf 1351821) (lf 9076743951245441122378) (lf 1351821) (lf 1351821)) (lf 67626072629275) (lf 3408249) (lf 8560199054298754662412)) (node (lf 12819292319) (lf 1892547) (lf 9371765736944066543656) (lf 1062977062656868372))) (node (node (node (lf 918820095555379332) (lf 8560181047596826542106) (lf 918820095555379332) (lf 918820095555379332)) (lf 1679437) (lf 1702429936633856090) (lf 1125990077601628196)) (node (node (lf 10671579287) (lf 8707755006783841157158) (lf 10671579287) (lf 10671579287)) (lf 118761551708356) (lf 3522881) (lf 9224263824355973709832)) (node (node (lf 2506804) (lf 137454792163436) (lf 2506804) (lf 2506804)) (lf 9224371956382669815962) (lf 963877534855512118) (lf 945838390622994452)) (node (lf 1153025970560958624) (lf 1892519) (lf 9372080996614564446262) (lf 7453223278585886048278)))) (node (node (node (node (lf 13221568645) (lf 108861718052886) (lf 13221568645) (lf 13221568645)) (lf 179225630408775) (lf 1941613) (lf 9396297740)) (node (node (lf 1237015) (lf 137449289236506) (lf 1237015) (lf 1237015)) (lf 14027448523) (lf 3252619) (lf 1126008769299300422)) (node (node (lf 1368103) (lf 135251071254566) (lf 1368103) (lf 1368103)) (lf 9076798002144061571270) (lf 3293523) (lf 6125012663782550487052)) (node (lf 1107989974287311014) (lf 14967038159) (lf 7379454317788934766616) (lf 1125990074983677972))) (node (node (node (lf 40133852274697) (lf 137449020801046) (lf 40133852274697) (lf 40133852274697)) (lf 114912455614661) (lf 62129722695761) (lf 1157540563022135318)) (node (node (lf 7896026205551422750854) (lf 8560181053094384680996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 14027448465) (lf 3293461) (lf 16510099574)) (node (node (lf 101716168319113) (lf 9076743949046417866822) (lf 101716168319113) (lf 101716168319113)) (lf 14564368585) (lf 3342691) (lf 8560036924712169029644)) (node (lf 16711622809) (lf 1810593) (lf 7379454321087469649950) (lf 1107994367903711252))) (node (node (node (lf 7379454317793767399556) (lf 8560036932408750424090) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 58829174317131) (lf 140204310192311) (lf 17248239642)) (node (node (lf 10671579283) (lf 127554355527716) (lf 10671579283) (lf 10671579283)) (lf 8929188018558074372242) (lf 3260711) (lf 84671522357256)) (node (node (lf 129754184581260) (lf 129755928952906) (lf 129754184581260) (lf 129754184581260)) (lf 138003676356819) (lf 3187075) (lf 115458116829196)) (node (lf 466993) (lf 15638241477) (lf 7896107283534492270646) (lf 15838576660))) (node (node (node (lf 13825720464) (lf 9224263834251578359834) (lf 13825720464) (lf 13825720464)) (lf 100344827939109294114947084) (lf 68727732019293) (lf 1157552658723962918)) (node (node (lf 14966579351) (lf 7748542329347709157414) (lf 14966579351) (lf 14966579351)) (lf 52232641470535) (lf 3260741) (lf 9076707886164538376200)) (node (lf 12349513892) (lf 14832853205) (lf 7895891089861657165840) (lf 1125982378402168852)) (node (lf 1728707) (lf 1908841) (lf 747686057956655112) (lf 9076536757075279380502)))) (node (node (node (node (lf 1122439) (lf 8707773012386257649686) (lf 1122439) (lf 1122439)) (lf 8486466157489772093634) (lf 139104396091621) (lf 2105364)) (node (node (lf 47832447049751) (lf 8560036937906308562980) (lf 47832447049751) (lf 47832447049751)) (lf 14966972619) (lf 3482023) (lf 13557309514)) (node (node (lf 126455112851590) (lf 111063828348996) (lf 126455112851590) (lf 126455112851590)) (lf 9076798001593970114710) (lf 3359067) (lf 8559982881516640485388)) (node (lf 1107989974220062870) (lf 14966972575) (lf 7896026202248525037592) (lf 1044926379994693652))) (node (node (node (lf 110511187370119) (lf 7305649328194964455450) (lf 110511187370119) (lf 110511187370119)) (lf 128106595147913) (lf 111225898279994892218925104) (lf 1107974029086474262)) (node (node (lf 84628054252200188107194376) (lf 9224263839749136498724) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16174948553) (lf 3424537) (lf 9224002615577585745928)) (node (node (lf 6789194545579406164104) (lf 129755660517446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564270233) (lf 3285391) (lf 9224119711366920847372)) (node (lf 2056347) (lf 2105553) (lf 9371765731446508404766) (lf 1062960569982205972))) (node (node (node (lf 1155085) (lf 9224119719063502241818) (lf 1155085) (lf 1155085)) (lf 58829979639883) (lf 9372058511608756486326) (lf 1157560354500165658)) (node (node (lf 15944730714125) (lf 9224434976534976888868) (lf 15944730714125) (lf 15944730714125)) (lf 48933972369477) (lf 3162419) (lf 7453223270889304653832)) (node (node (lf 7583703081) (lf 9076843034835289964626) (lf 7583703081) (lf 7583703081)) (lf 120410684874907) (lf 3391869) (lf 137448349712396)) (node (lf 1564833) (lf 15369543845) (lf 9371864823832450269238) (lf 1126035154961088532))) (node (node (node (lf 9731940489) (lf 9076707896060143026202) (lf 9731940489) (lf 9731940489)) (lf 130305886871749) (lf 140754468831452) (lf 1157560355305472038)) (node (node (lf 270353) (lf 9076707902657212792870) (lf 270353) (lf 270353)) (lf 65426780905495) (lf 3211591) (lf 129751499767816)) (node (lf 1499191) (lf 16980353237) (lf 7379517363785671557136) (lf 945840589646282772)) (node (lf 178126521434181) (lf 66527500509225) (lf 10805641224) (lf 7748380190965030502422))))) (node (node (node (node (node (lf 1204357) (lf 9224119716864478986262) (lf 1204357) (lf 1204357)) (lf 8412670172896167502018) (lf 9150666052579048063176) (lf 725164211797442572)) (node (node (lf 14161240211) (lf 127553684439066) (lf 14161240211) (lf 14161240211)) (lf 130305886822541) (lf 2105473) (lf 909835987185123398)) (node (node (lf 1351717) (lf 9224317884044176670758) (lf 1351717) (lf 1351717)) (lf 135804250415255) (lf 3195211) (lf 1125976880844013580)) (node (lf 7986405399) (lf 6376087583) (lf 8043483061248158040088) (lf 1125984577425457172))) (node (node (node (lf 1368199) (lf 9076743922658138800150) (lf 1368199) (lf 1368199)) (lf 48933166964805) (lf 17114652879) (lf 747686058896179222)) (node (node (lf 118208171532435) (lf 7453367401470543560740) (lf 118208171532435) (lf 118208171532435)) (lf 5436465225) (lf 3326217) (lf 1108000967859552338)) (node (node (lf 57727112241189) (lf 135253084520516) (lf 57727112241189) (lf 57727112241189)) (lf 8120901717) (lf 3514795) (lf 7453223273088327909388)) (node (lf 12416639145) (lf 1827033) (lf 6641584557038233780252) (lf 909834881834975252))) (node (node (node (lf 110512261177481) (lf 90170288537626) (lf 110512261177481) (lf 110512261177481)) (lf 8560262142083443769540) (lf 16846348531) (lf 1157532866709061658)) (node (node (lf 972878685320454294) (lf 9076707901557701165092) (lf 972878685320454294) (lf 972878685320454294)) (lf 185823237144659) (lf 3178789) (lf 945830694041583624)) (node (node (lf 1450149) (lf 9224480031222948347974) (lf 1450149) (lf 1450149)) (lf 67626072694859) (lf 3211639) (lf 108861046964236)) (node (lf 1564855) (lf 1990885) (lf 7379517376979811090472) (lf 14093533204))) (node (node (node (lf 10537279629) (lf 9076680874462378754074) (lf 10537279629) (lf 10537279629)) (lf 113263389532354) (lf 1153058409375531192) (lf 1044925284308811812)) (node (node (lf 1302559) (lf 107763280150566) (lf 1302559) (lf 1302559)) (lf 121510330785989) (lf 3326259) (lf 8560181037701221892104)) (node (node (lf 16174686353) (lf 129757942218856) (lf 16174686353) (lf 16174686353)) (lf 9224371956933029675162) (lf 878301994975412276) (lf 882787994900283412)) (node (lf 1450145) (lf 15638257831) (lf 9150666024534118629430) (lf 6125057705276382412822)))) (node (node (node (node (lf 106662426886276) (lf 7453376400973216923670) (lf 106662426886276) (lf 106662426886276)) (lf 8412670172895966150788) (lf 8255283307) (lf 1157554856002420748)) (node (node (lf 46732801155093) (lf 9076861018447473901594) (lf 46732801155093) (lf 46732801155093)) (lf 8707854107422429315212) (lf 2105593) (lf 1157552660871446598)) (node (node (lf 12148088997) (lf 129753513033766) (lf 12148088997) (lf 12148088997)) (lf 135804116164759) (lf 3162451) (lf 7453160222693544607756)) (node (lf 135802505322663) (lf 14967070927) (lf 7379409281792660979736) (lf 1044925280483049492))) (node (node (node (lf 13356032135) (lf 9224416954439885979670) (lf 13356032135) (lf 13356032135)) (lf 57729259970569) (lf 17047617742) (lf 909815645481811990)) (node (node (lf 7896026205551489900690) (lf 9224254832549881741348) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 14027448525) (lf 3490065) (lf 17248878696)) (node (node (lf 128104447402149) (lf 9076707920249398837318) (lf 128104447402149) (lf 128104447402149)) (lf 14564384969) (lf 3228003) (lf 7305658327697637818380)) (node (lf 12416622745) (lf 1810649) (lf 8043591149838238384156) (lf 1126007667169984532))) (node (node (node (lf 7379454313395251101828) (lf 7305658335394219212826) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560262142083443769480) (lf 1684412239320891446) (lf 1157552657918656538)) (node (node (lf 50029859676187) (lf 115459727441956) (lf 50029859676187) (lf 50029859676187)) (lf 120410819158163) (lf 3326245) (lf 9224047651573859532808)) (node (node (lf 1941669) (lf 127556905664586) (lf 1941669) (lf 1941669)) (lf 104576584825608357357895706) (lf 3424633) (lf 111060070252556)) (node (lf 17114325175) (lf 1990851) (lf 7527172394363048755240) (lf 15570108436))) (node (node (node (lf 10604380294) (lf 8707755000186771390490) (lf 10604380294) (lf 10604380294)) (lf 59928551710789) (lf 17114816755) (lf 891803996489564198)) (node (node (lf 12819095707) (lf 108862791794726) (lf 12819095707) (lf 12819095707)) (lf 120960574963908) (lf 3178821) (lf 8560199052099731406856)) (node (node (lf 2506806) (lf 9224480052113669275756) (lf 2506806) (lf 2506806)) (lf 6241820749) (lf 981891933365026870) (lf 1044917583901540372)) (node (lf 1614019) (lf 16577781959) (lf 725162012505718792) (lf 7748371183765775745046)))) (node (node (node (node (lf 13221601413) (lf 9076689879462610255894) (lf 13221601413) (lf 13221601413)) (lf 179226167279687) (lf 68727060930637) (lf 17248124940)) (node (node (lf 30238650343447) (lf 7305658340891777351716) (lf 30238650343447) (lf 30238650343447)) (lf 14027448523) (lf 3350935) (lf 945866983227408458)) (node (node (lf 30239724216359) (lf 137450094542886) (lf 30239724216359) (lf 30239724216359)) (lf 8191327264458147414166) (lf 3342675) (lf 7231817308207136849932)) (node (lf 1107989974287310998) (lf 17114587351) (lf 7895963151853741735960) (lf 891803990382395412))) (node (node (node (lf 40134926016521) (lf 9224480004834669281302) (lf 40134926016521) (lf 40134926016521)) (lf 119310502125765) (lf 62129722695729) (lf 1157552657650221078)) (node (node (lf 1253401) (lf 8707755005684329529380) (lf 1253401) (lf 1253401)) (lf 14027432137) (lf 3326229) (lf 6124949611188743929864)) (node (node (lf 128105521160357) (lf 127556637229126) (lf 128105521160357) (lf 128105521160357)) (lf 16711885013) (lf 3211625) (lf 8707610877302113878028)) (node (lf 9150418326558640242840) (lf 1777873) (lf 7822230222052832739358) (lf 1126008766681628692))) (node (node (node (lf 221197) (lf 8707610884998695272474) (lf 221197) (lf 221197)) (lf 5302231115) (lf 9372063017957968363734) (lf 1107970178647597082)) (node (node (lf 14698143899) (lf 9076843009546522525732) (lf 14698143899) (lf 14698143899)) (lf 8929206032956583854226) (lf 3309863) (lf 9224065665972369047560)) (node (node (lf 166030416937007) (lf 135253487173706) (lf 166030416937007) (lf 166030416937007)) (lf 138003676356811) (lf 3219847) (lf 127552744914956)) (node (lf 96718788214909369626001440) (lf 15638241445) (lf 8855337975369133785142) (lf 1126029657402867732))) (node (node (node (lf 13825720454) (lf 8560199061995336056858) (lf 13825720454) (lf 13825720454)) (lf 114912724082885) (lf 68727732019261) (lf 11141390374)) (node (node (lf 8191210140627843104918) (lf 8560199068592405823526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 65426781003847) (lf 3293509) (lf 9224281838754483224584)) (node (lf 1507509) (lf 14832853197) (lf 6715317483540607893520) (lf 738675003700232212)) (node (lf 1613893) (lf 66528037642313) (lf 891801246032773128) (lf 9224110709665224228886)))) (node (node (node (node (lf 10134560903) (lf 111060741341206) (lf 10134560903) (lf 10134560903)) (lf 8486430125394151096454) (lf 16175177957) (lf 135250735710228)) (node (node (lf 1252047977422454807) (lf 8707610890496253411364) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1695947) (lf 3514795) (lf 1107996569813041226)) (node (node (lf 1035927981128999046) (lf 115461874925636) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1777753) (lf 3539291) (lf 84671790792716)) (node (lf 3825655833) (lf 17114587295) (lf 9371765728147973521432) (lf 1062940778772611092))) (node (node (node (lf 110512261111943) (lf 7453223280784909303834) (lf 110512261111943) (lf 110512261111943)) (lf 128107132035269) (lf 16175177961) (lf 1157560354231730198)) (node (node (lf 101715094462601) (lf 7748542328248197529636) (lf 101715094462601) (lf 101715094462601)) (lf 14027399313) (lf 3522841) (lf 675614712372822024)) (node (node (lf 8560118009301034123428) (lf 9076861042636729712710) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16711884953) (lf 3408241) (lf 8707745985290935238668)) (node (lf 16778772634) (lf 1712289) (lf 7896107270340352737310) (lf 13556596756))) (node (node (node (lf 1946296333) (lf 7748515301152875118618) (lf 1946296333) (lf 1946296333)) (lf 6107553867) (lf 2039929) (lf 747687708901818404)) (node (node (lf 85837127663781805736280076) (lf 135250937036836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 51132995625029) (lf 3195187) (lf 90169080578056)) (node (node (lf 7583703057) (lf 9224416987425234813010) (lf 7583703057) (lf 7583703057)) (lf 138003407855771) (lf 3416479) (lf 9224479999337111142412)) (node (lf 2105535) (lf 1062977070777794724) (lf 9371900852629469298742) (lf 6051225692985136201750))) (node (node (node (lf 11879456905) (lf 9224281848650087874586) (lf 11879456905) (lf 11879456905)) (lf 112713566560397) (lf 2089087) (lf 1125991177113255974)) (node (node (lf 1319071) (lf 9224281855247157641254) (lf 1319071) (lf 1319071)) (lf 103367511432038939215052822) (lf 3260743) (lf 9224434961141814099976)) (node (lf 3825655847) (lf 16980353229) (lf 7896026197850478526480) (lf 1044919782924828692)) (node (lf 178126521466949) (lf 1621357445551554600) (lf 17248092168) (lf 8560036930209727168534))))) (node (node (node (node (node (lf 1204359) (lf 7748515298953851863062) (lf 1204359) (lf 1204359)) (lf 7822338331541218279556) (lf 9150666052579048063144) (lf 747686058225090572)) (node (node (lf 115459056910483) (lf 9076843004048964386842) (lf 115459056910483) (lf 115459056910483)) (lf 8707854109071898132676) (lf 1056889) (lf 909835985037639750)) (node (node (lf 19596116005) (lf 127554489745446) (lf 19596116005) (lf 19596116005)) (lf 122609976631447) (lf 3244363) (lf 6051207673089068548108)) (node (lf 65424633159703) (lf 6376054863) (lf 6198817661073102192664) (lf 747687700647411732))) (node (node (node (lf 1630343) (lf 9224317875248083648534) (lf 1630343) (lf 1630343)) (lf 57729259987013) (lf 139654084739278) (lf 1157516373765963798)) (node (node (lf 118209782145171) (lf 7748515306650433257508) (lf 118209782145171) (lf 118209782145171)) (lf 5436448841) (lf 3408145) (lf 1157560358258262098)) (node (node (lf 57727112241161) (lf 8560199086184591867974) (lf 57727112241161) (lf 57727112241161)) (lf 8120901705) (lf 3539297) (lf 7748371178268217606156)) (node (lf 12416639129) (lf 1827025) (lf 7379454319987958022172) (lf 945863679390810132))) (node (node (node (lf 110512261243017) (lf 9076536759274302636058) (lf 110512261243017) (lf 110512261243017)) (lf 7969930299079227113608) (lf 16577880275) (lf 891801247240732698)) (node (node (lf 972878685320454280) (lf 9224281854147646013476) (lf 972878685320454280) (lf 972878685320454280)) (lf 185823505580115) (lf 3195173) (lf 1044909887320129544)) (node (node (lf 1450125) (lf 8560235117180634153034) (lf 1450125) (lf 1450125)) (lf 50033349713947) (lf 3252619) (lf 9076689873965052117004)) (node (lf 1564831) (lf 1876163) (lf 8855256902879259574312) (lf 1108000964973576212))) (node (node (node (lf 13758505101) (lf 9224254827052323602458) (lf 13758505101) (lf 13758505101)) (lf 119860459299010) (lf 2056315) (lf 11007172644)) (node (node (lf 52231030431767) (lf 7453376409769309945894) (lf 52231030431767) (lf 52231030431767)) (lf 990910679573217476) (lf 3350935) (lf 108860778528776)) (node (node (lf 20535754804) (lf 135255500439656) (lf 20535754804) (lf 20535754804)) (lf 9224371956933029609626) (lf 954870335466537012) (lf 891795194289242132)) (node (lf 2105521) (lf 2023655) (lf 9372026953419035902006) (lf 7231862349700968775702)))) (node (node (node (node (lf 9463472261) (lf 8560181045397803286550) (lf 9463472261) (lf 9463472261)) (lf 1630279) (lf 7315742795) (lf 9395511308)) (node (node (lf 1243039680132481045) (lf 9224434971037418749978) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 8707854109071898083468) (lf 2105585) (lf 13288874054)) (node (node (lf 15369314469) (lf 9076861025044543668262) (lf 15369314469) (lf 15369314469)) (lf 122609976533143) (lf 3195219) (lf 8559964867118130970636)) (node (lf 135801968320663) (lf 17114587355) (lf 7895918115857467949080) (lf 11006148628))) (node (node (node (lf 1122313) (lf 129752439291926) (lf 1122313) (lf 1122313)) (lf 99135754527527676485877768) (lf 17047535822) (lf 945844442500841494)) (node (node (lf 7896026202252887867526) (lf 7453376408669798318116) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 14027448521) (lf 3178773) (lf 1157560359734657128)) (node (node (lf 128105521160359) (lf 9224281872839343685702) (lf 128105521160359) (lf 128105521160359)) (lf 16711885015) (lf 3260771) (lf 7453232280287582666764)) (node (lf 12416524441) (lf 1810641) (lf 9371765730346996776988) (lf 909835981346619412))) (node (node (node (lf 7379454317793297612932) (lf 7453232287984164061210) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560262142083443753096) (lf 1684415537855774774) (lf 1062938033081122842)) (node (node (lf 6107144219) (lf 9076743930354720194596) (lf 6107144219) (lf 6107144219)) (lf 8929206034056162730178) (lf 3162407) (lf 6051225685288554807304)) (node (node (lf 1941645) (lf 9076843030437243453514) (lf 1941645) (lf 1941645)) (lf 138003542139091) (lf 3473785) (lf 9076707888363561631756)) (node (lf 17114325151) (lf 133056343867586) (lf 963870381587218478) (lf 1108013059601661972))) (node (node (node (lf 113260302041222) (lf 108861986488346) (lf 113260302041222) (lf 113260302041222)) (lf 42336231399437) (lf 17114816731) (lf 909818394999078950)) (node (node (lf 14966579355) (lf 9076689888258703278118) (lf 14966579355) (lf 14966579355)) (lf 120960776315076) (lf 3195205) (lf 8707773004689676255240)) (node (lf 1482805) (lf 8389369941) (lf 1144021519950659638) (lf 10066509844)) (node (lf 1630403) (lf 16577781927) (lf 725164211529007112) (lf 8560027923010472411158)))) (node (node (node (node (lf 13221798021) (lf 9224263832052555104278) (lf 13221798021) (lf 13221798021)) (lf 179226167328839) (lf 1639371844329750604) (lf 1125988426924900364)) (node (node (lf 47830836387863) (lf 7453232293481722200100) (lf 47830836387863) (lf 47830836387863)) (lf 13893198023) (lf 3416479) (lf 1157552661139882058)) (node (node (lf 161631296618535) (lf 9224480013630762303526) (lf 161631296618535) (lf 161631296618535)) (lf 9076770979996205891734) (lf 3391829) (lf 7305604284502109274124)) (node (lf 1107986675685179542) (lf 14967038111) (lf 8043591147639215128600) (lf 909818389160312852))) (node (node (node (lf 1188989886728896521) (lf 6125057707475405668378) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 128106595147973) (lf 13577380161132188991536) (lf 1062938032812687382)) (node (node (lf 13745439023113) (lf 108862657576996) (lf 13745439023113) (lf 13745439023113)) (lf 16174948557) (lf 3211543) (lf 7453115184498247565320)) (node (node (lf 128104447385737) (lf 9076843028238220197958) (lf 128104447385737) (lf 128104447385737)) (lf 14564368537) (lf 3178861) (lf 91268860657676)) (node (lf 1564827) (lf 2105561) (lf 7379517371482252951582) (lf 945866977925742612))) (node (node (node (lf 614413) (lf 91269800181786) (lf 614413) (lf 614413)) (lf 6107537483) (lf 9372063017957968363702) (lf 1107974029354909722)) (node (node (lf 14698111123) (lf 9224416962136467374116) (lf 14698111123) (lf 14698111123)) (lf 8929206034056095482002) (lf 3326247) (lf 6125057697579801018376)) (node (node (lf 3288719377) (lf 137452510462026) (lf 3288719377) (lf 3288719377)) (lf 122610245001371) (lf 3244411) (lf 129751768203276)) (node (lf 1564857) (lf 15906676933) (lf 9150485880549023481910) (lf 16509747220))) (node (node (node (lf 10035389090458612408332) (lf 8707773014585280905242) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 114912724082829) (lf 14020102025498287898684) (lf 17248337958)) (node (node (lf 270367) (lf 8707773021182350671910) (lf 270367) (lf 270367)) (lf 47834326425623) (lf 3342661) (lf 9076743914961557405704)) (node (lf 1482916) (lf 14832853149) (lf 6715326490739862650896) (lf 882790193923571732)) (node (lf 46734412161093) (lf 66528037642281) (lf 909815644542287880) (lf 7305658333195195957270)))) (node (node (node (node (lf 11208302727) (lf 9076707893861119770646) (lf 11208302727) (lf 11208302727)) (lf 8486466154191170060422) (lf 16175177933) (lf 725164212468531222)) (node (node (lf 1252047979033067543) (lf 91270471270436) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1695943) (lf 3547567) (lf 1157560357721391178)) (node (node (lf 126456052375686) (lf 9076743947946906239044) (lf 126456052375686) (lf 126456052375686)) (lf 5973401685) (lf 3318163) (lf 9076491715581447454732)) (node (lf 8120639541) (lf 761937) (lf 7896107267041817853976) (lf 11140382740))) (node (node (node (lf 84122371432581) (lf 7748371185964799000602) (lf 84122371432581) (lf 84122371432581)) (lf 128107668906181) (lf 16175177937) (lf 1125988427595989014)) (node (node (lf 119307280507017) (lf 8560199067492894195748) (lf 119307280507017) (lf 119307280507017)) (lf 16174948497) (lf 3391773) (lf 693629111150739464)) (node (node (lf 8560081976655523119240) (lf 9224434995226674561094) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1794139) (lf 3441009) (lf 107761535320076)) (node (lf 8389107741) (lf 9445732885817342951584) (lf 7527082322370501181480) (lf 1107996566926999572))) (node (node (node (lf 5167521805) (lf 8560172040397571784730) (lf 5167521805) (lf 5167521805)) (lf 7181295691) (lf 13872528070709319761976) (lf 891802896977936420)) (node (node (lf 87971467575436) (lf 137449960325156) (lf 87971467575436) (lf 87971467575436)) (lf 46734814781461) (lf 3227955) (lf 91268592222216)) (node (node (lf 1450153) (lf 129756465823826) (lf 1450153) (lf 1450153)) (lf 138003407790235) (lf 3383707) (lf 693636807732150292)) (node (lf 1515697) (lf 1908967) (lf 8043744286519220420662) (lf 7231817313704694988822))) (node (node (node (lf 7674638256168252833928) (lf 115459056353306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 121509793849485) (lf 17114816759) (lf 1157554859760517188)) (node (node (lf 1319069) (lf 8707809049979369701414) (lf 1319069) (lf 1319069)) (lf 119311441748167) (lf 3293511) (lf 909804095509004300)) (node (lf 4228309031) (lf 14832738461) (lf 9371765723749927010320) (lf 1062934181702746132)) (node (lf 117111747322053) (lf 136905372803301) (lf 1107974028146950152) (lf 8707610882799672016918))))) (node (node (node (node (node (lf 1597575) (lf 107762206408726) (lf 1597575) (lf 1597575)) (lf 8412634141899923931268) (lf 8855486620552901755048) (lf 891801246301208588)) (node (node (lf 29139004497941) (lf 9224416956638909235226) (lf 29139004497941) (lf 29139004497941)) (lf 8707800064226900869260) (lf 2105599) (lf 1157536168196784198)) (node (node (lf 160532187643941) (lf 9076843010646034153510) (lf 160532187643941) (lf 160532187643941)) (lf 135804116164807) (lf 3293515) (lf 6124994649384040972300)) (node (lf 135802102669479) (lf 8523603999) (lf 6641539518842936737816) (lf 891802890870751252))) (node (node (node (lf 11208417415) (lf 8707908120375079010326) (lf 11208417415) (lf 11208417415)) (lf 40136939708425) (lf 17047617766) (lf 882794047717539862)) (node (node (lf 6715326495144419672198) (lf 107763145932836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7583965257) (lf 3440913) (lf 1157554862176436328)) (node (node (lf 57727112224777) (lf 8707773038774536716358) (lf 57727112224777) (lf 57727112224777)) (lf 8120901657) (lf 3162467) (lf 8707601870102859120652)) (node (lf 16711622839) (lf 2105567) (lf 7527082315773431414812) (lf 13153894420))) (node (node (node (lf 6198790635083801870468) (lf 9224110711864247484442) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560226109437932765320) (lf 16846315731) (lf 1157533966220705818)) (node (node (lf 1269787) (lf 8560235096289913225252) (lf 1269787) (lf 1269787)) (lf 185823505596499) (lf 3260709) (lf 9126969352)) (node (node (lf 1941681) (lf 115462277578826) (lf 1941681) (lf 1941681)) (lf 67626072694811) (lf 3342711) (lf 9224263826554996965388)) (node (lf 2089151) (lf 1990887) (lf 9150404808059149271080) (lf 1126015363751493652))) (node (node (node (lf 13758603405) (lf 7453376403172240179226) (lf 13758603405) (lf 13758603405)) (lf 119860593516738) (lf 69827243630683) (lf 17248321572)) (node (node (lf 10551960982613844549658) (lf 7748524314949199642662) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 120960776315090) (lf 3473729) (lf 9076689871766028861448)) (node (node (lf 20535754804) (lf 9224480049914646020200) (lf 20535754804) (lf 20535754804)) (lf 9224362949183415074970) (lf 954870335600754742) (lf 909809593067159572)) (node (lf 2105505) (lf 1892551) (lf 9372062982216054931510) (lf 7305649325995941199894)))) (node (node (node (node (lf 11074084997) (lf 8707754997987748134934) (lf 11074084997) (lf 11074084997)) (lf 1468220762757857351) (lf 8255266891) (lf 10805673996)) (node (node (lf 1243039680132513813) (lf 135250265948186) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1695823) (lf 3219847) (lf 1157560357452955718)) (node (node (lf 1026919682362613892) (lf 9224434977634488516646) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 135804116066455) (lf 3277139) (lf 82472767504396)) (node (lf 855785096552431766) (lf 14967070879) (lf 6641584554839210524696) (lf 1107975676205760532))) (node (node (node (lf 22541666230281) (lf 135249997512726) (lf 22541666230281) (lf 22541666230281)) (lf 99135754527527676485861384) (lf 1974385) (lf 945838393777602582)) (node (node (lf 7896026205551489900678) (lf 7748524313849688014884) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16174948559) (lf 3277077) (lf 17248911468)) (node (node (lf 128104447402121) (lf 115462009143366) (lf 128104447402121) (lf 128104447402121)) (lf 14564384921) (lf 3309923) (lf 7748380185467472363532)) (node (lf 16711622825) (lf 2105565) (lf 8043735265026314502172) (lf 13288128532))) (node (node (node (lf 7379454317793767399558) (lf 7748380193164053757978) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1663051) (lf 136905775308983) (lf 10805788698)) (node (node (lf 6107160603) (lf 9224317882944665042980) (lf 6107160603) (lf 6107160603)) (lf 8043744303020015894674) (lf 3211559) (lf 7305604282303086018568)) (node (node (lf 15906152589) (lf 9224416983027188301898) (lf 15906152589) (lf 15906152589)) (lf 138003542139083) (lf 3539321) (lf 9224281840953506480140)) (node (lf 1056831) (lf 15906709733) (lf 9371765743541136310324) (lf 1126027458379579412))) (node (node (node (lf 13825605766) (lf 9076689881661633511450) (lf 13825605766) (lf 13825605766)) (lf 59928551661581) (lf 1144052860663513306) (lf 1044926383820439590)) (node (node (lf 12819095703) (lf 9224263840848648126502) (lf 12819095703) (lf 12819095703)) (lf 1761367) (lf 3227973) (lf 111059801817096)) (node (lf 3557072917) (lf 8389369885) (lf 963886881576763476) (lf 1107967979624251412)) (node (lf 1663171) (lf 15503777959) (lf 1157509775756574728) (lf 90170020102166)))) (node (node (node (node (lf 882795696314450053) (lf 8560199059796312801302) (lf 882795696314450053) (lf 882795696314450053)) (lf 118211393167559) (lf 1639378441399517260) (lf 1318932)) (node (node (lf 47832447000599) (lf 7748380198661611896868) (lf 47832447000599) (lf 47832447000599)) (lf 13893198023) (lf 3449251) (lf 1062960573539254346)) (node (node (lf 161631833489447) (lf 108864805060676) (lf 161631833489447) (lf 161631833489447)) (lf 9076798002144061472918) (lf 3359063) (lf 7453178237092054122508)) (node (lf 9076653869361651826838) (lf 17114587343) (lf 7379517368183718068248) (lf 945847186716147732))) (node (node (node (lf 1188989886728962057) (lf 7231862351899992031258) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 110514274869385) (lf 13577380161132188794928) (lf 10805755926)) (node (node (lf 84628054252200188107210760) (lf 9076689887159191650340) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14027432081) (lf 3277079) (lf 76974940848136)) (node (node (lf 128105521160329) (lf 9224416980828165046342) (lf 128105521160329) (lf 128105521160329)) (lf 16711885001) (lf 3244397) (lf 9076545758776975998988)) (node (lf 2056383) (lf 1777825) (lf 7896026205547059920926) (lf 1044946171204288532))) (node (node (node (lf 614427) (lf 9076545766473557393434) (lf 614427) (lf 614427)) (lf 7181279307) (lf 9150697582724241866934) (lf 1107970179386490906)) (node (node (lf 981871590655615122) (lf 129753378816036) (lf 981871590655615122) (lf 981871590655615122)) (lf 1744981) (lf 3506479) (lf 7305649318299359805448)) (node (node (lf 7583703087) (lf 127557442535506) (lf 7583703087) (lf 7583703087)) (lf 138003407855819) (lf 3277179) (lf 135249326424076)) (node (lf 1564849) (lf 15906676901) (lf 9371846809433940754486) (lf 16778215444))) (node (node (node (lf 82209907429036952849055752) (lf 111061009776666) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 121509793849541) (lf 140754468946140) (lf 1107976778603741222)) (node (node (lf 270361) (lf 111061815083046) (lf 270361) (lf 270361)) (lf 65426781003799) (lf 3162439) (lf 127552476479496)) (node (lf 12349513892) (lf 14832804045) (lf 7895918111459421437968) (lf 891797393312530452)) (node (lf 178125984563269) (lf 62129453998121) (lf 1157554855733985288) (lf 7453232285785140805654)))) (node (node (node (node (lf 13355786375) (lf 9224281846451064619030) (lf 13355786375) (lf 13355786375)) (lf 8486466157489704943750) (lf 16980484301) (lf 1157509776696098838)) (node (node (lf 1252047979033116695) (lf 9076545771971115532324) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1827023) (lf 3211529) (lf 1126010968322555978)) (node (node (lf 1384489) (lf 127556503011396) (lf 1384489) (lf 1384489)) (lf 5973401673) (lf 3375457) (lf 7231862344203410636812)) (node (lf 8120639529) (lf 106390194915959185433296928) (lf 6641539521041959993372) (lf 1107976775717404692))) (node (node (node (lf 110510650499205) (lf 8560027925209495666714) (lf 110510650499205) (lf 110510650499205)) (lf 119310502109321) (lf 16175145137) (lf 738678859909857306)) (node (node (lf 828750302635278472) (lf 8707773020082839044132) (lf 828750302635278472) (lf 828750302635278472)) (lf 1728595) (lf 3490079) (lf 738665108095533064)) (node (node (lf 8560118005452542083208) (lf 135253218738246) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 51133398278171) (lf 3482023) (lf 7453376395475658784780)) (node (lf 8523341871) (lf 2900074) (lf 7822230227550390878248) (lf 1126010965704917012))) (node (node (node (lf 42333143965709) (lf 8707745992987516633114) (lf 42333143965709) (lf 42333143965709)) (lf 7181393995) (lf 136905775456441) (lf 909817295487451172)) (node (node (lf 120957017759898) (lf 9224480012531250675748) (lf 120957017759898) (lf 120957017759898)) (lf 12544200349672429617172) (lf 3277107) (lf 9076545756577952743432)) (node (node (lf 1450129) (lf 135254024044626) (lf 1450129) (lf 1450129)) (lf 9224371956933029675210) (lf 954870334661230632) (lf 738672804676943892)) (node (lf 1515681) (lf 16577798375) (lf 8855401025763917086774) (lf 84672461881366))) (node (node (node (lf 10403111059) (lf 9076743924857162055706) (lf 10403111059) (lf 10403111059)) (lf 130305886871693) (lf 17114783967) (lf 13154656324)) (node (node (lf 1319065) (lf 115459861659686) (lf 1319065) (lf 1319065)) (lf 135804250415315) (lf 3342663) (lf 945832893064839180)) (node (lf 3691307031) (lf 16980353181) (lf 6715317487938654404632) (lf 10334978068)) (node (lf 125907840344261) (lf 136904835899593) (lf 1125988426656464904) (lf 91269531746326))))))
set_option maxRecDepth 524288 in
private def p16390 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x179401585d707e600ec1dc83af03c2010c2ec828d00b201942be805f033e067408585c88087104c0fa867c805700ec243848d0bca12242f4802b0bb2104c357402b890e00ac2e48043005a0ed40f381e11315019e03f800a8057010c016803b090e0ee41da83af086a173c2be802b051a093402c83f100be0742022c487091a1794154815b01f2122c2f384830089017e243848d0bca0aa40ad80f90916179c2418323008b11742a58497094e01d2015c487091217a421a8043005a122c2f38483076a0ebc0f381e103e607f42ed832306da00ac1f8845d0a92125428a82df018a166c04482c88057010c01683b9076a07940f0824b028200ac1f7811c808717ec243848d0bca122c2f382e507ea172424485e90906056402280430b3615f407b82a900ce1764209805f00b201dc255849b0a8210da02fc487091a179424485e9082600ec305805f016d019e243848d0bca122c2f382e507ea1724021857d008a166c23a815900ce021a05bc9c90b59019e243848d0bca0aa424585e7064e03dc02c8077094a129c2548495092e126425e84b909ce148405b80db00ce16b206dc0910912121c2f48483074e079c0ed836f037a0e7c06d81d301ca031c07985b885cb10d4172839d064110d6243848b0bce0ed40f381e1034211d433342e58bf6121c24585e70bb60c8c24485e9090611742a58497094e12342f284350826176401d83b9075e0564172828d04821aaa172c05900ca15f407c82e4886b00ec243848b0bce12342f284830bee056421a853d092e152c23a84390bb60c8c22e453b92ee13da23ac19f03421724022859a887300ec2fb86a704820c8221ac487091a1794241843482b305640ad85c9008615f21cec03b090e12342f284890bd207f42ec84130bee09043534321876a0ebc17642e5855201da01dc65100760f3c35541d185da176a01dc4870916179c2468489076a0ebc210803b03a20c8c19285db05ca175a0e8c48d0912108424383af03ce0744164c5ad00ce03820e8c6510822121c24585e7091a179424485e909060ed40f381e106de06f423a80410ab207440cf81a1092a17242cd853b018a10e402282a70bad01060de836f08ba11d42a4855b0ab100ee24684890842194420884870916179c2f285e909060ebc0f3803b0b92067c0ac804108ba15242a58495092e156429e8439073a0aa423a857d037a01944e34041890e122c2f3856d076a079c0f0832106460c9419385e10bb6175c2cd82c9018a184c020800a9317173c2be802f0ccf03142cd45cf8772079c0f2806500f913ce2658108880713240bbc51d09e500ee01d81768217042c2e741778916123432884030d5500ee0f281e1029605340bb803b004604e2328c4870916179c24685e507ea17240f0810b0296121c2e789c30ccd12ee24e84ba8c3307dc275c3bf09d615462a88526810f121c1d781e701c216b430c81e102ee184c2cd808702e6173a309c3b503ce0784061801b018905de243856d075e079c0f086130016186407085ad1316199c0bb89c48c27184c24389c90ca216b24e4c3af03ce03824e3c0e10b5919463288487076a079c0f0807f02e6030c30c85cf010e166a328c65101b218624e2c16f0b9d262e24383b503ce07844c5800f0bb60314044859a938705bc30c49c187ca10924dfc3e7043d17be07480d689ab13542f78212937b020c00549bb890e0e5c1de421f83da087a06fc0fd01bd1106246844093730dc41b9820a936f07ac1044525893a149225ac553096926d61e8820893670afc04242e583fa0b920b8c4430799042e085817093230f3c1e640bf81fe02fa4c6c3e507991a760f782668d0f11f41f28458843307b410c45558a8a155228bc55d0a2d14d62a885348a5314a41df465989a212de29c84b68c97079400a801302a113f628e84fc8c8f25f4266449389261352321c4d50c3f08542f7c49309fd133e088848d0916122424383af074e133c22183e508de2644212845308aa0cf41b0828f05de05e414a816b1336136c344848f891e13e627c8214899f123424384cf0782109a267c48d090e10ac2468489090e133c23783c7084d133e14d84ce88070f7420144cf851e04440ed81e103220ebc1d3836103e2111c1e683e707ba133c32380570d0d133e1d783a706c207c426786590c9606042f1821504220be411282290c3e190c4d985ee8d2b004400545e3931a13e2267c4cf00ae1a72267c9830302136c24784cf09f2045c10883f700ae1a521fbc48d09160fdc1fc85e29367004400c89b18102002a4d7c2f3135b08544d5c2c7135313e42a9850c8997124c26549a783de004c13d820a934b25dc28544ad8aa212b24d1c18105e6266a4d0c01b0015144628e85108a5b14b41df499f877e0b14296c52d0a1f14e4287499d877e133c2a9852893370b1c4ccc16b132f144428e84e0932b06044bcc3bf12f205aa4c9c01300152646245848703c2076c22984550616063a4c7c4cf131b123c26d816a93170ed41d7801505d9262606c808e930f123c2678116930b05fc31d4983830205aa4c0c52d077d25fe26c897d8aa2130a4bdc3bf02d225e629684df8a72137a283c079003201ba282c51d0a0d1246248850492ef154427549758042002a4b9c019001525c6294852b8aa613e2248c4910a560efa4b7c553099d25b62468487084d) (q (ReplayFast.packedGroup 6 0x37c03441d5889e0752228c0810616111416841cb8726072c22883828b470cec061458f86760e9a11ec58f0b7e02242d140af847a1022055c0ab000a02ba2e7c35704c91736221898c89cb0a0c27245c987ba10ec214434d86e60ddc169402b80560d32159c02b05650aa601582a8877b00ac1de41e9805607a22e3c02b023204740a381a303d1054e19e81528b8b09a414782628b730cf434e45b7851e08422d0c5a1012616021adc08306b6035a2d6c0790091081617382048a0b1414264459b92fa041a248c49104c115f64c0856d89be059a21ac4350829148600c8520803b0074005455d84f6098a271c4470799105e27184168a8b15140b4416d823e05b22adc01f03e915662548214897b12f434e4557803e08722a9c4eb03f115461eb83cc8a9b007c005454b86860b1a2a4c17f12f115164cb82c48a8704142a0c987098904a60948540808b08940224541803a046229fc2f5091114f611284d489ef14ec10844d58422135427b4539844a18621b2c37106c9116e22d844a8a6f05e408d45338302045a298c185022d14be177852d85ae0b42293c3dd0799149615784408a47060c0b5452183e226f228fc3e7043514760c081668a330ec41dd80fd02020a14034416d82da043a267c181022e047c267810e8a2b0f8c0954509885e0fea280c2f3042504ae095811889f308ac24244e985860884177821c8983090426043af875e11ba0eac1a707390666040876a832b06640ea819489cf08940fb4351824a045a1a6c34d06a20ef2272c013040d138e29a805e89af111c16a44d592ee07da267c16d02cd0ed612083b4846308c410d44c382420412260c011076912962528214897f01dc10944bd867a0b1a25cc1eb07a20f32259c22105ae26da1fcc44b07f2045a258c225042512be11482128917122c1df44ab840e082c11082d7042612a64d482c2886703a415341938346064a0e9c43303a5129e1138212894b0a3c22684a388f610b2250c8a7093f0b743c6449d84d60b740fd449b82de126206dc0db0585122616e84888933059c24bc97f021112561ec80150415123613581fa8917144416144898586121e4d281fa890b09ac0fb4483868a0b1a0dec01103791176242845c817303dc05c448189ca138a23cc4e5096511de27284a288eb147425844638a3a1282230c53f0a1110e62ae8518886f14e425744358a8a14da201c5530a650fde2a9849e877f14bc1df439f8a420e7a1fac51f073d0fce0f5899281cf03d407342df89120b7a104c0130411056e00a815a859307ac16443b983d626e21dac1eb136901f6080807c840f07ac10340dd81fa0372131c1ef04c503ce07d80f2840b07ac102420b83d6082a168c1f105a10b3e0f882ce859b07c4166420383d6080a10ec1ed0439086e0f6821a85a707c416942d583e20b52062c0ff0189030607f80c0818703fc061426583de09921d7c48908f10e9e2458462873b122c2304383890e1202043c1eb010d074e0e9839f0a4a13a21bcc3e7053a009410f426783de099c069807286df008c08e432783de0f32015c02b12d902de05b816a864b0be410a424986b2099a0f3c4db1305078629c855683b700444d0402b87d200aa0dfc10902af0efc2a884c280570f9c01581b9099e19d2015c3e50055054e147869c816f187c271404180420dba015c1db03c206442468487076a0e9c1ee842b051e06ec063804100fe03540688083062e02dc015815302ae0e743474157864e0de20a9c5cd0bbe16dc2ee81bf02ae03d41c180e702a612fc29184d68083076c0f081910792010412481e7016e0c9433886ad0c66260c26d85530d160be427c439d8d120bdc314432785e60be431840b7864e18940c180b686f31a9417a863a83cf03a401081e7054d0dbe03f80e901610db629682c6864b1234245832507ee174c1fa85d4864f060405b4325891a122c2e285c707e6170a191c99d022d079e1e4800b03ce0ed40f080a7007a0312190c02101d201ca176c531077d0b96177821484930f241dc83b50486092c028c0190d29013e0288001009d091e12383b304910ace159837307790b7e1bc847681c303f407041e588860792043c01107a2021a164c3d5040d0aa61958391055a0ef2153c02100d5019e0108066845f135408b420984f601a20fac00d001507961ef83cc83a307b40088237040d06f611b804c834307b414b8266833f1274260415b87b208220acc3dd084d01d61cf80750a421264254410b889a136c072c5530a85036e4cb8166816f261433c40878482081a03bc971077d018e27581fa80bf149c1df404583ee100c08240438a7e1402020c1e503c204ec0a0803b801e25ca015c4870916179c021859b034212342f2802b0bae0fcc19282a7007612242f4848307720ebc357845d082615342ec84990a020114117804103e60a32022c4870086166c01585d7005a00c42e7857c8087121c01d80430ada0ed41d781e703c20bb417380c30c26192c4d8404180b2121c24685e50916179c01585d707e60c941538483034211742a58497008203dc25385ad00c615f40ad807680830164243848d0bca122c2f3802b0bae0fcc19284890bd2120c0208045082615f403285d88087121c24685e50916179c01585d707e615b4021805f0026021a02fc9b50d55010e24484870bd2122c2f385db091a) (ReplayFast.packedGroup 6 0x17524c2c98500bd25ee205897a938b05bc2be447788ee141a4e1c22706730b7419c41ad80f2001400181ac89df089c108447788ee0e640e280f2835b07740d6804a88ef001403c806a817f02fc0234435886a13ba115c0b504560eb423b8036819b0bd410a408f819a023a247c2f5091e19e24dfc2dd137d270616e866c937f0a6c336453b85ba089419cc1f90a76030e17a8212817f02fc0618339009526f61d083ab062526e61c583648ab70f142ad49b5881a13aa4d8c17f0931264e1e183c11325265e4cb82c2934b13fc27a825105d9268600283c1028a04740e181e88bef00142fb42fd87860f0417e868f05a1174e34e863f0ba5266e04b808c884b0f0c1e08425083211ba325c4f503f1114e22c861908a515b6083854f8ada131a0e0c1c1033e153a2fbc3c10232047409685f6858b07ec32582c4932711f422a498b820e14de08f853702cd261e285898592fa175224ec40d09d61272159c2950d3a0acc131497f85da132c2614971824200da4b6c34f04c90a461b8837704c909d6148827504c51abe27e85110d5b085425ec28f09791aae11281f90a761402353c22509ef13dc0fc46a5878a1a7e00689a0869b0d5c2e7834d0d391a6e1b883bc8d2f018c12a899e834f16fc0d385a28473007c11c821c8d2707ec12a82c48b37059c090859b09b10bae187802904390ba617583ab05d11a4627e817704a1191e32381068d1705fc0b5468785ea12fa341c40d04d6018a33dc343081e267a0a9c15303f109fe1a3854484fb0d5c2e7827f04fa0eba336c2630d3a09a419e85dc8cd7267c031864b867a09a4132463b85ea0b0c286850b0a5625dc0fd85c504290e9e01283a68c5307ac32545ad83d618ea1b4c3dd06d108161558204815f0f4405741dd801a16b209fc023023104f609f81dd0279182e30586288b7f110c34345a3888616fa0dec01f037915c61f085708b1f06c42c741d5865a0752272c3d509c912a60d885a2871b071c1c644058a020bcc25443ad845607e20d6c1ad01850da621d8404840b0eb41d982ad040909c61b5827086cf0da41d083668cd303ec07f8001000602a225cc3dd0971056621d81588cbb111418382d48c9b0a6c34e427f84fe099210dc2f30ab1011609180448237046c0268409034a168a0a9c4ed09e214ac287821102a60b1207bc0050436087c11082ef0d1503d607b80f505ea026a25fc225097d19261ca80f280fb057c03e42b3937e0acc28f4645843a0ab410f463f84ca0aac34e4557846e155a2f7c0030bdd09260f782488c7b13d428982dd0c2a09540fd45d582de04221a6c2ab088e0d3422384d70baa0b4a128c1f704a2084230ac2dd0589056e0f5815a8c1300344b9460787be12e2300c02500d909861d883a904c20afc282836103720d7a247c48f0a19100620082428bff040407d85e08beb11f44e04049809e0124007813a8bdb0bdc24445d785ee266a2e1c2f305ea18e22c2c2f502fe266a2bcc221023e1022130c50504c115561db8101077603fc023804f0022090a282c10101f60a6c0384503820203ec012829700d9125e3238104870f05bc192c49702d1098608080fb01fa0cf4130806b054e00040118069064a015402b86010c0a180c0dc8615081e1522192c10101f601c4147806b004a006401182a70d2614140dc869f064a102c1c3814b0d2d098608080fb04c201aa248c5eb02421882130c269067a008c00c8025004212440ef810101f6078c282805500ae187430186410bda19140a4814d027218fc32680710242103414785850a060982282c10101f619240298609029201c4147838689bb0f9423dc44507990c960ec81df004600840c78025020203ec33686830c561a7c0bf816b09b61374038852b0aaa0a3c10a832508d20bbc34d847b07ca111422c4491867a14140dc83bb07620a2401080250032008c134810101f6052c038828f070e01542488606870f077c0f181390cda17d4341862b0cbe15e41c34505829a008c01280fb003204040108269067a05240dc8071051e170c34886830cba19ac2f9840f0986141413045c3892219b431586970d3e05fc2c8c40b12f112460ef81e302721644248867a8b23124431e86690bae17fa2bcc1210b0a1312248c40f09210e1e33685f50986197a0e0c3870382039a2bbc0fb01fe16c40498590805f040407f85c30b2e00bc2bc45718472007c10d43198aee024c2b8431586320e8c18a469583e207b419583108d1f0cc4194821c8d170b0c4d281f88d130a5c131467d87da05c233cc2f5058511e623c84f48ceb0f640874671844e13520d3c1a703d107961e981e48ccf05240a5828c871b0e3423683828ca30a6c131464b87120ef4195832902b518ee154839102b60ca41de463384c618c634e821b043e0ace1c482b286fb0df407043a7800a008426b82d306520c5a19bc337074d18a6011862587d20472145c30f01590a1e14583ad050d11de23b84f48c3f089c0fb460b80460fa430542b386560aca30cc1a7074d184e0d185e88c1704642fdc1a30bef070c2f4c15d03d1179e01185e587d204622f0c02300d5177e08080fb00d517760fd85db934a0b122ecc2f51359175e0908585098a130a2c2c0fb01fe14ac4b78215022e025c04c85848bab0ca42e9c391077916fe1f2847d08a5034e0e2838f01a603ca227c079001a))) (q (q (ReplayFast.packedGroup 6 0x11dc3ee86ee8f93035446080050f760b7432589e502de088411384750dde1f2404647dd844e02d44b847c9816607723afca01112914fe2db850689ab14fc3ee84d50e77015438d44d58fba13541e9853f01aa1c5c43982250f9213b427a81770a5612041df840b10f60434426816b042605e40c082ef0b7e21e229fc4d5010601fc3ee875f07a61cec135840d0a7e089424e83bf0eda13f4061475f81aa0f4c3af483188161efa3eec14909a91d7e4a387bb103614ec4a5473b80aa1d42343c0d50f75135626a884300fe020c26a80d50e760894343849911760ce43f44687810603543c4875f0f861034343473b8106135406a89a9093e1a0c46044d589aa035443b840d0e4f2854176471f89fa279a325c2dd138e192a26ac07f0106035426a840d0e3e25e4176817f138e275238fc0d5010601fc26a89ff13fa17de4e3863c89ab206c3dd8947130e0b7433c4499881a09ac29c40d581aa020c2fb89fb13ea126426a80530e3e0f5c1ec873a8e3f1c7c1ea872689ab27341eb84d4893327d42fb89fb0fba014c24c47dd93ea0354040808310620f643ee8a1910ca1522418c0d5010617dc04087db106205fc508897893eb27dc0298a1d07a6035404089fb0e1e1d4c4fa8a0c93ef28741e980d50106020444187df13ee27bc42a817f141128762fb89fb143a014c3944a1d81aa020c2fb884293eb05fc4fa8880941312040b549cd906e0f54420491b91ae0f5445348e1879e2342345c8cb07ae257206ac0d513f61d4447080d50bee1a2c46583d912351a2e06a85f7135227d4270868b13f926a646583d312ad23f64d4882090b70f3c3a945f791fa0204041885b0bee014c3ef49a980fe21f23b4c76900fe1de247ec85b01aa17dc470c82100fe014c43e485b93f603542fb875101021c3a412c9ef11f9191e1cc80f28bef26a432385f7010620944e382ed00a62732412ca090efd17de4d486470bee020c4f642e5851e0b92266c9d9024613344be88048c8f17dc4fd80d50ea22874029864707aa27f443e895d03722092323c85b0c8e27bc4704a1d92360f444ab4a1b93de214a50bc883079e22222fbc9a90bee27d44fb805309a603544ec89fd010628564e3877e93fb27bc47f45f7935203544fe89a90bee209c029849b02fe27bc42a45f781aa020c35087c3093617dc0bf88fe93fb255c04189b180a6220a4d4c9fb0e0205bc4d88a0c90bf201c1ec87ee89ab0f6442f44998e7a0f6439440d5857e03520a9c0c3135219e2031c26f00c5035626a815309320f4c06a44d582a612641e984d4821b0f04002810c8ed70f0400289fc82a7054c3b583d9142a0f6450b8a1b00fe27b6029886090cb102c4f688649437283c4034a1993de212250bc3d913e128564fd873c8ed71dac24c80d581aa01fc509c0531085284620589ed108d099e14d8266941f12f4500c17f110313840b5483193de20d23b5c49909ab27ec394415394021dac11284d502a60b743b6807f104f014c3bf47ed85ba1f423b5c7ed07ae280424c876b141e014c418882700fe2202418c05304de07ec0bb83bf081620c403f81b91055283e16e87ca8ed718ec02982dd0ed51fb650081f309321fb411284a102a5280e4f7889c8fdb1e2c16e863b0fda01fc029883e940327ec50082251406054a505c1610881280e16e8700940327ec3a94827904e0f5c3f6453f8f9614fc414410d821a04624bdc70f00fe1c6a047c08f0c291f2613784e689331f244fd849907a2282c50444998f9227ec1e183c114020f5450184fd0a2228240b78a0f09321ab40bc818100a60bbc3ab875508b225ec23e8758941f05bc4f7890b12f627b44894a0d93de1cd2504c9fb140f014c3804a0383e60f0400284c913ca13ec4f38a030f3928064fd8a01140e2824505c9c900a61cf2504c9f50f4d281e3e589c9123d28064f28a009407041408f81189063220420589ed110d1f263e483d11406271c4f282ed097a20c44e6c3d51112102c4f68890906301fc1ea882d081606e441847c98f920f3c4e68a02940b218403f88069407274c3b684bd14031f2c4f389ff93de1e723e4c7c9139b273403f89c910c127364e489e5097a201a3e4c77f00fe1db425e83bf0fa2102c0dc87d68ed71f244e6877b0ed612f41df840b03721f3a4fec11902ba05424fac22509fa05dc4fa45418a8220124fdc0050ca20a6c032806e904b01fc3e1816f138e1264176817f08162092402c16f020d191e091807f0f4a20140b7864713b127e6264810893ef089427f84f513eb08442e284e693e705fc24d49f193de238a263c4c709be05a24f7c0050bf527b61e089eb85361a74236842c93d324841e7891e81ab021414d80d50d39279e09184c90209279626485d493c7071c0dd49d9824627624d0c3c1000a26844f0c11d0346046225ec2f509fa144425e80cc93bf001414d89cb0d3913ee3d383d10f95135606184fb0a1e0bd425e89ab067a135413249dd88fa109a4edc07f10851dce1a3840b133d1d7e3af807f0ee527660bf811693af02cc04e49d58eda274e03f877e936708940cdc2dd02a502e604889b28137026c04f819b0171274627f85130d590c0e18185a293570bd44d580c2939f02cc04649cd80fe1dea2fdc5df07820dbc2fd813e89ab09a426a49cb81a601ca4e4c2dd130e185419e826504d207ec27a89c78996) (ReplayFast.packedGroup 6 0xde407b876881470014051437980ae0de41eb80f70c62192a1bcc3d70f75028e14e8379014601ca1ebc7ed01ee0f04508895c852b206c31b82b2821b188415940f781aa03dc086886500ae024408680d513be24a2086c10d01061922086c29501ee1a2c07b829507ae0434227866087af0a5407b868b07ae0434227c40d0a910f5e07b894707ae113a432c86d010624ba42fc3d712711dae06a88b4821b1dac0864661800a198415988ba821b03dc06a88e701ee035414a810d115d0a5614a886510be05fc24d8688934305bc3d74865852a27c442fc0c70c93024432447ed800a1f7628182b28a330c1c10f449792720f3c4994295852a125c07b851910ca13343bf451982fe146420689c50efd146606a886d01ee1f74002885e892f0a540bf849b010603dc3e1429593de215407b808311fd03de07b83d7052a27bc44e80d5116a1e345018a00852b27bc14a87ed092e19b4500449793de1fb428c82dd092e11da3f6c0d511d61e74349ca0313c919b60bb85110d2503de4fb87ed078203da14ac5190cda040c47089a1052a0f5c3f6c5190fd9268606a83d70a3224e2336c519134218c447089a10c6219b2508c2dd01ef0a7407b466d8a3227bc336410582460412336c463092e23da318c29505ba18c214ac2950cd9268628c80d51422249c45689a1079e125c4924a118122277a4fbc51901aa24e24d0c0d513de23923c9c3c1000a0a5a318c3c1000a185c318444f83e61d7a0d6c44f035901a603c80688c67185c15987ba8a3318cc24e8633081a14642a4810d0f39146628c876b8122197e32f86488a3318cc2068549049e10440f980d50a321e4a32fc005053a0344039463381aa197c31989290ed6280c0868a0111ed1dae32f87bb0c6718cc4fb82bf0122021406a81b91282102c086854911d518ce20881f30ebe1a2214bc2970a0618ca3afc005052a0acc13183b107760524146468981aa1eba32fc41101aa1a243b58a11115a280c32f44e98a2613d4274465f8cbe26843af4a1193f21a22501c2dd078200140bb851109d313a40fc49f982de0b744f28987130b11d4161808d012e126a3b5c9c9057e0244042876b130a27de14a89c0930b03544498549081606e445c476b93820a544c245198006268428c876a930b10444c24649800a0a741bc8073038a19224f8c0d513de23aa4c2c0d50d1a268224bc123092e2762490c97d02091a2634487ba90bf193c159468981aa00143d78617056518c634482970c61113e1d583b3050a113a06ec2f501b91e5e3cb808301021f6a3cbc83d00fe1faa2fbc42d02c2149227dc057118103761df84fd0a22033412d82c681ab13ec06e80d50bee0f6448d45f792360f5c49040d581aa1e5c2fb805709f603741ec89db10bd17de06a879700ae13ec06e85f710bd201e3f2807f106d169e1e888a281ab035427d85a707b223023e0c7e900fe20ea3cbc79707b213ec3e0840d0a92280a3e0c79707b213ec06a88c08f2f169c206854901ba27c22d3c0dd01aa246227dc4fb00fe169c06a879707aa254402b88888f2f037406a886100ae246227dc5a709f603743cb446188c20e7a3cbc80707aa20b2343c76101021e5a0ccc1990f81169e2d3816f01ba03544e382ed081a27dc34388258246131e26388048bef01fc43045a789f603542d387ba89f7037427d89f914220f542fb89e9099a242a2fbca1107aa26142fb84fb0222015c50d80831049284606e84fb13f227bc4f484cd11c527e627d80dd14221e9a4c2c9f913ca27e417a85f70a220b1c12f898494230f543e84a0d818e02124fcc5f713f21e744ffc2f502fe152450484ff0a26033412cc259058d27f60bc888093d327a41e883d512c527e617a85f713f205e444084fd0a220334163825912f127e61e08005023917de4fc84fb01aa17dc23149f981aa13ec06e87a307aa1ee22f3c12f0bcd02e606380b889f713ec4fc89fb881a26124fcc4fb01ba03544fb84cd0d0f035420881030d32268447b44fb89f61a1c206810305da124c4ec84110c2e1e744d0c9a10ed513ee06e84fa93ef252c1e8891891c323041eb89508f931f241eb88e093eb210c1e98882939b0b7424549a991820f4c4a54971905a0f3c414495d903602044a348fd92160f3c482486589aa020c50b47dd90ee020c4a3464b8f8602043b644f18f6a02043b344bf844a030a06ec0dd09e2192c25f80570d16020c3ee83d710851f76345808311111da647e808301021f7a25fc4bf0ed2089432589c713491f263ee88d68ed3192c27880dd09aa020c02b8a168c9703543e483d711821da427884bf01aa251c040881b0bef27bc26688f689e312fc16e864b0bee08940fc84f102ee143c1df861504b213da2fbc865079e0f5c32584bf0bee2342432c64b097e03743ee85f711ad1f761e989628c9712fc06a8769044a1f241eb864b11811f2606e80d512a11da606e80d508c51d763e4876901021d723e4c0c701061da225fc4bf0d0e1f0c04180570efd13564ae83cf12ad12fe34384d5097e169e02b89d4897f089417a89ab04be12fa26ac0dd08ef1f441e787ca88c7252c1e7895081bb135402b84d501ba03540a480530e95037626a80c7082207cc06a8463050e23043a5826f02ea1eec06e80d902de169a231c4d5018e035446087c9128e020440d87bb02de27bc47b89f908c6)) (q (ReplayFast.packedGroup 6 0x192c3a682dd000a000c14784f70442089c234807f110e1b4c09a804d021e02ec0b94469800a000c41586cb026a013425483dd0811119e0f080b5011a1d3416e866b077e19b40a9443b83c202d4046874d045e27240a9422f85ba1a5c0b6c25f04ae121a0a9c81f00fe21ea086c87100fe2052046c08d021a0b7433c85130a1e054c4e3822501c6123c05a8005130218ec12e88c511f614544a74129844a048c117410d816a1f5a046c0b5014604a445c87b305ba043447783e9011904360a58149140224f43a38177021904a605180b508d1046e02f848b0afa12b44cd408d800a04a428a86e9011a24da085c83900fe1f9a05ac43b08ce046c08582dd03c2123403f80b5081605b43e0814900c61c5a05ac67b0f82052c05a448d8236042c16e81e1091a102c0b687c10292018c385448d8cf61f040a5881888cf0e1c085443b937e042a162c80b00fe219a13fc7f500fe212a0c9c18713b601fc0a587e6830f203c03f886a81c70b7433c850d096a0bd4002817f013e123c071828f00e505b61a1848c823b22d40a589388237042c08e82f505ba19e428984810a46142c4bb81f90442122429d89c3012203dc002800302da271c0c3819302360f8c4b24193913e09fc0a5826f1219061e16e89c305ea122433c85130a1625dc0fc8221138e14ec04880f7000a000c0c383ed0237046c09489888237234408d86da830f22740a58149121609bc39a416d82160b7408e86790a22280208ec10b030e05b40c982c501220472162c0a3099217b4476419382de13cc16e80a30a260b1430a82c306860bdc495416d830e042c16e80a301ee000c0b689f3116e10ec2058630830f042c0c38193030e119c16e80a311d622d41f6808d02521b92233c0a3000a119a264c89313a60524137872a88cf24cc47585151169064e16e816f03260fb438884c90a2626120c9c16f05ba028c2798513058a18541a188e4830f27cc0518091116a05243a189df00aa24a2085c1e113aa042c048818708ce16e408ec3e9000a1dcc08e8119036a064a233c18708ce278a2dcc79f0f36062e0c18590830f00141f285db0f3a04740c3818b0232185c2f444678b721522085c1e113aa18dc38185c70306042c23345c787d200143b9861b036a171a381c3e9000a04740c586170b8d18de3ce85db93c6176c2a4410b9332042a2dcc40f02fe0bd450484ff0a26033408582c7051e16e43de45db82fe0bd450484ff0a260334163828f0b7225722eac77700fe1d92246c5db0919119e1f4863682170bdc1638467021605aa251c2f3058511e617981810759078623c81e10946014c02b85d48947078402989bf0945175646281490e9d128e3c881490e0511e60f0847900ae0e1c3df447983c211e427a85130fe61f5a162c4f50a260b1223cc4cb0baa1f5a234c7b3014605bc279851309ea18f43f9892c83c30784063877284ff11e444f41e18e8207841a380c713de102c13f82dd0c2a142c4bb805303f2235c112814b1166234213fc78d02961f420f0c741068e09fc3ce89a30faa0f940f0840b0fa2053450341e1868e015c4c087bb03c20a6c251846893df0d1c4f782dd133d27be3c6805302921c023b9c00507d21dcc08e47418e82278e05187ae9167278c0ac45d78306175a3b9c1c303751d064f782dd014622cc0a4877300a61d02459c2dd01461dcc13f88b293df028c0a5814d00a609fc39049db90d6052c41c49d391d2052c449443b887624ea4e2c3e5064d10ee0a588b6820b25f408244078876101a4cec40f05d9248609184d890f3060424d4835903a01fc43c47e38902260a26cc983124213623b8c7e300fe20d23a6c74d0ee1121e243861490eb052c4a840b5903201fc43a409d816a02723fbc84d00fe1fda4cbc85700fe20024c5c0050a2914de0b78710899305bc00284c909c214dc40249898a2a1bda467c8bb081e233a46bc8d702921d524aec7d7081e1eea493c057128d09fe0b782dd04fd22be02b8950910307640dd4873868a23ea432c7a1081e1e5242fc05711ed211e0048170902f132c08247f385ba0b122a7c54f10091dae02b87ba8ebf1f14040876e8e9b01fc3c147118902132c002898a8d2705243a6447982921cda1d6c9990585023604684790759023607b800301191a2e40b807f10e5198642680530c9108ae02a871082db0bdc4cb8522811b02d4115816d0119197e15f8a0c8c971fcc03f884689d30b74274412f8b9a236a08dc12f023519260a4872c8c6f001408e817912f118c64ce862086f70dec14640a38146197a310c17f0afa05b408b447583022202086c26f03f50296052811c81ef035407b810d0f5d0de603f886c81ef03dc03f810d01aa21b407b808106f218c40b7810d01aa188416e89c913ca261c23a861513120d1439f814d124d18c608680d510be04343b5437981ee0de404089bf0c430354086892e811f27944c38475011d0de607b808106f10f5e02b88ac86f303540868379093a24ba1bcc10d01aa24a207bc0d501ee2044086c379021a274c08680f70ed90436086869307ad15461e183c1061e115a086c0f706f215441eb810d0c4201fc44483d701ee0de42a8849d0219188607b849d105915461e183c100121544227c9db0fdd04361bc80f703e60014086807f0567193c1598876821b04343af881a821b001408687e887af) (ReplayFast.packedGroup 6 0x17cc038828f016e009c2f582ef05f216fc2fe408b81160c7c337408b82420494331402f876e077c1dd81e304960504017408982de153a024c0fb01fa035a013c0270102077c08080fb03b203fc01080a9014e0c2c2f08190804f1a8407d80fd004e01fc13080d6804f193c04a80a50112009c440808b0c9e08341db81df0776078c05580490486092c1ec801b027502ae1e983d10cfe19944e486168093077c08081e301fe02ac00d804881571aa433981df01f603f40f185f9028208a409285a5019216c2052c0a5004e033444040a58c9e025602b8698811703ec07f8339031a0a8c06a867c804f022410683b7075203ec1d880ff062219a40558179011603541738027051e1a8402186b10cfe0bcc4db82210bc6083a013c089041a0254013810101f601b204cc121022902561db83a903be03ec0ec80ff06220644055408b876e0ea40ef80fb03b203fc1888191004e02a2044c6170d4203ec07f808900fe022c0b786650d1a07b401480a7015205e417783ad05ba19fc00a8066811701fc35080fb01fa03fc3468029014e02a40bc82ef02ce138428882c7067a035a044c64f0d4202240b786650d1a022c06c81490c1d022e0b7866507620edc173808b012a0cf41a281a10d31025607e82610b5d022e0ef817307620edc17383a901fa078c07f82dd011619fc00a815b052e0bac04a85830a060d8204ac3ef01fe03f4014834505821a642c080a5025502260ef817307620edc17380fb01fa025416e867f0112167c06780fd04c216aa044c3a9020203ec07e83b101fe022406c85870c1e032c10483610b29025607d80fd0b5216cc0658544812703ec07f80930b2e162c04c859c8127024c2e880950b69024e04b80930b750d0617a82f90d450cfe08080fb053a180219cc027076e0ea407d80ff03da00240f882a301520634188413b8276155218fc127024a196a17dc42308dd0a2e014828a85d708dc11a814085bf0ddc17342db86660b4216cc02101590b162688116858703944b7852b05e606041fc8500854b028c00542a3804e029a14bc0150ce909fe13f8903109e0d24478427f84fe0d1c1a1884c84ff21cc42c41e18522078213ec3e508510076006801c84ab238c3ce82dd11fd08e61dc8362845b10b4215822387ba110210dc06b0c8e01ba0fdc2df0841078619485d283bb18fc4dd869c839f089412841c1936a12120cfc27b040d067622383a6832707bc2714187888e09f20b6c1f109c5054e1e78368829f00640ee413f87c208e2097c3eb05d504b62ff860a8097003403c8019009504ae0f7800a823b271c3ca411b82de1ec2086c3e70119033622189c48047008c2fd40b98b8a07da04dc02307c602e2047c16f0f75023601282968087033411780cd05ba046c086808d011e010c04d868b0d5620d208dc0cd0136010c047808d021a0b7411783dd000a20d417982c30a2611e43fb853702561f02046c0a30086026c046811b0822064a08dc0a30086026c2ea808f023a0b12046c0a30086026c2ea808f058a023407b80090b9a046c096863d04fe0fa429b412d82de1474240863c823b12740c340f585e603d44e0410f86f22042047c08f021d046e409807f10dd043e021809b089e2724066c0430136275205ac51309ea1fca021c0b505ba010c087811b00a6015c04680a301ee0024002867d0a2a1a4c06686ab02921d2208dc10f008602d408d805300ae0b7404680f70012192423c85cd0d25046e08780430146014c02b80cd82921cfa047c08d000a07cc0664043823602d416e808f025a047417986ab0586143429584a70086015c45e85e70db1010e096808f0086015c44a412d823602d416e89c1051e086c08ec08d011e03dc004812e8237028c087808f07ad010e05a82dd0086015c046847901ee0024087808f0b9a230a047c0b505ba05bc047404380ae043c05a82dd0136028c3428681115a05bc279851309ea185416181fb03f20d0419f82a5063e0fd41cf851700860bec26c8921024208b2087c9bf016b02d43b540f5851e1562071c493099d033614d82630d3a01bc1a782b70ccd02d64f180b5013e02343ce83e9000a177c09f810f06dd02e62ef813f036e04b42f440b5811a03dc00485cd0fa9027e17981811412274204dc0b505ea02e404d810d01ce03d416e853b067219e431d82230a1a144c07184b501ca12044e3809f019903d605a809b01ce1eec08680b5097a138429187d481cf097412f85d8813702d417a89cd0135027e0c1844d0896059c04f819d03821172066c8c311f2262c4a6409b816a0bd405c808d08ca03742458981077e0b6c16c84b70a1e13f407a82c7019a030c1c082a3044e0d2c28d84390976067c1fa809b039e039a05ac0b50146046c0a78929081a04720a7c9f913c5046e0a989e305ba02d4051811b077e122c0bb82f703f624ac45b826b04da24ec0a7874482a7278c16e80b5014603dc001811b077e267c0bb81fb02a607841f688e5112605b4136814f0e55078604680f7108d05b6472849d11d1054e294896f0c420954456411b93c60b740b7811a816b023404880a3057e278c042835d04ca09a424482f7016a24fa087c1b70c25043604680b581ee00242e6408d8146078405a808d021a1d3416e846702da054c4e0828f0d4e043a0b6c2dd02d9043e05181e1016a023408680f70876)))) (q (q (q (ReplayFast.packedGroup 6 0x35606089a704f60b2c13240c181820b6c1ec80d5116a03dc06082db07b2113c02b811481ef030416d83d901aa22d406082db07b203dc08a840d0a92046444e4115800a0b6c1ec87dd0182230207bc2db01820f6407b891a821f0a6404940df865e053a060c0c102220baa060c2db07a203541e080c1120a24cc06f888300fe20a43e5811502fe059c26d8089096a047c09086f70aae06f417789d681bf035416d83d11266001402b87dd12950306175830901aa001409180c103fe13340ab810f081a037c03f829483ff035400289d50f5e27644b783190a51037e00282b28183048c18482db07a20f64063820506020c3410e822103fe08dc1198201027a0bf40ba876d018205bc402823d0b7a131406f84030b82104c1fd42fd81020bf2186c0d5125e0204408421d8782001410e830d062e0b160c082c4862f257c040882e861b0c1c0978820858b0b1426f898286031334051868885fb0bf44934205857e031c042812306120354102830102f2060405187af127e055c20585bf12810c06044831f12f1081615f82db01aa0f040028003062e06042c880890fae1ebc102830d0602024c18f857d00ae023c13b896c863f03543d7800506331034319431785b60f6406a8317057a131c3d74317800a0c3c3ea8157081a1f744a9430985b60f54485830905b60f5418b88ae86130b6c1ea83d112c622243e8807f06110c5e16d83d501aa1fb449c4309899a20b2175c11905d50bf606a8793125d0bae3ce80d511d60b6c1ea890b13f600143ee88f685cf05bc263415782ae201216dc0a301ee035448b428786860db2118c287051211041bb83b4840b081411842a5804a0a92064c1450191035e04180d6820301fc08040ff801203fa0cfc013033d03160d180c485470a7415140278106009a014c08100510b4e22b839308a9098622c8455137a09841ca832d012504661f480050c4a04644f080c485830abc21641b382ea06ca0b9c173058223b417a890085830bdc17c88e6857b268445a418d8056135a0c1c01900e5049e1a9869c8157060c093818c814b194413982770156029434e42b7804a0fac28c42ab888a0b52154c04900dd0a8e012851e852f006403c821a850b07c426e41278242049c3cc4223853210b20c1c6c503061afa0b1c2bd02c6088a130c3a507660c4a129c273012507560f885a3131a07542df405b8786016a0eac3cf0786075416d861883b303dc1e18225039a12c2070c0e103b1091601083f284870894280421f86420b9402041d1888e07c4293413f843e19141c583710d1e024a07ec3d1002204fc26081d10ae20ca41bb839101fa024a10bc3e513b9035e1ac827b04e609dc170809301ae0e6412440d786fa035a107c26f0c3d082613c8650839b0bbc29681f8817313f40bb80b90421009e1e18359004e0b52014c3090051016e02d82d4804f0f0c1ac802705a500a61e182d50052016a079c1cd01e506861958217034107a60b7884283c7014c37e41e183021502062c1c30189077e003800907320e4405441dd836e022a079c39b01e507662f7806680930adc02441a7867606c41ce41a1855a092a0cec0770a01065e07780e90375063e1ee83cf080d029e07480a6831b1e14092878a8307048c36041738fea200417987f882b70d0c2c241418a5214ac129821082771284465413982de1dfa08ac16f0f9500be05480b1066a00ba080c02101d202a207fc0d50799037e1bf80de81fb0aac11d820681f70b444dc82d481b307c42238990819f0ab415c85f4804f009c0f040cd804e0772065c0270699032601381a6818b009c2f440ab804e18a2052c0270b5900ae013802a812b009c1544093804e0ef2045c02703d1016e01383c1043e0e2c32282d105fa1a6a024c06500f900ce0768072806302a4017c1a50189009e07d80fd004e098406b80050bbd009e440810101f6009c00c806a804f0cfc018809300b6009c08080fb0bc200bc31180930062110c019868d012a077c0f1860707be07943138991092204e41138505004e18d431383bb076218ac142826b0b9500be018868d012a00bc04580488127001c2ef408b8886181c113867e80930254346802f04521aa2017c031088600cc04a810101f6178401381df03b20124017818f012500be2218033004e0edc1d481df01f603f40ec831306b6063c0ef81e3028200bc2bb808b029205fc32080530c09016e1dd81e308fa17341f2842708361102024c031088600cc01383b707520f7c0248093062605b423e899307fa109a024c10101f6178401381df03b2063a019c3b70776092c303824480631a3408080fb0bc2009c1db83a9062e00c4270803302d605fc0c186768067040407d85e1004e18e44c186228063040407d85e1012a13f405280cb042a084c147806d000a02ac0ef810101f603f40f180ff0632168401880330b1a164c09c814904c2016c06480490c05032e05582f902fe19da055c0270c72060431140a589fa040407d85e103be07640138197014a040407f857b0b3200c410940a589fa040407d85e103be07640138197075203f4065835b01560294108828f00da09840ce40cb804e170c1a0862c8157009c30e82f90ca9029607d80fd01fe02942bf80c90b11029608080fb01fa00c42b980c90ae9025601385eb01f604042f085f103be07640c7817f067e) (ReplayFast.packedGroup 6 0x67a03bc01f00ee028c05ec3e910a1028e00f807710860f94442818109361dea03bc3dd003d016e03b84ee809b0bd4143402b848a1c72011c2f70a95007e0968855004621dc00f884305960234441401f803e013443b844304ae00ac02d8843024602f4206886b01461314402877c817b048c29480a302ae1dda051c96f0a5611f408b81790b7e0b94216405b8046220a015c01f009a110c12b802310ee00ac18081eb0b9a03044bf86d100221532015c1eb0886095c4418841081a14a44b7817100561b341a8805b02fe1f6a015c011018207ac2a640238056007c02688770046210c448840f12fe224406c86d08057007c026828d10f900a612080bc80470f440f58170803f2184014801f10ee0c5c1868876803f218443e801f00520134011887705fa2224135886d077e1a0c0bb82d70c3e07dc22882210056015436881ad0e3500ae43b81f100aa1b44304871a8047111418380a301f60ada00fc029116621f42088029009a21dc0f88445079a030400f8891081e21b4294805f0a5625dc0ec8022803f0c1c222865d01f60b4409f8365003e075a014c861009a00a4015847d0bee085a046c10500bd00ae014804d108621dc0468883024621b4015826d029a1c6a046c44303da02341e6405b861e04bc08485a3031207fa014c04d0052016c43b828b1111016e23e8158805300a443e402b844a139c29e84ed051e100c28485f48053016c026887702da00ac014847d00aa075438940298182110c014402b90ee013402d81e9040a05b401582350512073406081f100aa279c159817709f10a260e6886a846b11f402a871903ab05142168525042d00ae221816d018200a623e81d505fe00a410b8419055e00ac23740298182110c0144205809a016c0b682db08860c1c06081d483d320dc41f82db03e2110c1e680c1051220e40ea82ef061606f43ed405b90fa0fc4026805b02da008c43080c103e221b423e887700aa09ac38d8609085a1b44147867082cb0c2c2df405b809a05b4012805a809b2154026888e81fb103c14340d986321302026c84301fa03640b28877009a09040f4404d9122267424983d103d200440c08117023e10240d38019009907a60f486d1081e0a4a0f4c6d30f0606040f4859a81fb223c07e884310ee081443b814d0e75081644182eb111103f644780d9108621dc18f820501fa08d426082d710da2224179840d091503f607e823591120ca4368420587a208d4436873b05e6081211ac23509ca1cea18fc31f10f90ca6206829284b3143412c425783d60f541e640e581ca095a18fc3d102d90c6616b867a862f08bc3c1430d881e0d0c4c0850f0c2a1dfa0a0c225028214e2184c2250d210bf6207840d1119059643b82fd05da12040c082df02ca05bc3bd42fd881e221c09181e10f05036606c887705961c9c42141c1844e0702165c40f1121023614e808c85671b3c3048714851712743bf425788b60a2a06cc0d9111d036e34b825704be177206cc2b310aa0364421886110da0bcc0c080db0efd036606c82fd01b20b2c42141cd844a07344f342cb90fa05b44368883024608940e684d30a65036643b80d905950c06206888881b3036443e42b38566223c180885485fb217417e88368603210c44181230273060409c856c85fb048c0c080890ee90bae0c0840d05bf048c19142db87b605b2159c88f10ee0acc42a82cb911210344ca42b383da264414ac46b02b10a4e090818106450676114819c8523004410cc2f30431081600982830955061617984a6817b004411b80bd0409027617b8185013a196429840db82de0b7406d402f871e00ba146c4450c0d0a2e295896f042615e408b428981820c1c32e89f50512043441d428987e203041e182d10782093c144836501f611fc216428987ca11f42d1833308a509f6132863f06f50336223828d05120b8406683ae84e3263c08b40ed81da01b2129c17f0d9109463218116821f0a4c087420781020c1401080f1005d075e1d282068163075c0dd4031806202c2126c081004200ba11ec0110a41034e069869c846f006c0264233800603044db421d84ee094a10dc12303c1086624584b30339084621a81f6840f0e8c1c4824d043108164db82df040d030e06184b30cf10806328864d05360dcc190807301e20d8a0ffc3ff066d07e601f807c80f7022c00c807b0435073606083c309fa05dc0e68212828f051c04541bd82fe178c258419f89ea13fc11282110426139c12881f9070a0a84138836b063a118202dc0c100b50426060828b0b1e1542020c2ef008102d617989d080b70c1c02d408d8782106c214402983aa11f42fa82ff084a10f401540278182156a011c027004623f2013c02708c603041e2802903fe182402a81bc8053023424b802508ee1f2409089e9078200a426a8805099613a2014c7c90242030402d802905de25c4402817f098a12d404e408d833e27a41138027134a118a013c10909ea13fc4f480c1078a0f040138a1700a606f40468609092e08040ff4027821227a401384d5016a11da100c22703ee171427741ff8dee0f3c37c41098f92132c084816f08ed06f642d8754833f132c3e48023098623f2039c02100e5059e13e838c822b1574149811480e30cac18940498c9a194414d80d3009201c208ac0c1134e067c2ae82910662043a07bc2210b6d)) (q (ReplayFast.packedGroup 6 0x2c50780fe81ab02d41ec800b01aa1f0a05ac00b016a1eba06bc357088e035c0b640b5813e002c05a87a701aa1f0c507804301ff1db4024800f801e04aa06ac00b0f4e1c0404f814b0fa20354363800f01fe1f5c20585490eda020409540d584de19c41478249104d02d6005801501aa1f0c05a8a0f0faa1db4024813f021e08e206ac701014a19440328826815f0154380409f80161c0402a87ba80531034418400b8292002c086814b0016035401481fd00521d0c04f81b90381027e01487430382002c09880d5057e02ba014c00b01aa04c4014809f02f626fc4f6409f801607bc3aa873d013e0b743358757081607943ac413389fa27f2014c00b01aa0afc098817d00a6283c09980290fbd05f600580d5057e283c387802980520122099c00b057e04ca098c13102fa074a0fec9bf122d074e00580cd0383014c436417d81aa04c40be800b02f627b44d989b082fb002c029801507b2027c0f7817b111e0a2c11c417b819a002a098c0d500161d0c3a9817b041204c20bdc9b30e7904c63aa809f0eae1834308875303de0f6432882690446173410e87590636102c02f83bf12f2105c29a86af02fa05ec2388473082a0bc421881d2821f050c0ee865104ee00541ec80bb026208dc0fe810e826706e405740d5801603543a88053019a21f206ac0d5001503360668266815f0a4c1ef8651053a09d4099845f015e0872087c10f009103fe223835701fe035e34e827d05f50356024800f00c50196041835901ae0b3a031c1ef01aa0a92005c149001601940e089470e96246416e814b12a2018c029820f12a90706032800b00aa1d44117873c80cb01943a581eb02960702107c1b910ed01960a5805507b200540f58755081a18c402b870f12f625d2005c149001621d400582b512321d2c151802512522554205823f041e019437742b58296002c3a581f1038325440e082a38372014c43b41c1802a0f644aa840b0c62014c151881a80170524005805500ae1c6a005c149004a002c02a87428017002c0a5808303e2015439e87550076070435b400b829207c404180150016052c0dc81db002a0f64318805500421c3a11fc05300aa21da032c00f0a41013e032804e821f043c10589b7047e0872089c55f0ace044c2b042398c9a088c142823885671aec03386bc85171734447420f89d6083a116c263045a0ad4215427182fe09c20b0c07305160a9a071c21702c2282a05ac0e30169043e1d1810e856307ac22185cd0c0e085c0b083d51415069e2068218809f10240d3804e855f01543a242ab8b920e5c0ac42a982421bc2151c06710ed08ee140823b059104d629482a3130100a61ec813500510a9602489df12e50a8e287852b01850a760a181b5011502fe00c80be808f00640234069801a01a20e6c12d112d03e604081cc80eb03e403a425d85e61f8c12e40638816018a14cc24f068a06e403b41898312115213ac3a3053209d2111c3e508fe088a095c01b02550a4e22484b881bb059c06e41f983f2231420588be803b046400e40fb89fe03ea07fc44701fe032a062c625018a1792019c38b0065011e03c800d008d00c61d083ab062200c2093c081024d0a3607781ba81ab07c40408974812b032c06a809485170ac403e428994261ca2058c0b102a101064d6818900810a1e029872284eb098c34e8355043909ce11385290a56084c2978552824f0c2c155410f821e049a0c6c2e1031903ee28980fa84cb089416e840484bf015439b425d8a26152a12cc8c9029a1c9212bc40f12fd094616e867a80d30dcc1ba806881c71204071423580aa1ca2119c817133908c63ce816f113905a60b78168840b040c3f4402783da009c1e642038fc626720ffc40f05bd07e6206840f11b107a6206840f12d5076e206840f12d10766206890a83af0ad4118413982721e5a0eac2bb03f105c606086a48207040c0b8403f82e2232a012c3e703da0a9414e82a3004a10a403782b9007e018403e4091812205c406c88c0839f01fc03b410b80ae042a048c09100ae05c42274091812206e404241cd8616114405682d7139d06b609082e6817f003403c80be82e306e40b840e781ce03720cfc05700ed05de21f815080a307ac028417181b201dc02b80d9011f023c192416784be09744d7413f83d604fa0b0c47d07ca0b0410b414187aa080a04ac44706ae0252066c0190091025634e8265019a09dc1198095059904e60218806809301240108138827f01fc0ed413985360aa4328412f8a2213f417986ac8173089c05c40f585ba03d2084c475020b13f428880fb894612cc28040cd84e60ddc13c8357019903664f580d901f60f9414d864d071a05440b0842a81f70f94328829b0c9a0e3420e842a81b305341ee8275028a0a6c32684410147059c215407b836e01ea044c3e501b101de00f808900ee21dc00f8843014603ec08283e502460424206888b029a015438e410985e60b0c0c0825904a10416091852902ae0b0c1f2878081f700ac43e40a3814621b206cc3e910ad028e1f3801e8057007c015808987d22152015c01f07ca01dc43b88430112048c09c88630f0213343f08055010200aa044c01f10ee01dc42183e70146048c04482df022e0364269830910dd0366091853309a613f40bb81cf0eed028e09181810ca6195c437814109321e0440284cb00aa) (ReplayFast.packedGroup 6 0x11ac236869d08460c9c06080cb007d0076006801d007e061c04a403f81ae003201cc00b01b1007600680d7019603040c983570d3a173c2238423083e11ba006c12d001a05240a581b9001600742068660803b1ccc0298852801b003401c8103003a040c0dc8077007e00660a68018807f040c0dc8077036e009401180e3115a230c45e8067007e014c0f88723052e02043044039837201dc096885e801b026c00686dd001a040c00ec0230db1003600684b908860f74120808707a2004405e81b708d6109c21f81d7011604dc027400d817a003423e844307ba06e410b81b7087e07740a8845f03120a5a006c09b001a23dc05e81d9001b003408181b900ee00660118286801b00340a281dd026e00741e58447003201e44b98047037201ac0508084804f076447b401d828a077409b804b028a077409b8027078a03040b883ff003a07d40ca80390365009e1ee8027028a077409b816d0a4e04b417480470176069406a81030276044a06ac31504aa05cc2b740c98462159205ec14d0372040c14440ab83e20f7c23d409d888e06341684091801600540db844308fa085c071842d087e0a3c0a881dd0192117c177845502660852044c2950971008e011804d8206002c0dc80d480630aac1c18158804701540ed840f029a1d6200ac3c107ba0f9407a812b002a008c02680310206022406b8091013a048c0ab8055081e07a40a6875a813b0224048816f0206259c20781be812305bc412894c811305bc17981e10436147409084db09c214ac288812f020a0854163801104b61baa018c01500160f74018808901ae22f2044c015011204ac0338022811300c400a800b07ca035c4614031802a002c011812b07ca0f7401888d304ba268c14c88d48063093c00a800b0256008c07a83e707ca0f240338089037200c446f815b0fe1022600580d4806306e409f807f0061019e16181e6809b035c0264031848a00c2026c3e907ba0f9407a812b002a008c005804d0f9a1e3c3de810304661f62026c00b07820b1405580110211008e00a800b07ce0f9401187b10f0e040c3d980d704061eb2011c015025603d41f383e507ba013406b80890206008c49589351286048c207815680470f9c081801107ba0f240b7821b0a3a24dc49284e10a22008c406806700ae21a2044c0d701ea0134008812b002a002c1f383e5079222dc4568973012222e41a1800b0bae042a026c01501ae01341ee83e7013a0f940f08088813b048c0934089820624ac37382571285013607a8015001604ac1f383e507ba22dc45888ad0dae049404e87e7009a042c122404d87ce005400588ad00aa1c8200ac0d707d20f9c47580ed002a0fa41c38794802b0fa4026812b01ea0f9400a890d00ae097c044840d07ca0fa41e483c10026019c09a8800802b03b400a83e9009a04ac17980bd081a103c4878299058e261c3cd40bd82560bcc1f483dd077e144424184fd01f602f410a80dd051e0c843fd40fb825603d41e0819d05220fa41e082190026015435940ed802a0fa41ee804d025603d41f383e50782224c44c889f11360bcc06b8895081a0efc27e84af05221b52026c3e9009a03d410488f6809b0fa41f28911025604c400a804d01da0bcc14c836c81db04ac0b38130809b0f9c1f488eb01ea082409580f507ca0f741f4804d00260044076825f11f103b607682f311ee058c07e86e081db23cc02a8730809b04ac07a83e507ba0fa41e483c101da04740ae80fb1212103c02b804d028503ee07d86e102c7059c0ce415d920e1b7c48a8229068626ac02b899712ea200208ec0ed025603d41f283e90782047448a840f00ae04d44cb805082871fec0338850823b04ac076801501ea0fa41e483c1023a03ec450411d85e603ec06e880300ce09fc163851113ca1e8207dc40f043103b600a812b01ea0f941f483c1112a23e408e80fa802b00541f488f701ea0f94328827901d904c61f383e911d500560a583e907ce23ac09583e907ca03d400a83c9078204c40a180dd034e1ff20a1c01500ae019c42a413187920f04486840d026a015c4008067011104ae09583e911fd04ae06b800b07ca0f740958959119a2524081823312c104ae1ee812b020604c44ad8203128904c6081818104361ed40ff87c68257002c01f88cf132900fe005803e824f0484371410f8536060a06bc0d700920a6c32682010032272a07ac3e907ba0f941f3810f0256049c09883e507ba03d4465895f0436255a07ac3e707ca0f7416e80f5116a236c35588d081eb0b741f383e507ba050c4b2893301b603d44a5414387ce0f940a1821b127d050e16e822501b6066c202895282630f9c1f283dd0f961ebc3ea87c30f1a1c7c121412b8f4e049c1f283dd1246229c10d891e824f0fa447183e90f3a0fa41ee83e507ce23ac482891104ca23fa087c00b11d6002c12a88e30016241448886ab11fd035e0248651053619344f5801908da10ac037841d02c5025606580950182035a05fc15d017d04362e481770851035602b884280d30d9c03480d506bd038629483230a56047c02582210a7d00ce0e282a680630084074803101c200cc1af40ff88a20c2c0938207049a03a41b240ed8c9a0a6c0a1838d0459035603c8019053e03b204fc0e902c1002e005810d0292027a05ac0550dfd002e0a4800b0f5e02d404f80d50182))) (q (q (ReplayFast.packedGroup 6 0x314063800900061d8400982b28023002c08c87fe8003052c0a6812d00c60014001806d0e161c14383810300ae01dc000870d01a2004411d807d00d501b603180551035018e08c80650fde01b403182bf022a1da4029870e80db02140638069870e2752031c06900c62812034c06300861da2031c0290cbe000c09680630ff100a632f80290902002c060898300d21fac14287f080d3260c06081690ebe00040cc80ab104100fe01f885e80cb002c007405f8a56008a02dc1490e5d013e02b822a8003000404640478002154a022c001042100ee0008980803b00044bc4007800e1a7a007c01d0e6a003c02a88f6803b0524023400f81ae011444e800f0106052400e400f8002013c471802511d6011444e81ef001e2444222827300761b72007c04f001e238a027c045113a1944052827b00ca007639a805310a9003e000802511d6013c485801d1226011444e83bf01721b74007818b0ffd013e022814b11390076022889d007e23fc0a5801c808f2274022c3870f3900ce000805a805f0004275402980020bb2013c609000f052400381f1025a07ac12a817505d20322003c029006605140ee802f017601140038303004d00ce03c8031832e0a9a013c047029e07ac1e581ed079211f4067840108a9001e03c812d000e0024023814f00661a540568031004e0642019c00701e2077c0364031800e002405d81a3015900a6019802903e20f2c0f683c9008a00c422b82d3062601c406f4045835e06c40234029809600a43f88103009d00a60f8812d032a07b418a8033008a017c45b817f0052046c2b14045800207c40f6806e806700040f8812d03da00cc18a8195008a012c027806900df24c40bf80e080d307c40f681ef00be250c495817f068601a42b5405f85ea05fc2b4404f83e207ac0f788331012208c40e82510edd012e0008994808b01ec03c8007008a03ac0354045817e022a019c033000e01e403580eb028a022a019c1f1000e0f2c0f683c900f20a5c035802701e60982017c02f006306940d18046805f070c0454029835606a40234027800e07240354023800214a200cc00100bd005e00083be802700044bf400d8a920006096800d081e00040138045004e003412781b90296067a006c04f025a23dc000c001001a004c00b8121009e008c0188766802f013c009802f002e002c20780130f21005e00587890027008c0058013001a00b402488c0802706b40064001802602040f88001004e003401689750296053400b4013825a004c00c802911fd00660278091004e002c081801900ed00a60968001009e095447b812d0002024402b80db1091004e0488027001a00b40a6828d02c100060438013004e0004141804f012201dc02b812d0051004e009802700020a0c02780910016040c0498076805f040c005804d0f11004e006802d004e00041418281012201f40194001804a012c081804b004e0f54017820b0006004c0a081d503d6173424a812d009e024403b8001001a00b4044806f055a068404e809b113e224c44a81670399026e0278093809a0a1a025c091005e009c1ea820b002605040ea8032805f00bc043804f0122067a017c04f0096013c005802f02060134460402f8136005401383d503f60b841718081004a026c1e38027001a00b41ee843d0496024c1648305000200bc16a409b8016013c048801f004e05340298057009e1d2a019c03303750256131869d083a028a048c027029a0034016809e810f052c0134067870e1e9a013c027009f003401680488053014c3964027825a00a4013404b825a23da014c0290016040c011804b009e05e40bf8181040a0594461404f8206002c006816b09b625bc1a888bd13520742025c0290016040c0118025115a003400a88bb0122230c0c082f30fc6019c4c184ff117a136c0c285a701c900a6096804b001607e41c380288097012c207840d121d012e47d840b11e90036027812d0096003447b403f857e035a006c00b001900c60bf8542802305640e38147026e00c2006c03f004a012c006804f010e02540fc88ad0fd20534500827109fa047c00888bd07ba043407b818e8023013c0258095001a231420588e10096013c0068025007e021c04a87e9140207e40a687230db222b427e805310ee144404d88a3047a004406188ce8137013c025803f012a1fa40068025010e280427e88ad037a12fc17c88cf050a230a018c15308be00c204ac04b009e023a043c04f009604b40068895070e2192027c12d001a103c2068023121e01160a680550e7100fe012804b025a0034010804f036a10cc190807f01d2057c147808b008a05440b0813f0176040405382ef039605e40ac8087012a103c011803f0936228204ac12d012a1e5424d8894812b025405b88ac812b126c3db87ad02521e8a043c04b025a0034043840f00461ce2043c6fd09361c8a022c05900f20112027c04b001a06ec077804f008a01640b0404f801a06ec019804b00f2013c043802310ee0e1c1434087809e012c0968087081e0e1c44a4087801a013c09683871141013e025812d001a219401181e310ed012e0068049019a0a6c08781bb01de034a022c00d008a103c20686b9029a1bea022c00d0de61ad4205814d0dd900a601487b9081e1f4a01fc7bf0f421e443d587b30f9e09b4022401d82920252006c01d001a) (ReplayFast.packedGroup 5 0x360068001000a06043f18015004a13fc2a3800705e61292006c0050012002c45483870f51002600680230012006c0098001000a005c27e824f002a002c02b80e700aa007c00e8179043e1c3a00dc0230012000400d838701690026011800100360e1c01380090d85009e00d83870026016407380028047006c1c3800101ae1eea00dc01b00430004002800b01ae230200dc00500161b6c002800b001208d2006c00d00270094003400d80020014005820d044e003400980d711760054019828f0852006c136826b04b1006e000842f005a07cc0058111008a23242e4841d118e091c09e81250b95004e0198023044e00140068013005e07dc1b582a1024214ac1fb896f042600dc01a8099022e0bbc18e83850166025c0aa81790036017403a401b8002009c3174013844e011a006c227008e001400980050016127a003c00500160af4192804e80071db4024870080030134001800d03e2000400d8021020600ac02d828f032e0a9c01e803f000d006e02681f1001a0004081806100610036026800d00330e1c3b64003800600943d74003801a01340218005004a000c0b78019093601544be8709020e0024090825280070014026800310f206b402681030086093c01280ff0dcd000e026816f000a010c0128003003600ec24d843702f2060407c82ae801b0034002404b80960012028c9f3000901360218005009a0034028828f00a6016e190828d00e5014e00587ee80a3008c2958051042a0bbc002800b001a010c0f887ef0002014c219810100c200f404f4053849e067a028c025009f001400588b4808700e4021404980061b1a021c08f000a002c4604039800a00e400580cd0536012404a8507016100fe177805f042900ae0cb81608053004c0024001800225d2013c00105b100460008050801f000412240098002009a003c00101510016096800e8007001c000c005001a00240058003000201fc04080110ef20e1c41e40118006000404087c30012002c00180010102015c1c380d7117500260018119000202043438009070e0732004c0010102000c08c807f109e014c02d40058232003a001c119000a00fc00480010102035c00180048013001402b80050012010c0334009801204540474009870e281a002c0050002020406b800b039d001608c800511ee000403f80690ee2052402740058002020406b4003801613ea000c0110002000c00283870ec500160018063008600141c384f0800b015c021875d070e000e00080630272015c3f44001800a0004062800e8003002c0318001010a00a40154001800a03140328001000a0344035815f02a201e43f78387000a)) (q (ReplayFast.packedGroup 3 0xa41c3800301ce1eea004c005070e02bc0474001800a00041c387c2800b003400480130002001400582b1001e232c002800b004223741a18005001616143f7400980020014005800d0012229441b8025007206e400388a3115606d41a185850fca10cc190815f051e0104045400d802e0094003804b002a003401c8011000a040c007801904e227fc154400f8022003a00bc025000e0054025800d000a002c4228039002206e446188df068616143f8800f801e00aa00ac0010096003443f80010f8a001400588cd002a06b437a40158002001400588cd027e0144411400d801a000400480050016229448e88790f49) (ReplayFast.packedGroup 0 0x80570085000601c800900b200040128007000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16390 : (runProg 6 (evenMask 217) (s16390,get4 s16390 0) p16390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h69 h71 h74 h85 h89 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1091 u69 69) u81 81) 85) u87 87) u117 117)
  have u93 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u87 87) u117 117)
  have u22 := (R u86 Z1095 86)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u86 Z1547 86) 93) 96)
  have good : Claims4 f s16390 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7330,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1752,Z2674,Z6038⟩,⟨⟨(R u65 Z447 65),Z7474,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1962,Z3260,Z6569⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7616,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2224,Z3656,(R (R (R Z6914 u58 58) u74 74) u122 122)⟩,⟨(R u25 Z1375 25),(R u48 Z2403 48),Z4915,(R Z7200 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7380 u58 58) u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1818,(R Z2781 u117 117),Z6238⟩,⟨⟨Z539,Z7500,Z539,Z539⟩,(R u48 Z2032 48),Z3357,(R (R Z6642 u58 58) u122 122)⟩,⟨⟨Z992,(R (R Z7760 u58 58) u122 122),Z992,Z992⟩,(R u48 Z2248 48),Z3761,Z6950⟩,⟨(R u32 Z1432 32),(R u112 Z2472 112),Z5067,(R Z7226 u74 74)⟩⟩,⟨⟨⟨Z182,Z7406,Z182,Z182⟩,Z1860,Z2892,Z6298⟩,⟨⟨(R Z613 u74 74),(R (R Z7543 u58 58) u122 122),(R Z613 u74 74),(R Z613 u74 74)⟩,Z2084,Z3467,(R Z6751 u74 74)⟩,⟨⟨Z1040,(R (R Z7795 u58 58) u122 122),Z1040,Z1040⟩,Z2308,Z3831,Z7004⟩,⟨(R u32 Z1582 32),(R u113 Z2506 113),Z5350,(R Z7272 u74 74)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R Z7450 u58 58) u122 122),(R u86 Z285 86),(R u86 Z285 86)⟩,(R Z1892 u33 33),(R Z3101 u122 122),Z6374⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z7590,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,Z2164,Z3560,Z6817⟩,⟨⟨(R u96 (R u86 Z1242 86) 96),Z7832,(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,Z2343,(R Z4396 u87 87),(R Z7175 u74 74)⟩,⟨(R u96 Z1654 96),(R u113 Z2604 113),Z5697,Z7305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7360,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1762,Z2678,Z6070⟩,⟨⟨Z472,(R (R Z7480 u58 58) u122 122),Z472,Z472⟩,Z1974,(R u112 (R u96 Z3306 96) 112),Z6576⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50),Z7622,(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50),(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50)⟩,Z2230,Z3675,Z6923⟩,⟨Z1396,(R u112 Z2428 112),Z4925,(R Z7207 u74 74)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7385 u58 58) u122 122),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1828,(R u119 (R (R Z2836 u87 87) u117 117) 119),Z6260⟩,⟨⟨Z560,Z7529,Z560,Z560⟩,(R u48 Z2050 48),Z3395,(R (R Z6662 u58 58) u122 122)⟩,⟨⟨Z1018,(R (R Z7773 u58 58) u122 122),Z1018,Z1018⟩,(R u112 Z2269 112),Z3767,(R (R Z6956 u58 58) u122 122)⟩,⟨(R u96 Z1450 96),(R u112 Z2476 112),Z5120,(R Z7255 u74 74)⟩⟩,⟨⟨⟨Z189,Z7413,Z189,Z189⟩,Z1868,(R (R Z2942 u89 89) u122 122),Z6318⟩,⟨⟨(R u5 Z620 5),Z7547,(R u5 Z620 5),(R u5 Z620 5)⟩,Z2113,Z3495,Z6770⟩,⟨⟨(R u86 (R u85 Z1127 85) 86),Z7801,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,Z2315,Z3859,Z7010⟩,⟨(R u96 Z1604 96),(R u113 Z2513 113),Z5362,(R Z7278 u74 74)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7455,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1924,(R (R Z3131 u29 29) u57 57),Z6398⟩,⟨⟨(R u71 Z761 71),Z7600,(R u71 Z761 71),(R u71 Z761 71)⟩,(R (R Z2186 u74 74) u122 122),Z3619,Z6855⟩,⟨⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u29 29) u57 57),(R (R Z7847 u58 58) u122 122),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u29 29) u57 57),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u29 29) u57 57)⟩,Z2347,Z4492,(R Z7181 u74 74)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R u119 (R u113 Z2614 113) 119),Z5707,Z7312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7367 u58 58) u122 122),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2734,(R (R Z6091 u58 58) u122 122)⟩,⟨⟨Z512,(R (R Z7487 u58 58) u122 122),Z512,Z512⟩,(R u119 Z2006 119),Z3322,Z6598⟩,⟨⟨Z936,(R (R Z7630 u58 58) u122 122),Z936,Z936⟩,Z2236,Z3704,Z6933⟩,⟨(R Z1408 u89 89),(R u112 Z2432 112),Z4942,(R Z7214 u74 74)⟩⟩,⟨⟨⟨Z159,(R (R Z7396 u58 58) u122 122),Z159,Z159⟩,Z1845,Z2852,Z6268⟩,⟨⟨Z564,Z7533,Z564,Z564⟩,(R u112 Z2065 112),Z3418,(R (R Z6702 u58 58) u122 122)⟩,⟨⟨Z1029,Z7780,Z1029,Z1029⟩,(R u112 Z2279 112),Z3774,Z6965⟩,⟨(R u96 Z1458 96),(R u112 Z2480 112),Z5198,(R Z7263 u74 74)⟩⟩,⟨⟨⟨Z193,Z7417,Z193,Z193⟩,Z1874,Z3044,(R (R Z6340 u58 58) u122 122)⟩,⟨⟨(R u93 Z656 93),(R (R Z7554 u58 58) u122 122),(R u93 Z656 93),(R u93 Z656 93)⟩,Z2133,Z3503,(R (R Z6790 u58 58) u122 122)⟩,⟨⟨(R (R u86 Z1147 86) u94 94),(R (R Z7809 u58 58) u122 122),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,Z2333,Z3866,(R (R Z7019 u58 58) u122 122)⟩,⟨(R u32 Z1636 32),(R u113 Z2551 113),Z5666,(R (R (R Z7284 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u87 87),Z7460,(R (R u71 (R Z350 u69 69) 71) u87 87),(R (R u71 (R Z350 u69 69) 71) u87 87)⟩,Z1948,Z3166,Z6428⟩,⟨⟨(R u71 Z768 71),Z7605,(R u71 Z768 71),(R u71 Z768 71)⟩,Z2200,Z3637,Z6861⟩,⟨(R (R (R Z1355 u89 89) u94 94) u122 122),(R u112 Z2375 112),Z4745,(R Z7187 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2628,Z5978,Z7318⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1812,Z2771,(R (R (R Z6224 u58 58) u74 74) u122 122)⟩,⟨⟨Z531,Z7495,Z531,Z531⟩,(R u119 Z2017 119),Z3335,(R (R Z6618 u58 58) u122 122)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7745 u58 58) u122 122),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2241,Z3733,Z6940⟩,⟨(R Z1412 u89 89),(R u112 Z2436 112),Z4996,(R Z7221 u74 74)⟩⟩,⟨⟨⟨Z176,Z7402,Z176,Z176⟩,Z1854,Z2866,Z6286⟩,⟨⟨Z591,Z7538,Z591,Z591⟩,(R u112 Z2073 112),Z3434,Z6730⟩,⟨⟨Z1036,(R (R Z7788 u58 58) u122 122),Z1036,Z1036⟩,(R u112 Z2286 112),Z3823,Z6970⟩,⟨(R u93 (R u85 Z1512 85) 93),(R u112 Z2484 112),Z5257,(R Z7267 u74 74)⟩⟩,⟨⟨⟨Z247,Z7422,Z247,Z247⟩,Z1885,Z3051,Z6344⟩,⟨⟨Z676,Z7560,Z676,Z676⟩,Z2138,Z3553,Z6798⟩,⟨⟨(R u32 Z1219 32),Z7821,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2339,Z3874,(R (R Z7035 u58 58) u122 122)⟩,⟨(R u96 Z1646 96),(R u113 Z2558 113),Z5679,(R Z7292 u74 74)⟩⟩,⟨⟨⟨(R u71 Z380 71),Z7466,(R u71 Z380 71),(R u71 Z380 71)⟩,Z1956,(R (R Z3210 u94 94) u122 122),Z6444⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7610,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2209,Z3644,(R (R Z6875 u58 58) u122 122)⟩,⟨Z1360,(R u112 Z2386 112),Z4839,(R Z7195 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z2648,(R (R Z6018 u58 58) u122 122),Z7325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7331,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1759,Z2675,Z6042⟩,⟨⟨(R u65 Z450 65),(R (R Z7476 u58 58) u122 122),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1969,Z3264,Z6570⟩,⟨⟨Z883,Z7617,Z883,Z883⟩,Z2225,Z3663,(R Z6916 u74 74)⟩,⟨(R u25 Z1376 25),(R u48 Z2405 48),Z4916,(R Z7201 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7381,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1820,(R u119 Z2830 119),Z6242⟩,⟨⟨Z551,Z7523,Z551,Z551⟩,(R u48 Z2035 48),Z3359,Z6646⟩,⟨⟨Z993,(R (R Z7766 u58 58) u122 122),Z993,Z993⟩,(R u48 Z2254 48),Z3763,Z6951⟩,⟨(R u96 Z1444 96),(R u112 Z2473 112),Z5075,(R Z7249 u74 74)⟩⟩,⟨⟨⟨Z186,(R (R Z7408 u58 58) u122 122),Z186,Z186⟩,Z1865,(R u113 Z2930 113),Z6312⟩,⟨⟨(R Z614 u74 74),Z7544,(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3488,(R Z6757 u74 74)⟩,⟨⟨(R u86 (R u85 Z1122 85) 86),Z7796,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,Z2312,Z3852,(R (R Z7006 u58 58) u122 122)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R u113 Z2508 113),Z5353,(R (R (R Z7275 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z7451,(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R Z1920 u69 69) u117 117),(R Z3104 u122 122),Z6378⟩,⟨⟨Z724,(R (R Z7594 u58 58) u122 122),Z724,Z724⟩,Z2167,Z3561,Z6850⟩,⟨⟨(R u96 Z1247 96),(R (R Z7834 u58 58) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2344,Z4424,(R Z7178 u74 74)⟩,⟨(R u96 Z1655 96),(R u113 Z2605 113),Z5702,Z7307⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z7362,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1763,(R u49 Z2686 49),Z6084⟩,⟨⟨Z475,Z7481,Z475,Z475⟩,Z1975,(R u112 (R u96 Z3309 96) 112),Z6580⟩,⟨⟨(R u86 Z920 86),(R (R Z7624 u58 58) u122 122),(R u86 Z920 86),(R u86 Z920 86)⟩,Z2231,Z3697,Z6924⟩,⟨Z1404,(R u112 Z2429 112),Z4927,(R Z7209 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7387,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1834,(R u119 (R (R Z2837 u87 87) u117 117) 119),Z6262⟩,⟨⟨Z561,Z7530,Z561,Z561⟩,(R u112 Z2058 112),Z3397,(R (R Z6664 u58 58) u122 122)⟩,⟨⟨Z1019,Z7774,Z1019,Z1019⟩,(R u112 Z2273 112),Z3769,Z6962⟩,⟨(R u96 Z1451 96),(R u112 Z2477 112),Z5122,(R Z7256 u74 74)⟩⟩,⟨⟨⟨Z190,Z7414,Z190,Z190⟩,Z1869,(R (R Z3023 u51 51) u57 57),Z6328⟩,⟨⟨Z622,(R (R Z7549 u58 58) u122 122),Z622,Z622⟩,Z2116,Z3496,Z6778⟩,⟨⟨(R u86 (R u85 Z1128 85) 86),(R (R Z7805 u58 58) u122 122),(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,Z2319,Z3860,(R (R Z7013 u58 58) u122 122)⟩,⟨(R u96 Z1605 96),(R u113 Z2518 113),Z5373,(R (R (R Z7280 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u87 87),Z7456,(R (R u71 (R Z347 u69 69) 71) u87 87),(R (R u71 (R Z347 u69 69) 71) u87 87)⟩,Z1930,(R u93 Z3144 93),Z6414⟩,⟨⟨(R u71 Z764 71),(R (R Z7602 u58 58) u122 122),(R u71 Z764 71),(R u71 Z764 71)⟩,(R (R Z2187 u74 74) u122 122),Z3632,Z6857⟩,⟨⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57),Z7848,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57)⟩,(R u48 Z2359 48),Z4496,(R Z7182 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u113 Z2615 113),Z5966,Z7313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7368,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2748,(R (R Z6092 u58 58) u122 122)⟩,⟨⟨Z518,Z7492,Z518,Z518⟩,(R u71 Z2007 71),Z3328,Z6602⟩,⟨⟨Z941,(R (R Z7631 u58 58) u122 122),Z941,Z941⟩,Z2237,Z3706,Z6936⟩,⟨(R Z1409 u89 89),(R u112 Z2433 112),Z4946,(R Z7218 u74 74)⟩⟩,⟨⟨⟨Z160,Z7397,Z160,Z160⟩,Z1846,Z2853,Z6272⟩,⟨⟨Z565,Z7534,Z565,Z565⟩,(R u112 Z2067 112),Z3420,Z6718⟩,⟨⟨Z1030,(R (R Z7784 u58 58) u122 122),Z1030,Z1030⟩,(R u112 Z2280 112),Z3794,Z6966⟩,⟨Z1463,(R u112 Z2481 112),Z5240,(R Z7264 u74 74)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z7418,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,(R u5 Z1875 5),Z3046,Z6341⟩,⟨⟨(R u93 Z660 93),Z7555,(R u93 Z660 93),(R u93 Z660 93)⟩,Z2134,Z3505,Z6792⟩,⟨⟨(R (R (R Z1172 u7 7) u21 21) u55 55),(R (R Z7815 u58 58) u122 122),(R (R (R Z1172 u7 7) u21 21) u55 55),(R (R (R Z1172 u7 7) u21 21) u55 55)⟩,Z2335,Z3868,(R (R Z7024 u58 58) u122 122)⟩,⟨(R u32 Z1642 32),(R u113 Z2552 113),Z5668,(R Z7286 u74 74)⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u87 87),Z7462,(R (R u71 (R Z352 u69 69) 71) u87 87),(R (R u71 (R Z352 u69 69) 71) u87 87)⟩,Z1951,Z3167,(R (R Z6438 u58 58) u122 122)⟩,⟨⟨Z773,Z7606,Z773,Z773⟩,Z2203,Z3639,Z6862⟩,⟨(R (R (R (R Z1356 u74 74) u89 89) u94 94) u122 122),(R u112 Z2376 112),Z4756,(R Z7188 u74 74)⟩,⟨Z1712,Z2645,Z5994,Z7319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z7374 u58 58) u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1814,(R u86 Z2773 86),(R Z6226 u74 74)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z7496,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u119 (R u71 Z2019 71) 119),Z3337,Z6622⟩,⟨⟨(R Z986 u81 81),(R (R Z7751 u58 58) u122 122),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2242,Z3741,(R (R Z6943 u58 58) u122 122)⟩,⟨(R u32 Z1419 32),(R u112 Z2437 112),Z5001,(R Z7222 u74 74)⟩⟩,⟨⟨⟨Z177,Z7403,Z177,Z177⟩,Z1856,(R u119 Z2867 119),Z6288⟩,⟨⟨Z599,Z7539,Z599,Z599⟩,(R u112 Z2074 112),Z3439,(R Z6748 u74 74)⟩,⟨⟨Z1037,Z7789,Z1037,Z1037⟩,(R u112 Z2287 112),Z3827,Z6996⟩,⟨(R (R u93 (R Z1515 u89 89) 93) u94 94),(R u112 Z2485 112),Z5271,(R (R (R Z7269 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨(R u5 Z249 5),Z7446,(R u5 Z249 5),(R u5 Z249 5)⟩,(R u5 Z1886 5),Z3052,Z6350⟩,⟨⟨Z695,(R (R Z7564 u58 58) u122 122),Z695,Z695⟩,Z2141,Z3555,(R (R Z6803 u58 58) u122 122)⟩,⟨⟨(R u32 Z1221 32),Z7822,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2340,Z3875,Z7036⟩,⟨(R u96 Z1647 96),(R Z2574 u122 122),Z5692,Z7293⟩⟩,⟨⟨⟨(R u71 Z385 71),Z7467,(R u71 Z385 71),(R u71 Z385 71)⟩,Z1957,Z3211,Z6446⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7611,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2214,Z3647,Z6877⟩,⟨(R u25 Z1362 25),(R u112 Z2388 112),Z4843,(R Z7196 u74 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z2651 u50 50) u51 51),(R (R Z6020 u58 58) u122 122),Z7326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z7355,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1760,Z2676,Z6050⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z7477,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1971,(R u48 (R u32 Z3283 32) 48),Z6571⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50),(R (R Z7620 u58 58) u122 122),(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50),(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50)⟩,Z2228,Z3665,Z6918⟩,⟨Z1380,(R u48 Z2406 48),Z4921,(R Z7202 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1821,(R u119 (R Z2834 u117 117) 119),Z6244⟩,⟨⟨Z554,Z7524,Z554,Z554⟩,(R u48 Z2041 48),Z3393,Z6648⟩,⟨⟨Z999,Z7770,Z999,Z999⟩,(R u48 Z2259 48),Z3764,Z6952⟩,⟨(R u96 Z1445 96),(R u112 Z2474 112),Z5078,(R Z7250 u74 74)⟩⟩,⟨⟨⟨Z187,Z7409,Z187,Z187⟩,Z1866,(R u113 Z2933 113),Z6314⟩,⟨⟨(R Z617 u74 74),Z7545,(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3489,(R Z6758 u74 74)⟩,⟨⟨(R u86 (R u85 Z1124 85) 86),Z7797,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,Z2313,Z3854,Z7007⟩,⟨(R u96 (R u93 Z1601 93) 96),(R u113 Z2509 113),Z5359,(R Z7276 u74 74)⟩⟩,⟨⟨⟨(R u86 Z289 86),Z7452,(R u86 Z289 86),(R u86 Z289 86)⟩,(R (R Z1922 u69 69) u117 117),Z3105,(R (R Z6390 u58 58) u122 122)⟩,⟨⟨Z743,Z7597,Z743,Z743⟩,(R Z2183 u122 122),Z3613,(R (R Z6853 u58 58) u122 122)⟩,⟨⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u29 29),(R (R Z7840 u58 58) u122 122),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u29 29),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u29 29)⟩,Z2345,Z4444,(R Z7179 u74 74)⟩,⟨(R u96 Z1656 96),(R u119 (R u113 Z2612 113) 119),Z5704,Z7310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7364,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1765,(R u49 Z2687 49),(R (R Z6089 u58 58) u122 122)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z7482,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1976,(R u112 (R u96 Z3310 96) 112),(R (R Z6590 u58 58) u122 122)⟩,⟨⟨(R u86 Z922 86),Z7625,(R u86 Z922 86),(R u86 Z922 86)⟩,Z2233,Z3699,Z6926⟩,⟨Z1406,(R u112 Z2430 112),Z4931,(R (R (R Z7212 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨Z141,(R (R Z7389 u58 58) u122 122),Z141,Z141⟩,Z1843,(R u119 (R (R Z2839 u87 87) u117 117) 119),Z6266⟩,⟨⟨Z562,Z7531,Z562,Z562⟩,(R u112 Z2061 112),Z3412,Z6668⟩,⟨⟨Z1024,Z7775,Z1024,Z1024⟩,(R u112 Z2274 112),Z3771,Z6963⟩,⟨(R u96 Z1456 96),(R u112 Z2478 112),Z5137,(R Z7257 u74 74)⟩⟩,⟨⟨⟨Z191,Z7415,Z191,Z191⟩,Z1870,(R (R Z3025 u51 51) u57 57),Z6330⟩,⟨⟨(R u5 Z627 5),Z7550,(R u5 Z627 5),(R u5 Z627 5)⟩,Z2130,Z3498,Z6779⟩,⟨⟨(R u86 (R u85 Z1131 85) 86),Z7806,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,Z2327,Z3862,Z7014⟩,⟨(R u96 Z1608 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z5526 u87 87),(R Z7281 u74 74)⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R (R Z7458 u58 58) u122 122),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,Z1931,(R u93 Z3147 93),Z6418⟩,⟨⟨(R u71 Z765 71),Z7603,(R u71 Z765 71),(R u71 Z765 71)⟩,(R (R Z2188 u74 74) u122 122),Z3633,Z6858⟩,⟨Z1307,(R u48 Z2360 48),Z4512,(R (R (R Z7185 u58 58) u74 74) u122 122)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u113 Z2616 113),Z5970,Z7314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z7369,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z2757 u22 22) u50 50),Z6098⟩,⟨⟨Z519,Z7493,Z519,Z519⟩,(R u119 Z2015 119),Z3331,Z6608⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7632,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2239,Z3708,Z6937⟩,⟨(R Z1410 u89 89),(R u112 Z2434 112),Z4986,(R Z7219 u74 74)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z7398,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1847,(R Z2862 u55 55),Z6274⟩,⟨⟨Z567,(R (R Z7536 u58 58) u122 122),Z567,Z567⟩,(R u112 Z2070 112),Z3424,Z6723⟩,⟨⟨Z1031,Z7785,Z1031,Z1031⟩,(R u112 Z2281 112),Z3810,(R (R Z6968 u58 58) u122 122)⟩,⟨(R u93 (R u85 Z1506 85) 93),(R u112 Z2482 112),Z5248,(R Z7265 u74 74)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R (R Z7420 u58 58) u122 122),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,(R u5 Z1880 5),Z3047,Z6342⟩,⟨⟨(R u93 Z663 93),Z7556,(R u93 Z663 93),(R u93 Z663 93)⟩,Z2135,Z3506,Z6793⟩,⟨⟨(R u32 Z1209 32),(R (R Z7816 u58 58) u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2336,Z3869,(R (R Z7028 u58 58) u122 122)⟩,⟨(R u96 Z1644 96),(R u113 Z2554 113),Z5669,(R (R (R Z7290 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨(R Z377 u7 7),Z7463,(R Z377 u7 7),(R Z377 u7 7)⟩,Z1954,(R Z3184 u58 58),(R (R Z6440 u58 58) u122 122)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7607,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2204,Z3641,Z6867⟩,⟨(R (R (R (R Z1358 u74 74) u89 89) u94 94) u122 122),(R u112 Z2378 112),Z4772,(R Z7192 u74 74)⟩,⟨Z1723,Z2646,Z5998,Z7323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z7375,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1815,(R u86 Z2776 86),Z6234⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7498 u58 58) u122 122),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u119 (R u71 Z2022 71) 119),Z3339,Z6624⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z7752,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R u48 Z2243 48),Z3756,Z6944⟩,⟨(R u32 Z1426 32),(R u48 Z2462 48),Z5015,(R (R (R Z7224 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨Z178,Z7404,Z178,Z178⟩,Z1858,(R u119 Z2869 119),Z6290⟩,⟨⟨Z600,Z7540,Z600,Z600⟩,(R u112 Z2076 112),Z3452,(R Z6749 u74 74)⟩,⟨⟨Z1038,Z7790,Z1038,Z1038⟩,Z2295,Z3828,(R (R Z6998 u58 58) u122 122)⟩,⟨(R u32 Z1535 32),(R u112 Z2487 112),Z5343,(R Z7270 u74 74)⟩⟩,⟨⟨⟨(R u5 Z251 5),Z7447,(R u5 Z251 5),(R u5 Z251 5)⟩,(R u5 Z1887 5),(R Z3078 u58 58),Z6366⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z7565 u58 58) u122 122),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z2145,Z3557,(R (R Z6815 u58 58) u122 122)⟩,⟨⟨(R u96 (R u86 Z1238 86) 96),(R (R Z7824 u58 58) u122 122),(R u96 (R u86 Z1238 86) 96),(R u96 (R u86 Z1238 86) 96)⟩,Z2341,Z3881,(R Z7173 u74 74)⟩,⟨(R u96 Z1652 96),(R u119 (R u113 Z2602 113) 119),Z5693,Z7297⟩⟩,⟨⟨⟨Z405,(R (R Z7471 u58 58) u122 122),Z405,Z405⟩,Z1959,(R u119 Z3248 119),Z6552⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7613,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2217,Z3649,(R Z6909 u74 74)⟩,⟨(R u25 Z1371 25),(R u112 Z2389 112),Z4848,(R Z7197 u74 74)⟩,⟨Z1749,Z2665,Z6022,Z7327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7359 u58 58) u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1761,Z2677,Z6066⟩,⟨⟨Z471,Z7478,Z471,Z471⟩,Z1973,(R u112 (R u96 Z3300 96) 112),Z6572⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7621,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2229,Z3668,Z6919⟩,⟨Z1395,(R u48 Z2411 48),Z4924,(R Z7206 u74 74)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7383,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1822,(R u119 (R (R Z2835 u87 87) u117 117) 119),Z6254⟩,⟨⟨Z559,(R (R Z7528 u58 58) u122 122),Z559,Z559⟩,(R u48 Z2047 48),Z3394,Z6656⟩,⟨⟨Z1005,Z7771,Z1005,Z1005⟩,(R u48 Z2261 48),Z3765,Z6954⟩,⟨(R u96 Z1446 96),(R u112 Z2475 112),Z5118,(R (R (R Z7254 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨Z188,Z7410,Z188,Z188⟩,Z1867,(R u113 Z2936 113),Z6316⟩,⟨⟨Z618,Z7546,Z618,Z618⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3493,(R (R (R Z6761 u58 58) u74 74) u122 122)⟩,⟨⟨(R u86 (R u85 Z1125 85) 86),(R (R Z7800 u58 58) u122 122),(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,Z2314,Z3857,Z7008⟩,⟨(R u96 (R u93 Z1602 93) 96),(R u113 Z2512 113),Z5360,(R Z7277 u74 74)⟩⟩,⟨⟨⟨(R u86 Z293 86),Z7453,(R u86 Z293 86),(R u86 Z293 86)⟩,(R (R Z1923 u69 69) u117 117),Z3119,(R (R Z6392 u58 58) u122 122)⟩,⟨⟨(R Z748 u7 7),Z7598,(R Z748 u7 7),(R Z748 u7 7)⟩,(R (R Z2185 u74 74) u122 122),Z3617,Z6854⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z7842,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,Z2346,Z4488,(R Z7180 u74 74)⟩,⟨(R u96 Z1657 96),(R u119 (R u113 Z2613 113) 119),Z5706,Z7311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7365,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1787 u3 3) u33 33),(R u49 Z2698 49),(R (R Z6090 u58 58) u122 122)⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7486 u58 58) u122 122),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1977,Z3320,Z6596⟩,⟨⟨(R Z933 u81 81),Z7626,(R Z933 u81 81),(R Z933 u81 81)⟩,Z2235,Z3703,(R (R Z6929 u58 58) u122 122)⟩,⟨(R Z1407 u89 89),(R u112 Z2431 112),Z4939,(R Z7213 u74 74)⟩⟩,⟨⟨⟨Z158,(R (R Z7395 u58 58) u122 122),Z158,Z158⟩,Z1844,Z2840,Z6267⟩,⟨⟨Z563,Z7532,Z563,Z563⟩,(R u112 Z2064 112),Z3417,(R (R Z6680 u58 58) u122 122)⟩,⟨⟨Z1025,(R (R Z7779 u58 58) u122 122),Z1025,Z1025⟩,(R u112 Z2275 112),Z3773,Z6964⟩,⟨(R u96 Z1457 96),(R u112 Z2479 112),Z5173,(R (R (R Z7262 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨Z192,Z7416,Z192,Z192⟩,Z1871,Z3035,(R (R Z6338 u58 58) u122 122)⟩,⟨⟨(R u5 Z633 5),Z7551,(R u5 Z633 5),(R u5 Z633 5)⟩,Z2131,Z3500,Z6784⟩,⟨⟨(R u86 Z1140 86),Z7807,(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z2329,Z3864,Z7015⟩,⟨(R u32 Z1631 32),(R u113 Z2549 113),Z5597,(R Z7282 u74 74)⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u87 87),Z7459,(R (R u71 (R Z349 u69 69) 71) u87 87),(R (R u71 (R Z349 u69 69) 71) u87 87)⟩,Z1943,(R Z3152 u117 117),Z6426⟩,⟨⟨(R u71 Z767 71),Z7604,(R u71 Z767 71),(R u71 Z767 71)⟩,Z2189,Z3635,(R (R Z6860 u58 58) u122 122)⟩,⟨(R u25 Z1315 25),(R u48 Z2364 48),Z4652,(R Z7186 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u113 Z2617 113),Z5972,(R (R Z7317 u58 58) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z7371,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1796,(R (R Z2759 u22 22) u50 50),(R (R (R Z6222 u58 58) u74 74) u122 122)⟩,⟨⟨Z522,Z7494,Z522,Z522⟩,(R u71 Z2016 71),Z3333,Z6610⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7738 u58 58) u122 122),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2240,Z3716,Z6938⟩,⟨Z1411,(R u112 Z2435 112),Z4992,(R Z7220 u74 74)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z7401,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1848,(R Z2864 u55 55),(R (R Z6282 u58 58) u122 122)⟩,⟨⟨Z590,Z7537,Z590,Z590⟩,(R u112 Z2071 112),Z3427,(R (R Z6728 u58 58) u122 122)⟩,⟨⟨Z1035,Z7786,Z1035,Z1035⟩,(R u112 Z2285 112),Z3813,Z6969⟩,⟨(R u93 (R u85 Z1507 85) 93),(R u112 Z2483 112),Z5252,(R Z7266 u74 74)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z7421,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,(R u5 Z1881 5),Z3049,Z6343⟩,⟨⟨(R Z666 u69 69),(R (R Z7558 u58 58) u122 122),(R Z666 u69 69),(R Z666 u69 69)⟩,Z2136,Z3542,Z6797⟩,⟨⟨(R u32 Z1210 32),(R (R Z7820 u58 58) u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2338,Z3870,(R (R Z7034 u58 58) u122 122)⟩,⟨(R u96 Z1645 96),(R u113 Z2555 113),Z5671,(R (R (R Z7291 u58 58) u74 74) u122 122)⟩⟩,⟨⟨⟨Z379,(R (R Z7465 u58 58) u122 122),Z379,Z379⟩,Z1955,(R (R Z3207 u94 94) u122 122),Z6442⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7609 u58 58) u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2205,Z3642,(R (R Z6871 u58 58) u122 122)⟩,⟨(R (R (R Z1359 u74 74) u94 94) u122 122),(R u112 Z2385 112),Z4778,(R Z7193 u74 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z2647,Z6012,Z7324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z7376,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1817,(R u86 Z2780 86),Z6236⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7499,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u119 (R u71 Z2023 71) 119),Z3352,Z6626⟩,⟨⟨Z989,(R (R Z7756 u58 58) u122 122),Z989,Z989⟩,(R u48 Z2247 48),Z3758,Z6949⟩,⟨(R u32 Z1431 32),(R u48 Z2471 48),Z5060,(R Z7225 u74 74)⟩⟩,⟨⟨⟨Z180,Z7405,Z180,Z180⟩,Z1859,(R u119 Z2873 119),Z6294⟩,⟨⟨(R Z612 u74 74),Z7541,(R Z612 u74 74),(R Z612 u74 74)⟩,Z2083,Z3465,(R Z6750 u74 74)⟩,⟨⟨Z1039,(R (R Z7794 u58 58) u122 122),Z1039,Z1039⟩,Z2302,Z3830,Z7001⟩,⟨(R u32 Z1581 32),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5345,(R Z7271 u74 74)⟩⟩,⟨⟨⟨Z262,Z7448,Z262,Z262⟩,(R u5 Z1891 5),Z3087,Z6370⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z7566,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R Z2162 u58 58),Z3559,Z6816⟩,⟨⟨(R u96 (R u86 Z1241 86) 96),(R (R Z7830 u58 58) u122 122),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,Z2342,Z4288,(R Z7174 u74 74)⟩,⟨(R u96 Z1653 96),(R u113 Z2603 113),Z5694,(R (R Z7304 u58 58) u122 122)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z7472,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1960,(R u119 Z3254 119),(R (R Z6558 u58 58) u122 122)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7615 u58 58) u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2218,Z3651,(R Z6910 u74 74)⟩,⟨(R u25 Z1374 25),(R u112 Z2390 112),Z4909,(R (R (R Z7199 u58 58) u74 74) u122 122)⟩,⟨Z1750,Z2668,Z6026,(R (R Z7329 u58 58) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16390 ok16390)
