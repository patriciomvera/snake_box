import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s37761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 9076680881059448520742) (lf 57349)) (node (lf 97318121824421) (lf 954863187500105782) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9150341752166807830558) (lf 1663051) (lf 1663051)) (node (lf 974887) (lf 7231799291609604079624) (lf 974887) (lf 974887))) (node (node (lf 25840603750407) (lf 3408249) (lf 9076861044835752968266) (lf 25840603750407)) (node (lf 16174686383) (lf 1144050655733727352) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 7896044225443127574568) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407239156768852) (lf 6125012664882062114830) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386419859607) (lf 819744752580083736) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 7379454317788934766616) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 909815644542287880) (lf 1777753) (lf 1777753)) (node (lf 16980484317) (lf 7231862349700968775702) (lf 16980484317) (lf 16980484317))) (node (node (lf 105014032031895) (lf 1080953531370700830) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 6198817663272125448220) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 141298384814118) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 8707745992987516633114) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 107756837699634) (lf 4764917767)) (node (lf 6789194545579406164104) (lf 1080971125435793466) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162629) (lf 8043600158137004769310) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 7453223270889304653832) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325524299813) (lf 6346391609265000529936) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544200349672429731908) (lf 7822320301741961707564) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827109511255) (lf 9076536752677232869390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576584) (lf 1134996726496591896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576115739) (lf 7379481339386699038744) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 738672804677034006) (lf 14564368537) (lf 14564368537)) (node (lf 17114783967) (lf 82468070113302) (lf 17114783967) (lf 17114783967))) (node (node (lf 270365) (lf 1116985077504344104) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 6641584557038233780252) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 115457378631730) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 9076861018447473901594) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261243017) (lf 3391835) (lf 1108000964973576242) (lf 110512261243017)) (node (lf 12684992677) (lf 1117004868713644108) (lf 12684992677) (lf 12684992677)) (node (lf 43435743043599) (lf 9298059819944828796958) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 945830694041829384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026940553) (lf 783715955024183312) (lf 14026940553) (lf 14026940553)) (node (lf 65424767508503) (lf 7600959357463881646096) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416773) (lf 7896107282434980642868) (lf 16443416773) (lf 16443416773)) (node (lf 1144050661371592886) (lf 882783596988366862) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120409073901723) (lf 918823944650850332) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 7600878297068635340824) (lf 8389107757) (lf 8389107757)) (node (lf 14832853147) (lf 88521021374490) (lf 14832853147) (lf 14832853147)) (node (lf 3252619) (lf 9002920917566147346454) (lf 3252619) (lf 3252619))) (node (node (lf 1315079681179164676) (lf 810743601377476654) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1459208065542299652) (lf 6863008536317934354460) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1056849) (lf 141300800766022) (lf 1056849) (lf 1056849)) (node (lf 3260715) (lf 1107975676205875236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13758603403) (lf 3285391) (lf 9003074065242245660740) (lf 13758603403)) (node (lf 11745419407) (lf 981902379597906006) (lf 11745419407) (lf 11745419407)) (node (lf 5436448841) (lf 7600869298665473605672) (lf 5436448841) (lf 5436448841)) (node (lf 1657395039200706640) (lf 8707773004689676255240) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 30238650327047) (lf 1116982327450206224) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968320663) (lf 6862900447727854010392) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 9150566947541339553850) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114833083) (lf 9002956941965119864846) (lf 17114833083) (lf 17114833083))) (node (node (lf 1548445) (lf 783715955963707422) (lf 1548445) (lf 1548445)) (node (lf 8523341883) (lf 9150485864056349065240) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 882795697723179044) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 747682205236772890) (lf 3293455) (lf 3293455))) (node (node (lf 3691372583) (lf 900818892459933748) (lf 3691372583) (lf 3691372583)) (node (lf 5302181895) (lf 8043735265026314502172) (lf 5302181895) (lf 5302181895)) (node (lf 9445732885817342951584) (lf 1098993766457311314) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522871) (lf 9076743930354720194596) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 13020446858) (lf 3490121) (lf 1098969576328708134) (lf 13020446858)) (node (lf 97318121824393) (lf 1080963977066709046) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459019851) (lf 6862972508620426952734) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175112361) (lf 9076473698983914684424) (lf 16175112361) (lf 16175112361))) (node (node (lf 9961593097067841052678) (lf 3506553) (lf 9076897078030818508882) (lf 9961593097067841052678)) (node (lf 11879653521) (lf 6346364587667236257808) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 7822320299542938452008) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 7453178238191565750286) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028833030774806) (lf 900809545872900120) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 7895963151853741735960) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 693632410155433998) (lf 5973401625) (lf 5973401625)) (node (lf 9445872510601273245884) (lf 8707601875600417259542) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122608365592731) (lf 783718705078321192) (lf 122608365592731) (lf 122608365592731)) (node (lf 499769) (lf 6862900449926877265948) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 945847192018108454) (lf 6376087583) (lf 6376087583)) (node (lf 3326235) (lf 945840589646643226) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40134925950983) (lf 3539279) (lf 1107993268392067122) (lf 40134925950983)) (node (lf 19998818348) (lf 918844288233209928) (lf 19998818348) (lf 19998818348)) (node (lf 14027432139) (lf 7896044219945569435678) (lf 14027432139) (lf 14027432139)) (node (lf 68726792233005) (lf 9076536749378697986056) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 7379409277394614468624) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704738771155) (lf 8043618181331607306286) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523800663) (lf 7453232281387094294542) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 878288799225069596) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107355) (lf 7895990173451506008088) (lf 12685107355) (lf 12685107355)) (node (lf 9150562459341049888920) (lf 1107967979624341526) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056893) (lf 1098960780235522070) (lf 1056893) (lf 1056893))) (node (node (lf 1319069) (lf 819749701120606252) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 7600815248872875294748) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 135250735710258) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 747687702794911780) (lf 3309861) (lf 3309861)))) (node (node (node (lf 109962438312073) (lf 3375457) (lf 909834881834991684) (lf 109962438312073)) (node (lf 1062952877965025444) (lf 963883583041880142) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448523) (lf 9150512888952648220702) (lf 14027448523) (lf 14027448523)) (node (lf 1080994217999302828) (lf 882780298453483528) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14295474329) (lf 837759150552727568) (lf 14295474329) (lf 14295474329)) (node (lf 65424633258023) (lf 6420169582758764707864) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254355) (lf 7822320307239519846454) (lf 65426915254355) (lf 65426915254355)) (node (lf 13872528070710259286072) (lf 9002893891570336563214) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 981886983818403978) (lf 963859940924637212) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107357) (lf 9150404799263056248856) (lf 12685107357) (lf 12685107357)) (node (lf 14967070875) (lf 945840589646340122) (lf 14967070875) (lf 14967070875)) (node (lf 3318163) (lf 9076897045045469675542) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 900827139535339566) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 7527109337371195686940) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827033) (lf 141301337702470) (lf 1827033) (lf 1827033)) (node (lf 3440941) (lf 8707745998485074772004) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13758734481) (lf 3457393) (lf 1062960569982206022) (lf 13758734481)) (node (lf 3288719405) (lf 1135024764781297750) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 9150395800859894513704) (lf 5436416017) (lf 5436416017)) (node (lf 1974509) (lf 9002956938666584981512) (lf 1974509) (lf 1974509))) (node (node (lf 10256632915856673923078) (lf 734172511369134104) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1107986675685179542) (lf 7822131139562495524888) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441748119) (lf 9150539933640156676168) (lf 119311441748119) (lf 119311441748119)) (node (lf 17047716026) (lf 9076897040647423164430) (lf 17047716026) (lf 17047716026))) (node (node (lf 17044242358287) (lf 837759151492251678) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 7822347312344609701912) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 90168611094564) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 9002758790178584969242) (lf 3490065) (lf 3490065))) (node (node (lf 819750800968704162) (lf 927840490224205876) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 48933166964805) (lf 9298140883638609985564) (lf 48933166964805) (lf 48933166964805)) (node (lf 15302410402) (lf 6124958618387998687240) (lf 15302410402) (lf 15302410402)) (node (lf 3408193) (lf 882796790993535014) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1006706695) (lf 3244363) (lf 9002920926362240368678) (lf 1006706695)) (node (lf 11342766217) (lf 900822190994817082) (lf 11342766217) (lf 11342766217)) (node (lf 927853687049044106) (lf 6862999530218191224862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712081577) (lf 7231817306008113594376) (lf 16712081577) (lf 16712081577))) (node (node (lf 113809185431691) (lf 3375485) (lf 113809185431691) (lf 113809185431691)) (node (lf 32439284441139) (lf 6346382602065745772560) (lf 32439284441139) (lf 32439284441139)) (node (lf 117661972979906) (lf 9298059825442386935848) (lf 117661972979906) (lf 117661972979906)) (node (lf 139104664461493) (lf 6125057700878335901710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416393367) (lf 927831143637172248) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 9371702677753190219800) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 747686058359308302) (lf 5973286937) (lf 5973286937)) (node (lf 1720445434923302974) (lf 7231871356900223533078) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 122608365592719) (lf 900812295390167080) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788214909369626001440) (lf 7822131141761518780444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 4698030113) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 7748542322750639390746) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 134148203790386) (lf 22541666230281)) (node (lf 3288703013) (lf 1080973872671359048) (lf 3288703013) (lf 3288703013)) (node (lf 15906480331) (lf 9297996769550045495326) (lf 15906480331) (lf 15906480331)) (node (lf 1639378441399271468) (lf 7453232278088559411208) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907429036952849072136) (lf 734172510832263184) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 8043492064049366286352) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 7896107279136445759534) (lf 14832804051) (lf 14832804051)) (node (lf 13798732086666477617206) (lf 9076545759876487626766) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 1270064576834289691) (lf 878297595318222876) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124085) (lf 9371729699350954491928) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 1157515274522755098) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105597) (lf 8707745990788493377558) (lf 2105597) (lf 2105597))) (node (node (lf 1368227) (lf 927836092177694764) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 6862963500321660567580) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 141300398080068) (lf 778321) (lf 778321)) (node (lf 3309863) (lf 9002758795676143108132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1663115) (lf 3490145) (lf 1107993268392083524) (lf 1663115)) (node (lf 3154436111) (lf 1144027565989544014) (lf 3154436111) (lf 3154436111)) (node (lf 13893197967) (lf 9150566932148176764958) (lf 13893197967) (lf 13893197967)) (node (lf 16174932143) (lf 9002893888271801679880) (lf 16174932143) (lf 16174932143))) (node (node (lf 14228357272) (lf 927831143100301328) (lf 14228357272) (lf 14228357272)) (node (lf 65424633159703) (lf 7600761203478323494936) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907539) (lf 7822320309438543102010) (lf 65427317907539) (lf 65427317907539)) (node (lf 16712130777) (lf 1062927584633339918) (lf 16712130777) (lf 16712130777))) (node (node (lf 1279072873855819802) (lf 1080953531236483100) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 16980091061) (lf 7600896311467144855576) (lf 16980091061) (lf 16980091061)) (node (lf 14698504347) (lf 1107974029354909722) (lf 14698504347) (lf 14698504347)) (node (lf 3449251) (lf 738675005982015514) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613922) (lf 963865988708352046) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1026937276696404162) (lf 9150422815860589019164) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1810649) (lf 134148203790369) (lf 1810649) (lf 1810649)) (node (lf 3162419) (lf 945846087204782116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112161729937546) (lf 3178869) (lf 1098993765584617542) (lf 112161729937546)) (node (lf 3288702993) (lf 1117012565295038554) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 7822239234749645635624) (lf 16174948559) (lf 16174948559)) (node (lf 1974449) (lf 675618012786769934) (lf 1974449) (lf 1974449))) (node (node (lf 10256777044239291965446) (lf 756694357796782104) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825655833) (lf 9150296712871999160344) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 88520216551438) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 7231817313704694988822) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 918823944785068062) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325103) (lf 9298086838244058185752) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 945846087204503585) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 909811792090644506) (lf 3227927) (lf 3227927))) (node (node (lf 100067236438178) (lf 1116991674574110772) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399365) (lf 6641584558137745408030) (lf 14027399365) (lf 14027399365)) (node (lf 1876133) (lf 7453124191697502322696) (lf 1876133) (lf 1876133)) (node (lf 3522881) (lf 1062940778772709414) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1543626759) (lf 3440973) (lf 9076743931454231822374) (lf 1543626759)) (node (lf 12416524453) (lf 963872585778118714) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 8043591150937750011934) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549839528) (lf 9076491713382424199176) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 113811198828687) (lf 3473789) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 7895909104260166680592) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 9150548923247225389096) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027413064843444) (lf 7453223274187839537166) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 119309428007063) (lf 963877532842246168) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124083) (lf 7895981166252251250712) (lf 4094124083) (lf 4094124083)) (node (lf 16711885015) (lf 78073983189006) (lf 16711885015) (lf 16711885015)) (node (lf 17114783935) (lf 8707610882799672016918) (lf 17114783935) (lf 17114783935))) (node (node (lf 8191210140627843104910) (lf 963862690173468712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 9150296715071022415900) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 111061479538738) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 8707809043382299934746) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 1098989367538040882) (lf 79791760605869319544422404)) (node (lf 11068532865974057410596) (lf 927853686511222860) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15906480325) (lf 7822320294045380313118) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 9076545756577952743432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14026940559) (lf 756694357259911184) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 8043555114444149587984) (lf 1499191) (lf 1499191)) (node (lf 14564368581) (lf 7379517383576880857140) (lf 14564368581) (lf 14564368581)) (node (lf 140204310192311) (lf 945833992576712718) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102814874558603) (lf 837759151358033948) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094074925) (lf 7896017195049270280216) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955624935450) (lf 88521021210650) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3187075) (lf 1062931982679851030) (lf 3187075) (lf 3187075))) (node (node (lf 29139809902597) (lf 1080958479508570156) (lf 29139809902597) (lf 29139809902597)) (node (lf 46734412161093) (lf 7379481341585722294300) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 1062957272856887364) (lf 761937) (lf 761937)) (node (lf 3506473) (lf 909817289648783396) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10537279627) (lf 3178861) (lf 9076707919149887209540) (lf 10537279627)) (node (lf 11879702695) (lf 1117009266760155220) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 6715398561528040243240) (lf 5436465229) (lf 5436465229)) (node (lf 16107815086) (lf 1062924286098456584) (lf 16107815086) (lf 16107815086))) (node (node (lf 1237015) (lf 963877532305375248) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 6346391613663047041048) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 8043699252721969889338) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 8707773007988211138574) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12684861595) (lf 756694358199435294) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 7822320290746845429784) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1157516374705487908) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 9002749782979330211866) (lf 3383707) (lf 3383707))) (node (node (lf 25841275035655) (lf 1135002774548742190) (lf 25841275035655) (lf 25841275035655)) (node (lf 43435608825863) (lf 8043681221830785957916) (lf 43435608825863) (lf 43435608825863)) (node (lf 2105561) (lf 1157554860163170378) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 7748542328248197529636) (lf 3309875) (lf 3309875)))) (node (node (node (lf 17043571204103) (lf 3342709) (lf 1108019656671526982) (lf 17043571204103)) (node (lf 7583703057) (lf 1135039058432458864) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 9371765736944066543656) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 7748308128972945932302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 783715955561054232) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 6420223625954293252120) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 738678858701897736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 8707556839604143472662) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550798358) (lf 963859941058854942) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 9150548914451132366872) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 1157532867514368038) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 1107970178647736346) (lf 3424537) (lf 3424537))) (node (node (lf 31338833158153) (lf 837769597188259894) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 7527028273677414498334) (lf 13490495625) (lf 13490495625)) (node (lf 16443547845) (lf 9076437670186895654920) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 7453367402570055188518) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 17314136068) (lf 3342663) (lf 909818389160575014) (lf 17314136068)) (node (lf 101716168335525) (lf 963870386754863158) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 6862963501421172195358) (lf 50033081294923) (lf 50033081294923)) (node (lf 581671) (lf 675614715594063880) (lf 581671) (lf 581671))) (node (node (lf 43432789794823) (lf 3424633) (lf 9076897073632771997770) (lf 43432789794823)) (node (lf 11879686313) (lf 1144052854756982908) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 8043618178033072422952) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768820) (lf 693632411296284686) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 117659959279767) (lf 878301993096364056) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639145) (lf 7527028270378879615000) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 1157536164036034568) (lf 5973401685) (lf 5973401685)) (node (lf 16980484285) (lf 738672806958759958) (lf 16980484285) (lf 16980484285))) (node (node (lf 122606218076311) (lf 1116982328389730334) (lf 122606218076311) (lf 122606218076311)) (node (lf 516153) (lf 6346391615862070296604) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 909818389160312865) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 9002893898167406329882) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 909834881834975282) (lf 4765048839)) (node (lf 3959808045) (lf 1116994973108994106) (lf 3959808045) (lf 3959808045)) (node (lf 12249124504285802504266) (lf 7379535385880762466334) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930637) (lf 7748371176069194350600) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837191354310794) (lf 3408255) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11363464596172608782372) (lf 6420178585559972954128) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544308438262711230546) (lf 7896107278036934131756) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511223) (lf 747675606824828942) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 7527055291976643887128) (lf 4228341787) (lf 4228341787)) (node (lf 16711885001) (lf 882794047717539862) (lf 16711885001) (lf 16711885001)) (node (lf 17114783935) (lf 909809593067388950) (lf 17114783935) (lf 17114783935))) (node (node (lf 270361) (lf 1134999476013858856) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 6715371533333206204444) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 129751030005810) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 9076897047244492931098) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92369178460297) (lf 3440987) (lf 1099008059235991602) (lf 92369178460297)) (node (lf 130304812884133) (lf 1135019267223158860) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423588720623686) (lf 8043699237328807100446) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104127393965) (lf 1062924286098292744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14027202705) (lf 810737552788455440) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 5829873772398985314328) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406084) (lf 8043681235024925491252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654554370230) (lf 7453367389375915655182) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 837756402579759242) (lf 927831143905607708) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107741) (lf 7822239225953552613400) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 84671052955674) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 9076707893861119770646) (lf 3260675) (lf 3260675))) (node (node (lf 1315079681447600132) (lf 819750800632234030) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459212463588810756) (lf 7379517370382741323804) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 663585) (lf 115454224416801) (lf 663585) (lf 663585)) (node (lf 3309867) (lf 882795691616272420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13758734475) (lf 3375473) (lf 9076861041537218084932) (lf 13758734475)) (node (lf 12819226767) (lf 1080981569252753494) (lf 12819226767) (lf 12819226767)) (node (lf 7583965261) (lf 7822230227550390878248) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188794928) (lf 9002920909869565952008) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47830836371463) (lf 1134996725959720976) (lf 47830836371463) (lf 47830836371463)) (node (lf 855785096552431766) (lf 7379409281792660979736) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511432038939215151126) (lf 9298140900131284402234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980336827) (lf 9076743918260092289038) (lf 16980336827) (lf 16980336827))) (node (node (lf 1810589) (lf 810737553727979550) (lf 1810589) (lf 1810589)) (node (lf 4228309039) (lf 9298059816646293913624) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 1157532867380150308) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 7453232287984164061210) (lf 3375377) (lf 3375377))) (node (node (lf 3691307015) (lf 900827139937992756) (lf 3691307015) (lf 3691307015)) (node (lf 5839052807) (lf 8043744272225569259548) (lf 5839052807) (lf 5839052807)) (node (lf 1876163) (lf 5534662808028219293704) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 9003074047650059616292) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 2483101701) (lf 3539273) (lf 1107976775717666854) (lf 2483101701)) (node (lf 11879653543) (lf 1116992774085738550) (lf 11879653543) (lf 11879653543)) (node (lf 120410416455883) (lf 7379481342685233922078) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711983273) (lf 6051225685288554807304) (lf 16711983273) (lf 16711983273))) (node (node (lf 9961593105864873598982) (lf 3539321) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16174686377) (lf 6420151563962208682000) (lf 16174686377) (lf 16174686377)) (node (lf 185823505596499) (lf 7896107275837910876200) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 8707556835206096961550) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210760) (lf 900827138058944536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 8043537104443686584344) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 725164211931660302) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 9002749780780306956310) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 810740302842593320) (lf 105014031999119) (lf 105014031999119)) (node (lf 1056829) (lf 7379409283991684235292) (lf 1056829) (lf 1056829)) (node (lf 6376054863) (lf 1157554857747251238) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 1062934181703106586) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 111055641034802) (lf 13745036271621)) (node (lf 19998916652) (lf 954873083104755784) (lf 19998916652) (lf 19998916652)) (node (lf 130305886871749) (lf 8043618172535514284062) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441600868428) (lf 747672308289945608) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 10035244966473436872712) (lf 3539327) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416622757) (lf 7526983229984559317008) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 7527172397661583638574) (lf 14564368595) (lf 14564368595)) (node (lf 8523800631) (lf 7748380186566983991310) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738740763) (lf 756694358065217564) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325083) (lf 8043564126041450856472) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 1107967980363235350) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 1107967979624480790) (lf 1056889) (lf 1056889))) (node (node (lf 1319065) (lf 837764099630121004) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 7895963154052764991516) (lf 1450145) (lf 1450145)) (node (lf 9371950412022486253726) (lf 107756837699617) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326245) (lf 7453232293481722200100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900812294652559497) (lf 3408225) (lf 945863679390826564) (lf 900812294652559497)) (node (lf 1433647) (lf 1080977171206242382) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 8043735266125826129950) (lf 14027448463) (lf 14027448463)) (node (lf 1135037413527748780) (lf 7453367386077380771848) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295670937) (lf 878304191582781456) (lf 14295670937) (lf 14295670937)) (node (lf 65424633258007) (lf 6862891440528599253016) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 7896107283534492270646) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710125068344) (lf 9076680867865308987406) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 981886983952621706) (lf 963877533110681628) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091067) (lf 9297978751853001097240) (lf 16980091067) (lf 16980091067)) (node (lf 14698569931) (lf 945840592800858138) (lf 14698569931) (lf 14698569931)) (node (lf 3326211) (lf 6125057707475405668378) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 918829992434565166) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 7600896313666168111132) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827025) (lf 129749620408353) (lf 1827025) (lf 1827025)) (node (lf 3457325) (lf 9002893903664964468772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13758734493) (lf 3482023) (lf 1098989367538040902) (lf 13758734493)) (node (lf 3288719401) (lf 1144031964036055126) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 9371756729744811786280) (lf 7583965201) (lf 7583965201)) (node (lf 16175177937) (lf 9003074032256896827400) (lf 16175177937) (lf 16175177937))) (node (node (lf 10256777031044749778950) (lf 878287699444989976) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1107989974220062870) (lf 7895918115857467949080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 9150548940839411433544) (lf 135804250415255) (lf 135804250415255)) (node (lf 139654889947322) (lf 6051225692985136201750) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 34636696870935) (lf 878304192522305566) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 7896134288639582126104) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 141298250596388) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 9076545766473557393434) (lf 3522833) (lf 3522833))) (node (node (lf 819750800968704162) (lf 954870335466537012) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 40136939708425) (lf 9371927859933582409756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 639585917232857096) (lf 1941733) (lf 1941733)) (node (lf 3440961) (lf 91264163135526) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1543577607) (lf 3260747) (lf 9076707902657212792870) (lf 1543577607)) (node (lf 97318121808009) (lf 918836589504331834) (lf 97318121808009) (lf 97318121808009)) (node (lf 981896882577490058) (lf 7379508364282998194206) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16174882985) (lf 693629114103578632) (lf 16174882985) (lf 16174882985))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 168228903354419) (lf 6715317483540607893520) (lf 168228903354419) (lf 168228903354419)) (node (lf 119860996235458) (lf 9150512894450206359592) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135043461982748884) (lf 738668407570071566) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14563877015) (lf 927848735823216664) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 6420241640352802766872) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 882794047180668942) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893308837950) (lf 747680006213517334) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7010483411371519295630) (lf 900827139132686376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564861) (lf 7895918118056491204636) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 10805100594) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 8707773014585280905242) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 135247849635890) (lf 40133852274697)) (node (lf 4094009381) (lf 1117002669690388552) (lf 4094009381) (lf 4094009381)) (node (lf 14027432133) (lf 9371783745845017919518) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091621) (lf 7748380183268449107976) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389090458612408328) (lf 878287698908119056) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 16443220149) (lf 8855148803294062952464) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 8043681231726390607918) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672215) (lf 882783596854001678) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421711769739) (lf 810737553593761820) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094124077) (lf 6715425574329711493144) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 747682203089248282) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 9076680872263355498518) (lf 2105593) (lf 2105593))) (node (node (lf 1351717) (lf 963864889196724268) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7379472334386467536924) (lf 1663171) (lf 1663171)) (node (lf 1056863) (lf 909834887673495620) (lf 1056863) (lf 1056863)) (node (lf 3375401) (lf 9076545771971115532324) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10403045515) (lf 3514795) (lf 7748542345840383574084) (lf 10403045515)) (node (lf 4228243471) (lf 963886879429279828) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 9298140884738121613342) (lf 14966972559) (lf 14966972559)) (node (lf 17114456239) (lf 9076680864566774104072) (lf 17114456239) (lf 17114456239))) (node (node (lf 116560313417880) (lf 954852740864573456) (lf 116560313417880) (lf 116560313417880)) (node (lf 93696104730989123407757334) (lf 7895909108658213191704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641470487) (lf 7896107285733515526202) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130745) (lf 1098956382189174798) (lf 16712130745) (lf 16712130745))) (node (node (lf 10478164998020239958042) (lf 1116982328255512604) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12684992669) (lf 7896044216647034552344) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 1107970179386490906) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 7453223280784909303834) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 963877534318641198) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276964839618) (lf 9297996768450533867548) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1810641) (lf 134151224066118) (lf 1810641) (lf 1810641)) (node (lf 3195187) (lf 1062939679261245476) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112161730035850) (lf 3228021) (lf 1108000964973576262) (lf 112161730035850)) (node (lf 7583703085) (lf 1135026963804553306) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 7896026211044618059816) (lf 14027448465) (lf 14027448465)) (node (lf 16175177937) (lf 7231799294908138962958) (lf 16175177937) (lf 16175177937))) (node (node (lf 100615985504407) (lf 878294296514854936) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639543) (lf 9297870665461944008728) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068439) (lf 91270270689318) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020102025498824900668) (lf 693636810684973078) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 34636696838159) (lf 927831144039825438) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 9371873814539030609944) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 91270270042150) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 945840589646479386) (lf 3277079) (lf 3277079))) (node (node (lf 1384489) (lf 1135006073083625524) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 6715371534432717832222) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 7748272096877392019464) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 1098969576328544294) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 2617368583) (lf 3457357) (lf 9003074048749571244070) (lf 2617368583)) (node (lf 11342749833) (lf 981886984287633466) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162635) (lf 6863008537417445982238) (lf 59928820162635) (lf 59928820162635)) (node (lf 131956697792680) (lf 6125057697579801018376) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 783713206245908618) (lf 3506557) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638579237) (lf 8043483056850111528976) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 9372062974519473537064) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041811574325428) (lf 7748371179367729233934) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416393353) (lf 981874339165716504) (lf 12416393353) (lf 12416393353)) (node (lf 33539064487963) (lf 6641611576436974796824) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 909805195020738574) (lf 14564384921) (lf 14564384921)) (node (lf 2089183) (lf 9002758787979561713686) (lf 2089183) (lf 2089183))) (node (node (lf 8191210140627843072142) (lf 963877533915988008) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 9297870667660967264284) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 111059332055090) (lf 17114587355) (lf 17114587355)) (node (lf 3473695) (lf 9002956948562189631514) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92919001391241) (lf 3359063) (lf 1107996566926999602) (lf 92919001391241)) (node (lf 11879686309) (lf 963882481382768716) (lf 11879686309) (lf 11879686309)) (node (lf 15906611405) (lf 7896107270340352737310) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 882780298319118344) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059465) (lf 878294295977984016) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 7379481334988652527632) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449557) (lf 7896026217641687826484) (lf 16443449557) (lf 16443449557)) (node (lf 139654621749462) (lf 1062927584633176078) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 120407060603019) (lf 878304192388087836) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094074909) (lf 6863008534118911098904) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 882794047985975322) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 1098960780235685910) (lf 3195139) (lf 3195139))) (node (node (lf 29140078338053) (lf 1116987276527599660) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734143692805) (lf 7600842270470639566876) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056861) (lf 111055641034785) (lf 1056861) (lf 1056861)) (node (lf 3162411) (lf 945846087204618276) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11611021451) (lf 3244397) (lf 8707809066472044118084) (lf 11611021451)) (node (lf 11879702671) (lf 1135023665269669972) (lf 11879702671) (lf 11879702671)) (node (lf 5436465225) (lf 9150368779262130241576) (lf 5436465225) (lf 5436465225)) (node (lf 139654084542638) (lf 1098953083654291464) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 30238650343447) (lf 981874338628845584) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 6420178589958019465240) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 8043708259921224646714) (lf 65427317907479) (lf 65427317907479)) (node (lf 16711884985) (lf 9002920913168100835342) (lf 16711884985) (lf 16711884985))) (node (node (lf 14832345243) (lf 878294296917508126) (lf 14832345243) (lf 14832345243)) (node (lf 4228341815) (lf 7896107267041817853976) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 90163309215777) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 9076536759274302636058) (lf 3211529) (lf 3211529))) (node (node (lf 3154452519) (lf 1144009973803499566) (lf 3154452519) (lf 3154452519)) (node (lf 5839069255) (lf 9150485866255372320796) (lf 5839069255) (lf 5839069255)) (node (lf 1777825) (lf 1062964968028782625) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 9002920925262728740900) (lf 3326259) (lf 3326259)))) (node (node (node (lf 25840603766799) (lf 3252619) (lf 8707809069770579001418) (lf 25840603766799)) (node (lf 11879702701) (lf 1135039060579942512) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 7379535391378320605224) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 9002686725987477143566) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100066162573463) (lf 878297595049787416) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825541145) (lf 6641584554839210524696) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068054) (lf 747686057956655112) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549869) (lf 9076491721079005593622) (lf 16980549869) (lf 16980549869))) (node (node (lf 86441664369572614550798350) (lf 963877533244899358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 9298122867041077215256) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 91264163037217) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 882790194058133530) (lf 3473689) (lf 3473689))) (node (node (lf 10920724719606218145828) (lf 900819991971561526) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399305) (lf 7600815249972386922526) (lf 14027399305) (lf 14027399305)) (node (lf 16443547813) (lf 6051207670890045292552) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 7748515307749944885286) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1335435) (lf 3424585) (lf 945847186716409894) (lf 1335435)) (node (lf 92919941079177) (lf 963877534855512118) (lf 92919941079177) (lf 92919941079177)) (node (lf 181424653697099) (lf 7379472335485979164702) (lf 181424653697099) (lf 181424653697099)) (node (lf 196820500791334) (lf 7748308125674411048968) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 43433863667727) (lf 3449251) (lf 9003074072938827055186) (lf 43433863667727)) (node (lf 11879686289) (lf 5756068777307456864272) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 7527172394363048755240) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675405039931916340) (lf 7231817309306648477710) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1253401) (lf 837759151089598488) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7600815246673852039192) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 1107974028146950152) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527069) (lf 7453223278585886048278) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014032031887) (lf 1134996726899245086) (lf 105014032031887) (lf 105014032031887)) (node (lf 516129) (lf 6420178592157042720796) (lf 516129) (lf 516129)) (node (lf 6376087631) (lf 909818394999078950) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 9076680874462378754074) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3440975) (lf 945863679390810162) (lf 1122313)) (node (lf 163831125229612) (lf 1144016570873266234) (lf 163831125229612) (lf 163831125229612)) (node (lf 12249124504285802504260) (lf 7600896314765679738910) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930605) (lf 8707601867903835865096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 6641539514444890226704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262711230532) (lf 9150485875051465343020) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8121147479) (lf 7231871352502177021966) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 1144003925751349272) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840795) (lf 7600842268271616311320) (lf 3959840795) (lf 3959840795)) (node (lf 14564270233) (lf 909815645481811990) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 945838390623223830) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 1144006675268616232) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 6862945485923151052828) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 134149076582450) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 747687701452734500) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109961364504713) (lf 3539291) (lf 1108015258624950322) (lf 109961364504713)) (node (lf 15906218149) (lf 1144026466477916236) (lf 15906218149) (lf 15906218149)) (node (lf 12322848423588720623630) (lf 8855355976573503766558) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1135039063399366860) (lf 1098953083654127624) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7674638256168252850312) (lf 878300893047848976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65425170161715) (lf 6198808653873847435288) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 7379535399074901999670) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7748515294555805351950) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615114) (lf 927848736091652124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107381) (lf 7896026202248525037592) (lf 12685107381) (lf 12685107381)) (node (lf 14967070931) (lf 909811792090505242) (lf 14967070931) (lf 14967070931)) (node (lf 3285391) (lf 9076743922658138800150) (lf 3285391) (lf 3285391))) (node (node (lf 99517413531813) (lf 837765199141748782) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857246212) (lf 8043600157037493141532) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 106390194915959185433296928) (lf 115459526115398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326251) (lf 7453367401470543560740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11611119761) (lf 3408241) (lf 9076897070334237114436) (lf 11611119761)) (node (lf 855780697969049742) (lf 1080981571400237142) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448785) (lf 7896017203845363302440) (lf 5436448785) (lf 5436448785)) (node (lf 1657395039200477232) (lf 9076707886164538376200) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47832447049751) (lf 1135014318145765392) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974287311014) (lf 7526983234382605828120) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215052822) (lf 9371927876426256826426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114554555) (lf 9003074035555431710734) (lf 17114554555) (lf 17114554555))) (node (node (lf 14832607389) (lf 878300893987373086) (lf 14832607389) (lf 14832607389)) (node (lf 4228309023) (lf 9371846792941266337816) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 90164651393057) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 7748380193164053757978) (lf 3440913) (lf 3440913))) (node (node (lf 10846928735012546469894) (lf 918833290969448500) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12027664488512367419398) (lf 8855419025868775440412) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1876131) (lf 5682236760618164142088) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630585349) (lf 3162443) (lf 7748542329347709157414) (lf 4630585349)) (node (lf 101716168335497) (lf 1135007172595253302) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416439435) (lf 8043564129339985739806) (lf 120410416439435) (lf 120410416439435)) (node (lf 15369576617) (lf 6125012661583527231496) (lf 15369576617) (lf 15369576617))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686353) (lf 6862873421732043227152) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 8043681228427855724584) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 9002704740385986658318) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028833030774792) (lf 918823944382414872) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 9150341748868272947224) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 738668406630522894) (lf 8120901717) (lf 8120901717)) (node (lf 1720445434923499582) (lf 9076536757075279380502) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 122606218043535) (lf 819747502097350696) (lf 122606218043535) (lf 122606218043535)) (node (lf 466977) (lf 7526983236581629083676) (lf 466977) (lf 466977)) (node (lf 8523604055) (lf 107762944606258) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 1098962979258941466) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293829) (lf 3195219) (lf 115454224416818) (lf 22541129293829)) (node (lf 19998916654) (lf 963880282359513160) (lf 19998916654) (lf 19998916654)) (node (lf 13758980293) (lf 8855274911780210950174) (lf 13758980293) (lf 13758980293)) (node (lf 1639378441600868396) (lf 7231871349203642138632) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 10035389081661512728584) (lf 734170311808974864) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702591025317) (lf 7600770206279531741200) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785989) (lf 7600959373956556062766) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 8707610878401625505806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270046982769180699) (lf 878294296783290396) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 104466222637210) (lf 9150368770466037219352) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398278219) (lf 738675003700289562) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056881) (lf 882787995034877974) (lf 1056881) (lf 1056881))) (node (node (lf 1319057) (lf 900814494413422636) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 8043537106642709839900) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 107762944622660) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 7748380198661611896868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171595) (lf 3440993) (lf 1062957271447289924) (lf 1171595)) (node (lf 3288719399) (lf 1117005968225271886) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 8043744273325080887326) (lf 14966972619) (lf 14966972619)) (node (lf 17114734799) (lf 7748515291257270468616) (lf 17114734799) (lf 17114734799))) (node (node (lf 14295670941) (lf 900809545336029200) (lf 14295670941) (lf 14295670941)) (node (lf 34638307581975) (lf 7379400274593406222360) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 8043681236124437119030) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130805) (lf 909805195021041678) (lf 16712130805) (lf 16712130805))) (node (node (lf 1286173) (lf 981874339434151964) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371765728147973521432) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1062938033081122842) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 738675004639838234) (lf 3350935) (lf 3350935))) (node (node (lf 810742502202319010) (lf 927837191689322542) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 954875284611965122) (lf 8043618171436002656284) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105567) (lf 129751030005830) (lf 2105567) (lf 2105567)) (node (lf 3506477) (lf 9076680879959936892964) (lf 3506477) (lf 3506477)))) (node (node (node (lf 94568470151306) (lf 3506545) (lf 1107996566926999622) (lf 94568470151306)) (node (lf 3288719377) (lf 1144031966183538774) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 7379517376979811090472) (lf 14027448525) (lf 14027448525)) (node (lf 16175177905) (lf 5682272792713718054926) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777044238889312262) (lf 734173610880778264) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1515577) (lf 8043492068447412797464) (lf 1515577) (lf 1515577)) (node (lf 135804653068499) (lf 9372062992111659581512) (lf 135804653068499) (lf 135804653068499)) (node (lf 16913219770) (lf 6125012669280108625942) (lf 16913219770) (lf 16913219770))) (node (node (lf 52228882915351) (lf 900809546275553310) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 8043708241229526974488) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 909817295487451172) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 882790193923768346) (lf 3162391) (lf 3162391))) (node (node (lf 95668787273890) (lf 963869287243235380) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535120437257) (lf 6346436652957855711262) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 7231763262812585050120) (lf 2007269) (lf 2007269)) (node (lf 3473729) (lf 909818389160411174) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 2617319431) (lf 3293515) (lf 8707809049979369701414) (lf 2617319431)) (node (lf 11879653541) (lf 927843788759089210) (lf 11879653541) (lf 11879653541)) (node (lf 981897982089117834) (lf 7600869293167915466782) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16711753897) (lf 7453178234893030866952) (lf 16711753897) (lf 16711753897))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 168229171789875) (lf 6862891436130552741904) (lf 168229171789875) (lf 168229171789875)) (node (lf 119861130453186) (lf 7896161319033439420456) (lf 119861130453186) (lf 119861130453186)) (node (lf 1135043461982748852) (lf 7231862345302922264590) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 101715094462601) (lf 954852741401444376) (lf 101715094462601) (lf 101715094462601)) (node (lf 9150418326558640242840) (lf 7379472332187444281368) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384981) (lf 78070023462926) (lf 14564384981) (lf 14564384981)) (node (lf 2089207) (lf 7453232285785140805654) (lf 2089207) (lf 2089207))) (node (node (lf 8191075032088930599054) (lf 918826693899681832) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564857) (lf 8043492070646436053020) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 8657616946) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 9002920919765170602010) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3342675) (lf 945866977925742642) (lf 40134926016521)) (node (lf 7315234853) (lf 1135017068199903304) (lf 7315234853) (lf 7315234853)) (node (lf 15906513101) (lf 7527172388865490616350) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956873) (lf 734173610343907344) (lf 9731956873) (lf 9731956873)) (node (lf 16443154597) (lf 6862963493724590800912) (lf 16443154597) (lf 16443154597)) (node (lf 14295916741) (lf 9150485876150976970798) (lf 14295916741) (lf 14295916741)) (node (lf 140204444672183) (lf 78070023602190) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008792731) (lf 819744752848519196) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 7379508360984463310872) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 747686059164614682) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 909809593067552790) (lf 2105585) (lf 2105585))) (node (node (lf 29140078370853) (lf 963877534184423468) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8043555121041219354652) (lf 1728707) (lf 1728707)) (node (lf 778273) (lf 945863684692525124) (lf 778273) (lf 778273)) (node (lf 3424553) (lf 882795691481907236) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624270987) (lf 3539297) (lf 8707773037675025088580) (lf 13624270987)) (node (lf 11142112670088899641358) (lf 963886881576763476) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378728590) (lf 9371927861033094037534) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17047617742) (lf 909801896486158344) (lf 17047617742) (lf 17047617742))) (node (node (lf 14228553880) (lf 954870333050617872) (lf 14228553880) (lf 14228553880)) (node (lf 101717107859607) (lf 8043483061248158040088) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 8043681238323460374586) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114393) (lf 1107963581578133518) (lf 16712114393) (lf 16712114393))) (node (node (lf 1279072875734892573) (lf 1134996726765027356) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 16980091053) (lf 8043618169236979400728) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1157560354500165658) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 7748371185964799000602) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1080959579020197934) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9371783744745506291740) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 134149076582470) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 1098968476817080356) (lf 3227955) (lf 3227955)))) (node (node (node (lf 112161730035856) (lf 3277173) (lf 1099008059235991622) (lf 112161730035856)) (node (lf 3288670225) (lf 1144034163059310682) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 8043600163634562908200) (lf 14027432137) (lf 14027432137)) (node (lf 16175177905) (lf 675618014128947214) (lf 16175177905) (lf 16175177905))) (node (node (lf 118208171548823) (lf 774708756306296856) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 9371657641756916432920) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101266) (lf 725157614459142152) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020102025498824769596) (lf 7453178242589612261398) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882882575) (lf 954852741804097566) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 7896161310237346398232) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 141298384650278) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 1062934181702942746) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 1144013272338382900) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270277) (lf 6862945487022662680606) (lf 14564270277) (lf 14564270277)) (node (lf 15906676933) (lf 8707502788712033533960) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 1107976775717503014) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 4764852231) (lf 3490125) (lf 9076861025044543668262) (lf 4764852231)) (node (lf 11879653513) (lf 981891933633462330) (lf 11879653513) (lf 11879653513)) (node (lf 59928551710789) (lf 7379517371482252951582) (lf 59928551710789) (lf 59928551710789)) (node (lf 136354744303784) (lf 738665109035188232) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 927828394321764490) (lf 3539325) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 33538661834789) (lf 9297861653864642740240) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610181) (lf 7527082324569524437036) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8707601871202370748430) (lf 2023543) (lf 2023543))) (node (node (lf 14563877001) (lf 981891931351760920) (lf 14563877001) (lf 14563877001)) (node (lf 4094124059) (lf 6715398552731947221016) (lf 4094124059) (lf 4094124059)) (node (lf 14564368585) (lf 1157536164438687758) (lf 14564368585) (lf 14564368585)) (node (lf 2089151) (lf 9076545764274534137878) (lf 2089151) (lf 2089151))) (node (node (lf 1318945) (lf 981877088682983464) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 9371657643955939688476) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 141300800766002) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 9076743924857162055706) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187435657) (lf 3424599) (lf 1062964968028782642) (lf 110511187435657)) (node (lf 130304007577765) (lf 963882483530252364) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 8043681222930297585694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 74771488718856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559503) (lf 774708755769425936) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772796951) (lf 7600842263873569800208) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832804037) (lf 8043618184630142189620) (lf 14832804037) (lf 14832804037)) (node (lf 139654621749430) (lf 1098956382189010958) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 120409073885339) (lf 900809546141335580) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107765) (lf 7379517368183718068248) (lf 8389107765) (lf 8389107765)) (node (lf 14832853203) (lf 1157532866709061658) (lf 14832853203) (lf 14832853203)) (node (lf 3219847) (lf 1107967979624644630) (lf 3219847) (lf 3219847))) (node (node (lf 1315079681447624741) (lf 1135001675037114412) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 46734412128261) (lf 8043564128240474112028) (lf 46734412128261) (lf 46734412128261)) (node (lf 1056857) (lf 111061479538758) (lf 1056857) (lf 1056857)) (node (lf 3195179) (lf 1062939679261081636) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13758505099) (lf 3309933) (lf 9002956971651933814852) (lf 13758505099)) (node (lf 105015105872015) (lf 1144030864524427348) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 6715425583125804515368) (lf 7583965263) (lf 7583965263)) (node (lf 17047339182) (lf 1107960283043250184) (lf 17047339182) (lf 17047339182))) (node (node (lf 47830836387863) (lf 981891930814890000) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 6641539518842936737816) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 8043735281518988918842) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 9076707889463073259534) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684861595) (lf 774708756708950046) (lf 12684861595) (lf 12684861595)) (node (lf 4228341807) (lf 8043681219631762702360) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 90168610930724) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 747682203894595610) (lf 3211535) (lf 3211535))) (node (node (lf 3691323431) (lf 819754099167117364) (lf 3691323431) (lf 3691323431)) (node (lf 4899528711) (lf 8043699236229295472668) (lf 4899528711) (lf 4899528711)) (node (lf 2105553) (lf 1062964969438281810) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 9076707901557701165092) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43432789811215) (lf 3277175) (lf 9076743951245441122378) (lf 43432789811215)) (node (lf 11879702697) (lf 1144046257687216240) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 7600896320263237877800) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 9076473702282449567758) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117658348617879) (lf 810737553325326360) (lf 117658348617879) (lf 117658348617879)) (node (lf 8120639529) (lf 6715371531134182948888) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101206) (lf 882794046778015752) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16980549853) (lf 6125057705276382412822) (lf 16980549853) (lf 16980549853))) (node (node (lf 86441664369572614550765582) (lf 981874339568369694) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 9371909843336049639448) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 91270270205990) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 7453367395972985421850) (lf 3490073) (lf 3490073))) (node (node (lf 10920724719606218145800) (lf 918834390481076278) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270217) (lf 7822176178857304195102) (lf 14564270217) (lf 14564270217)) (node (lf 15369543845) (lf 6124994647185017716744) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 8707745999584586399782) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1597579) (lf 3457353) (lf 1062940778772873254) (lf 1597579)) (node (lf 11342766245) (lf 981884785264377910) (lf 11342766245) (lf 11342766245)) (node (lf 181425459003467) (lf 8043555122140730982430) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175112393) (lf 9002686722688942260232) (lf 16175112393) (lf 16175112393))) (node (node (lf 9961448981879765196806) (lf 3473785) (lf 9076861049233799479378) (lf 9961448981879765196806)) (node (lf 16174686381) (lf 5829855753602429288464) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 7600959370658021179432) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407238955171892) (lf 693632412638461966) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10330428900450345598984) (lf 878304192119652376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622839) (lf 7822176175558769311768) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 675618011645919246) (lf 8120901719) (lf 8120901719)) (node (lf 139104664527037) (lf 7748371183765775745046) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076303) (lf 1144003926154002462) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056831) (lf 6641539521041959993372) (lf 1056831) (lf 1056831)) (node (lf 8523604059) (lf 1157536166049300518) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 909811792090808346) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 1062957271447273522) (lf 13745036271623)) (node (lf 163831125229612) (lf 918844286085726280) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724082885) (lf 7822257243650597011486) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 9002749773083725561864) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 3473791) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716799950966136882) (lf 6862900443329807499280) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311307530437) (lf 7379508373079091216430) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 747675608167006222) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 734173611149213724) (lf 50029859676187) (lf 50029859676187)) (node (lf 11584834534455804051482) (lf 7822203197156533583896) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711884953) (lf 945844442500841494) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 1062931982679687190) (lf 1056895) (lf 1056895))) (node (node (lf 1319071) (lf 783720904101576748) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 7379454319987958022172) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 135247849472033) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 7231871364596804927524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 109962438246537) (lf 3318163) (lf 1108019656671526962) (lf 109962438246537)) (node (lf 15906349229) (lf 963883580894396494) (lf 15906349229) (lf 15906349229)) (node (lf 12322848423588720590862) (lf 8043708244528061857822) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399366828) (lf 1107960283043086344) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12147990681) (lf 819744752043212816) (lf 12147990681) (lf 12147990681)) (node (lf 30239992635415) (lf 6346382606463792283672) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 8043618185729653817398) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 8707745986390446866446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952629915) (lf 954852741669879836) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 8043600154838469885976) (lf 12685107373) (lf 12685107373)) (node (lf 14967070923) (lf 909815645750247450) (lf 14967070923) (lf 14967070923)) (node (lf 3293443) (lf 9076861016248450646038) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 900815593925050414) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 7379535384781250838556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 115457378631750) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 7748515306650433257508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13758603409) (lf 3441009) (lf 945866977925742662) (lf 13758603409)) (node (lf 1450033) (lf 1117010366271782998) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 8043591156435308150824) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132188794928) (lf 8707809033486695284744) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47832446984199) (lf 1144003925214478352) (lf 47832446984199) (lf 47832446984199)) (node (lf 1107989974287310998) (lf 7600770210677578252312) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 7896134315027861192776) (lf 135804250415315) (lf 135804250415315)) (node (lf 17047716058) (lf 9076861011850404134926) (lf 17047716058) (lf 17047716058))) (node (node (lf 1302559) (lf 819744752982736926) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 7600977376260437671960) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 90170758578212) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 8707610884998695272474) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 918841538447507508) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9150566931048665137180) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 6051171642093026263048) (lf 1597603) (lf 1597603)) (node (lf 3375425) (lf 9076897052742051069988) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 4630814725) (lf 3195211) (lf 8707773021182350671910) (lf 4630814725)) (node (lf 12416524455) (lf 1144014371850010678) (lf 12416524455) (lf 12416524455)) (node (lf 981897982156300482) (lf 6715425577628246376478) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712081609) (lf 693629112761401352) (lf 16712081609) (lf 16712081609))) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 8855234388183685070992) (lf 5829873768000938803216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 981902380739748034) (lf 9150485872852442087464) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664461525) (lf 9076491716680959082510) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893321) (lf 918841536568459288) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 9297915701458217795608) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 738678859104550926) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308837950) (lf 747680004871340054) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 122608365592727) (lf 837761900606865448) (lf 122608365592727) (lf 122608365592727)) (node (lf 401441) (lf 7600770212876601507868) (lf 401441) (lf 401441)) (node (lf 6376054815) (lf 107760797122610) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 1107970178647900186) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133315338245) (lf 3227987) (lf 129749620408370) (lf 40133315338245)) (node (lf 1417261) (lf 963880284506996808) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 9150422816960100646942) (lf 14832738507) (lf 14832738507)) (node (lf 1639371844329504812) (lf 747672309632122888) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10035389090458612408334) (lf 878285499884830736) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16443187381) (lf 7822131135164449013776) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206611) (lf 7822320302841473335342) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 9002758783581515202574) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064576834273307) (lf 774708756574732316) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548349) (lf 9297942723055982067736) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 738678859909857306) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105599) (lf 7748515298953851863062) (lf 2105599) (lf 2105599))) (node (node (lf 1351843) (lf 918828892922937388) (lf 1351843) (lf 1351843)) (node (lf 9445588753034933305504) (lf 9371702679952213475356) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 107760797139012) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 8707610890496253411364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1269899) (lf 3473761) (lf 1098986069003124804) (lf 1269899)) (node (lf 3288719375) (lf 1135020366734786638) (lf 3288719375) (lf 3288719375)) (node (lf 122609439694991) (lf 8855419026968287068190) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114734767) (lf 8707745983091911983112) (lf 17114734767) (lf 17114734767))) (node (node (lf 12080873624) (lf 918823943845543952) (lf 12080873624) (lf 12080873624)) (node (lf 65425170161687) (lf 7526974227183351070744) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426915254295) (lf 9150485880549023481910) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775554777) (lf 945833992576876558) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1279055281669775386) (lf 981891931620196380) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12685058205) (lf 7379535382582227583000) (lf 12685058205) (lf 12685058205)) (node (lf 14698569883) (lf 1107970178647597082) (lf 14698569883) (lf 14698569883)) (node (lf 3416479) (lf 7231862351899992031258) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102818) (lf 954858789453594670) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026932878649893058) (lf 8855274910680699322396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1826977) (lf 141303082745926) (lf 1826977) (lf 1826977)) (node (lf 3359023) (lf 909817289648947236) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112160656195722) (lf 3539313) (lf 1062964968028782662) (lf 112160656195722)) (node (lf 3288703017) (lf 1080983768276009050) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 7600878305864728363048) (lf 14027448521) (lf 14027448521)) (node (lf 1974481) (lf 6124994650483552600078) (lf 1974481) (lf 1974481))) (node (node (lf 84023517546408279848181766) (lf 878288798956634136) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655861) (lf 8855148807692109463576) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 7896134317226884448332) (lf 122609976631447) (lf 122609976631447)) (node (lf 17047437498) (lf 693636809342795798) (lf 17047437498) (lf 17047437498))) (node (node (lf 52228882915343) (lf 900827138461597726) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325111) (lf 9150512885654113337368) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1157536165915082788) (lf 16980353243) (lf 16980353243)) (node (lf 3211543) (lf 84667093368858) (lf 3211543) (lf 3211543))) (node (node (lf 100066833784994) (lf 1080962877555081268) (lf 100066833784994) (lf 100066833784994)) (node (lf 12101460473106039095304) (lf 6420223629252828135454) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876165) (lf 639585918575034376) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 945847186716246054) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 4764803079) (lf 3342667) (lf 9002956955159259398182) (lf 4764803079)) (node (lf 101716168319113) (lf 954865386523361338) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 7896017198347805163550) (lf 1679437) (lf 1679437)) (node (lf 136355549839560) (lf 8707556831907562078216) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 113811198713999) (lf 3441021) (lf 113811198713999) (lf 113811198713999)) (node (lf 168229171806259) (lf 7600761199080276983824) (lf 168229171806259) (lf 168229171806259)) (node (lf 1744981) (lf 8043744278822639026216) (lf 1744981) (lf 1744981)) (node (lf 1135043461982617780) (lf 738668408912248846) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119307280507017) (lf 963859940656201752) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 7600833261072361553944) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 88520216068110) (lf 14564384969) (lf 14564384969)) (node (lf 17114783967) (lf 7748380190965030502422) (lf 17114783967) (lf 17114783967))) (node (node (lf 8191210140627843104918) (lf 927833893154439208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564849) (lf 8855148809891132719132) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 111055640870945) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 9076707896060143026202) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 1062960569982206002) (lf 40134926082057)) (node (lf 7315365933) (lf 1144024267454660680) (lf 7315365933) (lf 7315365933)) (node (lf 130306960629957) (lf 7600959365160463040542) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 9002758780282980319240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11879456911) (lf 878288798419763216) (lf 11879456911) (lf 11879456911)) (node (lf 1098981675520925860) (lf 7895981161854204739600) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416787) (lf 9298059828740921819182) (lf 16443416787) (lf 16443416787)) (node (lf 136905775308983) (lf 909805195020877838) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407194837147) (lf 878301993364799516) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 7600869289869380583448) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955625000986) (lf 747682209196195866) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 945838390623387670) (lf 3162371) (lf 3162371))) (node (node (lf 24741763391493) (lf 981879287706239020) (lf 24741763391493) (lf 24741763391493)) (node (lf 1613893) (lf 9297933718055750565916) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 1062957271447273505) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 90164651507748) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13624369291) (lf 3424615) (lf 9002920942854914785348) (lf 13624369291)) (node (lf 97318524477583) (lf 1080980469741125716) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 6641611585233067819048) (lf 1712209) (lf 1712209)) (node (lf 17047617710) (lf 945830694041993224) (lf 17047617710) (lf 17047617710))) (node (node (lf 14228553884) (lf 963859940119330832) (lf 14228553884) (lf 14228553884)) (node (lf 135802102669479) (lf 6198817661073102192664) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 9150485882748046737466) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 7748542316153569624078) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286299) (lf 1144003926019784732) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 7600959361861928157208) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 747687708901818404) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 8707601877799440515098) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1116988376039227438) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302198343) (lf 7896107269240841109532) (lf 5302198343) (lf 5302198343)) (node (lf 1777873) (lf 1062960569982205985) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 1107975676206039076) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171471) (lf 3309941) (lf 1108015258624950342) (lf 1171471)) (node (lf 7583703081) (lf 1117024659922944112) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 9150404808059149271080) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 7453160223793056235534) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 878296495538143256) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 6346436649659320827928) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176150) (lf 725164211529007112) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14020102025498287898684) (lf 7748326147769501958166) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 86441664234464075638292494) (lf 954870333990141982) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 8043744270026546003992) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 882796797234806822) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 1098962979258777626) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 1144021519816441908) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 7379454321087469649950) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 9002650693891923230728) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 882796791127900198) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 2617434119) (lf 3539277) (lf 9076897053841562697766) (lf 2617434119)) (node (lf 12416524425) (lf 1080966176089964602) (lf 12416524425) (lf 12416524425)) (node (lf 59929625469003) (lf 7527091324072197799966) (lf 59929625469003) (lf 59929625469003)) (node (lf 136355549610152) (lf 738665110377365512) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 927837190414786698) (lf 3359103) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987412517) (lf 6198817656675055681552) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 7379535393577343860780) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523817079) (lf 9002749776382260445198) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 1080953530968047640) (lf 14564139161) (lf 14564139161)) (node (lf 4228341811) (lf 6862972505321892069400) (lf 4228341811) (lf 4228341811)) (node (lf 16711885013) (lf 725164212468531222) (lf 16711885013) (lf 16711885013)) (node (lf 17114587327) (lf 882787994900512790) (lf 17114587327) (lf 17114587327))) (node (node (lf 270367) (lf 1080956280485314600) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 6420223628153316507676) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 115454224252961) (lf 14967038159) (lf 14967038159)) (node (lf 3522847) (lf 9003074042152501477402) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261177481) (lf 3359067) (lf 1098993765584617522) (lf 110512261177481)) (node (lf 15906250925) (lf 1080976071694614604) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 9150485867354883948574) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 909801896485994504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879456905) (lf 878296495001272336) (lf 11879456905) (lf 11879456905)) (node (lf 31339772698647) (lf 8043618164838932889616) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482325) (lf 7822320306140008218676) (lf 16443482325) (lf 16443482325)) (node (lf 136356019486902) (lf 1107963581577969678) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 102815008776331) (lf 900827138327379996) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094009373) (lf 7527091320773662916632) (lf 4094009373) (lf 4094009373)) (node (lf 14832853195) (lf 84667093229594) (lf 14832853195) (lf 14832853195)) (node (lf 3227907) (lf 7748542320551616135190) (lf 3227907) (lf 3227907))) (node (node (lf 1315075283132653572) (lf 1144008874291871788) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459212463857270853) (lf 8043591149838238384156) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729121) (lf 111059332055110) (lf 729121) (lf 729121)) (node (lf 3244331) (lf 1098968476816916516) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11611119755) (lf 3342701) (lf 9076743947946906239044) (lf 11611119755)) (node (lf 12819226791) (lf 981902377450422358) (lf 12819226791) (lf 12819226791)) (node (lf 5436465169) (lf 7379508369780556333096) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 7748542312855034740744) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 1080953530431176720) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 6715326495137909162008) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 8855419042361449857082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114833115) (lf 8707809036785230168078) (lf 17114833115) (lf 17114833115))) (node (node (lf 121508719730843) (lf 878296495940796446) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 8855337958876459368472) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 882795691481792545) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 7231871359099246788634) (lf 3244303) (lf 3244303))) (node (node (lf 2751782919) (lf 837768497676632116) (lf 2751782919) (lf 2751782919)) (node (lf 5839118407) (lf 8043708243428550230044) (lf 5839118407) (lf 5839118407)) (node (lf 1712289) (lf 1098993765584617505) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 8707809048879858073636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863553039) (lf 3375481) (lf 9003074068540780544074) (lf 43433863553039)) (node (lf 11879702673) (lf 1135043456478969976) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 7822257249148155150376) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 6051225688587089690638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959230615) (lf 878300893584719896) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639513) (lf 6862945483724127797272) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568553951382) (lf 88519813414920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549821) (lf 738672805616582678) (lf 16980549821) (lf 16980549821))) (node (node (lf 87421577519247) (lf 981891931754414110) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9372062965723380514840) (lf 17114325167) (lf 17114325167)) (node (lf 9298154428528259072156) (lf 91268122722342) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522841) (lf 7748515301152875118618) (lf 3522841) (lf 3522841))) (node (node (lf 10920724719606218129416) (lf 927841589735833654) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 972891882211803272) (lf 8043537107742221467678) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974919) (lf 675614714251886600) (lf 974919) (lf 974919)) (node (lf 3342661) (lf 9002893904764476096550) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p37761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ac57041e983d2100411d8241035e0afc0a6816902460364017802b005a01dc006802521da1ce40038063102a0aac067830f060a07442fe81ef221d205606c8123029a43b409481af21f607140e58859102a443c88981ee902b0f4c25e80cb096a2c2c56b859d0aa51ce60f4840104760914120814d02d2048c06c802f005600b40528077004a01bc3a490fb0e72071488988588e9306bc1ca83a70556064c06780d7061e15cc0e88bf70bfa11d421e4739814a05340378417004a01dc016802b005e03640918169048243b409481e90476091411781af21f6071439c8407102a1d243e18d9d045132462bc8708961f2c3c0908c9090b321640c983af15ae17648784859834e06ac56b4739814a0534037841702520afc6b98325080e3fc440688150e721d2442c87c30c5e08a432f824b1aeb1c7432b4d73864a35d46b983ae83d308ec12081af057e05340b4812301b200bc015802d00ee0094876910500a2441c88581e9040607ba0f4d10b035e43ec6cc81c503d20df48865105804a01dc016802b005e03640918169029a0904876823b22224414885d10b21f636640e2911386f24432888c1af09a5443e1928fe8a20b009403b802d005600bc06c812302d2053412090ed057e0034883910f072a0e9c15591050406064c2fe8bf117e60a44811510f857e009403b802d005600bc06c812302d2053412090ed220e06bc87d81c503dd367612581ea9b330c946ce8d99075d441e1928feca1db43b48838395074e0aac0c980cf061e2fd2876c32d21da0e5487d81c5221b2fdc0908ad6a2170aac18280cea2130dbc1965107a1f6071457f812118f544160d782ab0406074287dc0cf21f6035a881cc0b02422b6a26fc3b109bd440618790faa1ff21843e050fd845e08a287dc52121e143e620290a1a14208aa87bc5ef0bd143d62fa85e8a1e708041d741218356149409050f183560482877c441209543b60d3837303251d763ae888f101d43ae1d88008a1d31224873c40721cb204441750e381d21dbc39e87d3052d43761d881af21b9134e1d980088997134c26585c4a1c317c42f450df91421f8a86ec5fd0bd1436e38a86c29b4b19a46d1c7150ca9363e20b84068e271c9c2c887129abb1db431648738e4e1c4a3d7c8950f191db639686650e8b0e44434886b0fd9137e25a8492888704c43c287451026102218ec5c5107e228442442bf829a05a4015802d014e02a400082510f5e0b1c3b682bf07160c741a182250f761ef43e087390e7a1d1442c875d0ede1e1404580eb02620f7c2c5844309bd20ee2fd85e89067228441d44df814a0034005883309bd110e439862d080619942218863104322844104833a05e09147db44df80ea105c439902f0872408215fc76d02d2137c09482be8b671224166c8330d0e1d2443b42bf805a00ac12887af059a0afc16380a7034a002c2d98d8f02aa1e343a787e907221ca43968d5d048a368c114862d0f7616ee44688588b6700b401582510f5e0b3415f814d014e02a40d280a500ea105c2dd81550f161e343ac874f10421fa41c885b31b4916ee20b82510f5e0b3415f85ad0b760e443f3875910423696128800104521ef43e1873d0e921d743b78815011603ac20383df0885363e0a680a5001a002c2b3856910e636946c782292142101a6d2c05100de10b421890269b1f40dc1228fb889bf1db4016802b02d209443d782cd057e0b4405380a9034a000411287bd0f821cf4430875d0ede1e1404580eb02620f7c2c5855d02aa1e2c3c687590e9e208441d87e908860e4429a85bd09bd1f1e2f887c690e708a4414c7bb0e722164318476d805a00ac0b482510f5e0b3415f82c7029a029c0d280a5001608bc19f90d905461db40aa878d0f221d3c3a987e90f960e4411c87290e561cb403a8829082e18ac42d874110e61a0a414c0a5001a002c03680051b1e35746d285fd0f8f0ad40e9476d82d200ac000802d04a21ebc16882bf059a1db4075833f0016069405380a90b5a16dc2dd855d0ac6159c2b483910fce1fa43f687590e9e1d4c41d87c710d208e4301866509be18ac2448859111a20aa3b6c33f00160694053822f04a2053405480a500021db43b787710e721cf43a088590f7a203c3af808b0c0608b4094882902aa1e343c8874f0ea61fa43e5839104721ca4396862b082e01d2414c5ad0b76159c1c884070fe2110c3ab8828a1b31f743ef874f0ea21fa43c783910b7605523d7c00103ca03a43d7877390c21dca86bc3b5001142a68548408a1ab433c116473f8e7e000a869c2510459434685387828f8b043c27e474d8e9a1f12867c7c30e8f000c3a48746a19b1024865d0a104594326447875c87470e6c398872f07460cb4374481190f62042863c00f03851efe3df81bf0e821e923d5c74d0f5543161d9842d07a5430e3d087baa1831fd441550938006424c0e150bf852a42f685a8488a177211c41950b990c220c285bc48b052e42d641988470fb142ce1648296a1631f443d0c88d0f4142be14f8294a15b21843eb50ab880e42a60018811214f21ec39f50a5801e06fa851d09b078142863e1909f908e205284ec41d080d426e40687f5911a1fd284cc04d016a027a84bc1c1212b000c849c7a1111a1cda848c04d001120064478800a11f21ec3df47ad911e1eb2846c1b104c9422e23382770cc9) (ReplayFast.packedGroup 6 0x455a0c9c1a50152029c016802b02d207a40c9807701b2048c1ca910707162b5c1888af100160c2456e830315be1cac39c8d73073a0cb239cc35b22350e2e176800d00160004185830f060a0c4c5c08bf317e230040648bfd0cfa1434167833906622fb4096806b0f022fe439e855f0ede446407542cf8e560aa43ee874f0fd222041c882cf0d8d064e89d816900560094005800d034a02a4053802d005e048c0f48c0503262b0c5718ad7019a2ba48a98ad922b62b941c587cd22250e2e8ad802500160034015802f034a02a4053802d024605a40f48c0503262b0c39c913b22a603345748ae50abe2b64000838b06660d04570812d15e60dd43c08af50e7a1dbc075858d22ae1b8c576515b82d200ac012800b001a069405480a7005a00bc09181e9180a064c56188ed11de452a8acc6130cad454e0b49150a2770094005800d034a02a4053802d005600bc091816903d230140c98ae301b21ce456e914d220601fc573839b15862b5c8a98ad90c2644ec57751578a0612142e284a122ab212c41bc895106d21463aa88510b8945361b8914d15c1454e0b4802b004a002c00681a50152029c016802f024607a460281931586454647688ef229f017c004514d86b20ddc1bf8adf15ea44de393911a8e7305a40158025001600340d280a9014e00b4017812303d230140c98ac3226e0d3c0d48ae315ae23b44778077019a2ba48a38ad90f920ebc1458aef0e721f348a58ae48f9b157c31387cca297018400451498b92115239cc025005600bc06c802d15ae2b0c1a7800b001a23bc57180cd228e2b6409183330e711f2639887330e6a2bcc5788aef0ac20d0433c850d0c4a129411c8839110a1f228a3c34f050607140358d63228b18341e9513782d200ac012800b001a069405480a7005a00bc09181e9180a064c5618161226d20762b286290f9b08e421287cd10a6207289bc1a5014e00ac0b481e9004a002c00680a9005a00bc0918c0503262b7489b8ac303522b8c56b80d9075e0a0c145827d15b22bbc881807f15ce44ee8a281a902c644ea8a2c72d067200042c085a50b3e2bd4575836b228603a43b7873d0f02088c096514385de1ab48a0c39110e644fe3f3913d9142227a89dc46f0bc244e628e80d4a26f002c00087250e5e1cc43998af515e62bc419e867b05f20aa43ee874f0fd20e441b08367025a03a43c09135911e1dba899c7250e5e1cc43998af515e62bc41b5912b867a0be46cec67b2239064e012800b001a069405480a7005a00ac017812302d207a460280d900ee069c0c9819506f20df41c08d9d06b217242e585a71882448c89287272236447c898912b15f201fc5825131964201fc5ab512b872e0094895912f844207c60d881f0a25b1a8c3568b78a257033401281c907fe44a61d8912100c20f4a88dc33105de0a441c8911b0545449e44a87dca24b2cc403f8b72a2472c7403f8b40a24306bc875511f963601fc59b4c41959201fc5684c0581b201dc0d590f10a0217242ec85210a4a149c28d819517ee30ec61c8c3f17161cac0638c130cfa0be488b91190abe158461a8c4106ae0ebc1ac806b180a0ce488ec2a90722446e3ee88950fd1446639584a5106e1d3c42588810b8a136c3635117850609f4602910306720aa43ee874f0fd2094c1c8478390f61e0a6b1cd631ac20eba88ac5ef07a1444e3098aeea2231854578510f835643c42ec83aea21722143ef50ed80c6002286cc1c5057f0d3415b41e9829a05a409180d9005600b405381a500ee002c0f48395073a441c1968d73057e2b5c60ec309019d0afe19a82ed06160c3c1828bf117e60a441ad90d9054507a60f482bf029a05a409180d9005e00ac01680a500ee0034005802521da01d40368005000e01448878393183a034406782b7098212dc7da8fc51f8e0c9429a8d9d15c2110c1b8807f220530761cc8393029a048c06c90f10b9214840ca80d722160adc09485ed1839443e0a68123220e443c0688ae30ae60f1c23a91050879443e0919107029a43c4290852501ae442c0948739068a308a876c12300ee43b41c983970732092488780d1019e0adc2f984c11f6a3e9c19281b11b3a23bc2f4510fa1e217242908525032a035c4b7896d056e44362f985e8a1db441c87680cf11de2b5c476834d05060924882c5eb0bd143b60d590f10bb2148429280d717ee1d261a68283075d07a615f814d02d2048c06c802f005600b40528077001a00940f4807500da014487681af0e920aac2fb81d2a1db0534052806d00a2001c8768074a1e717dc2fe843ca1db05340b4812301b201dc87d9105025243b4879910b01a22b8c1e3910f040e2b5a885c0cb21e2146c24885c90ba214942a98c3ca1e70e6403b819506fa17242ce85a721e22cac03f8b6ca1db048c883910d21f6048c87680d115c60f1c103910ea1db072415881ab21e243b42ec90f2a20f069c0c9510581b243ec1588169024601dc39c8d9d221a036487d81af039217a260ec0d9019643c428d84910b921744292855307a230ec6118c39187a0dbc24290db183a4094165905ea1db032c878851b092217242e885250aa60f4461d8c39187a12147fd4d9d873201dc0ca837306fa17242d390f11b332d4403f8b1e8e730cb439c819315c204846114d7397ea0c3c57048598f260e443aa87ee902b1c7432e4739834e)) (q (ReplayFast.packedGroup 6 0x13041e390d900e91d660f480ce899703945a042c183d204cc0c9802f0056029c0d2807700162d6c5718acd00f605cc0ba807d16422d5c06782c1162a071469884ca858309f419f814f0f161e343ac874f113e1fa413281e70ca62cf45b2872710e60b041c84b5b83d2064c006800b16b6033a5aec46f08a92d6e0528b5b01a12c7656f807b16392d6e5ad8b5d1a612d6e2658b5b00e92d7669e81c5078e01d25adc3c71e9e34ec1588215075d132e0e28d2f0e9107a6099819301b200bc03b800d0016009487885c90bae148429285270a3607a4265839716b62f6c5ae8ba917db2ebc0044bdb90b20dc45afc04f02852d6e03b82bd16be001c06b81c900a20f447b684911efe11545ad4b5f857a03640528bda96b721641bb8f7b0d82135c7c282cb1995132e01280d921e214842ec81ab0266064c01780a5001a002c5ad84ca96bb0ecc22a44cba1e2149429085d90356029403b8b5f01ae132c42c41e981b243c42eb85c9014a01dc0f48b5f06ea2d745d4814296bb43c429285210bae172415e8b5d17b743ec0e2806c9753015c22a4b5fa1e214842ec85d70b9206ac06b874900da2d76028845483d3036487885250a4217640d580a510b20dfc0f48b5b9752035a42cc85900fe01f46054859986e01ec65642bd9e9e0ec415e41e981b243c429085d90356035c0f484cb8e9209f40368007099507a606c90f10a36149429085d90356035c3a4806d000e0144265849103d1132e87885250a42443c15882bda22a3d3a0f4c1e91ea63d447aa844109ae339a0f4c1c904020f447bf8f7b1ebe135c1288cb083130ec41e8413383260364017802b005a029c05481a500ee00340058025034e07a40c482ed072a441c0cd85810b3a168c2d385a9057a04d409984cb16222c2c5848aff0e4e0d8442c830706022c3457d86a1169f0cc48a0487fa27e0e4242ccb110e4e2c2439e8b0715fa1ce40668afa89970e941ca81a500ee0c24181831107122dfc2658859211a002242cc5cb0b921c3e1d883fe8997069488f91230e72366215ec0d900ee069c1ca819b0b52168c2ce8581034a3074265418983d2069c06c802b005a01dc42c837d057a062447888f315f201fc58285a7032a04cc0044189857a21641c0837d06f20dcc1cd835903d2069c06c802f0056029c05481a500ee003400581890b4e065409b915916ca2d3c59e838916ba1c9c2c3815b16be17842808b5b16c21a8c179870f113e1d643f3887f07221b1c199867721b22c525adc51f0a322d6439e8b5a96bf161c393847116be1c445e1c89f0eb2218c3324189857a21641c0837d06f20dcc0f48193005e00ac05381a5001a002c8919131224a36643938739223e2f0c2d181890c2a44b436080cd17af3e147ad81c922512f0e15e81a701b201dc0ab8194975f06bc0d882209757056c2f042bd90b20e041bc837306b207a40c9802b005a029c0d28bab158a2c4457f82bd15f92eae42c838106f20dcc1cd835903d2069c0c980d9005e00ac05381a500ee1f8c5d585a7175e06525d5c38106fa0de41b9835917551f8e5668b65169e2cf415ec727066a053c3c5878d0eb21d3c3f187e907220af41934baf97662eba5dcc4d905962d125d9c51d01a12ebe23785e1009e05242b580d0975706948919131224a36646208727066a053c3c6874f0fd20e44179861516de01fc596438987122d9242cc0d900ee441c0ab80d900ee069c0cd85a90b4616742c081e9032600ac01680a9034a2164265cac516222c2c58487270aba05443c5878d0eb21d3c41f884b099614da42cc0d910b2029403b9107034e066c2e68ba98e922e8e027806c96ff1c9c3958b7e97431d5c42a485983d2033a1c4c72705450b0e0f382e285472cf459a8739169d07a60d3816703260364017802d014e02a40d28077001a002c01281e905da0e541d2830b061e0c141899107033616042ce85a30b4e16a416182a3026a03241c488590e7231d4639873d18e121666408c830e7a31fa1c4cc6718c61cf463242a3805a0b0c0c980a700ee002c1c488590546052242cc0050f1f07bc13242c38e4e1cac64d42a3862e064c015802d014e02a40d288590546053c5d78bab17422e8c1b391428547002c000878d0f1e1d3c3a887e90fbe0e445d482a30586438a5d4cc6b06ce317242cc859125624b400448838ea2220a42cc33b18ce31a4632855d0a0e1dbe0a885c50f1a22544254389834a0e243b7833b029e1e343c7874f0ea21fa43ef839105460b0c63c836b18b11dbe5d4807f173d0e2662b807f18c107a60d380d921e214042e485d10bb2148429285270a3606540cd835906e60de41be8381071204dc063876f0f0207a4393872b19d907a642c855703d2330488d8cca90b3330c88d8ccc8f0333a465f8cc90e56446a3b7ccd70e5633446698cd50e7b155c0f4438986b20e2463d8c8f18da2e9c19a872b05e6128642c814e8713035c1c48bb9127e2f0c5eb8bdb178e1a9c25081c504462eca250d1150d823f321c4c39707260e240a7878d0f1e1e443a787510ea6212c41c87cb225e071415a873d0ac6128425287810ede08e431082230e1232d433c8cb68edf328c3b78ca48f03334c66b876f8e56132a39ecca119a2088c657438987260e2419a833f19a2334c66b8c9f0ac644640e28677056d0e2e2aa85710aee2bb457481e98b06) (ReplayFast.packedGroup 6 0x2bac5788ae906fe1cac353873d0d822bb43e5c15709423e140288bec8eb32bcc56f88ed15de2b9c5988aeb0c2a2bc435387cb0eb22baa577caf315be2cfc392872f0e661cd457a8af115de16441b386a3178621ca59fcaf315be09f41a781a9075e0d641bf8af50b222d3c30a8af10d460334574850d167e2dac576857118152dae393855716352d3e1a781a904fa0ebc1bf8af515e62b7c57586ad0c2a1b040668b4b82ae2f5a59fc5910e4e11d45728b1f8abe2c6e2e28873227a21223e4c8ed11de06945ad87c90b92174428b85230a3a2bac5788ae90e561cf457687dd801204ec20684a08f9311bc477874115d61854578872b019a2ba439e8aed0e9e0e6c3e4914715b11f2e39786c116451d66578872b08de1d3c576873d019a2ba23a7c1a90fb90b0e012800b001a02a4053802d005600bc09981e90472064c0d28077058605cc0ba807d0f961d3c28085d90a2e148c28e8b1b09962bcc13e81a9163e2d145bc8b7505de1cac33e8739059e2d4c1978758963f03945a48b430e560be433e873d22322d1c2af8b13964a2cfa265cb6b15e6132a3a7c27d175e036458f8b130c2a2cc4579874e9663167c5ed87e9876a13da3a7c1a90e9e2d145bc872b0e722d4c1a48371075e1cbc3608b7d0d462c8a3a7c0e516921d3c3f4872f169a1b043508b2382ae35523f4c1a9075e0dfc1b88b4d16761a844e447dd8ae22fe23a7c2f90e560cbc1ab839116961fa433d874f0fba0aa2589c27d03522bcc5a082ef164618545b7872b0e722d441a483af0e622c4c5b84b2386fe0dc45b9913716a12c7e13e8baf11fe2f6a58dcb3901ca2ccc579c37718251f2e03d80d9034a01dc5ad8b1b0f96140428b85230a3a2ca45968b270e560be433e873d22322cac2af8b2516451f2e237807b11f605d40b981a50c2a2cb439582f90e822ca40728b1d15e61f2c3988b2f16270cf46ce47cb83521f2c2f04af38ae215dc595873d164d1f2e17c872b0b4a2cc435089c9163e2b1414187cb1625272617c872b169d1d063c0872f0e6a195a161c0250016003405480a7005a00ac017813303d208e40c981a500ee2b74161824b04fa45346098adf222207a40d481330056029c0d2800b00021cac17c873913922b8404583490ebe0ebc3a087310ee22bcc075833d0cf6141c1674c1384fa30160f3826493930be439581a90e722b841a483af0e5e1cc457a8af306ce1a8c19e887f0e250b0e06c81a516b6440c89c82c2871701ac57242c383522b74899861515e21cac23788ef0f022bac16189c9071617824e4c2f90e5616042d28af50d420dac4e48ac5169e2b82562c1a906920dbc1d749c986d60be4395828315b21f2e19c91408f0311bc0d4859f0bc20ffc2bb857b22890b0e56e81a922661854578872b05f211bc575850705862ba433e91190e7a15545fc8aec85872bc456f8aeb0d4e11bc47681a90aee17842d286c102ae3d6c7c291210792017c0e9423981b206948788121018e032428085c90ba2149c28d823900f605cc3e5827d180a0b0c4e4878105de0be466742c386ee0b0a3c0c9c9158a1e043958ceb01ca333a602c34906e2443a3c0d11b0f020cc4667867d22392b1666280e519a5272665c80e519811f2e0d28859195e32c44e48ca7196a19f417c872b22321cf42af8cb319561e3e2058157094312442a9423981b243c428d85270192031c090814d187630e46028c13187e19f40ac82f90e56445c39e910f187a0d6409e8c23066244720f4c1e9074a0e541768133032600ac01680a7034a01dc11c87cb15ae23c4562807b02e601f457c8b0517de128419d8afb06021e3a5f7c7270ca62c423e5c2ed00ee0c2c18283130f962e9c1d283950f1d2e9e1d2839521192e7e2f881d095b70e741ca832c8f97069456d807b02e6315c5cf87cb18b52b6e5c08bf118022fcc5f7833b0e560d8c25047cb86761cac250476f80fe01f456d423983d20c3c60e41e98266064c06c802f005600b405481a5004a07a411c8b0117ee2e9c87881750a0214842938c89191e158c395876e847307a4099819301b200ac01680a7034a029403b800b004a048456b807b00fa2be411c8b048eb30dc41d7423981b2048456b80d902421f2c11c804f0eb203423e5c46f07320e6c1bb8afd01ca2c2428b859f0bc20ffc22a85ef097a431211cc0d902422b140678c3715fe0cd40a787910ea61f2c06c8121158a033c61b8aff066a11bc068875900a2310457b807504720f1c2b9862108793106028846f04f60d345fe8454986f0d1419647598a3a11bc03782c1878e0ffa0f4c02f005607a416087591212242c5d4c04f00111d663ac82c103d204cc06c802f005600940278ba897f316642f04ba9872e01dc0a1814506e22fe45adcb5b113d2d5e1d8846f0b322d5c5ae85e1081614741e947598eb20b040f480a5001a002c5d480d09817165c2f04bed876209f45f64bfd8b9a173c1d74bf98b3211bc5d7845507662f6e30685e89753013c5d1806f050607141a683c71ac52d962378b1496b701fc03e910296af15ac2b683d2964b11d42cc8b15881611521c4c37f06e20ddc1c4489f95ce01ec59247e38fd20e42160c1e90266064c017802b014e06941608359113e2b8c03d8b2106fe0dc41bb87e2913f07a43ac8193001a002c01280d10a3a029444f8f4f038a01d423a83fe913f))) (q (q (ReplayFast.packedGroup 6 0xfe41e747cb878a0b0616081c08f931cd439982110c311dae3ab876a8f1f17c439a8733040e18623c6c3c10f030b040df47598f1a22543bb47418ea621a239ec05b00111ce6443872590d6201a387c5eb0c2d199e00683c08c7b0144004440d834a11ac05943d1834215a41a186f911361d543c98154879309e423586668717225444942cf801e0f14161c7ff0f56070a160c7a90547211c3fe42398fbe221444b41e98eae1dfa0e4c0530295064e39a87310c8905d62458173800620c4430874282b31cd43978654827f014c004413b8e5e16942f0413986e604fc0cc41338506071411040a981520cdc1998bb681532ec41a08bd2814f0e4436488830fd501ae23a82c0805f11bc3878008805b00bc015802d014e02a40d28077001a002c0128193026607a409d82ed075205640358ad7160201ec0b9817500fa2be45828bef02722c1c1e885010a2e148c5848b0d01ca1cf457e8b0b06022bec33e91190abe2c94581413988de23cc47883a9035215dc28e85e10b4a167c5888b0901ca2bf41838301161a2bec35089c915fe04e41ce910880d705640d2807706120c0c18881c9174e0b0c0b9817500fa01ac4858b610e5608e4151406b974e0c44181830905da03641c583c9081a18f458f8b4516722de4286867d059e0ce419e8b1916f60c445bc8303168a24641d2839d072a0994101865304921b045be806b0c7e1a8c1e98fcc8c7b145c598440d974e0c44181830905da244c59b8b4116de2da4286867d059e0ce48a78b16879313140728b1f16822ccc5a4850d0cfa4464395855f16262cba1c5cba706220c0c18480d90a3a0e2c1e48b3112322d1459c8b790e561ce411c8b5287932e9c18883030612244c59b8b4116de1cac39c823916a10e2e28e8577174e0c441818309075206a40728b4112062ccc5a4846f0bc216945a686a1139208e459d42c386220c0c18481a515ba2b7c578872b0e7235cc4778077174e08e656d8139827200220e4c30302b21dbc58e889f039201ec0728b2111f62ca428b8740839305643b7889f06062c74188830907520bb40d28ae315ba2bc439581c915d2143433e82cf06722b6411c851715d644642af838a847311bc47787810e9e2bac39e8aec83931dbc44f846f11de0c0c58e8311075206a42bb851d0bc21e042d28aeb15ea1b04356815711da0c247c28f5b079245440e94159834a0c2c1878305062607240ba807d0472317c6368c8f0e561ce40ac8c7a84730c4c182830f06160ea417680d90a4a032411c846f0e9e103431e859f0fd20b0a31ecc651932325464b872b0a1a19f42ab8ae6881b039463a8c5d18e231dc2ab850d0cfa446211ccc9318c231bc395873902b231f20e4c313060a0c3c1858bf117e6300439587391ae605660ab8ada827707a4099819301b200bc015802d014e02a40d280a500ee00340058025039208e456b8b0100f605cc0ba807d15f22c140ac813b0e4a1cc43998b0f161a03345778b0682770d3c47988f103522fbc0668b0707a217242e885171612039439e8afd16160ddc1d7827b02761284206840b00e1056606c8afb02b21c943988733161e44ac586415995f62c045f78159160e0f4428085c90a2e148c5848b0d0e7a0be433e8b0b2232157c5b28b02899718f42f443d1960e11bc479874f05862c2c39e8b0882b32c0428e8158858711bc0d4859f0bc20ffc2bd85ef07a50566580846f11e206a406c85770bc2167c58480e515fa0ddc0ac83af04f607340ab82c28713013c03842c39e9e12d47aa84d71ea105664788b01065e0d4c1ab81cd15ee2c3c40e8b03078e05647a7423981b206948788121018e032428085c90ba2149c28d8bf71326317c6448c8f191601f433e872b05f21cf46439119191a157c3c78c84839307a40998193005e00ac01680a70152069403b800d0016009411c82c315c601ec0b9817516420e241e881c8827704ec00443d18e4a1cc43998b6316c203345778b5883930d3c13e81a9075e0ddc59e890b019a055c0e442bd86661f320e4c2bd03920f447b68207058e3d7a1c4c27d03522cd41c484cb075e1c94398873316c644ac5b044cb871209f41a4835716c61ca460282a285870094005800d0152029c016802b005e04cc0f482390352064c06c81a505860d3c3ac817302ea132c28085c90ba2176428b85230a3a1f2413e83af06fe0ddc3608b1f0fba24645a28b7d225a2dac3e58b768fbb0dfc1bb86c116fe03945978903169a2d2435087ca8f9301ec06c81a516b623ec47c8b29165a2c9c395873d0fba2caa265c07d02ea05cc06c81a500ee1f2413e8baf09961c943988733019a2c8c5988b6f16e22da4577c50d15dd2c8e57987330e5e1b0459f8b4516fa44b45914b3f8e661cbc0728b4d16921a845a54b1f968603945ba44cb84fa2ebc1a781a901b20ebc1bf83770c2a2dfc2658b3116e62d045b786a3019a2da42868b6b16da15c42cb85e108ea2c7c5b344cb869e06a413e83af06fe0ddc30a8b7f099611bc3a780cd165e2d145bc8b7d16ea2ddc286912d16d52cbe0728b430e7a2d1a3e4c17500f603640d28b5b11f61d0459480cd164e140c3e487250e621ccc5978b2d15df19e42b08ae78b8a455425247c988de1d3c595873d0e5618545964759869e06a40d2807711de1f2413e8af315be1d642e485d10bb2145c291851d075e) (ReplayFast.packedGroup 6 0x201a62ec4790189316e19583ae98b3149c06a4c578e36195262ac31704552206440838b0de9080612c820103d931061498685187f21343e84c3b8fb60a4a61cc3790335199e20e86669867125c14c8698982714ac4474c0b9bf600347804c0589aa13647814c01864a3eda5fcc325165e3e325fbc00b037d2fce0d881ed03e606fc0de800f00160a645b28f2d1c92055c08780ce97e30ae40f84bef883a003c1e28485080d2fb620490e510f52fae192887d0d5e2d225ebc41d114314d44504b6d905e20ac84787a116d92da65b481be97ab004c3a34bc384c207b25dbd08f1022213c5d0c229080a18bc1258b448e1707c40f7824b03e61c2a5cfcb7903860ae43d281f1211e2df6125822890fb14d443d8325105e42dc84782b9045a092c0f8470b8f7e08a237ec6fd0dd91ac632c865504961c2c11486b110fa1f025bdc29f16f30a4c85881c296ef0c2c1d74b75846a10740078b6f08092dce1928b4896e31fe4427863096df203440b87a10e9a2db60df8b6b84522da60f98b67849607b25b2c04f21d51e7e1d8879e96c70c9414a822b16c30a6411781d296b7043c0684b2b8de2197c3154b1f965a0724125831704592c4e2fe83d2961f06bc5d44ad7887e1012450d0e710f5227e24390c10789225633f8294907706bc41d488f809e055c0a4488d8a6a0c9420482970fb6205a442c65d0a5610fc204487b8a6a122a43ad09f081121c60ab80d690d7198c430c74110951dfe288877e857b09cc15e485b88d22caa3b3c1a30ecd1dbe3b7889e8eab1cac3aa485783462c3a429c55f1625211e3948b1e9013068456b474986121d22365c72b0d951b2639586c882a706840a9414f8342053a0a8c1a102a11c4639387108e1b1c9c38640ab834a02aa056c1a501591b1e39586c68de71ca437940b3834a02ca057c1a5015d19863968660821b068c086410983460422083c1a3020d042e0d1810a8deb1ca437a46f98e521be237bc7290ded198e39686628fcb214c404479d90a61e723a5c7e50e951f6e3f287da8f131f943c44787908e1e1a413c86b104d206e435881a8c0b2214302483d910a20f241cc88510712016442880490832254420483f914220fa42ac86110e91e164308784909f21ec42d475b911e1d6a426c88d10e1181642b86048b8b21542e2484b909e1712424c84d0b891fbe42585c48fdb21242e243918fde0e4239bc7ed0721000e39b80028e971d2c001473b8e76000a5acc3b1212105de0cf817682f3067c0bc417b833e05ea058c1a5016105f60cf817c9647168c5914b158b322c5258ec3b116392d4e0d78b9e96170cf45854afd834a2bf2588c55d16210f2639683c880d714740354139834e04e2099c30902652d461d89114969f1cc46484b4d86124362062c1ad01890f3e1d883ce88230ecc208419b834e066a0cbc1a7032d0f361d883cc87a70ec41e94491876a1242247c3b5091d2d2e396908a89270ed42494495876a1252207c3b3081d10561d9841483db06c40f644138766104a384c7310e1107be0d881ee83d706c40f546dd8e661b720e7c1af039d07460d781d0839b06bc0e641d3835e074a0cac1a7032906660d38198964f06b459347cd87621f323f5c1fd07221fac3dac8850f692d2614b87d704552d1e37886ec968b197c21f86588fe30e442e28ba10fe11f9e1c8832721be1f9a5a1c7e707211fce1c887f30fe12d0614b822d0faf43fc3eb4b3f82fe027259ec04d016a01c259dc6eb0de218b432f8656839305fc0e44b37880e122c244841f083a13242524b35816a026a596c05316591f7e3e487de8f9f22843e74b3185720a5a3a1c74300052cbe14f81bc8ec3211c3b0487d90c221f2596c17f01452b0603e807f1819202e42c8ac08ebf05a400c808b0006429c3af477f821a0fbc405877e965700cc138888a8d1f1a3c2f44b298b4213d2593c47f051a031258ac46d16292c9623a856d0bc119963968664964706ac07a819a96431cc4186868b0db92c7e1a186f68f9b17bc3e64b1d8bea0f3a58cc5170b3e11bc2f04b178c1e18440234b13877211842124993833e116404285c5132605f2588c1a1066a04a40a94b0f8a1203740844155834a159c0aa4b0d83420cfc0aa4b0b8e52158433f86f89613000c868812c960f0ed425b84928ecf0bfc28985c50ece04223c0c78107852c1610d8046960710b4580c05100dd202e3f9880a95ff21b43b4c8530ed12bf613c846b015d2bee2f685e895f306bc004475583460bfc289875502112bde44d879390a61e4a3cfc5f90bd11d463a88beb17aa04ac5ce47518ea230cc0938ce48eaf1d5c3cf477d8be6191a3a8c129024a3152251c7511072128a3aac77d0eaa22243654af5868615a4578c1a102a92bbe0d1856915ad1ede43587b68eb3068c3ac4779910a1de2575c7eb0721222e0d1810d01661f863bc88850ec90b4e44582d30eae1f82574c88915c7214c3be4adf80aa002256dc7350e5e098432b4ad981ee43c256bc34302a927263aa81a30efa0432387c7350e661c3a4c9c7951091242e05a8454920717143b3c779110a21323a9c7530ecd224e431879591421e52434c3b10bea0f4a3acc10d0eb20552153c487216a0a4a11cc239054d20c62fd8694903b043c07f4807835e17ec0e847fd819a1a4a3efc7350e6617742ec83ff0c2d1f7616083c08f9b)) (q (ReplayFast.packedGroup 6 0x8ac11485ff062e092c6c08feb064a3d842a78b3b18f21c6c20b8c85079d334e2ff86012009333e29e85450bc112b637784950b4217842568492992b12c42494b779ff609447624b67816e01b2162c2af0d31054610781ec810f013c0ab888f028a034406b83290656069c5bb402982a20b1445080870bfe3d44014808702a20b142ff8c9517e614ac7818ca71ad6359c4478fb7062e316c165820f16ce2d0264ac8a11ea22db46b38d6b194e316c6098bf3a1ce122a5f6cc8b07810b161628087083a17fc7e14b6d841e0b540f744d182ba050a264c299052505465b684d109b2132426a82c5010e00a460281510a6a30042038813215a1abc5d5c2971f6d2c7e64a83c482a33d446538fc31ad6359c0278151080a101c21f852b090a05dc70f821103da07bc12f82d5075e316c24cc15d029105de00683c50ff21ffc847874b163e004474b41519ea2013c6538d6b1ace3f0c0d886210802205c3a681511c3e08440f681ef0496097c16a8229075e316c117815d00e62e8c0a480c10a8210f20a8c80d0fea20447a88d691aca0034333873f078a0fb400884990fda1fbc74b87950f5e05fc0ab8ba902ee05444944b6d810e0b1426a841d1f850b1601482c5010e17fc0d88b6c858b00a404385ef076206c426a84c909b213446b48ba91f6e3d4429a8325058a101c40986af083f42b414b42c58a6a105c20f83d3092e122441788350f06423c40887db058a10225b6cfb710fa2d947a846b197523d42043c029046a2fcc04385ff17561c2c5b68b6f0d6221ec11a841d1ef60ae4245852b17da4082653c25917df082c0f64bed96922fae18b888e9757003c0058dad1b62392410881ed03de092c12c82290f8642ec43d848b090e3dec295849702ae223c06b830118b51ac6203852d046a2dbc202843f0e160ae45db87a5037e070c0f981ed049608a43dd85bb0c5e18c432f827708ba0cf435886650cf6329a59bc14503522eaa20dc53517d9021e26c84d50836131411a8bb70f4a1fe40438b6f037e070c2038bef03e614ac29a8f2d1b5a36c40f681ef1ef6096416a8c7120420a7c8274087801e021c796441b8836107420f86af09a2136426484d5098a08d47968dab1b5e1fbc41b8087204208d45b68b6f17d62d245bc8f7b062e0a7c447852b166d021e000800b1c92084408781ed01fa010c125826102ce02941148ec1010e1d843e14cb1862e1bba5f9c02917e6333c0d8879f196133461658c8e996308d45db87a50faa17fc45083b1036232c415c81ef03e608440df800b1752384a667c1b10f3e08d45db87d5105e135435781b1199e32c42038beb16de122400584971c7a2fe61fc8b5097e700a411a8bf3082e2fe265ac173090d2fe634e85ff0bde2fe43e190bb196a121a658c3b119a12fe63e685ef046a08a4115824b03da07c41818bf901b20b9c38e86570c2632c25fcc1f1057206c43cf83b117f21ea43d390bb215a21ec6684bf983da2fe40f98325037e002c71e4bf383621e7c26a84170bde1abc5f9824b04521f0c3e090bb215a333c1e984970911333e1d8853519a12fce20b87cd17e610fc32c81ed0bde184c1e74bf38d5e136426a8ccf04561f0c3dd87c1213e1e8485684090a6a0a5c5f98f6e999f1abc0d8879f09b2135466784090a6a06c43cf83b117f21e9c8568cd197523dbc6478f8c999f20343d08b6f17f2002c5f58e3c97f307b45f981f317f23dba11bc62f0c5608dc37a446786ba003c3d087f50b76070c0df83c10c5e0cc417a826b08ce1db2666d0a30809332e3a6822899930bfc3f84bf783ee2fda662c00b17a92e8611a8ba0805318040144cc385922d02660c79d072132fe21f81670145324e413884a990b0fc41fa85ef193e1bb400283d3190a15d46a085e0805300a46498c9b8bfe3ea2649cc9b192608d42ff8d811afa3fdc20e800f176e1e943fc882f038606fc1e2887b053207cc24b849b1ec240242f686990c361b5c24586710a5631c264dc5ef192608d46584c9387ce324c11a85ff193532e67178feb2012002c65bc29f0385324e1fc85ef046a17fc717800b1fd632dc0e18299053e402464984c10d360a441e986f10456105c4144cb78f521e9485d8bb7090e105c65ac49707a532ce28c86dc99632d441e78497082e121c5db882e995f070c656d0c3045132ae0ab80d0994f1bd41c58864994b055c0a24c97883a325a651c317028500a626c84d50d5e3c4c0148fa899432ea47b0402980523faa64fc3b121ed00a611a8c93193e3fdc20e800f176e1cfc3d287f9037e0f040f9802918f638ba64fc2350bde0f3c0c4841709822edc80487d5191d324e11a8b49064a3d841f38c9319373fdc64cc41d001e325e1e08c95976e1fe2649c3f91c5e002c5bc8299053e402426088709923003c0058e2c991f0a7c1494c8d8c1e195a645c7f50005322612489be990f0c1407e4c858dde1bb40a4872f035215f42f04c81846a070a63fc251045131f605a804698f7043c0244c79845618c463bc317168d31d685d909f18e714d42038489082e125c589499383e607ba162c325052e04c411682c5132531c662d8c5e98df1dcc3a14c6d80221d1a635c7470fb20a4a634c74b102e1012633c17f013531968568b6298c707c40f6818506060b9a630c7410cc9316e1948c5a98bf1bbc376871d0dfe0eba101c2ad0406) (q (ReplayFast.packedGroup 6 0xeba156c5ff0559332e86782289943126c34342ad8c020ab2101c78f040e17c40d78afb000e07440e78203069a0ebc63cc5d50bbe06a40d6843d00dd300627a80fc855b30046658d55005217c40d7862108020ab47f58ca7040e1e3c12f81ef03a2073c180834d075e17542ef81a9035a10f40378bf3800e17a2156c0290be2358c0148ca11fee0ab4804849b1a62101c29585351ec22fcc243882f211e2fac1164bf38be2131426c86af1e262d046d78317042a0724132837d06ee040a156cca11afa360401481af18f21abc4508bf31ec214ac156827b0f8d31e66508d7d1b0200a42f88b411b5e0c5c1928219042a317c7b0852b18f2101a845c1d1039e0c041a683af035617540d485db098603426b1c20703de0ae46d74d5580521ac46658c011fee3fac01486b1194235f46c08d6311422fcc7b0852b18f2101421f8d549ac700a43588ca10be21abc5a08daf064a086c7b08e2f1ac631e40068ea7080e00442428e2d80061fd46754e139e22126c78d4daf83a2073c14c822f05261f5c1144ccb805217c460081af0762332c65382070f1e1ac40f781d1039e097c180822f069a08a41d78ba90f8631d46a04dab843607426ceceb307d637aa18ec31d0a6d366643f87109b1f20442034d73845e31526b4c659051a027a600c24b00521ac430085ff180240126b1c029200a35a47fb8ca11afa36046b14d6980a64482650c0290be206bc20e8ca11fed300601485ff0c02332c7fb841d0be235a47b08535080e30047f54d698c0217fc6658ff7083a35f46c0824b0052358e63c8405080e10fc2958d558cb219c42f8888f18b6086415581d0855b31c410c82ad100d31e620e8029101a204c40b85bb21721d34698849b18f24022698c80d0fea34c41f38813217233ac00684871c5e136410d8c7b1e2531e60d781570f8e0ad411780d718f234f624b852b091134c620e8667077e38bc24d821b2012339e15a8b52999700a42f881af19430ec47f58ca118ea2d8e3e187d916c532e60068e3298cb08bc0e74c01902e1d346328812975720bc41a908f0fb62d8a598c00d17d92c7e0d785e88d63081c0f644679996205a11bcb3103e1079e1928b4082ef003470d402988ce00a40f38cb903620ed4310869d0bfe359c6b58fc315f61074698849702ee339c78184950a56101c40688110fea33b41df8e1f07ce08440248047023a08da0bbc41d02ee1f0c15183bf078a0f9c0068b1f1c3d05de0d881771c3e08440f6824b045a30043584177883a34f4202843f080e14ac00683c50ffe1f6c5d581771ea134f60d88813102e42b43a68bab0d6134c6249852b0a9e101c7a88813102e42b43a68baa99db0034009873e97573004116824b03e20ae45d54cb99972119a675c41d078933a6125822c90530a5c306d0ad0e85107e192841e8a8b42540df42378182333a0f3c02908ce0ed40d88afb0bd217bc310869d0bfe08dc2a284971052413c30681e719cf123428a84fd0b8e1c6c672c6ef0dce0d2c384460d8c1a002c7248b1f842231ea306c2350c19079e0f38494905308d420e800f163d079e34e85ff046e08d40d883b50bd217bc57d88290a56101c2048417083a10fc25581b1076a17a42f78db11b5a2bec667866f090219640608e4900161c2c64b81e70c3d151634e85ff046e08d40d883b50bd217bc57d882909220ed40d88afb0bd217bc11a84930a56101c2048417083a10fc82785450a363394724821100913396005860d8e160ae45bd90208a8b06c41da85e90bde36c46d6854515f6333c27e866f09022db432c80c10dba392430f800b0c0f079c3854237876a06c457d85e90bde08d41f3860d0c0e08dc0f681ef209e36b46d8824b04521eec3e087a1215a339425884ab19d2125458c86550e36339c2f04ce99b6236b46678ce787f6392400581c3053e4082672c2b90926153c7bd902119af0c9414b4c9986a21c2264bc3070db92ede29584929053203440b8b6f0f421d34007800b0452092c0f681f3042206f4728829f1c750fb61658296846f08d464c402988ce00a411b80290bfe3f4211bccb9046e17fc0ea82351b8e370c825841d001e325c5db87a50ff2070c0df83c507da19fc4144237997217fc11a81d51b8e370c838904b0bda10740078b75176e2dbc64b87a50ff2101c1f3845b038606fc1e2858503e60fb42ab850b10a2186c3dd889b0cbe16ec11b4cb98362327a175c22b0fae0a52174c2eb072a0ba264dc3252165119e3008466974314ac6c74b3b8256022a233c4671935218624b84a799160f12233c235094e107400785ff0c0235fc6bd8bb7192e1e943fc81c3037e0f1428583ed0f861eec84f85bb080a101c317845b0b0a155c4308b4a87db142c17a841d046a08ac114833106ba119c135880d0fd6101420383ed0b0a155c3f844ad859237fa253c2350052334c59d87a90f4a427c847884f045617fc30083171fee36046be85ef1742105c1e983cf094e0fc42564b3b8c022cea642c61b0c2e0c4436e44ad999e12b259dc02919a62cec2ff8ff6967717bc1da82350c4217a40028b3b10be1d3411585ff062e3fac64283251ec2153c0a484930dda0d5c2598b4e967717bc11a869d167617fc6428417080e18bc295865f092a124c28a83c70966186c30b8cb9043e1b72642c5ef0f9a0f4c2598cb8967717bc11a88170e9a) (ReplayFast.packedGroup 6 0x166420951f1835a06a403751ef8362120c06c84d705c613dc4bc891701b6280a889c1af035a06a41d083ab222644c28f6c1a703560b8407d51eb89ae0b1c85b51e9835a069c04e4d898c0636228f3c6031a2147966a083eb19ed478e3668694a3c3180c6de51df82a605e43ca878aa247003c89151dd834e06ac02780fd1a3d476e3bc8aeaa3b316541b6817aa3af0d0c37a51d58bda1b3430e51d386120c040f751d1848a074a681c56b0b2e340a8e7c01d088231a28e6c0490086145c23e85e0a397001c144827d013d472613c846b0cc91f862f186930d320d4418483ae89ff0bfc289810b0fc202c227dc4ff0b9213ea8e3c3b50766167c22a85d709e947161da91c38a2e13d28e0c07b06d205f25aec3b316b946fe2d4819a8487006c0088e2e847b090c11e83aea37b08ec12083aea377121c860d0c1078546e637d86e8a36f0b6c0f851b589ae121a8d9c2050be21ac40e8870f236307bc1bb830102b146be18281eea35b0e042d48198a35719ec79451a989364612589c5fd1626104c1e7851d0b3215ac23785e0a327165c8c951a78b46443a8d2d11b0de9468e0e98309039d085e10b81d08f131e2440b519d840a46728d0c26103e1467e2b985e0a33b073c1a681d0a3370fac1e05199861e03ea8cbc54b0929465610881eca327145c59250e58812439424551918606462a8c7c37901f2168c0cd475d8eba022a8c6c5a70b5219728c5c283068e0eba8c4c2070c39461e0d681ab040a010a8c2c3c5230743042445181835a069c04d517f802e008c718517d8b4606528bdc51522f3167c2f051778e2a1aea8bac54b082545ce20e84048f03003c3c051718caa025c32b516f8d6e325a8b1c62522c545b628a848d09f145ae2788490a2d30d6c17787e2a2cf15a41c586f6a2cb15a43148af782a62bdc37b516384e6198a8b0c42b08211b06293851b0d81457e28b852501fd457657d8708a2b70584067515587ea1872890c5e50c3137662a584929b9f10e41e74dc18cd236c41bf86549b6319a432c4d8b8ada15cc2494d8780e601bc14280c49af317440b184b11adf035c068830b21e135ae33486489ab3014421784109a63083c66cc2d703dd080e792849b1e3d05660ac8202999f0564698408782b2021a638c15918e1317e0ac8c5e966f056459b4c5b82b2333a5e9c15918b52c960ac8b249633056458c4b5782b22d5a3a7c1590e9d1d260ac8748958b056456245e182b217821d7c159075d1f2608b85dc8e6b08d43e4473180d2011a397cce318a50e6e0938bd282b305641d987310e6a1cbc32b85e903620e6a160c00f05820f0a58dc59506da2c6a603c36d0e212f765ee8c43024a3362601cb83180e04a46014d03891a154a56dc07d00f6119a399c6e702821ba22eec0b50089176644d85cd8f26054a2a2c15315fa1d4c3c84237849608da1d6c24b16810ea617f85130d920e8e3328741110d064e3328aff0161056656d85450e6a1cbc2e683a302b2195c125843f03aa1cc40c987350e660eb41d486190c2e180c1108dcf1ad60fe411a8db1083a119a2e6c5dd0b9a11540ac43a38746014c39887350e6617742ec86190c2e086c89083fe95b71cc439a87330c2e18642ee85cd02b211542a285d915b6340c02681af043600ba68ec24b08cd340e0c98d8b0e621cd4399861707ce18640f983ad07523564110823507f245546bc47c980161c2a3c7c2c7052515163988d871b821f2468180170f1e35bc00587350e6618640f981931bb208d42a24b3f80a62cfa671cce3024a2fa2398c73122663474899872f0e6a19542ee85cd00ee115268ecd1d15b6361a8acc2b90d791cc639787350caa10fc32b824b0e61455e2f185e51751455620e878ca2a714d42445151801e0f028a7c49b078545368568292a14342842035147809e055c03951458f42070a8a1c29910e1450600790cea27f17942f18008a27701442168410a26f00cc44544d380ae134a899c5e50bc618f2898c24900d944b60bc87570b8944ae00783c48e631cc4397912aa197432c202512b8dce1ba43efc52b062e4332387c205039d064e0c983e70e1d064e39a8731032617d421c864483271cd439987310bba17642f586190c2e07cc3ef83ff0436064c3238417045e44ac3c68d590c0635aa895c7df1b62180c6bc478d801e1e32894d0c1090d361e6e086031b0d119e233840487371cd439783ad073609942288654a24b06c42f4512385860f0288fc3170dd144760d785f70bd1446e1c587eea2330f2457f8afc90eb21d43e150bda17a0a4a88bc20503d94456847822ca22701442188410a22317442e485210a361282887c37d0331440e2a78492a1ff0f9c30d50f786ee438e18282e4a1b342ec2454bf184962fc2868c811080942ce0e781d105d708bc14c82ea99870c9466150b187161f8a853c2b909912ede20e83c5080e125c5db50a3857207ba846d0cf0455422e10381ee9b93092c15c8b409b030dcc196420184020ed40148d63835e4382669c54f09290ab61da8ba8827f0ed409f4203869a09ec1d742018c020ab410080291ac600a42f886210802334c653878f0d6207bc12f8203211535d637786e90ade3262100c2ad005217fc1008d63840e334a100cdc51b9208048024d5584be35d2100c2010bfa073c0e881ed03de0d3412f8301075d34c67598d8d04c6))))) (q (q (q (ReplayFast.packedGroup 6 0x226c0f486f50cee0dac5c580330b7a2e6436e87150dd516f60d381ab03522b0c17f810c86d70da40d381a9035a2a3c0d58ac30c1e184c5cc8b8105fe00c40864369834e06ac0d48ac30a22144c5c5860f173105c601381a7005604ac09481a91252249c9148b9b066e1ca40d68a8f03562b0c0ce85b108be11a45c78b8b0c9a19443078751170a2e641b0826d05fe3662013c02b035a069c0ce81a907421754909817112d62e24553896916aa009c90a82ff06d216c4235845f185a3094326865122ba1d44604839b06d609b41a18d9886d300ac9098027242a144c17f8b55034e06a40b88b890aba06b4553819d0b7a1d442c385c503d20da49118bff184600c43098bf48b7b2d540159213004e485428981a7035205c45c4855d033a2bbc2e2876b035a2a9c2de8c25180e193c604826d00fe02ba603c1a702e22d540159213004e485428981a9171215740ce8aef10a221b461692170cc92ffe0f4810c95df05c40d3802b0b0a30942dec64d06d305c40d38c2d005625a40d68aa712d648a48e4839b10da1e4c2de402796aa069c0b8896912d600ac0d48aef06d2009c2c1858718522c843a84b55834e05c44b4896b07421754394915d18610da60d381710056484c2888c230c1e485c0d38c2d15de06b4553861517ea00c4059876906d12bbe0d381ad154e2afe2358469185a183c61140278056069c0d48171171215740ce88510fde171444d87af106e07a401581a7035205c45c4855d24260e842ea80270cee1c24577839a8b7b069c0d48af51711009e0d381ad154e06a45c483a10baa475c61887090d121a2c6138c1105ee0cec91180268b271c4463088a6881b1a3c384436990da19920b8c1a90056049c49d893924521bb2015c1a7035200ac615817119be10341b683690ea2193c654440d835200ac5e681a71856287450d817119be48a467183430ad206ac5aa840d19c2144c17f85bd035a2afc0ce85930ea2165438888a9115621443f9845f04da336c3288ca88b2706b455f81a718560674327864d1952336c136859308be1fc2440c595180d1d9e44086ca82e306ac0158b55081a33842de81a9179a06b455f81a7185606741d085d502e2338c3848a1b143a2bea0b8c2790a260bfc1a1876702e205b45a3c39115c604223b3c3430ad211ac13c851305fe1fc40b58766881b16f40158a1b143a06ac5aa81a9179a06b455f81a71856176c1d3819d074217545ff840d05f60bc417b8c83198e32f430891db19be1d442358595168e1c2436e861519c61a7466a85690a222c6a5a3c1ab16aa06a45e681a71856067433b868d0d16337467185630a1e46922dec02b143628740d38c2b03520e842ea872922ba338a206c02b18322ffc2de81ab16aa06b455f819d07221da45608cd5168e320c018860f081a337a5a3c02b18322ffc2de8b469833286c50e81a7185606a41b683650ea2476c6634bff835200ac5e681a718560e842ea833b068632f49128ce2968f06ac5aa81ad157e06741c88ac10c2a3352560cae30a22488a2dec1ad157e09d413c8c830c22337a015c1ad034e06740d48aed168e049419a897f156225f401585af0b7a16dc28785090a22144c6258c4d187a31445608b210ea22fa460687f304ea09e45ff8613189d30360d382fb0c2a2ffa5f4c5db074e069c455889d10e61a7436e86770d12487a590c5db074e1acc57d86dc9583069c4be897f03520d6c1b08c210707476c3a8402b834e2d1c09281ad15620cd457681a900562ffc018827505f60e0c3a88ac1189e11ac4454ac1835a069c558819d0c9a193c62380a1181a117c560835d19e2483a1c1caed05f606b40d3812515620cd40ce872706c22fa2015c1a7168e04944be81ad156225fc576819d03520e842ea922100560e0c17882ff05ee30846288c190c22313c23591db0ea22c8434e86b7189a163443988a910a24844912c68b0e112c860d38125035a2ac419a85db1642325c9088c530cee1bd49138898a3b7176c35a8afb192d00ae5a38125034e2bb40d4802b06ba0d8460687510c9e313c9128c3d034e476a914c3a10baa4572912c1ad034e2ac4912877b244f1d048e45225835a069c9118ab080572d1c09281ad034e2ac4015826d04f23034627864f0ddd487e37a8c52805706745a3812524420cd4575877915da487c0864027821a0554252802700562fb2911c033021948860d3872d0e56313c3088c50a43f2d1c0d3812515da06b45588033187a476e4be897f17b5034e0d481ab092e034a5f4c03104ea476c0864b4783522d1c90f8be88d3f1a7c439521f835217541d08709129e253457d521d8d1a2f8290dc849243320f42715217835a069c5538279185948560d381a9185e049c5e8439b834e06a41cd5213834e06a40d58acb024e2b825f3cbe7024a3142908c1250ad2314a576c1a7035206ac576812515a9483e05887530e6d330606d82f1198205f21cdc39b186144c61d583a1035206b489846fd8ada1bf2906ce972417180c7485209834206940cf8a8f007a2e2a903c59709ed481607c85a3032d480e02480c4a403148426151ff8856104a8fec235045547ee17091a0a3f3430c0e151f7882611b420a51f58df61bb28cdc00d2335464640b8408a2f71f54417829509120a6424b80d6900f0dbc0e99191100d362e2368d8b092a45ec24951f3a2c2) (ReplayFast.packedGroup 6 0x2b544a6894f05e21f8c5e245c18dd606a40d385af172a06b454d874517be170403d8653177917062d781a90e5e17042b08be1034e051c2b28bdd0b5a2f3419b87290b6e2e541af81ab15aa06b454d894d129e06746608bc523b62ad417f87370ea602c4012803300d62f623a2c1a90b5e1cbc2e081a70b5a2f3419b87290b6e2e541af81ab15aa06b454d894d129e067403e8cc1178a476c55a82ff1439170639781a90b5e2f3419b87290b6e069c5ca835f03562b544a6894f028e009c31085db074e067437b88911136227489e87f305e20bfc17b8bc5156a2efc8ed87510b2a21cc428869d0a1e487436e45b7835216bc5e681a7172a0d7c0d58ad5035a2a6c0a380270c4206742e085b908ca11ac5ee8b910c7618dc39780a90dee22743f982fb05fe2eb43088ab48b5f051c50d85b70e8a0c8c2d74745835a069c0a38a1b024a009c0d4872d0e522e4462986370c7201d22dbc1ad034e051c50d8125156209e45c88027035209c4601863b188618e4908872f066a1884423889b0f2605522d7c1a7028e286c092897d12fe0cd4576819d03521d142d785b70a12143c2898511189a312c55a8c3d164230343a887f317d11d160d38147143604944be897f15da1d1417882ff18422ad43f1d1db0ddd1d160d681a7028e286c0928ab1066a009c310819d03521cdc3f987e30e8222743d78be5161a1fc4908856717ba18dc3a28b90961b051c50d8335004e18842d6866317222c3437b872e961b069c0a38a1b024a009c0d48639161a300a5f2c1ad034e051c50d812515620cd40138621035211942358bdd172218dc8b3872e943b1cdc3a980ae9437286c50e9105004d2f063a0866297732ee401381a9127224ec8864bb9804e051c0d381a9025204ac493892922192e460d381a917ca04946274ab5828e2ad46704ab984ea00c417d87370f6e07fa397c147034e06a43974ab786c221ca55ac1a703522f9a548c147034e06a46638c1b024e2f020a3c86b028d0b3614f82cd090d051e0d381a9028e2a446a84a9d80a2104a549c5eb0cd2185a548c5ff1a8121ae38a86ee908b19a432b474584f211ac3a2878a8f8f114420a478b84f2198a37cc5690686176437c469184f211ac43545bd8a263322206c0510862104a03cc1af0f8d009e0d381a9028e009c03c822f035a3534206806c80f3009c0d381a9028e01e46a6841723e2103602885bd1a8d0c9e2ef85d507660ec421e4079881a0e841d58249064e01e40d688dd0742175441d87090dd90c9e03c81a70352051c0138691064e06b40d48a951a9a08ac3dd85bb0f160d0c318478b835a06a454a855d03562a342c48d3916920d9406d91de864f1a442c48079004e069c0d481470bb6173c1d381ad073206ac1af8845150a157419a81530f161e5486f883f02f20c9c29b80d909061bbc38a8d5109f20b9c5dc48458d22162420683a10756092403c8027034e06a40a38a910dde21142ae833502a614e441f878a908b351c1d9835f0b1206bc1d381ad03520e6454e8539108a1d5c0bc80d901ba036c54c8a930d720b9a54ec1ad03520e842ea855b22ba2a72548c1a70352051c0138d4d0b7b16f4377440d80f2009c0d486910bb6173c0d681ab15122ad455c8a9106be16242ae833502a61e2c3ca883f02f214dc06c80dd09062adc377871509f101e601381a70352051c348840d00f2351c0288545882e104a03cc4171a9a06b40d483a10756107469d8075045e092403785fd009a0f3c685807b04521ef44008d39009a342c03e807900f60f9c2fe8d4107ca180c2628d3523ba081c0728dae881b069c0d48147004e35340d685df0baa103411782351a5e01d4036805121e6073c1038d350c063502206c027034e06a40a38691035a15146a38adb081a342a015c02b045115160d381a9028e009c6a68691035a2c0c69d8c0919ee00342a28589180e100403b8d4123361fe442786310c5e2e4457e876b1089151601381a70352051c6048cf71a9a06b45818d3b0d22176c2ef8bff1a8247941ff919b17b21fe442786310c5e15a42a2833519a92ffe0068bfe98130eac1d08c09049230460d681ab0436010a604c1ad035201440364c079a162ffe03d807919952e462ad8538970f086c0e74b558bda1b3430b4aef8bda1b3430c4691804e069c0d481470dda1a441d985d507421c246a681a7075648a441d8d2f049208d44ae4691834e06a40a380270d221bba3b6c25108cd1a466a68d470b7b1c541008d50881b01348f4843f0056119a053c2ff0a26029a1b4c5cd072105c602691e88057092c04d4027835a069c0d4802b004e04ac0948a8f02e22e5c13c846b06d210343a883610b2510361b481a90056009c09581ad034e04a45478171172e11ac3968929124e06741d085d506d6472443688510ab6155c5cd840d17210dae0d481a7125206ac56189270a12144c5c98b2117310da60d4802b004e04a409581a71252249c1d085d506d20cdc1988b9b170e1c2434885e886d3009c015812b0252069c0d485870ea216145c78653170a0d740d58ac31252249c2c18b9316422e6417f81ad151e05c45cb846b04f206743b641718056009c094812b034e06a40b885870b0a1d443268b8e82e300ac013812b02520da40b881a7035224a4493922917360cdc2ad8729035a2a3c0d58ac30bb60e9c0ce88510b8a)) (q (ReplayFast.packedGroup 6 0x151629585448ea7008426b8cb48ea308bc03945bd82e61222287c1a30b7905ae287816a8e8b069455c40a78346029a39bc19f16351cbe0278b3688c7068c3bf42bd88c60af2094c35b02511a7e2fd88068d230cc48b446439626104231fc02718bd18d621591f28c670d048b245c58bde4552054c513015117062b491d68487007412145b9800a444a2dbc59722d916be2f891888b0f15a442341478bee051a299c379240913fe2fb91d089970e048df4465a30e46ca1cdc51922dd0e0e2fa8dce86d717f41e743238cd21862138c397074a0b8a0f4c25903e105be17081f082db09ec1324147848a073a094c33105de1cda083d1050e1102a617f86c8804f069c0d480270c42051c0b680a9025204ac0f4875102de16b42d88585171e041c5cd83370dee22643a081a9035a069c547864d0f162e5a083c1a70352051c0b680a9025604a4013816f0a6616c42d6810703562b0c17f8927035a2a3c494872b0c42067426585e9171a18fc6018423103e0c8c1c1416f828e02a419181a70352051c083816d015204a40d5812b1586144c0d68a8f0e56009c310836b10de0e6c601833304e205bc2dc855b0ab22e6c5c686370cc62e5a0b7c89d0c42069c0ce81a90b8a1bdc0b78b9a873706a40d681a7151e06741cd85c508ca11ac5c6863b172d0e6e0d381a907350dae083814702da02a409481a7035606a40958ac305fe06b4547872b004e06741c18c0306d60e6e2ad85591736190c5c6436b828e06a40d3816d015204ac0ce81070e5604a40d68a8f03562b0c17f83831806144c013862106d62e6c31c8691172d0e0e19982710fe50dae083814702da02a409481a7035606a40958ac305fe144c0d68a8f0e56009c310819d066e1bdc3f9889b04f209c44288b971806119431d8b8c83d3041c0a3816d015204a40d381ab035204ac56182ff0a2606b4547872b004e18840ce858706c207a45cd855b066e1bdc44d889d10a21fcc232846b04e22e345cb863b180507a6054836102da161c08381470252069c0d581a902562b0c17f81ad151e1cac013819d03d215645c686370c862e5c6018279066636620f4c027028e05b40548129025605bc1b08587020e069c0d581a91586144c395819d0fda44f434f416f835206b40d38a8f08ca11ac5c68637172d05ae08684a5106e1dda054c1ad035205b40a3836b024e2a5490980a9006205bc5d240a9804e051c0b6836b024e06a40d68a9501522f3c2358279020e484c17f85130c4205ac0b4810b17821dea0b7c1a9127624e40d68a9500662f6c5e3416b835a06a454a846b04f202c43b4886d079102a60d4816d028e0dac0938589020e484c289872b004e067427f80a9174a05ac2e281e9035a06a454a921305fe144c08680330c262f1a0b5c16d028e0dac09381a9035a2a54083921305fe1cac01381a708ca117c5e48bcb0c762ec432682710ea20db41c140a9804e051c0b6810724260bfc289872b024e06a40d68a95033a484c2c484ff02de11945e48637073618ec054803104ea18841c186f702d6225c3bc810a89ff06a42ad8559073618dc5e4416f806209d40b785c50ed602c21c1c1ad03522a54310819d0b7211945e4863b0c6e02a41cd87f3113a1bda1b5c027034e25ac4b49104820f05b40a380270c4206b40d3819d035206ac08381270aba04a4553896915c225ac617836b0c2a18446118abf185a144439683c910da2b0442882f10b0e0e0c548436b82da051c0838127034e04a45fa814702da041c09481ab034e049c57081ad154e00c413a8c2f004e188455f80b3034e06b45538abf03562b84018827505f61d943b4877910da198c616860f0b5e308a083c16d028e009c31081ad035216dc27f836b24262a5408385c108d611a45e7860f178d17060d681a9152a2e9401882750b8202c2083c1ad03522a545d2803105f6069c5c4862102d219a45e783c910da2b8c08345c1835a06a454a8ba5006209d417d87650ed21de44368663179e183c5e385af8a2204321b5c16d0b5e1a740a38027034e06a40958927125217045c0836b0cd22e5a1b5c1a7035606a40a3816d02562b0c0d68a8f0062009c31083c910c621b489e863306d62adc3a8463395c60bec08644ff828e05b42db80270c4213fc30a8635035a06a49098a95179e18cc5e3463582da051c0138621035a069c0d481ab02562a3c5618b97171618ce13c846b079200cc4368769016517060b68147034e06a42c385830ea22c845c945b7834e06a490a812b173116be0b685db074e2ee436e44ff835213fc3088bd089ff05b40a381a7035204ac3088b9882db009c2d7816d028e06a45e681ad153609e45c88271176a18d44a6894f0bd105be0b4816f1206042a0b6c1a7035216bc5ca81ad153605b403d807d177a2f7c32986ee82db06ac0d485af15aa06b454d816d00622eb40198bd9129a253c5ed416d804e176c1d3816d09fe2ad48fa86dc89ff06a40d685af153616dc0d38b9503562b541d3839909fe036406d82e7178905b60d481ad0b5e2a6c2db80b10ec644f43b48bcd034e2e541af81ab15aa051c34e85c1156a13fc06d80dd02da2f145f188730d721d422e0c5c1035216bc5e681a7172a0d7c4a6894f004e0674397863307220ccc5da863f0bd118ce0d485af179a25344a78147004e1cb45c886330bd11cbe0d581a90b5e) (q (ReplayFast.packedGroup 6 0x39fc403c53521d11f2e8da800d07d643023bfc0610f961dfc24b8807129e3a5c7538ecd177a17ac7684bbd801e124c2958299083a101c40688170f4232dc0e0494f8c06201c24b8e911d522ef44a74c2d82c603425dec00f083a124c29585ff1d6245ac737802121552afe11a8ab7838618c454ac84f0f49201e24b84910926165c29d88071d4e345c3008c2d1da9201e24b84910926165c29d86031a2217fc6168eb08eff1f2c3bf8ea7100e17ac7668abf1d2d201e68b805115d91dfe3bf920b0bd6180c2ff88071d611dfe3e586030bfe1dfc75847cb8f96313c54a86031d552a5624d8a948f9717ac0308bbd241a2adc007829919023a9c7688ecd19d610743ff87cb196f077c3a54bbd80c2483455b829919022ef47694ca9a16a121a640c299190132761f582c0977b003c6408bbd1da132060078603175a3ab43d48c80956f3aac3b5c6031d9d018655b80610ed5320e21a80c100e1303621d816300e501862f5806081a7183414a406181a6125c03084910926035c06a8c0d02c2146c2cb85e1188631845b680f703de07c4105825f075d318628d84fd1a6243c2629ce971d3a3a646f3841d080e0fac84d866680c32e548998c47092e035c62888710bca178c004805f00c2314c6308ee11db63a3429a841d064a4282630c49b053e3b5c20e8c9c98bf10743a58bed102e0f5c2024c53846a314676f849b1dc9313e769849b1d9d313616e825f03e1312e19282350e160ae45a44c479d72126c75e493b864a24ea621c21101820fec0234c3f887a361a61ec6b90dde1b9c1a5910898770dfc35e4c3180e611e40364c2f86de0eba3f1c4290fc530b62738b370bc130ae10881ee98470dbc6114c29864a0a52613c41523ee45e2612c2d5233207ba611c37103e1308638a86e6982f08340f74c0f86fa1972599ccbb181e03745994b398b3a06522b2c56510a12b7656e8c1701b62ce260dce71064a39b256ec0e501be2b7260cc37d033530362588c0782c6035a5ffc1ab0352033a44cc7ff0ff61f6c42a829311321a125f3c27f01892f863a584170ffe0f123b5c5eb156e2f84007876b1da63b945efc5e50bc600240288bdf1db51dae55b876b17c2003c2f285e3001201445f38be317ea2ffc14f82c3846a0b0c6754be78bc6179400480511a622a440f781f10416182c10886bf0d7a13c4273837f21e2456c06781a9075d2a4600782b9181a0a7c548868717ce003c1e18293180e1f6476883dd0e8d303675a8ebb17be3ada604cbe3001e17942f1800900a22ffc67587f9211e47f2603c00f05262de43ec862915c1300e0ae83ae97ff3b342ff8edc97eb3ad42ff8ebe97d307048a687a697cf30ec3ff4a9190ee21e415187db22560a4c5484be5848e08fc1d74be39da217fc7734be19d2e3a4c8998e99173717ac74e85e50bc62ea473f832517be00346f38211173607b43ea824b22292f7e20e8ceb1c5a1fe41f090d097bb1eac3ed8bc69773003c675841d0ffe2ee43e54bd9853e2f1a5e5c2e103de182c35f4bb98fb62ee23b5cab70ed6003c5e58ee10bd63b7c8998ed719d61ffc3d5878a97a330fc3434bcb956e1dac8998bca979f14d419290be979b1c5435e4bcb801e17942f185eb17963b34768841d19d61fe44088ba91d0e14d42034bcb8bd6003c2f285e317963b6c7728ceb0ff642e4244853517523a325e5c00f0bd617942f18ba9178a0a7c5d68bc98f521f645e3cbb903812f1675b8a911d763a0c5ba83df11412f062d084f6977f1fec85c91b4977b2ef489587ff0f5632025dec417153a14ac24485b3105618a48a242cd853e003c24382cd10561e843fa81c30c5244aa5d6c2a321762eb25dcc1f321460a4a3b5c76b1d323a6c2f285e3175239fc29a8489105e2044203841d0bd63a723b5c76b1d2d2ed61708ba58e2a07bc30586bc8ed73a6c02883b70bfe1dac7508b8d0986145428f91768ed717fc75088711cfe2e9441a84890a561c543b54bb1906a1ffc5d6c48707b60f0a5d2c7db1736379c00b800d0e952e6e10881ef0572335c7494b959d3e126c74d4b91898614840674b8d8ad615cc2094b8b8e9620d443d4b1b8a6a102255bcb1b156e3a9c5c4c6011da92c6e55b8b1a966f01442248429082100e60828038964313a42484b1b8c062c32589c82b0fea44aa586c5ff1d612bb62a591751b16105255bc5eb156d2b86151912a95831e843e890ae956f2adc8998e9715c22b0424b8ecd1da21074767823501ae058c24981610a561c248508715223d2b86560849b1da52b064038ecd157f3b440078ceb0ff21ffc84787ab046a08a40ed81be957314d4855478f853e1e3a55bc5eb22662adc905860315711e2e75c878b196d2ae60078ea91d563ab420e8807092e45ac7378021092614ac85548078e2a201a55bc5eb0e2a2a5424d920b0c06201e0078ea91d5a08d467587f9211e2044114880722e52ad642a87a695370ae426290da952b180c7574a919d6e107475d4a1d99d6107450dcd8f0ff125fe192860d215d253e2f58eac927708d48fc91fc9207131444cc2b90d8a1afa3bfc7150efd21be19290ae8ed710343b548478fb214ac1518413106f105c895481f898a45da3b5c0510ed6104a403c43f0fe3092c32e47e3885e17823c5c2351dbd1dfe028854b22ea1dde206876b885e33923b2c67104c905ce244800d02e5) (ReplayFast.packedGroup 6 0x46ea940c23525014a3e15a8daaa51b00841f6528b80260fb2654c32519514a261f386c50c394a1e3a38b6aa50b180c7b152838a2a1afa12ec2dd04ba07c2074c19f034603a26e9d0091ba63f52940c41d2141460e8c18ceaa4ff1354243527d8a56103293dc2b5040e074293cc18d013949de1308db098cb2d2410d8c64a4eb1b3434952739e7649c68ee9008a4df18048194dd39ba646c2936c6690c89038e41788350f06038c3a5526b8436051a934c4510145499e2ff8f12a4cb1bec3225263848a01e2930c2890189497e334861aa4bb0c0c172525b801a38a21f6c4d905961d0c0ba8773215a03c409583eca4b342ec11b52578dce1bb41ba832ca4ab1bec34d5253849636c2928c553004d48a600f922897ab00345ea524f82d204c2912c747046d20a600f8828a3bb007c91242378fb21f0c11b4ced802633b43a181750f0642b48ee524d845e3032917c29f245d20ce41984e4a497078414b5249802a3202923c2850f152a5654a81be83b306fc0ec8228a48b0a8c5b55243859648c2920c2c705964062071c0e3026148fe25f919ca1b314ac86c5239803205a491c8742a47b08d45b9522b846a33dc19287c324562d228edc01902d2476c3a1523b90f2328255bc299156d48e63b980f0a46f058c0375187a11e08bc6784ca989b232a41f64205a30e081291ac17d0eaf1d5c455519d8d9a1a6234bc2b500f2074411786310de2185434b51178d9a1aea387c7c321a508168ce9117040a1c3c0f781d104f60ddc8e983aea3631ac410381d12362073a919c20703a2073c0f781ed23a60ddc63c91bca4633bec1638f6aa34b17c48d24a1d8a6a28726c5c01b1b1548be24d8bcea45b0b5460b50cfa19e434a915c1e30e8d08de1928236a4530b1c6355227829a04b2912c32510530b1c41450fd8fb2335a39cc6c90e720fba21dd08f21f910d621a843aa4470944910c2350451487e8b9909b19d548760078ba4a42f17ac2f68ee4a42b105c8a851fd8bd647f2909c0190e8d484612586588f13101c3c4813081cf039c1494ed99db20a5a907c3970491286e50d83c496fb08bc5be520b82d20c9409852058aa2104a8fec5ed20e947e62f59068a3e73e2c2f98f8c9b171d1c6c551e586aa1ba28efc0b500dd477609880e5052d476e3c28130a3af0ae40f351d184ca19628dfc37704c915161e28545091146ce2f6906aa34b17b47ea519b80321d2a84ec535213946662a986eea32317ac81b5189883a439a8bcc4411a1646428bac373032d45be2208408a2db1bc4343516990f60f7c2044d4d8bde353265fc24b197d459e26b887aa2cb0c9467887d7215d4536220875e996f17b465b4f0b8bd645323e7c5f10bda3c2a12ac7cf04a945562f59154a2bb0c94846514d8be245328aac5ed203545362f68fe2a18317ac860514589361d4a83fc5eb0bda41fa873c53521ce44a624d9152a22b126c1ee51138bd617b482151118b4e065a86fc5ed0bde4172868c5eb0bda3e7a860c5ed210942d6170870aa157126c8da483f907e1bda1eec3e307ba46ea5e4c29f179120fe448883f0a71428e12591949db304c43c387d89d3f0c940694e338e8e2f22430c41710c1373e08280e89b93180c7d64daf8aa210526c7c023002e38ca55bc6f1156d332e00b8cca846f08dc1164b6b846a1ea43e18b6b2149362e3e18c7e9aa300740118ea49a9b17b42f590609a8f00743a34d4189ae00840ba4d39864a42bc3eb91fc9a5f02d40214d11816a01b2685c01d0e9533de11a8cf1864a08aa5cac2e11729338e1088cc099c30c9466fc21103de37240f64cdd820a03b266dd1292255335627591769663005c1f58b30999700846ff42cd89360b32664c045198f010c1f381f30f192a5654a862e99830b840f7478189361e0265ec02109ae2e2a65dc3eb09362efa65bc5ef20ad2efe5df83c2990314d42de4c618a6a42a262ec3e50e96200a629c4d7083531462f69070989f09fc1d74c478de21b9a618c37d032d30262e385d109ed2fd61d78bfd0bb613da21dc43b0bc12f8e151909f176d2f7e0148eb0977b174c2b98d86975b0a1c14680709627121c20b8b12929f01b462e80728f170d34124477f856e0d3c068406180c21dfc2f5878b129e125c249852b227e01445d68e971da23b340078235083a2dbc2034bada27e474c028804f0f16253c24b84910926165c29582990bfe2eb40078bbd056e0d3c0688c6122d62fd45f1893b1d1d2ef63c5894f092e124c89f804f00a2474c2f18c43056e0e841a780d12222316a5d6ce991d3a314c73f841d0422101c0f68e93102e092c192874d04592e9611a909297370c2c28d90f0929f17ac4a74a91835206b4036494f853244cc5d6913305322a4474f8ee5129e3b6a548c5ff226644fc0278b9b15222fd4747832518112a465488ba497373a645cd8e92972b08d4385486f869e0d34618839f069e0d34062806c8f1717ac4378b95189e2ef47708b95001e17fc771878b0f522f145da8e78978b00843a34bbd8936314400782990bca178c6238ba912763a32437c5eb10dd2ee61a282b690df44cc14c886f175b3a5c7668ed1129f003c161486fa2660a642f285e3129e2ea44378eb91dbe2ee476b486f801e2eb44378bde975b3b6475d8bcf1d1521be0078bc5175a2ee43ec886f1d11253e2f285e31d363a6474e841d1752)))) (q (q (ReplayFast.packedGroup 6 0x3649468cbd0ee61a5c3a98325178a125c24d87d921060a5c14a85ed05720a6461586990dae1b5487880d48ee7038c3b985ed178a1d4c3ec8497233a0a6461447738d2e038c65e802109ae1dcc5e2874b0ea61f0c401849b1cc60c941f583e5087e08b438a87f08ee7038c02a8c2b05722f1487e469780aa06c41d990e100aa038c34b85ed0bd604148a287c70ee6389a3e3c02109ae0fac3a5817517da200c295841707ca10fc2074773989639aa34bc3b3224a0152082cce100ab038c3018055020a1dcc2f8800d0c061a5c10d85ff1c711dce00785af8bfe3eca082c05501c6180c9468cbd20260ecc3a98325178a125c24d87c30fb2407c14a85ed05321a6c37d901d19ee20ec7d9405581c601540068603020a16bc2f8877304361a5a3b9ce311756459a34bc1d1039e0a6411785b3864a0a543ea908f19e116be301800f09ae3eac8b38bd7064a20bc20d8faf211e10fc929822c820b038c02a81050bda008426b832500a216bc24b83bb233a0a6414a87d30fb2200485d83e5091610fc95045af8d9a17b406c8483236a20d43ed8297052a0ae414c86bf0d7a1a6438b84bb09ed041607180550c06003400781051c6e386c34b90aa820b0ecc07180550c06358c007802109ae3ec4855832500a220b44178835226a1e0c84787db052e0a54082816702d23a4405a85b2820b03ac08285ae8b6733a404d45af85320a4491380ce80ab038c02a86cd0bda2f143a987d9092e467414c829305722f3202ac0e3197a01548a28c6480ab1d4c24d84d7004205d42958753092e1d0c3b9805523ba3abc1928169161203ac0a6810501a1015602a87c688cb38a468283ed8be246c2071c3ed001a003c2d780e30b6611942f68ca924f6387a232cbf508ca2f547ea45b39fae119472e43ed8b5e038c2d984d9059648e45fb83ed002620ac654887d1ca932a62f680d9042207b4615837705ce474c36b8699092e32a2415c82b17e92fde2d78b730b661364165923910564a2c5facbd51cb520ae2d7821110562f5624d8ca890572f0c76945b38b5e038c19285b320da14d4676882a8b6716cc2d78b738362211e1d98afa8b67038c2d790790b66004c415cce11cb916ce192874712fe1f647eb8295040e4a6a2d7c0e30b5e16cc007800d01b20ba424184fb108e20aa50ec43f1b6124ee84a8bf68b6716bc07180d905d2120c27d85b3108f13641658a0514062bea34bc5f1175516be2d7849b01c61a5c007800d195220ae8058fd71cba0b1c2f8882a8d2f16bc24d80e3195216ce8ee900a8b5f038c83c860120110c865d59128863706bc2f880e7876617a2071c0d90b660c6c07180e7001e003436685ed0a6a0c8420e909d108e201c4068e1f092e16ec34b85ae81cf038c18d85b30a6a036407383210d9a17b40098bd5171632043ec84c5092e1afc853919c86430c844238e5881cf17b429a841d213a460c55c8813092e42b485c919d10f60a6407348478d9a120c10881ed03de2bbc69882b905ba0a045b991770dfe2fd2190c5ed09061bec93a8b73092e0ae442381ef04220c82071c31b0b66038c007800d143a3384190ccff2362387a071c31b0b660c8449d8a1d03aa14d46e980e322510c8629a832092770c6c2d98ce1245e396a264c24b23ad0c6e2d9831b001e003449d84c9058e3ea494f8e2e899317b429a8b730df6335c20e909d100e204c24b90ad0992467266bc5ed1fa64a3c72c4b738bda49d48f18497053242f249dc31b001a003c2d98a1d127640247d48e2f2312086c0a39006943b17c42f591a523123f4a49dc2c7001a003c2d9893b225220d43ed8cd692773f5472d882b8436073c1178b72863703642d9831b1276004c00f85ed10563ea49478e2e92771b342f68b8b1902131424b86bb0d7e467438c830105c520ae18d85ed0b66036400f882b092e467493a82990df624ec803482b89062874423900686430c94676431b8b660c6c938849b2312320400f80131f52401c9358e2e863714d4938849b22520a7c640882b217e48a400987a1109a0c8418d8d7b1afe07040e1868505fa09bc3f540e3864a038c43e51b3853e2f3a632d1dd202116ce2d98c650be246cc8fc8d391f9d31962d992891f9e319480184651caa003400983250e7e423c116824b0d613196163832523ba00346328e54a51316cc06c8483001e4774801928920d6312c83486fb108e125c93a5289801e4774801832509360a7c857897f0fb21f4400982a3109a39541e1868504224a22953c299178d240e24d829f0d0a121c4818292a54b1b348bb4545906a1ffc2a252738da245da86cc29901ad16ce1d9812301b2120c2d986cd15f600140d8871522ee1af413890d90a2a481c27b844d0829436636687150d7a0ae48bb84c50bda467493a829906a20c0414991090c7e43643ec48478d9a17b437d927523c60a643bb82b90d7a1afc38b851509ed1dde007829316f21f6411782a3106e192a2d9c3b30b66179431e45b38e2a0ecc06c85e9035e00140d892730936036493985b31f520b1c19282970fb242ec244852b0eee104a2d9c29f108e0c5c37786e90a561bc42d952739faa003c93952a38b3e1b0a423c29f217e211c85752a18a56105294fc2b5253b086c5a9529b85322d4a94cc7d5052d4a5e0d88adf87662b7a94ac6fb0c954a4e26a91baa523006c73a51bb801e) (ReplayFast.packedGroup 6 0x21cc5c986b9173904e60cf81a100be009401f805b24120694547803b0b8616fc1c68883100a0b545c781ed03b604b45ce869d0d6a04e216ac1a1033e249c49481a5151e0246048800883b72014441805f0342067c01f81a5151e00ec02d920900ee170c2df838d070a16d401281ed025a1a7443988a7104e111c1ea8b930d6e04e63648b98825b0fbc07bc3d5172603dc17440ef8b860e3c1c285b50b25016e01f805b01de0de407985a7033503be0d0805f033e00fc0d28a8f00762e0405f9209025a009407781a1033e2e042e185bf071e0e340fe87b90fca0f6c1f7412d80b600fc02f81a1033a06940cf82d5018222ec5c980f70a36167c2f0845509ee14ec2178a9c81df07548df81db1709016e01f805f0342016c45d920900b604e40d0819f00be00fc0d282d511762e3c5c9851b01ee00ec5c080bf01820c141c7838d070a16d401283d901de07540f681fd06ee1ecc3da913d10ce2d2c5cb864f173a21cc34e82e681df067c0d08929124e2ea45c981a505aa068c15c91bf170a22fc6848d0701de1dc43c1812d04461cf45c148bf833a11041288d8300a235648b384148273068402f803f027222ee182837901e6463c88388af12962ea216aca8f231e2a6202dc03f00be06840cf805b24122e3c1ea81399a2a00fc0d2805f033e0684547803b0272249c49482b9175234fc0f38d908273092c12881ed1af5016e01f830500be06840ce81a506f203cc457819b220e16744478ba9116602fc5e9403f80be06840d188e9034a2a144758009007e016c563403f8342068c0d2805f150a04e401f88e911d6067c56182d500120de415c8ba900ba01440cc8acf0b3a169c56a8ad10806346c6a288bb03ce365a45dc24b04a207b46c141398346068402f88e911d6067c56182d5231e2b4c00481a5150a2b340248af31592088c56581390b3a169c56a8ad100ba01441ea8acf080636ea16ac1a10346017c0d28a85033e2b0c04688e911d600220e6c27d0085017e02f8379033a073418280f3115e0b5405a80bf1806441a457c1b105c50b5602f81cd01e60de416a8157032d0b5602f81cd01e60c141bc819d034a16742d385a302ae031c0648161220e123c1d790912132178c46a91cb11b22374462827b03a6121445d8a9f117d07360d181a5039a02d402688af115a00220e6c05f06f2068c0ce88ef00ca016405f806724e207341d7815d06ae066489f859d0b4e241420782d50012335c47a91bf120d0b560d1890f123a23dc49189130c9618a42018dd6839b017c47780bf24e20164032918f06f2068c1808303039a25ac482895b00120ab448c88f711e623fc47d81b504ca35946b882d705aa135c6028f0c92b72e9c4ad496b817e0de40d1910705aa46fc4b4c90512bf23ec004895b91ea241e11188f891f723dc11188fa920b2414483800891df017c1bc81a3033a0694637804315120c0c5798a8b04462a3409a8ac5235a066414585a70cb5017e0ab805e85530ddc627405f8552017c05a8a86857b25b44b780088553013402f40e9912e442c154405f857a016402f88ef057a00ec06381cd0192043c01e819f0572257c4b483b112ee256c4b78965036a34346908d5f077603a24b4c19f00be23bc15e895f0076031c0e6810f060a002466b896312b209c40da8ac51a5a356c19288b692bf25744af8008916f25a44b58008857b06940cf88b7116a0af48a58aaa953f06d46b842bd833e069415e9253154d0ef61a4832c857b017c0d2819f154223bc182819d0572088c5518af3153e043c06380c902c22a940e68aaf236206d45598d0d1a420af41de80e880bf019402f8a87834a067c45b88b5001123be0cf81a3034a2a1c47788ed00b20022637c043060631ba947c5eb0c394a361818322a51715f438440e9803203a2944c37924b949ee00d874698df0d4c1d7828318dd49d68d6865ca4e304d4929c349221131be142804281d331bc0744ad9860a2b62617c301185d48be37d91f50dd2166c2b58552a453097c8db4b338bda12dc2498491233a165c62c84fc95b3146c56c4add95ba2cca913c5ef07e2186a90ac56b0b361782620c2c71881467e5c6919ea40b0c2c07d51118136444404f51e38662478a8fbc6a71e19478e17a8b42a3af169c04a8194a3630ddc14083aea33f145461351838ad614548b3c5970bc1374e6e98188a28b11dc30b4c5998b21a622bfc1630afd43f608b811921c3187486cc61705162eba85ec37905c9429e8fb813b0829425618083070d29420e0028ca49cd716843774dd387a6464c2494daf893646ea682c5e506120c3430e4cff83120f3c28a919e990b17946424ab5956a1a0a676c7210d7933a60a1859d029127664ea89a70c4a276266bc1b1001118f61d9863c9953059c045454589361512632c157129d2f56163801f17a91cde393873687a31ca41e84c538bda478a625c5ed24e930a60d882ac864717ac1914bf780ae48125fac0571b5d2f5e184822097ab1cec91487ad04a207940da8d8a975718047eb4b0982ae050a41dc30b056d20ae2a8888e8fe309445a047c7868e0cb23b9c6fb0dcd1ac61f392148d2f053486c44c98532125c5e742078882314a082c5ff1fb9038e2ff8e2880ab1a5c006800f00aa038c26b8773020a1f1c10381ef09921ac23e3c87d1c411dce02a83b3036218f234bc05501c6)) (q (ReplayFast.packedGroup 6 0x6ac0d4886101a100b6405804a805701d401383270f6620140314027814e009c6da81ad035200ac689802d1a761f7c0d3402b809a2a440158dad252e16fa016c12300ea105c0258169005a36cc3c483251b1900b603b80271b6a05c467e854b005905c60138db5035606a406884b717fe014454881ad169a010a013c0270baa05c424185cf0c0e154a0d3c02b1745009e0138317035206ac5ff80d10532125c85f8d8c82e3012c0d381a9076601440b883991a26051469d816912fa0022016cd13004e0c5c02581ad034e34ec3c68169005a2ac21ccc3b30096176c2e783a7034e0e640d58dad23de42420b8c3b300ea102c2dc81711166424468948b380a201d420585b908620ecc02581ad034e0e841cc9131182233f40168ba91a7636341968169064a2a9a0b8c075081622cc0b88d129167012c00c817509ae36b2453c3b5220921d62f992949017004c00c8cf480eb06b40d48075101600aa42cc43f04964332420c22f211915163a58544904b13041e94771835a06a43b8480b835a06a45804805800a2a423d9c0071521071e1d890f48097012c3d98051009e06b40d4802b00ea177c2ea8d1f1a4a105c0d580d1092e201c69381c7087a001c00291048f67012c0d681a90eda2a443d98d22858307cc1f382c08fdf08bc84947df834e06a43ef47e5864e2a423efc54d00ae05123d9cb0300551e360258d3b1a26476c6914063835a06ac031476f853e2fa22dfc6031aed012e02585be8c83006c86741c1801e0702025c04b0aa2181e01581ad03522e8a025c04b035a06a4303864100a22c0c6c6876d835a06a4548832700dd181e0258d93034e06ac07e84f10ed9012e025876f034e06a40d5860701a11dc601580748edf0e841cc8027065a069c0d4804b028a0e9c1d08005076a17a457d85f1056e2ffa303c48d01f9071e0d481ab096a03420cec42b1639012e025819d038e47b46c445c3801607dc84b45b5893632720e5d0af001618320e3c5db0b9e069c0d58c00838b0514196419d9b8a012e0d481ab01a22ffc24b8299034e06ac07d80fd05721314153402b8056012c0e28bc30c0e071c0ce41c58b9e177c22a804b038a00ac0d785f1033a17a46d183b10cd248ca0e2c1cb038a012c2da85c2838b00ac02583a7073207123b6c5ff1b511d1629590e48a73100c0ba41cb800e00ac0d78bff039617a20e2c2e72115012e01585f1009606760038b1e8167105c850404b835a069c025809b23d210fc12580b30352067432081430fbe05120cec3b50b85012e02580b3a3c23612025c5cf0bbe11541cc816d0056012c8f38d16809708bc02584411afa31fc3e1909f014e1dc420340a78a5616fa025c22f0eda1e343b890f908ce2b6c19a835d04a2093c6be8cf3034e06ac3b781b3009614e42ff80a70e8a312430a8bfa809733cc0d681a7033a06ac1f3803308d233ec059804b0ed207141c882f718291e360d381a9177601ec5c7476d845e06b40d381a9157a2ab454b82510eda1dc620b91f08edb069c0d490f9062e04940a18d348c83173c1d085d5073219022e1c02b035e44742f485fd18f100ae01581ad0352170c037800517e51cf643a82288e4b088430d45c387560e842f5824880c701145ed804280570c9c1d583a1049210e40d681ab005633f403182110085018e6bb86031b5900ae19383ab0742092421c8d6100c608bc0d681a70016170c3928d77002a362c3a38d130f8600aa2e1c32707560e8412484391ac2002c193822f082e0e841d582490872348c6d980130e961d1c40b87c30b851c960d885b521d9190619692508b6b176c2e781a703560ed407d80fd05c213d22c9c015127514e60d681a70b250c9e29c8063048a0c9c57c459390b2164c55d80851551164e0d681a7101514e629c841707420eac12484310c8218ec2c94539876e08bc20b85cf0bbe1754200843d048a190431d80630b6a14e46b386071a1e1154220921108cd181e0d681a70e4914e60d681a70a72181c392c2610135181e2ef83b70bb60ffc20085cf08aa196430d800f0c0d170e203822b0a560c5c01345bf8bb6173c0d383a10bbe0e64013872f065916d62ea85df076e100421e863b0c8209141178417073216fc0b68659087e16d46ab876d1a1d16d61d383ab0b6a08840078405101a1fd487f83c08b7f018c0d681a7013a105c031822f087e34748c045b5845e14e22c9c22f1ada14e46b68d01076e176c2ef83ff1b7a0fac3c681f30c3514e60d681ab199112e608984bb01a10fbe25c84bd0bc10b4e16986c8871f17c41c743d983d207c41be83ae82031484080438f96a6462c0e9438d8a46325a1c2c51b0a42124216ac1c5038e1a6a09cc5f1170d04b628a85750bc103de1bc80ff0329024607f8196811f100c2ac805f8fde016e4208538807f023c1bc803f060a03cc457805b034a017c0d080b511664242047c05b00be06840d2819f151e24a44938091011e0022048c1a100be067c01f81a5151e00ec02d8927241224a42e185b502722094096869d05aa07b407b809085ab249c4948077088e02420edc3d5088d04b60cf81a100be016c0d28a8f124e24a4096809181222e3a096c139104a229402f81a1033e00fc0d28a8f0076016c90480770b8616fc1c683850b6a00940f6812d110e1b245cc8873088e2e7435a80f6825b1c941f7812d07aa) (q (ReplayFast.packedGroup 6 0x23cc2d4818f0eca1952479c1b101fa20fc081865d11df0c14475c37b05c913a628a84e92206065a474c27d04c9231636f8644912f147428b8490907f06c407e90f7020520e60d887939e3a1e463018f3c8e0b00cc01889e10c2a262a37ec46d00e11be62f28475228915de08e80d08aab1794292830f21b113e607f81af14b2294c48a8a0101be47da222c283175d06de52683d5146503de07b819882b7001437e85730aee06dc03986fd0aee15d42b9856b02b615542f28641068e188432286e706ea0cb409184450c9a13e44a189551282100c2c2833d107d13e622286fd0aea15cc0ad85550676054c3c887931036226c2c38a43149e100c22c8422888b1bf42bb85750ad6056c2aa8a73129a0cf457b41b78dfa15d42224165835e13e20b1c1af1f723ef420e8fb482b71be40b1857102b6059492b416382c6035c2b586ed02c615dc49985730ad617943828621036e192a382c5770ae600140398641800a06bc1a386408dfb058c60346f982c615d42be80d68d93003c675464180de0a1412446398f861e1c09741b7868e1b9c1ba81b68c1b179430b457f886a19122bcc355035e18e427cc287049106de1968123036d11162b586ec857f11642018444836f058c4f983430aaa2bda0b1c5e50d920afc27c85790d260c342bf856d0dfa1b9c1a28375035a20e415f81630afe15e437e834509f21b242f28693061a15b43738375035a225c3828235065a048c18b8677053206c4002806d016e0a2405f86f9036e19047f88ead1c6a0a54008860c8c8307dc3208df48df3268c37c892a912f231444b857f0af21bf41a284f90d921794349830d0ada1b9c1ba81ad02c60afc2e885c7000a06bc21a806d016e3ef4146827f1d2609444ec48c5853215fc2bc86fd062e0a543ea908f112e0d1427c86c90bca1a4c186856d0dce0dd40d68163057e00140d790d3184218045b38ea0912f15fc2b684f90ba2171c0d881af086a10bc7d78fab005230847d948398cda191a40cc66d0cb11d9e0028d108e0b0afc27c89bd02c624bc1a1857f0ada26dc2bc86770aaa001437e86e70b820d141ba889b065a1e4c46281448aff058c2bf457982c615e237bc6790ecd15e60d784f9057e1b2400280d106160adc1a285790dd915fe15f88d48af315b403944f98af20afc2be88d4894b01045d742bf857e12942bc857d0e0a237215fc6c9035e0afc1858c2c894b1b24252852b0afe17442e381af09f210d43c544f989f219dc14286f7112e238a37bc4a5103213e414181a10cee225c364852b092619dc2e885c70aaa296c53c872d08d6128c5348aef09e913e62e885c7086a15ec40c895112aa1ca43648947035e0d3406884a50a56124c33b85d10b8e1554002878b00d20e5c14188b1034a11ac251894915de13e407a81450ded20660d782870c761e2a252c819094a15ec2b6894c894b1b242f286930cee15540b188dd128e250431086450c1e129449e48198d92179434986770aaa053444b8a7314b615b452188dd0c4219143078a35094b142c1dc8853094a20e440c489795ea1e4c44d85c08947160c24285030946212237bc32d0df91b2637b84bf0d911bde2bb85730c422372364c1af019615ac64a85770aea15cc2f288eb0c9619141a682bf072a0bb418683010d9223a444b86f7124123a637b8a7e912f068439585130dee290c53986e70dda0cb4091808f0c9a293a37bcaf50f26226c2c346c98aaa25344aa894111d2254c49a87290346144c36488970dee0cdc49c832d02461b9c047864d1285023e2c28459011d1b2628985d10b8e220c3bc810901b2037c4a484f90d3a1b22475c5770ae6237600281af00de491c03948d5800a01ca462cb1102a626ac09188bf86e630da058c2790161009e25a8026917705fc07e48b3821e03f2106c209041a06b23dfce151cc238847318d391c7d12ce25980268dd71efc11540598b4e025423991d7235a06648878393072a0e5c1bc8373018a207408788b300b201440688d03025a1baa459c473018a043c06c845507661f840048af90ee2034406a80650e9e0adc28c8677116624143aa8a22916722cc4af82230eaa26ea459c8f90eaa275a3f0c7e10826019c06842a7819e034414c8497054d009e013849090c311bc23d8da29017289c51485e88a7f2cdc29f8326900b0d140d64027804e374a154c02705511f960138cfe87df009c1f7412d804e04b23f1c02723611f86013919e8fbf009c85347b3804e309a3c6c02724291dc601391828edb009c617438f804e0e3a1ecc02707b110d6013843487db009c1f64749804e2bb234fc0270fc5190e0138be48c0f009c8de45e1804e1f8211ec0270479177e01391cc8bb7009c8c945d5804e1a7a2e7c027231516fe013864282b3009c0ac45b9804e31c21e5c02718b50ebe0138bd28757009c59243a7804e2c621d0c02716ad04ee013813a8733009c3a44327804e17820d6c027075d06ae24d8a1a8353126c87441a789e22f2a0b8c00d1975029e393836715d501d620b8ad680c71104202404b918e075c46040278096009c0d481ad16061dc421c81ab01a20f2c1d583a1049220141d885e880974374013402d8cd2191a015c75f17e248e2013c02b00a201d43f28026805717542ef8075004e0c9c01587b3087a00b4007800d223a33e2016c02b00ea009c3b6804d005a) (ReplayFast.packedGroup 6 0xc4c18880a7008600d436b81af061a0bb422f86590c1e09d44ee89c300fe37dc6f3829f1bd509d613a81d7138e1444445452f93fe075c4e640a7923a240201ac1930066056c18986db064e029c29788ad006a2424307894d000a02742d486548a5f064c0ad86db064e029c29780330dae0c1c18989530da6183c4c88031118e06c400281af01fe235c06f895f0d5a239c2cd85a9092a02744918ba703ae22e2053c2bd014d1c162d48704857b197c62b41fb91521e748ec40a78b020e940c98025018a01dc29780330dae056c0d7830706260bb41ce8395057a2404488891f1092249439383670e0a23b40cf86690e12092449088f5067a06d413780a716861ed489e879503f61c4c168817c8e0b061c2ce832d0ddd0af636983a503260094062852f00661b5c18883070626068c01b87050c1e250c15e80df01b628b42d1896c857b212451b83670e4e16040d88005057a028c4e385a3031a16740eb8a2d092a248a15ec07702b600140d782ed073a0e940498669057a1c24124817d146a26b43ca833d04de2d0a424c0050b52193c0514705836206bc504899101fe298c06f895f0d5a29f42cd8495124607dc1648efe8a5f00940c9803302b60c341838313074a23f43828037118627840628523064e14bc30789ee8a5f16044f488fd13ba197c13b845d132227b406f865900ee024c4b1866506ca224c0be419380660c341898193109223f43828037118611f44f04193862225bc189830d06222414297830713ba115c019847d08f6230c4f782750326262e46189e9036200144e0809f03ae01fc6f44193974e01dc0c94905808611f4024484980660014188830706260e741ca8849082a2e9c4c5847d08ea027436981dd036224141488ff50bfe3faa482c90500622672482c005132e24124cec0051192265e196813500dd262e188896f8bca19bc30d48b991f200c446048499202250c018847d118d14be189852f061a03542eb85cb0dae056c0028311060e0c4c1ca86d30cde10546429227174e11f4261809d19a60242297c1af03621b5c08580af0d6614bc3008e468a5f0c3418980d50bae172c36b815b060e0e741ca86b30cde105427e84f5190a2e9c07d817f091a11f403b832d0dda1c24310852f0522287c88c88c88a5f282488c88c6882b19bc32c410b9c5638dc14f8e1a815f19bc32a40338dae0c443698a4d12de02bc188896f132e1b4c36b8a4d00660c4c47881a3061a262c183898d02b600140d782ed074a0c9c2c088b90c1e267c396845d132203fc4cc892f0a12257c08586ad0eea1de44d287951092166c2d48415133a25644f9852f06ca05e24c8c5a10ca922e62c088f1131a01244c889b70a2216842d1810d134a256445c877506ce036c901879500ee05f24b7ca4d061a0c444c586d70bca0c1c1898a2912dd2936019830d0622262c36b8307062614642918049136d28a62378a2788e2186a4f9cf411e0a0a7c79149d988fe195245cc8b90086265c478898d000a03ec4ac809d01b601f46f149b791e206bc07f892f12b737ec6ff829f1c0d00ce3698311062623c4019895b0db61b5c057c4570cde19644cf8c85174e11f403b88b904f247244368769015d00ce36d830d0622262c18988f1060e263436b815b036206bc19386d3006603fc4cc892f12be1ab44d2859b092a248c4d1c2c912ef3c8426a8f2480671b6c36b831106260c1c186898b12de056c193858111e226342d185a112b2269406d83650066264430786548067256401285e507ce00cc30d88b9164e01dc0be879d115222024b7c15b064e04ec95188f1131a056c0d783270276169c2cf89a501f603744cc896b8d5a257e7958f0d053e3d224adc47308de22e4019899092ab0b2c1638e3892a700c401b88cc92a31684373494d974e19624a3c1251ddd250e4c6803713f524ee2d184f4925f263406f899881bb037450180db12f1037606e80df12cd24ae49e894907aa250a494c097174d23ee2cf88fa92473c4c78e84d51e2d247647881d711f1244e4d480651269241e18f8595120d23ae0d8830311d5243e0d8925c920f0c943abc1790eae21ca3ddc58f0b2a29aa33ec67d05f21b1a1d6c6030759119e11a8466875b0eb42cc85cb02b6172409d85a70b3e1eec48381031e79241e0d882e901fa0c14172836f0ddd23de1b790e28f770eb42e5815b0b9204ec2cc87bb0c0623dc489903291ef094476a47bb88a60eb60d888f70f76241c487859d0b5206340c3849505d224741638a03140e0eb47c7853520e50eb616384d71f3a0c941d6865c923b23dc487818d0f21243e3dd88f7000a028c41f883903621eec00288f7014620fc174824b120e01dc2c082c712ce2d041af832502f61e7445488730e36283a3ddc8f7000a06bc2cb85a30b42028c125890f12263f043778317045a1b9c3dd86550de216ec32f8669208a18b611a862c92270b1c6588b40921f001447b85a30146092c04e827f0b42165c37786e7062e0dc41a5822d17fa1f048568839121e0ae430182972065243e2d1811101f5241e301903291ff180c83948f7836223dc2cb85a111fe1954140826506e21bba47fc8f711f7168432e48f791ee1c6c32e48f78c063b5412890330362001447b82e91e7a0b1c47d859b0b3a19544b3828102d209947c78371161123ee8198b41062e1c6c37748f78362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272561c6cd0d7e13ac2798326912b1bc485c90ad0e2a3084374852b062e22542444aab8b4e026460c448f87d6003400b83e50812131429583c3092e123a53fc10f01f5213614f8c6a806b014401a409788e6025a258c5ed0d9a2d5435e847f07020c9c0d682b3247d03ae0d1819f0042135c39d913501d50eee6d1865d050246fa1d4c2c703cd0af670a841d1c2d038e1f680e3098a003400782bd1c46387c26b84d51bf638a417090da81c7003c00680e300a238840278e0b057a388c00388a1083a38940d89104857b003c00680e3009a379c0288e211c3e110400381b1076e0af41d485ff1c52124424a9105092e12c42958e250812107440687f5077e0f6c677843d08ee368a1d4c2bd001e003470f85ff1c5213c427684e71af20c9c3378da2857b003c00680e3000e06c415e8afb1c4d0af6071800f009a0144006804f1c3e29fc2cf845508e611c4236846f08ae2a946f38e210882382c00381b10bfe38a469884f1220a37ec8be90f11c4a05a48b9841d186a2b946228aab101a0fa41dd8279109a0af41d4868494ff379c71084411c1617fc71484950a5616642048a7f1c3a204c6fd83d9864a1e1492740e38362435c1f6800d001e38747118acb1bf60edc70f83d905322b0c1658e2900aa382c0ab80e321b61c546048b9b0d7a034436886cd09852b2e07183d923a607a491491a110de06b2564c535213e42ec8b440e3801e0fb40068e1f15920b840714ac987b20ae400783ed001a387414c8e1f036237ec56190d71c452b1e43782b695870034007800100aa135c705829302ae1f4c153913519b9253612e81e903590f66006800f07da387c0d88e1d07b2382c00483b3076a3884711853500aa37ec2ff8e2902de47ec1258de708820c9486643d982ae06c40048ac31a62329c38a83af21f61ba40a182e1129a1bfc1ec4ac3801e0fb400680e31c3d2af62ff8e6483d7097c0f54abb86de0de40a14ab3833a0df40a14ab1856206b2557c04d16cd2ab610a81ce95530ed42f44aa79d8e3b2c1008ec2954b175c8a4405d84220172551c59d221d1346026817f154606b41d784d09547013412d80b701352a861f2848508112a7e17880df0211173e1b885ce8edb0d143b64a998b3211b419340e98cfe03a45854a978d4e1a12548c0510e912a3e28f928280bb0ec41fc87cd008e017466b4a8d88721f3236cc393073e0992162c6d909760b1229dc493092214ec2738326951712ac5904097812e2f9a544c27d04420e541324a8786020b941c982b6950b00c416c86be94ff0b840b7910f02050b6e8db82db06fa03ea046c10f092a22cc046859d01ed1dfe3bf80d494e705143bd8148949b14ac50d4a29873e0e9415b47dd87d607dc3ee4a1f82ce05124f9cfd1053e41c24f7c0b900dd27a620b9146939b12dc88149b7a1de3b1205dc0bb01391c861c0872090cf163443345118b1a14424cfc79502f1267614583030359265e38a865693172ea40cc403d807a04820edc45b03b525ae187822092d33d9c4adc6031f15255628b832692a70dbc2e7494d81ae15d44a1c3b507622e4406b40b1a3922bfc05849298b4e167c07e49218bc6186c30b827d123b0c440d64911896e1242482c1a10ad2446c2c348fd8a160ee457343f587ea2d4247ac4110aa522e63688326912722a4388488b86be05ea433c6a110e519f634486dc8a1b143433e47b7890a160c90d47b58626149c878477b86e6066a390c5a9032d1c162b98475064d1b6e0268b3d0ccb0d4c03745bf8a4e0c4c36e45118d5a21ca0edc58b03b512b60d1851310a111a63598cb2816311ac05842bd88d20bdc89b419d868a0dc40d641938cd21952085d1610bea47fc1d0819c806b10b42df40338bd6497a018c311061a0c1c18986d7006600d40c985cb0b32169c2d2859f0e0a125408580311202250c30782bc80631b0c01880dd11da039448b4031835e12b4288803111fa24944b589168a2306bc47388d712d6230a256c1af125212b40fb81d71e1a276c35689d0895b06c40d789231dfa3c3c78d845d853e27b215ec025074a240401888c722e20312085c1930dae0c1c01a85a50b3e1b0c18987050b4e0c44186810b008601244948c8c821706c40d782bd00fe042c56e8dfc857b06bc48089dd01ba256a13ac52308de0c9a0ffca27064d064e01a815b0bca0c4436d8a29064d012e3908654806b00d40c9803302b60c44186830706260bb436d86d3064e012c3828275057a183c024807f120227744fd8511019e04340a6877b12261edc0da826f03fd0af613a8313060e064c0ad86db064e1c1436980350dae0c3422e82bd00ff01fc2568e08857b064c18386db02b60c9c15e8a0888bb32140ad832707f219542d0888a84eb00d401986d7036206bc188830d060e0c4c176827513ba27fc08580490c1e282413b845d03fa1ed4433866484eb012c0c9815b0db60c9c36980350dae0c44186830706260e9413a804907f2183c4c8815b064e1954445c59b092a130c06a4849800a25a2382c0fb0b4603fa13ac1b1018a38ac4aa8dfd031a03ea025c19302b61b6c19386d3006a00cc36b81b1000a06bc188830d060e0c4c021804b1c56042c4ee898b12aa2e9c93c8dfc8097064c0ad86db064e00141ce839500961c1404e407f836225541688e46809700cc1838ba700960c1c0198ba70a5e) (ReplayFast.packedGroup 6 0x1a7400288b712f2261c493896306c216341ab8873035a44f40778959133a368a077c2670e4e0d848f181a501de22d4146898081d31b0c35d8031115e03f406c804b0dc606bc345869d000a05340d080e9029e1c9c252858d0b5a22dc1b08873227a0f1c06b45ad8d3a06c43ab43c781961854307896312b2260413b91e2829f012c4c386e3144a04941af86c30d7600c445780d914d6163c0bc87970f5e1b8c5128335029d03a60748a6b130e28945288a370b1e0d7c09283d50a0a05e4272883d0f3103a62d684a501d228441e3896c894b25e450c83c7824a1902074c0050a0a03a445b897306c20f544fb887281d314143208ae5024a229450a883d07aa1392025c6bb00621b0c34e815b0dd21b9c1b788af01b203f4293804b153203a41de83c70b5a16c42528a3514d22614527850507aa27dc57245b1924e25242d6892b127a2b9428289f6877b04f41de45ad8b5a16c2252c0e902b61b9c35d86c300621ba41b788af01fa149c0258a990d3a15a41e384a50b6316c42c685910c5228b2252c6bb0dd21b9c361836f006222bc07e85270096056c54c83c70ad20684074872701b21a740d884a50eaf0db457288a90f3a05f403b83ba894b25e44b9875712d90f1e0ad8a990c1e368a074c15b0dce1aec36180310dd20dbc45780fd0a4e012c54c80d90d3a29ac4c38a8314a2163c0cf87290fda0cb43e3839f065e0d141a489bf13ea255c2b48757146e11d425283cb134a0bd40da880b01d229741e391170985202e312860f14f91d5e28283d508b61d5a3f6c72902b62a645288549027a0eac1938957146e115c2b4850507aa1d5e41987ec8e6f25c452286418f760db43ab4629948e25cc52885050e6d012e35d80310dd21b9c361836f115e03f4293804b0a9e0f2c196839f07a319bc5ab404b8d761ba4361836f006222bc06c86e70c82279440580fd222e00c437486e70c82149c0ad804b132a25041cf8b570cde183c1938a2b135a28d44f08599069224f4314867f07a126560d78bb88097056c2f284c3079e0fc41f7860f0b32012a4a0c031035e0adc5b3480b806217940d7880b12e226bc52187bb0682250433b8615177226525b3c32d027a035a4f2c5e507ce0f3c35d80310dd21b9c361836f115e03f4293911713ca1db45ab866f07962b14293815b0986035a5abc15b0362265c6d182650b322d46225832693cb1794338861b04fa265a320c7c7027a190c3204941948a290c1b68881114622a41c5879d0b8205e44a08123077926564b88a45132a27944d7819f0f760db417a826f15d92bd6396872b14ed0f460d083d114b628d45278a4315ea2a0a5a5c37f06e21ba2595c59d06e605040cc4ae988da2a6409d877295cf0dbc1724ad386e20562251c55709452a860b384c501ba03944804a7b8b2a48d438648058b2a23f238fc6690df617cc34986d5100a2b4c18686fb0be61914321823f086a37042cc871e91cb29ec05888e4900b17cc37d802c8e3f1dcc8fa871f100902a6054851315d2042244fcc4b16562d52415cbd105291dee3a58803102e2a845d842dd85ba0b5c0d64635864a10ae14f8bd1215d0fe62fa842b22c218d41fc47318b4e02643bd43f987a60f3c23783ee87bb0f7478887cd07f204e410d873087bb0f749358f1887bb0f7478a81af035610744158f13003a4244737482b858631a45f683d71e250f760d7805103560022161c3dd05863c621eec00f1dfa00346fe8139001e3bf41ee8f0f056a3c6c1558299045e08ec2d98eed075e223c415852b0a9e3c5478b881f883a06a21eec00f1dfa003494e8dfc8357178c1d88f1103560f74006800f1bfa36ac77e43dd87663c545a58f1907623c441da8f171e26207c57383dd1c59207e78983b11e222d2c78c85ff1e3a0ecc78a841d03560ed478b85e30d9a467424b881f113d2d2e5a58f1b03563c4c2ff8f1d0df6314a5a5c3b11e220ed478b82c31e260b0624d8b2483570ed478b83b11e223c4c1608ae703563c641618b2587ba2afe3a58bb0858700340078b251bf906ae1da8f1705823c6c1d88f1107663c5420e91891dda06ac006800f035237f477e852b027208ec15583af111d06ae1d88f1107663c5420e8f13076a3c5c1608f1b0bfe3c745738299035633ac29587fb10aa45b461042c185820ad477e42c185320ec47888f1307663c542f1800f0bfe3c7436682c1092e1a4c3788f0f05863c6420e8abe85870ed419181f317d20ae435f86bd15ba2f02160c6cd05320ec478882c31e322a4c160832285870ec4788800f05320ecc1618f14964b49ac77e4b21809a02d48884b1f850e2bba58cc15717451df637d877c9623043c0224b0b813a30c404f44b38bf212ca581cbb50bd12c060058c6c93ef229441e84e493d70f5403e8ed493cf0ca437449e38766025422a49658126469a0c8c00708a6064413180a290a30694428450b93c627ac4f389f712ca142c230855f0e6d2bfe344857509852be60038ce895ef003c8a6468b86a21a2a57ac45b0e4e16444294af38772157c0b548fd88c2157c47e4aed8e4e3662429c55f0a16212c40d885295cf384c78b468b861a1a2c15b4ae586da21ca56ec5170a322a4a56dc5cb0bae13da56bc1af0be22aa256ac477064d2b4e2f99254959b0d1461181e915992b462f78026959f055c0674acda3a606b2565c46f08fa)) (q (ReplayFast.packedGroup 6 0x6c41748a0f14061c9c1b68ae5115222ac3ce81531542032c4ee81b923b21fc403b81b1035e3ecc7b5829b053a0cac3f98267049e09944e141b9827a012c0d882e901d2280c55080cb13ba14840d781b91f660a7c80f84b70982406402a9000837303a40b4804b03620ba45018aa1141e0db43dd819f1682092c12681b883eb0f2c24a41bb85360a7457641b983620ba400281af052e20a43ea908f0372263418790f1045600ec0dd809b1d4106e600281af05ea06e45768ea106760ce4489809a82a71eec0d882e9141e2b94454879d06da3c74320817d024601dc1288361138504f607487bb033e012c0d881af05720d94081815314d6039478e8d2b1e1a0aec112813d024613344df8231085608cc4af8b43072227d43ca8ae303ea09440be442b835e3c3411a82311a5619dc2158a83068242c437944cd83623c7400287c7072a0e5c1b889db03ae09444d28e7d166a2eba215c1af1e1a0d2c37d832d1e8e0e5c11a8c88827b0c5c53584970f763bec0bc8cd30f2e1e647a2838b110610ac33b813d0d121334540413d8dce2a0c09e85c112ad10ae0d78f0d1e92257c85f842b0a56311a112c005144a0a44192853713e9054e24b87bb036206bc57288a3114a1ebc44181531e3a3c3432082250576241c3748a190de218d47a486891446133628386c682a7125c0d881af01b6039416389171f66032c4f6829f053a407c25b84c101924904800894900aa336c2b38152844b0c5c3dd8ae511521e74452877911561c9c1b2819f036206bc78e8f0d0c8205f415d812300ee094400d81f506c227044af829d0fe613041188f33228208921b0c1b104eb0dc436c832c83eb0d14065832d06e2274442b88f881d3012c0d88979130e1434174896706ce1444452877901d223b42848a9e81d3012c4c380e912ea14342b184cd12f206c4174896706ce144445586ad0e4e032c4b181f5058e09d480541f583620ba44b382ef035e34a478e8f0d053a1fcc126823103ea25844ae8959061e173a13ac97903620ba44b386ad035e0b1c26b8fb306c20a7c25b8274899b0c5c4bc81b105d2259c1b3851111521ab4393858d1b4e3cac06e88ed0a4240cc26b84cd06c2334c8cb849507963de481d852b0dc6115c3c485651309158e4bc8987009606c428682e912ce0d9c28888ab0d5a03a44ba8727000a06bc37488b70ac6037447680cb12c60cc417782911b4e3fd47e087f304ce08c40fa895d12b215e44b5803b130209e445a4563800a22dc0d882e912ce3cac148832512c614de77d80cd028514360258005107e040c07e8961060a0bdc37488b704462574084c5790cad03a64c38979009606c424b8491021203a4377897d090a0d8417484a5990e0bda1b0c9790362040c4b386ad20820cd680c82c71e8904264c3897900961ba44c2810900620bdc081896706ce1ab428888a3114a0e2c3bc83350cee19fc4ca8962866b0bdc4b389850a06125c2f282750d36170449380c7153e23b217bc1b115cd04264c2849712f217940d88693130619e4350810904ea23dc0814275a08e06c480f82e91e920b1c4b34109836203f447682e901ba3d22074c9790a06261c02581b1000a1b8c45b836101d2260c3508867114622943d788830ef214344b1827501fa23b417480dd05fe042213ac0c7124e0cd42b18af081d3261c00286e3116e25e402581b1035e00c407486ad12ce0ba4172883f01fa0e4c1cb89610b7e1bec124822312b903a60d7868b12c6001437188b7092e12444bc804b01d2040c4b382911e56055682084d7206503a64c389790b1a001437188b706c221cc45485030e4e012c0d882e901fa149c25288f28097001434e86c30d7600c402580e904ea25e44c3858d0e4e05544ba850305ee1b8c45b836110e622a436884a58b32056c54c832712e2115c239855f10a222d217bc503130e1634377897d06960dbc1968557090a22bc091853701b24864421415584ea261c4bc858d01d2012c35d80310d861a7400281550dde0d2c1b7832d115e051406480fc82ab147c39381af0d16258c0ad80050dc6166454c88b7064e25c41b0833108e211cc4398981116a228c4558279034a1ebc3f9815505ee249c06488ec84eb03a435d80310d86056c2d88377115e03f429384a50b3209d419384710062179430d88b304fa2eba252c69d0d861aec018804b01d216c41bb88af01fa149c314860f01b20014377834b065a048c0a28641094918a61bb88af01b2056c22b83270b321bbc1a5832d05521f8c091864114fa11ac473460f8d861aec01885b106ee22bc06c819f00961a7430786ef06960cb43f181230c8229ac53a8a7d0a06155c39687b68c1f125c24886bb0d8600c42d88377115e03f429380d90f76067c074804b0d3a056c371859915320c9c23884490aa6048c320873714d6289453e855f0a060d7c396912c8b6303a435d804b00621b0c0ad85b107260e7c1a588af0dde03f42cc852707a20c9a2d8c04b0d76056c4cb86cd0b5b19a438444a581922972074c6bb009600c436180e90dde0d2c32e87e31b4503a636180e906ee1972077c9c1131216b413b826f13aa15e44d340e980961b8c35d80310d861a740d888af01b203a407787bb0eae12922d6c9c523c62622252ca2512ae0d5c6d185790fc60f1e4df814f8446276a077c1af0d76012c34580310d86) (q (ReplayFast.packedGroup 6 0x10cc19340e9810225e402583750dca297c09385890dc229a42ad80ef14ce00c44578a0301ba0d9448b822513da0cf417780e8844b00141a280c7038903be040897900960dd43728a5f024e16243708a690ab603bc50180dd06ca0bcc48b822501d20cf41a189ed018e2522074c729033e06c437a8891113a1e543f9817b04ce01dc12780e8844b1ca40cf81b106160c3c4f68999067a1bd4448889d0f2a1fcc0bd826b04de01dc4e8816d136506ee0d882e904e21ad43b6817994ce19ec4f641278246049c196834912910206025897901de280c04081b1029f3c3c3018f2081df06c406cc71505d102061b282b90dca297c3708375035e020406c82bb01de053c4f6871512bd053e4ca80310616299c054891681df1624534855b062e19dc07789ed068a0cb40918179052a1e5c3ea838b211e1bd41a0822a81df19dc5348729033e17940d88299067a1a5437a8031112222743ca87f302fa099c126807701d306b436c89d081b306c478e86bf00621b340d781b11dfa3c6c4ca845c81030b240d892668097012c040814f01b229ac0d882e90d56280a06cc0e9029e29ac1b680ef0f76012c06c810301fa0c1417b829b1431053e07780810096053c0dd86a903620ba411c82330062283c16482cb044a27d44ca868d0922248a112c1af03623bf414f8f1b1222248a0ddc081009606c40a782e9047208cc07781af0dd21a2c0dd8a0f144a0a444fa41bb8d5202020a7c0ef010203a43dd804b036206bc06c883f020603f418282f705ca1ba41ac8393072e089437d8249029e06ec14e868b0536277a14ec1bb033e0a6c4e289ab04d20ce44408aed11520bd43ce898f23822ebc01d88c885370c940bc879d112506ee1e38a24829f06ec14d86a1029e289214dca230446275a112c1b10096040c07e830505ca0e5c1ac82f7107e0364077808101d21eec0cf81af0b7e2a1c11288b304420a7439386a11446275c4d0832505350a760cf8a2513b62a044d283250e560a6e135899f23c508964fa86a113e103be04085ff01dd06ee4df86a1137503be077808101d2012c0dd822484731a843538a0e84672a043568a0a844b06c41748f2102a613645508a0f205a1a842488a0b01962ccc2df41bb81de020402581b1035e20fc08180fd060a0bdc17286e907260e5c7db81bb13b61a844eb85bf0df640bc1248235134d06ee0d88feb02b6094475a865d08a6112c084c113064d03be040804b01de06ec41f810301fa274418282f70dd228641118109136506ee0d882e91406054e0d88f2105a23faa09ec6770d121a340648a6913da2524177833d04721702077c5ff0101038618489948103012c04090330362180c7fa408181d2012c077808101c2089418b84910f7606c41748153141e280c57288a90f3a04f48ec81bb09ae1fc480541bb83621fc480c413d8f7606c41748a0f15ca228c3d7836d1406054c5508a01062e12440cf815b0bce06bc0918169027a40647f08ee31682092c126865d0376114422989dd0942031c5038127126904f618b8485052e281c3ec86e30f0e2834097856110110386077849101d2012c0ad85e503620ae408183351072036c07282c7122e038402a816920023ac41e98189082e11d429288a1064e404c2a3844f0b55038607487bb009603bc04083170572040c41c80e514d62b94454879d035e06c41638fb301c20d940cf85e52462476409e800f0016400471c908307a606241fb8549075504f63a190d5215a093c0dd8294810303bc07487bb009617940d881af0dde020415c8365020604f491881b91e1a3c7414e8325049628645128a170a062b94452883d09ca008c11990d5001e4314799423383623c740ad85e709420eb47a141b981ca0c9450c413d809603a404082b9020600140a1813d1432039441c413d852220e406d80e5122e031c4f64081827a06c402580812026180c8364081809603bc377813d02b6179c0028081075a06e2040c04b01d203bc09e86ef046602040d8800516123daa119c1b1035e08cc2a483ad1f663dac00583251c7227e445982e88467056c2f3800503732c24250413d8dde03bc074804b0aa204f40d88005035e06e419289f9144a0a5c174836d0faa036441f829d211e3ecc67b800f203a0fe480041b98bca06bc7ad800f218a3e1209ec6ef0aa203a402581b1035e02047ad8f6b027a2f5412886411df620fc4ed413d8dde154402580ef09223e740d88f6b0a5603a43dd80051d1e3e3c09e888b0f3a22a45728a0f05d220fc934413d944a47ac32040818f7606c419289f9144a0a5c174836d15ca1f6406c883f11521d1c4e2879d010205f2077c0e90f76012c09e81b90dd208cc5078a0315ca229445488ab227a220c3ce89f9120e2a8406589dd06620db4393819f064a476403b829b05da0c3c5d387f3049e03ba14dc0cb13ba148400281af0cfa032450581430a0e0be47ad829f0d8d08ce0dc86ef0a561ba409e849701d2012c0d882e901b220fc07e83050a420b9433e835907260e5c119829b053b0c9451289c504a229ea14dc6f1036206bc7d983250c6a407c37d901d049208d44d542338f76067c0d881af0c8205e453589db144a2a043cc87950e56141c441883d09c6122441a87db05260cc417c8b430d8e093414f8fb28373012c0dc8225894a040a0dcc317027a03a43dd819f0096) (ReplayFast.packedGroup 6 0x196430d827d035a0ebc2dc8265065e1bfc09b807702fe03740dd804b0372054a101c041070219bc0be80050406089433281ac844b09ec141841508de25ba101c041070219bc0be8388810319bc2eb85e50dba321430c808108de09f432c417d88e6049c049865882a724d403f8a0c824f06c423980a90cb1049615f8559192503962258005013e11fc32c40bd8896001412d80bd013d037653188d714d247244a4886507161702040c66f0bca06c40d786190c2e0fec110404b8cee0cbc2f281b1035e186c11080250566012c03f8a790162238a03fc5c10ad21762025c939126624d44958291206501062f281b10096020403f85d7024a049c020803104060ba436e883901ba1ed407283fb0c3600ec10e815306fe194c05d41538bca001438e8415035a11b437f80c985661a6c064806e817706c400281af04fa088405d826481cb11fc58b404180961c54112817d024e049403f85d7010206c417480dd01d20c3c8788025008200ec0a980e513f6231c306847113d627fa0a9c1530bca259c4c1896d05e6185c22b847112e60f5439c422580fe012c2f28005159606dc327861684071c5402541b7800a026c23980a282fb012c09381250e2a20e2093c1270095054e28385051465049602581b10d3a049408188ef01f9049634e807f08ae020402581b105d2080c2418cd3232e125424886df0dca05f406e84dd09b6133c06481b702a63dbc4b389f9024a24d20dbc1af0596259c50689f90e5224d4092890500523e1a0bec69d0d5e06c4174800512ce27e40be89ff0ca611cc4e188c7013601ec60d417d92ce0d7c0d8817d183602140db417d92ce163c0028077159605f44fd87990a0a0f5441e84e084071a740d88203010106de03e89c3118e0dfc054c27f04c901fe03f81b703ee02a2101c601037507de29385e5023a04aa0ddc9230376402c26b9018815302a402541bb89b2137480241b985920b444bb41b780fe012c0ad8525044903660d88923134620e203fc04b01b206e404080dd020607dc10181f70376179403f8617009603640dc808101ba040c0d88239046606dc78942398376179403f86170096036404080dd020606dc790423385923cf40dbc64d036d080e0d886a70f2507de06c89010376282c040807f13f6179430e861703e6012c06e810303ee19344ff41f785fe06bc1ea845b1e423c0c3aa829f17d2002c23140a982b6089203fc1bb009603640dc808101ba040c0ad817901521b7c372859b064e140428e83f507fa01fc4808a0b140228344fc82ff066e158437b407f8bca1a4c0d88923049a01fc119820314b213e452d86a703ee19ec79e85b51e65080e126820309360b2479942339e520b247a440a98102036406e81b1009606e40818179124606ec0ad800504721f7c209851d07ea0ff420b8233049a09c4242891b015229c2138ca59122a02a635382f3015108ce0d88923035e281c50080d5090a0a647838f371e5e08cc70242398362248c0ad85e5000a06bc41c89770592281c11c813b0ca6169432684550a3a0ff430c809b01aa0c24144912e849b3d141648f24847306c4491815b035e27fc38d83270a3a0fd41fe8a0101aa121414c8f071e7e3cdc7978e05080608ce00787dc8377012c0ad81bb044b1c6c19341bb806206bc28f86d50efd06e60ad871711721afa0bcc495112e0f2a06ecaa101ba23b206cc04b036205e418280fd01b105e6025837b02b617940d882e305ca03f438b86b5064e04f629290fc8257155430e408180960204093c10303620dec07e830501df1c5417240e98bca187423d9120818f180c6f7408180961c540408a19009606c400282e9140603bc53380e90dbe031c0938325161206ea093c08101de299c02580e90dbe031c0d88f2b0c023c3a063ca1914d20cdc0d882e9140625e42f280db122e16fc33b8127027a294c34d8561018e1bd44a4889b024a1732093c97903620ba450180db122e286400282c705960a440dc8f6b13da031c0a140e983620ba45018a1912f2001452f814b01d204ac11240ef83620ba45018127010228644bc804b000a05e407786df14be052c074812b8256490a077c6c503620ba45018a190bca29a411989ed0d2a0a4433d80ee846729a44bc81b105d2280c06d89170d8a28642f28005019608cc52986930286252433c812524863dda0bcc6c5024e020450c89790096001411286df047205e41198143128e25220bcca690d8a17940bc89ec847306c41748a03143225e4002829113da08cc0a18949024a06ea119c5e5035e0d3c3fe82b6844b06c41748a03143225e40028a5f029603a409581bb9dda0b2477d412792f2020450c835f033e012c2f282ed0062299c0938917037627b4180830901ba2664119822506660cdc4d98a690af21862119c26b04ee27443278a62844b144c3958b468377012c0d880d90532049c48b803114ce020450c804b0bca280c06e86bf052203a436f8a6902f31a548d541278062299c0408a19009617940d883050616280c35f89ed052203a436f8a690d2a19ec79480ef9fe60b4482340e9943225e40d8800514be052c0958f791dde0b447ae408180961b84534808101d206ec06e891701de00c4185817881df020402586e114d203a40dd80dd122e19dc372849502b626544f6867f0cf6294c533851f09861ed42df87cd0e2e)))) (q (q (ReplayFast.packedGroup 6 0x5042f2804101de06140478179035a1bfc349815b04ed0506047814102a619540d0c579050e0ebc374415381de01040a0808f030a054c0bc83af035a055638186e882a701040a0820301de023c5fa804b02b6029c19388d5087a2abc3b38baf0b89050602080ef030a023c002814101ba05e40d681b9069a054c32c809300d9054e0dc804101de061404781b102fe0b8c0bc81ad069a0cbc1d7814101ba048c32782330e56054c501894914d228644e889b305e606842b4835b04d20da20a9ccd3008203bc0bf81b1030a023c17180a70d7e05e41d781b9035a0d34327823302820cbc06e8bf50246012c0dd82730cd2054c35382c702a9054e0ad8935141a26a40a986330cf227f450083ef087909ce13989f91386088c4d4427383621afc0dd82330d4e1e42119c9d71446088c4dd41b98372029c025815b064e179411985250c2d08ce0778041030a023c0a080dd019d06e6020808f01de06140bf814101ba193c84c90fa82f3001412d8d688283056c0dc8357035a1c2412d881881df012c0ad80a7064e01040bc84cb01de03cc0a040ef808205e42658381011e06c407780fe83b712ec38f4179836205e41dd86c282f30104025815b014e0c9c04781190282303c0cd41418bca03fc8af852721f904660d890bc814f023c02085a70b3a16a413c86e706e60d2c196813517fa1954002828d0af201b2047c04b0082056c0d88395074a023c05381190a4a050208cc08f00621794187861c814f023c1ce8395009601040ad8d8104f20c9c08c8196811f029c1ce8041072a360413c809100624a34047414183b60c9a053c031014e0c8c04740d98df61a52053c0410612029c10180ce814f0c24025804102b616a4193913900622a4c047c39d072a012c020815b0bca09cc05385a9011e0c9c181809101ba0b1438440a7873a012c020815b0bca050410187091b020b1413c8326811f012c01885e5054a18740bc917704e60e74020815b036216a4327864d064e140428e85c50466048c09b80dd17ea1c2421e8699060203fc06c808f122e029c0dd408f83460acc5338a5f148e023c51d42b3834606c40dd852f01be282c50389fd011f1cac04740d981fe0362119c2330e410a96139839d00620e54020815b054a1c240a080dd0b521c840488a8511d64482152c273073a0e5402082a506060acc1018d8104f20242159c5e500620c2434c804b0082056c2d483270a3a185a06cc8f1131a266449780d8854b00c4890427784ee0c9a13cc59d0b521bba139c39d074a0e5402081b104e609e214ec0310537179430e42798096056c1938c1d0062179406882778a3a1872139c59d0b521bbc19681db830e09948c6404b83b611c402580ae82830e741ca86e90dce05041964271835e20ea0edc04b03b60102126c1af0726483a11cc5e524c9080e09b81350ddd076e2f281b10cae1954225837d08de099413e861a80971c5402541b9800a1b7c370814881bb04dc0ed40cd8bca186a064c1b1035e0a2401d8220809719bc0208381009600c41d285e50362032403b82388193012c01880c914ee03341ce83a5035e03744dd82490c42446206ec04b0062032453b80cd01ba1be452040dd8c4e4462064c04b019a032443687690372093403b82710082112c20b81a500622bd41c080dd08ae0014139807115fa08bc52582030b160492139c50704e32bf4531424d80820e040258031074a17940d8823984ca196423786168467044407f830101a906e6066804b00820e741d285e5035e06e411989af147e092431086450dc21b7c88c8077111e46b2119c0310df106e6020838101ba012c01886f90371076e09a86ec82fb001403840c9819a03248e48a628193033402585070192472401886f9147d0326066804b00622bd4020838101ba03241ce83a502fa076c20b839d074a056c0d782030792188c31082490e1226f2101c39d074a17940d789b914de231412441db882e06e600281b882fb105c0d28457000a14ac2c18559092a212c40d817d037308bc038417d82b606bc0be862104921c244dc8623137905f62ac85d708ae056c1e4842508460edc20184c31496295c23783b91461033602580410702172c06e80c9073a0e942eb84570bca06bc46b88df019a22f41248621086a191446786df11b6160c2ac817d10da19820bec03111c22bd422b84ad115a0c3c07440cd8062238446f839d08ae056c2f2822f04e6033447187090c421924331846d08ea218c32c88d1119a20845d3807703b50336312834122c621941c586f30b0e19ec33c88b11186033446940dd88fe05f2064c04b073a001406484770cd6059403840c98cee012c01882ed073a0e9422b81af01921bec12480dd11ae237c47088bd0a0e09cc0dc40df81be03620dcc3a30d9503760d7804b073a0e9406486fb04921b840188af50cee0bb42f2861906060c3c18481b90406298c50c89b3140603744f642038a0e1b2c44388890e822b8c8e48a09153e247a0dccaf5141629dc51189bb01ba27c2094c0291c4903761998279034a0a4409486910e82449c1e482350549032602580310bca1a5418480e88097172c02083810bca06c400282e50cde05f4040804b0e4246b404880bd035a1bfc06485e5036206bc23a861b021e0882025c041010219dc1c0866f02fa06c417285e50246334c101846d08ea) (ReplayFast.packedGroup 6 0x168c05e8093070213a428d8515011e02540ad800501a203740d0806711ea1bb2072c51501a9024e04780950126197205ec08f012601042d1815b01ca0c9a053c005035a0ebc1398148811f012c02085a3014e03d428d808f179a13f2047c0410b46056c053851b064e03d4002808f22fa112c585408f8082029c07a808f0a3602f43da8047006208741d786ef0a9e481a05ec5a30d6613f2053c0410b46056c0d7812b026a0d3c0d280310a32029c3458327117e1ba41c091ad017a06b20d2c08f008a04d40a0c5e51a0a438209ac12b011e01042d1815b0bca05041ab81350406069488181f70d321c240dc8add064d07de28c86b3127506960958135040605041ab808f0082168c0ad812d034a1c240dc803108d106e62f286730c2d0696020812b026a168c28a8203139a1c5427a41358282023c02085a302b6179400281a101aa04b40d283810dde340c09a84290df6093403841a58082168c0a0812b06ae03540968515011e056c0cc81a50e1210d4335844b0901069602085a30282035428a804b096e1a245e684f4828304ac04780450082168c0ad85e5036206bc06e80d50a2a0c9c0a086950062068437491ad017a08844b741a186e604220a0c0410b46056c28a832701ba179409a86e70dda0e0408441358a2a04d2095c08f008a01042d1815b0bca00140d7806f00da04ac143863b08ee0924193839d0a320502095c12b0506033209ec46d0cb104d62468d030986109c1e740f98bca06c40d780f8825701142f281b1035e183407cc0310e4903a628c861c812301040ad85e50df61c7c43a86470a2a2b52047c08f0082024407a800502b60e9c2d18517064e11d4208806f00e20d4c07482031b02035468186ee81d3001402085a302b6145c193847500e203e423d85e50c8a18840748af5012203d40d28457074e0e0436f812b033201dc09a81a1223229dc48f8a4b027a28fa0d0c1a511c222b446888cf027b144c2c28124826b236c88c8a6e82570e040d8817f023305b432c40f9800a01042d1815b0a2e0c9c23a807100de0d4c23d83a7035e092413d865881d301040ad83a70b46145c193847b0caa03a4018804102b60e9c2d18517064e11ec35984690cb202f488789cd238503a6018808f0082168c2f280e90d660e0423481ad0dfe470c25b869a81d301042d1815b0a2e0c9c23d83a70ca9037e1fd8326811f001402085a302b6145c1938475074e023c23d85e5035e1a2c32280df00e1029e0d7868b0062010439980a708d1037e0d7824d0f1606e406f8198811f01042d1815b0a2e0c9c23a847b0bca023c11c8649169a03a2047c08f0082168c0ad8517064e11d41d38005035e01c4126878b03720662047c0410b46056c28b832708f60e9c048817f030206c40d7808f14524742047c0410b46273404791c281bf055c46e40a7835e1a3434580dd01a1024602085a30a2e13f4047c0410b46056c047404b8082168c0ad81b101f20ba4025808f8a2e2184193404b808203e40d882e906f20b8c18186b7053501060ad81b10082012c04780a7064e037c293809106f21b4417240df8096056c0538327011e01048bb8119026a07dc048c09101be029c020815b01ee03fc09541358122037c025815b014e0c9c020852522be03dc095c72122ea04ac228919882571c8460781968123037c025815b014e0c9c047804109220e1444b84a90a3e45dc08c80ff01221c848ba83930dd22a4c3844109865a0d241a280ce81df179486c40df808203bc1018381011e037c1a981ad050603742bc804b02b6029c19385e50212148c30d4109808203bc1018381011e037c1a981ad050603742bc912081df012c0ad80a7064e04245d9804101de0424025815b014e0c9c09e851f025604d404a808f01be17940228141888a1872095c08f008206c40c0812b01fd04f608480df01de012c0ad80a7064e023c02081b10a5204f40c0817f01fe05b422a82e517ee154438a86cf132e18ec672413d81be023c08480ef008204d404a8045088a179430d864d03410426025815b014e0c9c292810881bf012c0ad80a7064e179406f81410a4e04f20a0c0a70082037c025818102b60c9c04781b101fe49cc172412ba2ee0b9206fc04b02b6029c193812b0a4a037a095c12b01bd04d607780a70096001422a855114e5037e06f80ef0096056c0538327011e010400281af019e034425d82b70726066c04a806c8257037c025815b014e0c9c084c5210aee149c2f2812a81bf03bc025815b014e0c9c0478041040609cc1c081ad01be149c084819b0c9a050408e855481bf01041018135026e09dc025815b014e0c9c147851d0a4601041018381011e09cc0d68267026a04dc0778cd3036205fc04a809905c61afc326823315ea212413c80df1366286411189d084f3280c4d489f91386282450388c714020ccc1ae85830aae11ac28741a5834a09e2147c04104060374077804b02b6029c19381af051e14a434580d4851f179428f864d0c2d09e60d188ac84ef023c02084cb10d6046407f4141812a026414740ef811e01040778185028205e40d641418096056c05383270282147c293804101a209ce1ab80dc83730014142827b013d054e37f89e6828305040d8804101de0614047804b02b6029c19385e5035e05e40d686ff0d26148428e81530bba08820a9c04b014e)) (q (ReplayFast.packedGroup 6 0x289a018c05b0082056c2f28031074e167c0ff4031809601040ad81b1000a00c40498477064e1684061813b11f60dc40338281014e0992049c03100b601040ad85e501ba0c9c23a861a8063016c025804102b617940028093014e00c406e812b0c3500c6002804b0126028c131815b014e05e4020847f0c9e0c9c2c085970186068419681ad024600c40bd40938082056c0d88093064e030c06e88fb015f0dc43b2409380e6001433786550cb21c74054807080b7012c020815b036200140d7809300b6167c193819908e611c432b8a89074e0164020804516aa1f1204ac32521a9016e049804b0082056c002865d0caa09f430880af064e16042cb80c3034204ec0b28371065a06b403b80a70246016c03381248127012c020815b0b421c7438a88eb064e024c32981090175024e0ad80410b420c9c20a815b00821684193847308da01cc0be4081833e068c47640598192020404980f9009601040ad8095034a06dc02c85ad01b9024e1c98092812b01040ad80950082146c28a808101f21ba407080d4810303e4025804102b6168438e871501020c3c18480e48103010438a85a1035e020428a81368103056c040832681cb04d40728326836f056c0028327033207140b2c1b102c9066622589d9014d05961b888e8827701042cf81a102ca04ea064c0f903320384067800500e603e418780c900d90666020819901a2069637780c301f2012c020815b064e06dc1c9839f07a204d20ccc0410186056c02580f90e3a1c5409a832701a3145428d80d0826b175c487808102130c3c07d84fc81f301040d7804b01f204d40fb82b706a2265437686e90e2a07ec28d8393021228a40ad81b1000a06640d241fb81f616dc3bf41f781f204240d78a29009601040ad81b1000a0e546828199874e145c0958327013a11ec8e84109835e28a4025804102b606c42c0859f0b2e168402c80c30342037432e8c990d160674138837104ca18dc0848077024605ee02d812592e229140fd888081f301040ad80f9074e06642d080590342064c384405b80b604940bd879b0f3a209c454871114a20afc53a405b92e625f42ac82bf0806016c4114125833e0e1c1b6836514a22a0453a8a0f08b204941828513124906660ad804101f2145c1938005074e11ec430804b159619645d3808081f3056c07c839f12de0334336870900b20c9c074804081f3010407c851b033206840d24199808203e428d815b053a06b438e81f7064e167c0cc41f78e3a06dc1b881c58cae06e6238865c836f01cc0ad85e50dd21c24335865508da192209dc04b008200142cb813a8333030c0b2c3710cb903e607c8165033206b402081a101d206960ad896f064d068602c834b0185024e1ab8092833300c418a40f98332012407c912083331c741c981650082056c0cc86bd0a3219bc01983270e1201620ccc395008232cc14d4165808217941cd861c82770714061412d864e04b409bc51b0efd04d602081b1035e28a41808a870eda0adc35c83510dd104ae28b847d064d030e02085971cd502f628c851b0d7a03ec27d4097801e473a039c04102b601cc04b83a70a2e11f419385a10186016204bc073012e03042f2804102b602f430b851902330c9c06ec59f132102f60398097008203040ad857900b20c9c03285150aed025e04b844502320e740188a9302c9025e03980bd012e037405c804102b6179430d861d0af2146402c8326817b01cc095804b0082056c2f28005036e028c2cf80bd064d04ae1428b27018a11cc32c41198bca11140188616817b146405e40e98bca03a2039c04100e6145c2f285190a36011405ec0bd0c3903760d8816d16961c74061c5790ca902f628b85190bca111456e8617073a0592039c22f009601040ad85e5036200140d780730de215e41aa80a70186092c13d816d06fe09246e083710df610fc1d3859f0dde186c30b852b0a7e07cc36280dd0232180c39e906b017a40aa08cc1b10e7a404405e8fec81bb06c40d780dd0c061cf47d540dd835e1cf47e740c38082056c0d786590cae265c1d3813b190a11b41128239049102f614f8ab5165d029e04e845316a1023e440870d13061a8c4b3407382b600140d78059064e01cc23b8bad00de0d4c335824880e7056c02c8327009606c40028073049a023c236809d0231024e37383bd0dd1023e00281af00b201cc03783530492056c112832680e717942bf40598082165c4a8404b80b2024c053808f0082168c0ad800501ba0c9c23c804b00e604dc05e404b80b2023c0208093017a023c02085a302b6037419380c3014e012c2a784f709ea060409586df06aa1af401881ac8257010406e85a3011e056c193847d014e153c23f85e50e6607dc30b40dd814e010428a851b01ba04dc06840dd80820164049808f017b259493a4059811e01640ad80410b46023c0498473064e029c2a88aa4814f024c04780410b46056c2f280a708e60e9c1938519017a2c9c30b40bd811e02fc0ad80410b46023c0538473064e145404380bc814f024c06e808f0702010459180bd0b46056c0958b27051a177c10f80a682570374049808f070202a432c40dd811e024c37783730cba02a60d880a8817b024c02085a3033246b41b986ee8127010405e851b0a2e177404985e50a3214540ad861d028203bc34c839d012b2b7438440938082) (q (ReplayFast.packedGroup 6 0x3e5a1a1c6031f0d0d0602485bf0c39085e1558216867b001442340cf9ea2001402e8c2b04220b847758bc3067a3d5c73f8f4f232a033c2f686cd01ce2bbc30e8f5308f6193c3288441083a2bec88b8a39076a302421e40cf8422017461582e11dd62f0c19e8f4f1cfe00647a6919504960ae47ac8b41062e1c544358d750dd205040678f55188608cc1e540cf89ae42ac416913519ba033a19ec0051e9e17ac019866906462aa41fe8aef0d6a0e6c7aa8f511eb2064c2f4849b09ae2d7452a85c709850cee00288a70bd6039c37d86cd16aa0374629861d0cea1db41a283090d7a1c640d64339800a18f2168c3f705a1082605f820900850cde36883fd0c2d00c62cb8030866b165c4aa4333830e0272198c4710cad0cbe74784411f2d0c5659c917d09290bfe0b080d085f3180c81040fd8926145424a40f781ee03f20d8c1b122190bde2208c5c85e709140ca42f18a76150c2494179881e11240bc42ef8de21912085c05102150b4e0028aa885a30fcc19342c9800a2bea162c005114d0afe19383cb09de125215dd16b09e2125c52684948567205c3ff840507ae0f020d7c817035d0a960058592853b096461281ac837b08d465681bc853702d436d428f81222adc6254279a22a2afa080c515020109de37f869484e70a0c48e42719f723d4c7ec80551e0909ae079809a837b08d40de4269846a32ba133cca70359093624d9292847307bc0f9909684670e141fe8048844b12bc19342238d9210745b84203876a2bea0ffc0050bd107ee342835b05e60b4a0e2c49d07d20f0a04bd13320fe07dc90b91fd003a11047858d4d001e025c3a581c5218207b63bd83b917610716899907f03ee485c8fe8441003a3c2c6a6800f2152351c3ec87a9038a455461490d103fe092c0f881ed057207cc852822303f507fe39d90c9167643520fdc2972225025e899907f03ee485c78580971a9907de2f285e32121071630191fc836f1cfc3a58811035f1ffc5db41a588660f320cbc345221103d62d180f5032d068e184819c83430c2c0ac419f8a2e13da0ccc5f30d36192c24b883680eb36c403a81958bd635aa0c4c20d03d905f60278b08816701b4037822f016505ee381864682f31134193416ba31a06520b2c51b0bb9058e18791ae82b70044719414186ae4a2a09dd0510402413209bc00b1c0104d65b4922082570ae46354127862e0496295886a82430dcc04d4119882e201a086c5fd01960aac09081888213107467583c1092e0f9c44f41078a3a1e3207cc59f08a903be170810281d31b342f68aef0c3a11ec1ff40e5872e2aca070c56f020d0376917871e819b12ec62c407f868601fa064c5470a7d019e2f680668187147c57f40bb8b4e278a057c2b50ba902a600783c2812317b48ce408f8606254a040c56d153101ce28e870480e31b342f6869306a24672033c20f0dae186202dc00f046a1ea43e190a5038608ac11482f504d60a7c150835d0fcd0166007841d046a286c675852d0ff21ffc847884f0f5608ac1148631214a070c1ae826b066e1bd417a90b080972b6c3b840418d861af46048adb0b4600c628c8326800b001402d80410062146428b85e50ca2185a002c05b00b2010401885190bca01cc2e480910a2e175c3f2851b0a02056c002804b134e275c47c89c705fe019c4e5843d08161f8442d88c080cf010401885150096273c2af8517138e0ee428d88f90a32275c17f80590cee1794162816b004a00dc07789888097016c02c8041006214642f285150d261bfc025851b01021a6403985170a0219dc038830901de034401280450512185c0d6864d06b2019c054808f06de02bc4d7897114822914509826911021cac06140af815e28dc54080bb14b902be39380af12da26b45198a11110209a4061c2ff066621fa057c0af130625d405dc2ff15e502be3938595110223f44528a5911060bfc36540a9810223b4484891516fe2494402890c811f02a4086877515c644f4444808f0d962a02054c2f105fe282a038c0410062145c074405b80b2010401885190bca145434c85c90a36056c02d807100ee02a405785df164e1962057c0a9008200c402c85190bca145434c86930dfe016c1848289102a06b2054c0410062175c025807300b2172404885190bca145434c86930dfe016c03880770a2e0a643f2851b000a092c5d3827f01520aa40ce92030e3a02f45e680fb0dde03440ab81f30e9214ac0a68067036206bc057809312d2030c11a80bb13623dec2208f7c81873d443018f4a815f06bc0578f6d1eea02ec7a640af836206bc05780c30192409c8178f2715ee40da064c235017625740b48f1e818706bc0b18fc11dfe0b444fe40bba442430c0e040af9fd63c3c7f68fe915ee3e92038c041009601cc01880590b92024428c85e50a2a1a6434986ff00b6145c14c85d70fca06c400281af0c2e1874682828b035a034438e814d0cba092c3f1819d04c602f45e686ef0e92153c295806700e202bc0498ea3035a098c12580931d6a333c7498023243902be7428e89083a0492049c3250c7208b2038cebb1d5a3b9c6618e8a80b7145c28d8519008a0502018c05b0cde016c01880770082056c19380c311f606c4057405b8082056c08c8073000a024c01880770caa1c74093805b08ea01c202dc05b0199024e02d804102b60e9c2cf83270bca) (ReplayFast.packedGroup 6 0x9748d0826117860ae44cb81f3133a2fa414c829f0c223e348f98276841f0a3c7a881ef001e0b840b7870b045e47ec074871521b61b042798435032907be16781ef041e0cbc2ff8f84865f0a3c046832f0bfe3e84007841d166238641088b6b1786351c747425784ae2fba197c5ff001e023419784571c3208445e180331d1e0f9c00e877a88af005c1b9c3eb0ef5083e1b981ef9f1e0a3c04680291f1619a42f58ca708ae083c03381ee88af3554228c1ad0e0610a6321864682b70a7c005815a859f0a3c16784291efe3d54046800f1f12115c2288f9888b317ac36680dd0df61a546118c3688a334c438a8451108a31346538ef7049606b401090d50e06447a22bcd4b1a920f3418e8f9a88a31c5466082e10e16436c35e822f046a13cc275860b0c223e6421a864888530b3c214828f01be3bc41da81eb1e9e3e0411a8f6d076a3dec01082c91f060a7c849800b1c2208446158c4304660f2c61e81f4889f0a7c719442b804200747364429811a0a3c2158428889319bc22a442b811a037c0078423076a07ac0078f7508561ea43ec82c917b23e7a222c609132d10ae7c58bc51df110a61da81eb08523d5a067c0cf01c510a67a88427883a033c5988e0a884b14f464a442397c62daa20acb6d2452190c0ca432f887e49dc1974385801638421a8c01103950b3e1c2841506a2023416282cf1a9e354c7c28fa1063a3e8a167c351082a0b3c2ff8f7a859f023416284230bfe0b3a211c5ff1f1510560e28385870a3e721a8c3511ea90dce2ff8f5a83630ed40d84351811a0d447ad428f851e0dcc1668f5e86e70a3c1b98f4b082a120c00784231ed2126c13c8f60884702341e68f670df60ef406e8c530e3230da20ac28f1e9634dc6998373011a3d9416284151ece0c747b44415858a0f347b34413887221a21e4c0150b850a3e166828e87570ec40ff43a7853e126c85f428f87560dcc14783a7011a0f243018d431a7e3e2c11a82231f1a0f4624d83d0800b00148754411800a2c0a207c0051315038600280e0881700142694403800a2b7a073c00501cd0fde0029090855b0014156413f800a04fa1fac00516c90fce002868e87d300145d4402f800a00ba1ebc00516b10026002800887a30d7436443cd846a088a1e4c00f0c061c547b783bd1f1a0a7c1e3c3c103c7077c0f18be88783003c84b81dd18d50ef638f87731a06445a1ddc77f043e010a1d6cf6f12063e321c4c49709361c7c7ac428f851e0e2218ec41d00b60a8c84f86c922a245cc203849d093e116c2c2831c851f001414788a7074e256c04683ab0c060b3e0078d431a7e3e345f1805a851f07141c44223883a003c147849704460b3c378829918a50eae3018f7a874f180c7a842f7803a0bda0e3c005038d0e8e002910c8737003c0d7439183e608bc1c6c0330d6206521c5c41d00c50e263018f88870f2b8443b43858bfe3e221bac3e706810d46162835086e70dcc7c786031ed50dce30085ff1ec10db61f386c515250da638f86fb092e2c4c3224365882e0d6a1afc4c510390d76151805a86a742b4647435180523d5a16bc4970e3d03a607d91a701fd00e607f81f300710236074808d059b001464f420b85320b5a0f8c005076244320f5c005220902367a983531efa0d441b28f9303d63e540468ef519820b84108835f1c2902367c3808d09ae0b347b841eb9efa3e1c1b483651f260d4c007808d0d9a07ac107820b06ba1eac5d8849700e20b740d68c3b03e10da600781f31f0e07ae1a98cc11dea023457786cd0bda18741f38bbf092e01c404882af0ce20b740f581ac86cb0d4c046836503e60da47ca8f87042238542da829f1ee10da6002836506a617cc3668211041e082c8868669152631342f081ad00d61c1c322436586a6003c0468cc11dea0d847ca849b1f0e2efc1f3803286c319a4577435f8e6a0d4a1aec23521490d6e117819486b300cc1c6832283df00cc191838d03dd0d0e0c5809a85f7125c3628c4085af1304048426f800a1e7a126c81d098a29fc12683e707f646ec5618497189615f45ad424d903a168c275810f16aa31ec022828b043e12c211cc29922b5089624b82b50121080e1ce90fa83fb0fac126408d811a03a61f6835281bf00141da81a70bd102367a98f711f2203a424a81fd038a3e5414f8f8715a23df4007808d1dea00841a18f63025630aa046c005092212ac2b583b5001222cc087808d0b3a037c02241fd9c2a3e440748491092e0d447b88f911ea603a47c3891115a23e547be829f113203b20e2c005040503b61f580a881d30d4c1f68f531f220d440748ad11ef903a61ac83531ee23e442788ef51f0e008416b86b709da139c11c81d5098a003c0748025042246541128f95053e2dec1498be904de1f4c3ec9135054603b40e282fb03fa27243dc42258bda2bbc30e87e307f6089403840e9801e0edc1ac8f711f2213c477a8f87004208e4074884d1f2903a61a98f9109ce03a410582dd096e01c21a8c3511f0d0d661a9823918563dc470a800b06b23e5414f899317d10d667c885ed06b2009c7be423984720d4c15c908a847308e47be8ad11f2108e67a982b91ee20d4c1ac8f95053e3e1c6158e15002e003c11c435986a630ac1db8f871f2217fc7cb84e701d207cc1ac8299096e02421accc2b1c2a005c007909686a74a147c343518bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x31a1ddc60300060f5c19c80cf20560eec29a90211c7a0fc400a841d043a40ba1ddc003067240ac29a848320420fc420b841d205e17ac10e8669023a02d400f86451e421c0437d810f09860eea1f8d1852352125c818871f024b40bc1e6812487070f5c8244353a11e06f210ec5350e8e42a455c87c3087e105c0de41dd9cb2396c10083cd1cb906f66d88b7d032906d610e8b1e81e30f5c811408b870610e41f840038672000c06781b501160fd400784688117180c19c8003019e0fd40da800b001e000407883390006033c824860122ae0944724905108ce0a7c0ff87150116413491181bd0f8207741a9408b82ae001c3348193066e10fc04587c3045208b41178317228e2be421a4467a0a207fc003904f02ae1c5436691170d7a0ae48c78ca30fe10fc61f88d86836b06d4001833907ea033a0dac603036a3b0423383390006033c0da82ad1d9d119e19c8003019e03c40da83c1002a007c0f18299159e37bc0878e7487830f043a58747053220d43ff87a90fb2119a234c6031d81117602f87a8836b180c19c8003019e03c422e8251009e006c5ea927b1b1643543d8822f046a0c5c0da8c6b05720f247248f2d209a043c641881d111e1dc4655408ba13e1d84204808b0a56287a233c04f02ae11844388317092e0a5c89581dd082e1d4485241a1911e05f4230852b06fa12240d084971955017e15190bb225602a4243805f091111864388d3d111d017e2c185590a0a118402f445d81e2094400d927b1b1643543d883c1036b06d414881e481e30ce400180cf01e20fd422cc00f05f110ae38a888510d50f164388acf08724802168d1f5174221d20d2c71523ca1172078c60301e20b42092d02f005240ca078c60308560ce400180cf01e219a42f581d524de07fc38a82cd132e368c810824b0db210fc22b903109360f1420b8195045e069439e832b02490f16202909b0789115e2f586fb222e1dcc5aa85db0c8910ae162902c81e3180c07842fb88da11520d2c16d08ae21146d8871b16b903c619c902a818f38f481081192059000e3018003067203c40638ecd001600541da82bf036e07ac76840c781e2031c6f780f10006003c76081a517110afe5688ec0818f03c46f7800301e20ce45688eb51d9a3b040638e75003e1d1c0db87d91da21e3c11c8ed281e3180c21580f10006003c0058ad11c9106e638a81b9132d03c600182bf0856180c0078601018e2b4400d84591e5a41443e98169058e071489a904f01e21c5414f84c50d760bec248442b88560afa22ccad11e5a1e3c0e2904e857f180c15f800f00062b4481042bf80060b1416840c7884a2a2c15f83fb01822c42001c4590ed61164001800b018e180c00184590672003c76081191d99118e301904a88b31164001800b001e118c2338e4d04a20c9411687c1215a42bc1378e6888cf0ce4001845908c6003c23383b104a20c9411687c1215a42bc86f81fe88cf00040ea905316ee0c941d487f1045a3cbc15c87bd14fe43244db8ca888c7180c81684598c06116208cc7cd02322fe222ec71510d61ba42b7870888b31164001800f059a14d4810825108b70c9404990d3029a423c8bd44598006003c19c82cd2091101e5468e548757427c58d40038c06000a19dc5ff20750b3e29a9178851f11844294003851e000c767428f8006006c1288095205900be552802e80070cec0018ed1046a0a3c167433b80060ce476685eb06763b0421c8a8d07a637bc24b924886773b3429a8eb5064a0e9c3008ed31daa1c7c37d84c918a5000e001833a86cb4a9483b433b80360b4419290ce80070ce42f583ab000614d400d874b102e101c1b28d8a8007006c00187f50e8e1f64824902b08b20f9c0918c9b12fe41b419d906a88b3453c05482d720d5046624b811888af00cc1398a92885f180c816442d9f86015478140c980a2436c5e6851901922a7421787b2885749ec192870e823b0ff408e85dc884f17fc81443cf8a96137a1d6c1eb1c850e8614f83c8871300546f743859582070a1a5c42d22762a742f783a1079d0b468178235059f362c75a42bd8c024142147d22b1da109e63009072847312dc38f420f801e0e120f7c7a90f8604d20d2c4b50922137c27684e70a7a0f2c16881a4819f0b340678f7b059e3db40468f4f03de0a3c1078f81046a09e40058e1104723bc426b91951856098415c8e851692110418b812521c908e666082e102de043c91681f3049603a44a68239037909e67c08235216a3bc401087532126125c14c829f01223e0a107c1ef04f20a3a067c0cf041e07bc167828f04f20d2c00782bd08561d1c3a58bb1092e126c3ec87a9001e0e245e3829901222dac7cf438996d63dd215ec08d04f21c540078cc105c205bc10886bd049618446d1843f08ae385c15e84668697120c12e8715234247ec1308bc3132e1974308899d08a645dc60485530dce0d2c43542b3883a0aca13cc7150bd621143348c4d04b234c40d687030dd21f1c32340cf841e07bc147808d019e109c7ab40cf859e0e2414781ef041e120c22c8f59019e09e2197c16100d9083e7a881ef051e02341078f6f1f16107411a800f16d61c2c84f82b9080e049c5a4420f851e0b3c2418f5103de3dbc007820f1de60cbc743801923361d1c41a87ff10f21ea43ec83ad178e037437d8299189a1f1c0cc432f8c42) (ReplayFast.packedGroup 6 0x1394284825d132e1c544ce850d8e06279a272c129252e09848d08bc302a21434222d1fb132e1c5432e9195088a1844229917715b21fa428a84e50efd143628480cf09c2142406791a1057248f42ff90808a13095c130815100a62f0c04d8289075e2c2227cc01709a32e2c232c3df18c1107e00584f88783003c0058e4a82c7055c567816321f50eee14c8460839310745984129839204a212bc2610a110726130815104ae211433485eb0e3a1142094d1a104c205445e18257232a0fdc094825d23f6265c38a86110d7623ec56c87e90a2a17843bf4129a52e0f5c13091950252038c1e08fc504023f22094d29704c24654094801723420ae420f929704ae46841308151075e072429584651a820eea232c26102a248a4268441f8e86107c0674445888a4492094ce2102521192284c17f18c5141e69881ac8a0b105c412450395921f6227cc0170e8d13be2ff905e89d717fc82044e981ae15ac4a1404b89ca012c88b44e584ba095c69880710359138e84f823689c32b2411b44df8bfe41f226ec2e11e6d136e2fb823d0c91052e0a58ac502890eee1dd8f0489b33f5c0148fd289a7045c27588ba899f0c5c3f840ef89e205bc2558aa301dd13362ff8fcc89932be461c44b1802e1cec62e875b098a00e2257d1471ae6223a01cc2e100723302256c47901022cfa255c4f1092912a600e80171bcd12967f180291fcd1286655830b158d127e192853521990fe602883f8893b17fc7f04485802231b46358cb510ee2a5a235c1eb1d59072602981c908d512062a0886a86bf0ae41af447b857229fa16dc04d0ada15c48ef420985b608240d6415f82be0522109c213039d11ae1738185029511a6761800f1d31119e144894e88c73a840078eca88b33a4c0078eb2826f04dc6054435886a003c0068e1c886b3ed40058e3a82ef32440bb44079d22003c75243f187e2379c0078dec87e3002c0068e9487a338ac0068fe887930ab41e3cce1019d0f0692d8fcc82ef05dc7d343bd85562d4a1ddcf0d00523c220c4c1ad04b206221d0cab103a50a962fe82d283df107466641e3812e0b4a0eec23503dd07660278c6481cb0e54072404b891a012a07cc46f01f1068e13e81a2817711cc05d40038366000a09fc13f1bd600646ff413f8022004c73841258b9630fa063c535064a079c4468cbf1db1024e38b91168007000c063813f0125031e001809300a60014063411d8bfe391a063c0c7023a003c00583ba823b180c19c80030126031c09280530012003c8248157023a02d41c88365174610d4117904d005241440f187151e5a1fa4163911716920c5c0d2412588b2031e0498339018e076409282a508c6180c30083a120a2413c38a815703b90a961de86030126000c0ab836507920a9414c829f13e608bc11a8c51019a451c21a906e877b00541e0809283bb1b3488b86bd098a0ae456c82a6824b0eec0928603078e0a6414f86011cb6397462986fb03b907660ec82f88777180c72441d9818e076430180930006005402983c9054a0a6411783bb0bd6055c60681ff03be250a1ddc235205d087638a884483b3180c71e41258c063952063c60303b2031c0018093024a055c08e80b507220d9458c8435045e413410090510e2a078c79684f7058e445c5bd904e83c7014c0bf8b5b0ae6029a0ecc2f9024b180c09280c70006024c0918dc71b86055c08e80b507220d9458c8435045e41bc18e9071044609e2092c125018e000c0498603077602d41c88b19082e08bc10e810f0782007c0f181d91e720a7c3ff885f04023cec0848f3c8777024c0018157023a0e441b28434824b10bc09280c68723014c0ab91de824b180c001809300a6048c6ca8d9102ae047405a836500de10d4817812507a240c21b4c8fb0fd1031e30180c686cb014c2a48187028906d624b9142818f000c0498053067241248158157023a02d40378ba3082e08bc10e810f1e6a0b1c5bd8b790c0241ac14c906d0e2a314c0da80c70dfe09220a6c22f1631024e0018093029a04641eb800f08c5053616686030299087605a8cc70bb9077e33481de83c31d2c3ff90930722425a0efc71f0df6125c5f08644829b0534049904b0232000a0a6c14d03be0ce406780930006046430090730e2a0d9483883cd077a41ba0efc09303be000a0ecc7ab0e9a07620efc1192059053604983390006419c08cc3b507ed024e00183d70c06024a063c04d0326112c2298327086a48da049c339019e077c29a81190016003c06380031c920c9402680b50166053409780930f06078494c41df8232003c19c80030c060e0a08cc0c70672033c0ef821d06d20d9430181190776005472d43bb864a1d1c04a87d924950da613781de843b077c0638339019e180c19c826f20d625fc69c8015080e41a20efc60306d2031c19c80cf03be0874827836592fe0a7c0f1421da4560c9429a83a70c0241d483c86691b4621644cb41dfa4560c9429a860103be0d9483b84c50e2a1b348ac90b683bf0874334877d03be08bc37543698c06031c19c80cf24560da472a9069002a0a94334897f045e1df483543698672412419c80cf018e48ac8ee83251e6a47e4834866906d241ac24d90af0c6a1f6437882a3106e19121b4c669090603741b4877d068e1314884881c870b0a7c1c240c78672033c24183bb0006003c00580f10c06)) (q (ReplayFast.packedGroup 6 0x41d41a88e58820f419c83582c520d234e4041cc29019d00fe19c803f0bda020c621821103f2337c18b81310e3e1bec8fa86e9020e1e3436a861c826330ac15c91950496079c0678cdf062e0844621805d0262003c28786cd10d612048ea833522ed04c602e8cdf062e30ac15c91950496079c0678377188604c429487a90f861f645e38229053208bc8a3887104d315cc21e413183ba04c413441f9a32a30ac1bb85ed06720f1c0fc82618df619a484a842883f30174824800f18560ae48348cdf046a2dac18b8b79026342ec1dd4083807e0ce40418131019e0fd465381f904bb19a46aa8067043b190c3be41f98512077c72c801116021d0c3d487d921722f1c10e829916da0ebc23041df80521452098c511059a04c2041c5ed09063954005801116021f0c04183f520924a1c0ef9068810717b40678cf720d21bec33480dd0c8e017e6aa87c6807f0ce4041802500ba08446159195057200fc125805f03ce337c067831f0632072c0fc823186b21c5428682dc83f307e4007904f209a323c3eb922083f30754284904d20ea373424d829f16f62f745f4823110f21fac17e86848397465405f827b1631017e6df906b20920a7c647800f09362f743ec838510f2017c11a8ca1051647e4378877681070ce412e808307ea0a2428481cb0bd619a40fc829f173e08bc32386f104c200445ee923b1c9109863a3909710ee07cc34186c5064507e6144804f0906413c72d801103c21d0c14c90b910e22b3c2308521062e130c926908c83970a240ea904d20ea39646e68dcb09360a7c00881cb090a2e7c84b831f0632181411881f915d5022e02781570115020e19c825d019e0c9429a8083051213741d38261046d13767248351209d020e18e8083087221a424b84ee81073964005808284bb097483542d1a09641bc0078029046a0774839870b24261372106c2ad1cad066638f84970df62e7c5ee8777045e205c3ff82b905a22b340cc41898e2a3134286820d19b20622294d0bb24263ce49168189073e05742dc852b0912125c5ad4515846a07743858b01242639741708e028a1308d45cf8299053e21c46ea8dd1209e125c02c41318106003c826850f247a2a6c43e40838a6a0c9411b8787213e1d1c0988083081113be29a9259091113961948188893b371c6e1904b20e204b4837445d8bda00440ef43859b7636fc824906b053e126c1c290c7064a1172222c8710a422b3a1c1c0570766335a18ecd3919ee396c58087c2827f04fc79485451e3d0a26007800b1c9109866368e5a84bb056c72a42578aa22fd40a285a714e5087695381628413043c91682088393464416941c182fe050a0cbc1190059057e2a083af02bd055600781c081b30abc06c4151846a18c2025c71f206100b694b804b04c22f0c0f9802d1f7640b481a84eb059a14a481281c9207900b6130804b252e05540a89067005a1c5416685290cba412c837843f16e900b694b804b02a2419c0aa8bc303e6468415c907307ae0804825906f001e00b44f98be882a346841308151178611140cb41c1801639320cbc155178607cc8d082b900964a5c0cb81c1005a003c3b785ff21110726007823516ea10745a28a948383070411a85ff210d07060078bc303e61bac18b83250a5a033a0cbc3d709dd0556130804b252e3f447ec849d0e2a0b347e38845232a3f7c0e48e22825b34e418e40f1845e08fc12382dd0e15031e5e281dc811f003c11a8b6b0e162f141708f3e80974a5c047804b04c2031c016852901e240ac81883d7204204b40679129105e204450e8b1a81e300b41eb826101e204b40678db1232a10fc21a841b07c63182078d023207640e40fe8196805b09840a88bc323420e8c016800702aa095c04d828909ca16e2063c2610096023c7db85ff043a3f02025c08f252e09845e181f301e2012c7db902f040208d481983d7132e408432f800f083a2a52025c0f11786098402580c70382410c1668515204d07065e181f307ae09748fd8211086a332c09440c79f7a07047df87150cba0b34108843f1f6a038c24d921e80972f0c0f9826f00960704063825d840208d481490a5001e1eac15941c19f7a08047e0404b97864684130825d23f6265c38a899d00961bfc37340f197863ee48159037046a070481c80f103e61e041f582111c7d07067dc8235178607cc130826f204642943d4841f032f465471f41298e8e0772063c5ff2089023e94b8129018e1424067826123420ae40478a1d1119023e5e181f323420ae40678fcf064a0a5c3ec87d105461e84047906b053e07041c1408f84de037437d9049032e023c0cc45118a6a1c7c24b88070912105c417918710e91426063812d02ab09840a88bc3234209744cb871502a904b68d0826102a22f0c02982570a21031e0949297025a033c8d082b905160134063428b9f9e48f4834412d84c22f0c0a8850923f6265c38a828b0cba0ebc337861108a6120443586e922ee012c096452d84ae05f228cc1ad075e1262287d04d00524142094d2970252143c28c452984c2087228cc4e1019d0556336899d075e055228ac00f0581144e19483af05ba305a288c09b0512052c272c8450cd217ac36f864700d21912094c4e502524a5c130850f043a033c8d082b904c20c9414b87d9083e465455e402d81ba17cc37d808f0059143e5e191a104c2) (q (ReplayFast.packedGroup 6 0x215485781fb191d0326205805181920144166843480a3032402880cf1c1e0cf4741803f003a1d2c3ff80cf1eee08747b6828901da3dcc24b85ff166e0bc47bc4051819200fc02880df1bd604fc75b81291d7209bc7598b31083a06c475d412989f237aa06fc051038a00fc02880c9027e342c3ff826f037e04a406f820f05ae03b2107d023059e40920dfc2311c7d04fe19e8051819200fc028813f1d6e37ac00b84d11d721d2c3ff82cd1b3a3acc33382c51d7504fe02880c9007e0b340df813e83df11041f581ee837f342c6a3820f037e11043ff8817100608ac24782a0845711043e18817046a4884115917304960c5c2158426837f083c6a387c30f52342c42f87ff003a365c81c9023166203b40df81c8841f342c40b8e3f1c7611048b9824e827f03241668051007e342c41a88170ffe083c09480df01c211041309179080a14ac20b8669032a017e02f886a81c340e481a82892045037e81b82cf20790146064803f00a2037c6f583cf1d66005c3a587ff01da125c6ec40df80a2032401f80df04a604fc1d98d0b0ffe0b442f5840d0862065412380e124d90b4681380ed166e17fc24b82f120890a86162902684a704a401f413f827e093e1628e42841708bc105413f846a007484685ff062e391c2a5886a81bf0f3c028c0c9007e0d2c0288deb1d7a3ae46ce8eb3002e037a028c0c9069600fc09f90251c820fac81f8d9f003a0ecc6858d4717da1ffc42f87a90f86105c07681bf207a01442068b371b0e058433485eb01c219120dfc235174a488421081bf05ea0a8433f824f04a6357209fcd0b0ffe0b4409482ef00a21034218852b1a82105409f42efa04e0a2482142e787d6037a094c01d025104d611a813485a339141608e3a84c3110400e842707d61dec2754231859e3902107ce3f1c8a39048948e3a8217110458d40df9916453a064c03f0192002c10780df07e2042c6f882311bee07c42598df51be633dc56487c284630c9469c90af1bea1f642098ac9096a37ca085c3f10016042c6fa8d3904c237da107c0c9041e08761a580ce81bf0324005800f007e0ce419280df043a12cc1e08b07088214ac86684430bfe092c0b48e5302de04da10ec21d02aa13841e0421d83e2002c1188441043a17e419282350a0a43e2118c00b1cc2130411a85b30bfe0a640488e6481bf002c00780df0462394469c82c51c9d08c656880de826312d420940df864a002c00780df026205541e08e510a0642ba06fc0df0f7e08762708e6681bf188469c8cf70f7e39a43e184410755032601f823101be033c6f280c9067a3a32064c017053e31ac2ff82b901923a3a06fc231007e0ce410e80df2449087691280171be613846f840df8042005c6f180df04390afe2ff8ee2846300fc19c8231019d0a2e82b82cf20b90a2624d80ec84c313042fc90c48463351c11b42239cd20fac82e421d8bfe37e2106c41f1791082e2188194840732ac41d887081e303c44f440e9821e05bc17080e882f709243c5820282f30e9451490fa82c7043c173404b81e2065201fc03f1f6e00fc1669021001e0ce4815804b205a0b14211902e809700fc1669021067240ac0078179205e17ac0258c2b0cd2097465381cb01e205ec16e404ba042012c75a83392056003c71e801119023dbc0cc81e10532058a0ccc6691aaa17ac5b68ca708a105e66c88d95046a10740149033044640c424d90e706ba44aa025c4970936012a096c52b02f100fe19c803f025a06640e28fd083333f3c0cc85111ea2019e38f84970be619a4653806724ca16e420b852b21d106661378fd309b21c540cc8f5103bf054c6268d3104cd06667e184e3213904b601f812d1fa20b1401f812d1fa20ed474b83391f9e3f4c26c871508223c0c00c82cd1f8606dc07184250422056e1198ce518860f2a096c03f06723a5c0968f5102b606647e186691aaa077c38a89970a1a07e612c850683bf17ac3348fd509363f5c0e58e1f01c600446368cb5094e21dc352841705de1a020e5c21106b230aa0ccc05d0115056e01f8339025a3d447ea8fcf1fa613641668fc3093610740d4852b184221ac3788317065220ac38482990aea21c2096cfd51f9e04b40988fc324b244a2098c3b10bea4492096cfd51f9e3f4c8c48107859a3f0a01fc339007e041c76685ed025a3b4437d81eb038e001c760813103320a6434a86d70cd2355410e412d805208d476a83cd1d8201746f7800b04162e7a083c03f1da60ce47668d151a32041c76782c51da204b415f4107807e3b4c14f83391d9a041c067804f02622e7c11782351da219a40ca85eb0c8e105c21c86f11d82328424d83868263003c76083b119ad041e14f83251a7214d45e78ed1074e125c2098ec0807f0ce401f81070bda072c098805d18564654614904b06ee419c0ad826120dd056e01483cd20e504c60fc8131058a071c72b845d209504c62f681310bda0b4c0ad41cb8672033c1928cdf020e00fc19c81cb058a07ac06e800718460cb43e3839f0692253a0e5c5ed026209bc16982d082b7395c837800b03bd04c61699066820f00fc19c81070262033c0ad805d042230ac614849d039608c20adc339007e041c09880cf03f2056c162808b13e6395c825801103c1056e0fc81df1cb2056c83a41f980160832098c32519be0c9418e8131058a41c41a88e568263) (ReplayFast.packedGroup 6 0xfc01c802f0106033c00e874b011e024e3a587ff042230ac8ca8323071a0ddc1838642811f205c811810b2049022e1d981ea81070ecc038c1eb0055016e615821106460c1c0198ca7232a072c0f58cc10d6a001c0c98aab16ba16640a5405180560b14028802b007200bc01f805b003a351c3a587c30ffe08448ca8b7d0719018e220805680b700746a387a90fb22f6403184410bfe01c402d8441003a0a2c63480f1019d01c68328c692152105c29581b480c7351c3d487d917b2415c2ff905900b708441b04057803a1d2c0f691ce80a300ac01f86211a8e1ea43ec8bd90097025c073402b80ae012c01f801d005e0ce40289037088242a42958c29019e125426285ff005641140778f2680af012c01f83391a8e08dc041404b809600e4017803f0672015c812903d206a08d42208b6f22e5015e19c805b003a1d2c40b928700ae40da02dd02700a308d46a387c3214608a2025c03f007200bc19c804b00a200746a3874b0f521f6440b85ff17b238cc031829900b610748429087012e1b3469882111856465430c82770fc5016e0ee905a80a3414c83d808f09bd012e00e8d470e96012c5d8849700a1015e22081ed00c501463d487d9178e0a644388237019d012e00e85ff1a8e1f643d48bd90e96205c41a885d0f86012c2208063215214c40ee815120c603ac1088cc11e61012e82a90a3244100e602e802f80a200bc01c83f507e100e602882ad005e002c0078051007e04a40aa840b1c9600e422085ff1ca61c540cc8157009e04dc26b90e50a56223c0a281930e62211201cc03f025200bc007800b00a205542058e4b088217fc7298157009e1c5401c922907d20b8466081e90d7a076418882730f16054c0af89428073055c027813709ae4394295888f028a29cc61083290b8e168c0498708805f015c025803900a200fc1668eb3080237ac2ff8ebf0e2a016c75d850d005e07aa02dc01718bd015e01c804b06723ada025c051055a022c02b803f00e2110401c805101520fac6668417009617cc33492648097012c2ff90410332016a054c4010c42047438a850d075a00be3348193108a001c626802f1241022e0388057025200e4028803f080217fc81487150a1a19a40f58193108a35544908007005d01c602b86210072014403881c90a9a1032038c057025200fc01c805100e2022c0548339206a0cec62686fb0e3e1c54610849702a61ba43e58b2b1e460a740b740a9867a408a045c03f007204a402b80710116032481a903902e20664791408ba04640942ff902901163c7c10590b4811749f46a040719c7638fc1d983a31c820b04722405780a204a401c803f00ae30a4220801d00e2022c81383732079022e00e81ef204a17fc8148235216a3c7c6a08127211901c671d8e431c8210742ff80631c8e20343fa85bb0d92042424d8e4480af015c0e28057025200e401f801d067238fc8119037206a17fc81d8235216a3c8c2f686cd0f9630cc849405780a20ab402880390252015c038405ba08e05c47954057824600fc02b90391b2e366c811903706ba038202bc03f003a048c1d98bf517ee10fc20b805707d645443fb82a310020f942ff808b09ae367c6d0903f00b640f2045c08b208a1044793408ba48a454202bcbf5089a154402b90270bfe08d481490b5184205045394071867238fa01cc039026a022c028803f0252273403885ff01523b1477183cd0e2a3b7c0d8c66908ad02a600b8747027e019c054413f802e0fac3bd8b3107be14e2054c1dd1d8d01c66f98ded0bfe37e403383cd1be900e60458039139a014201cc1350116014401f813f081637c476b8ec30072125c2ff8edd012201c462682af04cd00e61f580170f9602a48dd8e770fee131426a875b00723b7209ac08b038a00fc04581b1026906fe12c81d8836306c4220801d0cee1d2c6a38c6921521ffc20b852b036a09bc0ee8e671bba376c82d83eb083203b425182f6836300742208c69082e42a429581b1036b47d443a8317108106c600e826f088231a43a581ed0bfe42a4298885f106a351c33b815101d606c4854853118d207746db90631e6212c414783db090d06c60ee8e4e81d7135c07591b511fa0bda0a8c72d0e5218b46dc4135807e022c028813f026a00743a587ff02a21c7c24b833d20a603b472f41518ffe2dcc829907b1cbe08d407681b5212504d66a387d9003a1d2c3ff8835026a17cc37d871f092e122493f852b23ea1dcc18b829505321a5428f8151184241640768e6482a3015c5c687de826b351c3e187a9003a1d2c3ff8151026a41547308b3101da105c24b8871228e0a643f7415190be19dc2a88bf7082e039c04b823502a231dc846413f84de022e04582ad00a1037e610857519c9022e01f8051019204fc06f81b1011608346f9408b81be06c4160820d053e37b45cf8235011637d20d8cdf71dc2005c3a585ff1dd21c541668ec905660fac772877b087e064a06fc1d51be23b6c76b80df059a3b0a09fc129007e04fc00e8441089e42a43a58817080a1ffc6a385ff036210640f682231bc2377c17b84a3015106c6854852b0f8641944358715062e08b4846824b046a2114830413f807e014406481291a8e1f643d48bd9003a1d2c3ff90571cc603b424b804f094221c2094c3f500a1037e1f5829f0512126c0b881fd1b5e1ffc3fd84c70fb6)))) (q (q (ReplayFast.packedGroup 6 0xb47d6408b832e00aa02bc219077900b6016802a805f00ac906808b005e015c7e8408f8b8e0492045c08b0056015c7d440678bea019a045c057011e0ce47e78fb701163d443008fd70e2a1b3488b86bd231e0ae4267817c811f015c0178fd51f6e0ce47e7825101163d441668fc30c023f5c38a808f0a5601444358c2104060c5c06191590fe1023e24d81a90912105c417843b228d022e128853508b501c6195888e80cf10dc25e83d280af00bc0158dc90056017c015860300ae019c220871505921b3488b80070d7a13148c790e5083614ac6528f4a80cf015c301802b067a3eaa02bc02f0056372401586031f4a180c01582cd00e211047d3805f0e2a1004017805702ee019c2f58669108a064c19b824b0db2127c7a582030986171c041c5d308a9019e7d8805f1f5e10741c591890352205c7a5852b0e9a01446108b4f095d00be568802b00ce0b140178fa91f863f4c128801b06723f3c7db81b7001a387c1568f51064a0ea43f88f03057213c440e402f80560b1403383b50106180c7d38faf1f4a3eac164841d0716017459888130a56153c70d8785215a3d2c1928789241600bc0b38efd091a22ca041c3b50a96376402e83f3184101c619c8faa80cf017c5d58fa880bf180c2d7405b83d606dc7e9403f801e078201cc59d033500ae015803900b6017c19c8fb9007e038c21282c50422310c7de8233064e00a40fa84ed1f8100fe01f802b00723a4c19c8fb900be016c00e82c5036e3ef202fc02b00720b347da405b807200ac19c8fb91f760b347da8e93007e016c07185ff1f82020c067820701d23bfa02dc0631f7500e601c83390792017a01cc05b01c600ac01f84a900be00e419c8e99036e0b1474e405f805600e474d805f06723a6401f8067011e3a82033c5ff007d017e015803906723a6402d803f0952038c6f3874b07d60acc2ff877b1d3a3a8421f8da480b700e401582cd1d2900e601c82ad00be00fc015803900b6019c1e380e280cf07141628071019e153c02e806680e3071416282d3003a1d2c3a188170f0a019c0d3805d0a5645bc9058f0480cf007408281b70bfe3f9202fc05b007e00ac01c81c5058a0b4c1668fc5088217fc7e681a71e020174295854f0812033c1ec881280bb1c5406f849280b72a4401cc02b059a0ce401c8fc71fb2016c0718c2b232a0ae412581e7019e020c7f0809300523f7a02dc03f00560b3419c80391fb211047e3801d00b617fc7f080711fbe1074634405b807e00ac16683391fb211047e3801d0e96205c1c58fdf0bd619a42ff91cf21523f8420b852b00be192201cc339007201740718c2b232a329c12f808b00b61c5467182dd0a261bbc374854906ae066c5af405b807e00ac19c803900ba038c045919504be092c615801d0152110466f831700b6019c2ff8fe502fa0e2c0b3875c80b700fc01580e300b612942ff8fe5111e107429581a881530ae47ee84d502ae0a9c08d8162811730ac15c803f0056033c0458ce3015209c2045c08b01531104446408b84e23f74087820909aa0584153405d807200fc01583390152033c0458c2b232a329c12f805d0e2a338c16e851300a21ba4295854906ae066c0a1800703fe0b046a087ce811700740318e21020a0fac3a5808b0ffe453c7ed40a9807200fc0158339003a01543a5883500ba1c5406380a919c6018c78240c78d9a445c35e84c505c221ec78240a9803a018c71082e71fb501760318104807300fc01582cd06723f142208039019e1334038808b00ba337c67183171e0221ac26b874481171c540ef40718e2a19a4422850d1aaa07e202ec02b1f96055c7e4805d101a204c40b85bb112a1d340388417228e08bc62a81a480e318ac318865f045e06fc4cb405d809e1024202852b082e01446108d870ba61c2201cc4410bfe3f3424f8207049605bc780402f864a04bc34b8294805700e4038802f0056017422c403980e200ac017803f0072003c0458c2919c23a12045c00f1d8a0ce423484e1019e020c2ff846280e300ac007802f007e01c401c808b076a10942ff902905921c5410882c502b5022e015800f00e200e4812802b001e01c401c802f007e0ce481185ff2052338c78f8207011501c60178339079201c40178339015206241e340a980e200bc049c25d039501c601f802f00560ce401c807101060f1a047c4e10117033c041c08307d101c6038800f0116416c100905e8117003c22085ff20c608d427080cf232a337c125831718261cf2038c00f20aa17fc82c807119c2033c041c157185634c4671808f099205f2038c1ff07d2033c69c8cb6805701c41da802b0072020c75983391d6e108c0f58eba810701c4614808280e3022c0178071005600fc1c180931856329c15f871519c60b7473c850d018e3b7a049cc2b194e024c38a8ce30a260b7437781530a560b046a08e7a8127024c2ff8edd00ce3b9c5ba83e1250d024e2ff82c11dd1023e19584e4811700ac017803f01063ae474183391d6e17fc75f8cbd19c639c2041c02f06720f1a038c02b007200bc01f8eb300e23b141c18ec30106019c02d40839d8e020c0638e7281073b1c5ca8aa680e33a1476284e106723b0a015c02b076a01c2028c32910d500ae017808300a200ac01f801d0072022c049801d0e96205c8118441081210142958417036a016a041c0510056) (ReplayFast.packedGroup 6 0x87c08d8d2e81870ed447f407f803e0ed43c888ff0762135c8288ed5001e484c39d87d9226a030a029c1a1076606540018053019e01fc590824b02aa0c945a08cc301d101fe0298195016a0ed400383b304c6064438e809b22ea1bbc16d855280a7065405a800700a60614131809a80a7065400181a502460ed405a8077034213ec00380250c86069c029814d04f60564124829b02ba03841aa81a908ea11dc4a1867711ca01fc4a5894507aa24fa0d3c195034e11b41c841a7832a069432181a703530ec400383b3073e0a6c070843c834f06540d28643024602d403b83b500a2068417483b1076600940d6825b05060a1c32b815702a2018415b86e10cee239403f8931125a075c49b41a5816a2c620d0c3b500a2001c0d081a5000600bc05a809b030a01061718715008106960d0819503470ed400380b51642026c0648721008106860ca81a3076a0144003871504b6098c0d683af05c605740208142829b02d41258fb71e060b1c5a0831703421f0c0a6822883430ed47e890bb03422c620d1c3b507620ecc06781550006180c2168fd0833b3fec8028af72019066605a800704d62c820cbc305060634ba090c0b5000e0d140b7819d024206b20b7c30b061234ba077c34f026d0326003837706f2026a063d0f91f56448c7fc4061874a0ec400383b302920324557856d08da190c21e40518bc608140164001859a3a940008eab00c203bc75380510582031c006926b1bd101860288ea70bfe029c75840519d5a0144030802f059a3a9419c8ea9079a2f7a030cea7059a3a9419c8ea9083a2cc494f8de880a33ab403080011d560b3475283391d5210740779189103e3a9c2ff8e810a563ac40b78b311bd201444358217065604ba0b7c0011d560b3475280ef1d4e031c1604061859a17b42f8806081870b1c149829705320c5c06140ef82de06547574001832a066456b802b1d4e00041668d5080032b5c015819503323a9c0108e6f000203bc754400195ae00ac0ca81991d4e00847378001076a065c15d841d08d5065e0ca8ad70056065a077c0ef161906660b7819503322b447524199832a06645488ea8833306541da81eb1d5a0edc0db819515ae031a0cbcb0d1d4d065602b8003005d004600b801083270a14633418986160c3c0e84171860248120b7c3ed005504e601080191d4d029e38a81b0809b02d4026817f167e04e4053844b013f0b6c397405380a6027a008c0111d4d054e007815282c717fc7fa415f83fe17ec02e415b803a2afa030c0611d49006600e80191e25055600180570c063eda0a9c3f7005d016e00a83b500ae016a0a8cb2121320e44438844b04d1052e02b805e8283368c33783ca82770ddc61d4139809e02d42298332826f0134688413586e204be0d68607042504ae0698b612119049e14c812a81df152c25540e382720bac94e40c382fa2b3c0b38dce815f0ac412081d280af17c41698056815314ac255405780ae030c217405781de030c3008603206617c407387152056015c08e88450326092c054843f01c61bba02bc0570be240bc0578125206202a48c48997024e3dba094c1ad075e04060c2817c81df030c16682f881ab181c0e740cd8202130a061c0570be2030c03c8ce7056a03bc06686fb0e3e08f441884bb097e2d2c30881eb24ca001c0348ae9013d033607780c30c0603543008ce7067a02bc10d906d20ee397400a800d1c5a125c06640d5859a030c057833d0c0604ec82440cd856a17c406682c9000e339c10d807900ae0b5434c80d701aa1bfc139806521e20436131834281df0b3406180af19ce086c03c822f0c060af43008ed51cba00346c540af99ce085415a80570be2024436684bb22ee09dc38a81ad0d7a0b7c05792070c7d03ae0dc8454818717c407380c3023a180c0758279059a180c061811d01d60af4300811d00ae17c4836907920ee0c8424d881f1f1e14ac0298129087e0434131825b015203ba094c41d0be245cc90f880d001a1fd472e83bf04360dd2086c6590cba19c438e851881df12640d640eb80ae17c438a8125062e03bc05489970ce20ebc09440c38672180c0618ecf20ce094430090730e2a04bc0c98845087e02a443580e38a562c541ad873c8187015c2f882cd03aa0434075824b015204d46e0871d06fa0ddc5528137154a0b3434e81ff10d6436c35e86e90a562c5426280f9240e030c0ca848b006629fc117882d105e07cc5a680e30f5a423c28581e50522089a086c603059a04bc15e860100ae17c483690791daa41dc190849b0036207c7c78e2d0a560034447810d1cb904de36e83231526086c23783fe826b17c411e8aad04c904be02b85f10e2a049407780a9132e06e432e867108aa0ebc2cf910921b5047602b85f1023a1c7411e81cf03a608545584129a2121af430890b281d719a442280eb1b621c7422a846d09b5049e33883ae823b047442241258e2a35d40d281d28153015c2f883710152068c56981ce823b015c2f8826304b608f41d0410d8656181c09c410b8b321bba084c04d086627ba082c23b0c0e0ebc0c0817c81e310e417940ef87260ac4054402399560434438401f8046007c94840eb9b62169442240e38036038a074c2c71e19038e011838880bf0754300805f1fad03861ce815e81bf175c25640c9809a477a063c02b080d02a602b838e8127)) (q (ReplayFast.packedGroup 6 0x404c26b80431a8e1f6404882991fda05d402a82950a562fac0464043801e00347d5929f1c610106000800702b6003c6b18faa807b45fc01dc01d00730004018c00707ed00260038008804b052401c8142800f178c02082170766010c0228025000e132c1be865d0b4e0122003c04100ae0ed402880250002010c01881bb09f601141ee83b10bc6001c4bd8169009a2924042807d13a623640238377140a036c48c803d007628bc0e881cf019601940348a55028628f41dc8f5e809b010401283b3009a11545ae80c11609013601283b5008600c427d80510082015c0dd897b000201141ee85e30b321694377804706de274c502807b01b6236448c803d0076339c1a04025808a098c05a8045019201dc02183b500a2010402b8031037613ec012808113a500c60228043000e00c405a804d013606140d1404d8062098c0224031808a0ed4021804d008e0dfc09d83770d862b6c60480310ddd01360228723076a014402183b30cba195c238845511f6027c361404986621152022c5e3009a0102021c5e3008201340218049008a06040c7837d070202ac8e3865c808b010c1da805300c2011453f839305521972030c0430092471c4594045808601241d9804502060ddc1bd836f0cba195c238810b08a901160218061022e145c0224061876a2ca427a85970dde011c47d4049816a062c06481030246146c07d4043800e010c05a810d0082178c303812f01de074a021c0410bc6010c024804d84360352024c3b305be1c8c361865d0cae23ec224404380820ed402885e30db204bc1be8042808f178c02083b500a21b6409a404385be29fa020c3b500a2011c02080770086197432a828104ca46fc1be8a7f008e010c02483b500a2010403b865d0caa0a048df86c304ca0df405e8371240e21aa021c71500910106024804d076a014400087150082011c00380b5013a195403080f3008501860238655016a012458b86bc8083011c84c8263000e02d404e8049076a014406180408093011c02683b500a200940248077016a426403084fb05d206ec5248a0511b2117c0568763227a20840368a6d0c9e02c4532406d8b220d9c38985ff088d01860a6804880a70dec0298103022e2ca2029c38106f603ea024c06100a6011c087806d0cb219c4024838106f629fa024c10f076a014403f804907fa2ca407f88b305ca0c0456791ac80ff0ed4028821f00fe06b417f8b2880870114309804280db0ed4028837f04ca02fc0e6406180a601341da80510002011c27d81bb099629244bd808500fa274c46c837f017e0992029c04d076a014400080470766197432a8281237e09941b8837d02fa29fc06781ab09f606ec0b4897a808f01840298047021e01b2023c05300c2011c0038099016a026c0c587150cae031c07a85331a5e184435e40c7816a195c58b86ba8133014c0308047013202ac8c688b28157043c07b4099876613cc07c845508e62c42029c0530766018402383b500a202640d18aa5013e0da486d409f87660b8c1bd836f0cae11c422a859910d502661d98061019e011c02683b500a2009427d82e90376274c04c8077016a020204cc3b5037613ec0d5800102d205ac4bd4053876601840678047009a0ed40288395073a0cb404c81ab164200048838169013e13ec029409f876621ac2cc80ea8133018408a813700db24a407491c701ed01860238061017601b2040c3b509f606ec46c8a0504da02ac1b182550ec5018602380070102026c0c28b1900c2190c08d816f159d01860408391082e2c641178157008e001c04d818518ce10fc02683b500a20ec41d9815105320e643c58c7d00c20f9c18b80c68103011c00383b302ae01b4037918d05f501b60ab83b302ba166403680c1121501b6003806f01362c52023c43f076a01441d883b30496194404c804700ee02d4229844b04b6098c0368157072205f40ae809f087a048404081db128501b602683b500a20ec400383b3019e01b40b2818d01ba1f1c197832c831b024c24f8fa482cb0ed402883b3201a3fb402a8325168211ec0d540dd87660ec41da805100da03747f7832511962884865841d223103761d983b1076a01440368b1b102642e48948b1b102e1d3424f92211fe603747f8406d9ff63fe424f8fe8808f0ed40288099087e01b413280bf008d01b602683b500a20004017824b07620ecc1bb837114fe05f40d580cf0ebe06740078ff9040e3fda023c3b3154a0ed40288653000e09940b6827d163201b402383fb04ea1d3c3774099800e0ecc1be80bb0132169c0b686fd08a9027e2e8809e82bb001c652413785b21b4c5e64053837625ea026c155026e05740ca805309a6013209bc15d032a014c09b87c90a46335209bc05302ba059416f82b90766033c0ca832516922d04117824b167a04dc84c8199037215ec494832682cb05740ca8053021e34bc2ee87150c2a1af20aec195029a014a091c3b5000e0274081859f09e903a605a83b500a234bc2ee8123238a03fc07480c905c9048e003818d0245053605a83b500a2001c0878d2f0bba01fc28b893b09ea048e494809c81d3045418180fe80ff207494488b280a7014c03f819501870ed406181970d7e33b427b819f02c9030e18883131a5d01fe3008791076a014417484fb00a60ec41d980c30c0640cc7eb9051058e015450280cf00fe) (q (ReplayFast.packedGroup 6 0x175c539852b0dc6154401e90a1082e01bc005847f08fa03041248645163a35bc2f984c2800b008c008802f055a00b40ab804f00a200fc0b3818300820e7c1ce834710de00e4110888f088a2ef4295832707d20ce42f18195007a000400282430882102440790c901120294037847700d6186a020c05100460044156802d02ae013c020813300a60e94088830d055e092465583f5177a130c2eb851d0096361a029c2ad004600b4020803f002205b40ab82b7035a12e4005828703061a7c09e84550cb1010601f818300a20ab4011802d002205b40ab804f10e22b3c2228bbd008100fe1568023005a00440b68157009e05f40a283470a82152401f8acf088a01060888327035a002c143813c807f013c0ab81450a820ab401f811106020abc65583f5019900fe00882ad004600b40be8347032a013c0ab81450aa200f42958317035a0a140594011809e01041a6801102fe05c40d68159032500461fa804f02ae00440a28541055a010401f80310bae02e46b7806f098611b41578159014100fe027815700220514018854106ca15441568023005a0104099834d007e0c9a008c2ad004600b4018804102660d340ab818700b217442e9804d0022002c1f781ad07fe0fa4186805280b3061c156804102ae013c02c8011064e042405c84c300de0abc236847702b2196202cc40b055a008c0168031008204cc1a685d7007f00fc32181db061a080c28e8054806f00dc3ac404b8c76187a01fc0230f160fd401f40418062008c0ab8acf0082012c87d87b5074a0e7412485f301b1012e4388041097e11145678157009e07040bf8111028a0ebc1b2800b01be0c9a020c04b02fe0102025c03100460ab40ab804b00b201341e2405987ea013c0ab806f01722b3c01887b510e2440422283ff00ab014c1f4402382ae013c02a8023028a061402c860705562b3c0fb818880b3008c447815700aa013c0a28185006205fc19483d7055a451c5578079009a06b41558046804715242a0805d228e015401180b700b20c9c22282ab075e0404303405d80aa008c05b8059081615b48798069015e468c094402380b2102c02a803102ae013c5d1806f048a15b4011843c80b3015401882ad02ae013c2e985d7021202e403780df08da35bc02c84c3159e4404673405982ae2e8c02a804f0556181c0c280e50141015602883f502ae013c02a80590ba2175c6c3805d14e6154421e8245028e119c58c405980aa016402ec05d020a2c64024926122ae073a02ec11105562b3a02cc3f5055a055c0278d6f14e615ac26182b519ce2b3c18790fa80ab0fd41568157009e171c2e48549028a060c2d38d6f17ea130c931808e8047013c0ab805507de0c9c655811300450156219806f08fa0daa029c5e30c3901362e885731add012e0bc817a80932c6423c9146808f21c49008ace807f10f40054011833600c46b7400b82ae013c0378285228d00160048247200e058406b849722b614846bd8d7f1c5e002c0028017098212fc25b8ff7200a004420180590079004671780111c5a129c2de803d082e04b2002d15b1fd608bc0b080d70a420e7c33b91651ec20ab40708005098500e60b08b5b10de035a01ac157009e2aec171830506022b3a00bd0090072405c01a8fff008e00fc80d804900c6000400b811d1f61012601a8fff002e3ec4006926b1c6d00fe7f98047006a3ffc00b8fb10c4210745988e370be2086c8598317024a00fa023c0171f6217c4022c0e7007900e616980170be23ec201ac0351ed20ec400b8b0f1f6100d600b8fb1007200d401e4039802e3ec42fe8039202e31d45b18ff28073005c1528fb0802f0b347ff8045007238dc0058047007a4024310801707d62cc43a38097082e1f0c16981bd202e10fc3bd4039808a00e40078a8d1ffd00e601c803d008f0114310804a80730114310803903c6405a01cc0450072071c7ff4039a012018c01c4045a0120ce47f980451ed200f480d823519e21f0c3a68ac9202e2b441cd8ffe808b17fc80f803d2036010c16690171ffe003c20e8063166200040188e368087153c02e404187ee055c274815c807f17fc80f403d807e403401e8ad11ff100f6020803d009100fe01f82cd1ff101060208faa807f01047d5803d007e400a020d0dd1ff20104808929f0366011c801404183660104022900c808319dc0219002807b3fb4029900d200600f40208f14807b0134007803d0e9617fc5d89013092e0934093809080a7400c0e2804c8093400c024804c80a3001c1f4404d809a404400782c1201a08d4162900e809b3fb4808829f2022003c0e187a90f4e0a8c42a804d0bd60b4c806849b229e0db4342404d801e070c2ff90130f4a213c3d188010f524044807804d092e126c806849122d6124c26284e71e2a008402883b907ca10fc0a04051a01a18bc32f8da30796112c6a38000809b003c0e185ff20261e9c42a87a5211e404434386f10e2a31543744049807e0714806403fa2fe38c400680470bfe404c160874b20221ffc01f80ec808f3eac023804500864032023c0490ffe011a024ce31001a45fc3a540479c6217fc80983eb001a08941e1404595ae3eaa021c043202101060188040807f125c0488299007e424c11a900e80870b04007800d1f5638c40038d628083400c000804300821f2c71840438936404424b801d0bfe) (ReplayFast.packedGroup 6 0x1600041f6802c8003000400380030c06015c0a580091faa46940738fcf0d9a0b347e180a722ee3f4c262841d114200147a8400980ae00bc30182cd1f86126c19c8fcf000a00c47a88e1f0a6a00540b9400380060002003c00b0002180c00180388003002c00482cd0002001c7f480051ff63d7c2f88012800f002c00080090bfe0b340068ff51fde17c400b83d1000e07fa006c00b0002002400680051eca00442f8832501c632e4095400d800200242ff800d003200f401f8063002e003a00cc31b0001005e1608017056a024424b8b24801b00042f8800d001200146b183b3000e00f47068ac916c5004e5b18ac9008900060058009059a00040028fef1fd2006402680490582010401e40018672002c01e8009059a0014067801302ee012c02680011ff61104103853521ca22341af8f108027002c0248093002245743a58095045e08d440b824b00ea4052008c00b0076363a004c2cd1fee00240028f61064a00447d483390025004619c800b000a3d84802803d0022009400b90070bf600cc5b140138016401401e8005004a3d848038535250100460058ff7008e4012007c0130001002e08c81950022006c0058a91003e06cc00280cf001e0ed416480171a72058a00dc01f00162a440d9800f007a00a480540118036003e00582c5002204640009007003a2a4401e801f15a23ff4007844100423fc2008c00b038a005c548803d0232000400f8023001e10740d782bb0022466c0a740239522007c0d9803715a2007c00580348043004405490a8803f046456b802e8037002c162801f200d00660aa8f5c802700c471c401180220fb400883b507ee00aa008c3390042013c0088fa9007a004c00c87470036401c0028f61036e3fdc2fe8b628037008c27f82991d3d00661da80188027008402780111f520ed4002911d0042013c7b08325200e00447d4803d004e0ed421282a51fee003420e8e2f0062000418a81690f1214ac24a80fd02be402c17484fd0596172c21e8c1e8023013c01083b50366004c0a98ff7096600440028017200e34e47b04013809e008401380131c5e00c400d87470fb2071400b8cd1215e25fc80583171ec2153c4354013809e00f4010802700260b2c8058027009e33143e18021058a401c67b81c500863d82009c0130e961ffc40b8cc50fb2323c00b84b31fee2edc11c9006809f000c02b8021076a013c0a98106809f015c010802f0062387c7e7805b020d00863018027038a2b5c5688017076a00847d381eb1ffa34e401b4021807a013c010804d8096003c0174021802e0084069829f0099013e1928036809b0ed40f58faf0e9606bc5688fa6806f0014067402795ae0134301802701160ed401b804f00330fdc00c404f8586071400b897f000a3bb2013c04f009a022c30180271e21013e045804f0bde3c42027c603009b013456b808a809b3c4c02b80031e05007e2ff901c8033006400f8000809700c40bb40498a6a012420d83e102e901261f18464808f008c01e9189004a401a020c33d002d006e00f81388033006c00c403f801a04fa01ccfd100ae401201bc08b1df900d669c8fe88067427c85d909d18e63fda012c0051ec200cc0f5871f0766125c01e853522a6201c4178417004900ce0088ff7002e126c19c803d100e105c0088ff7002e0ce401e85350936454c41780259022102421f8352802303c47d48131200a07c400b8011004700147b040118826125c1fc803d23663faa005c3ed011500260aa8fea800b008c156802d000a01248a3800b0ada15241938445001200c40ab8aaf17ae15441fa843d002201cc28f928e80230ab4011802d000a01248a3800b0ada1524193815700122abc0188cab0a4a149c4b5805480130fd400291470046002c2a880490ada15241938445009e10f40ed8a2900120762005c04f02ae051400883f5001500460028049228e2c644388acf088a15cc0288327030e060c06283a521e1002e0278157028a001458c800b0022021c13f828d07d202ec32c4011911e0cac194804f02ae05140028049228e2c640118573002206b415b828d09761df4193843d0b4e2fd2008c005228e15cc15683a5055e076426180070b92103a005c00b111e0cac194804f02ae05140028049228e0ab4011802d00620d94557817f009a0fa419381ad010e1db428080d10a3a0bb408f8309151e06ec53089b51296266c48c8a2f0aba0cfc01b400b809e055c0a280050092451c1568023005a0654001803106ca2abc0bf804d064e021c01a8a8f00bd00160028071004600141c983970492002c2ce85990b3605f41b880110c76196a008c005001616740be83710b32172c0278157014600e2005c00502ae013c00585d10ba615ac2b6887101ca00440288157009e35bc5968d868023008c0028393072e092400580670ba617442058395055a00b4041803107fe0884019400b804600141c9839704920cac0be838107ea46e41ca839300460ab415b8046800b055c0278011000a095c1fa800502ae013c00882ad004600b41178025062e065401f8417007a42842958a730b92171c0a285a9001610f411f87730986021a01fc00b0022055c027803980a2361a005c011055a008c0168157009e00140128347032a0c5c11785d30b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37761 : (runProg 6 (evenMask 217) (s37761,get4 s37761 0) p37761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h99 h116 h119 h121 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s37761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7595,(R u1 Z3 1)⟩,⟨Z1016,Z4486,Z1016,Z1016⟩,⟨Z1871,Z5205,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6769,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z317,Z3859,Z7810,Z317⟩,⟨(R u96 Z1236 96),Z4726,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2079,Z5367,Z2079,Z2079⟩,⟨(R (R Z2967 u50 50) u57 57),Z7069,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4074,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z4942,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R u125 Z3192 125),Z7310,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z762,Z4238,Z762,Z762⟩,⟨(R u96 Z1608 96),Z5057,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R Z6416 u99 99),Z2401,Z2401⟩,⟨Z3443,Z7448,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R (R Z7688 u89 89) u99 99),(R u1 Z103 1)⟩,⟨Z1036,Z4540,Z1036,Z1036⟩,⟨Z1936,Z5253,Z1936,Z1936⟩,⟨Z2734,Z6798,Z2734,Z2734⟩⟩,⟨⟨(R Z351 u67 67),Z3881,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1325,Z4769,Z1325,Z1325⟩,⟨(R Z2158 u10 10),Z5466,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3005,Z7093,Z3005,Z3005⟩⟩,⟨⟨Z616,Z4114,Z616,Z616⟩,⟨Z1478,Z4969,Z1478,Z1478⟩,⟨(R u112 Z2281 112),Z6237,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3254 119),(R (R Z7344 u89 89) u99 99),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4302,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5075,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R Z6507 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,Z7481,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z187,Z3735,(R Z7716 u89 89),Z187⟩,⟨(R u70 Z1138 70),Z4610,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1990,Z5275,Z1990,Z1990⟩,⟨Z2779,(R Z6832 u89 89),Z2779,Z2779⟩⟩,⟨⟨(R u70 Z392 70),Z3994,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1370,Z4860,Z1370,Z1370⟩,⟨(R u74 Z2182 74),Z5611,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3050 u115 115),(R Z7128 u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z660,Z4154,Z660,Z660⟩,⟨(R u32 Z1534 32),Z4994,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2331 125),(R Z6314 u99 99),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3322,Z7374,Z3322,Z3322⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4370,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5127,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R Z6572 u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3522,(R Z7520 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3823,Z7760,(R u70 Z282 70)⟩,⟨(R u119 Z1193 119),Z4676,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2041 48),Z5344,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2861 u52 52) u55 55),Z6858,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,⟨Z1406,Z4926,Z1406,Z1406⟩,⟨Z2211,Z5744,Z2211,Z2211⟩,⟨(R u125 Z3135 125),Z7155,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4198,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1576 32),Z5018,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z6362,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3388,(R Z7414 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u51 Z954 51),Z4430,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u51 Z1784 51),Z5173,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2487 112),Z6643,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3579,Z7550,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3658,(R Z7602 u99 99),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1021,Z4498,Z1021,Z1021⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5224,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2667 116),Z6777,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R Z322 u5 5),Z3863,Z7830,(R Z322 u5 5)⟩,⟨(R u96 Z1244 96),Z4736,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5375,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7074,Z2984,Z2984⟩⟩,⟨⟨(R Z588 u10 10),Z4082,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1450 96),Z4946,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6109,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3210,Z7315,Z3210,Z3210⟩⟩,⟨⟨Z766,Z4258,Z766,Z766⟩,⟨(R u32 Z1632 32),Z5062,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),Z6422,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3449,(R Z7454 u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z151,Z3688,(R Z7695 u89 89),Z151⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4556,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1954 70),Z5262,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2754,Z6804,Z2754,Z2754⟩⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,⟨(R Z1333 u10 10),Z4774,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2165,Z5537,Z2165,Z2165⟩,⟨(R u51 Z3016 51),Z7099,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,⟨(R u125 Z1502 125),Z4973,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2292,Z6285,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7350 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4322,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5080,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R Z6526 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R Z7492 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3758,(R Z7733 u99 99),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1143 u85 85),Z4628,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u119 Z2006 119),Z5289,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2783 u117 117),(R Z6839 u99 99),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R u74 Z498 74),Z4006,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1375,Z4907,Z1375,Z1375⟩,⟨Z2192,Z5665,Z2192,Z2192⟩,⟨(R Z3077 u52 52),Z7134,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z669 u73 73),Z4166,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1548 96),Z4999,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 Z2337 125),Z6321,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3326,Z7395,Z3326,Z3326⟩⟩,⟨⟨Z924,Z4384,Z924,Z924⟩,⟨Z1752,Z5139,Z1752,Z1752⟩,⟨(R u112 Z2473 112),(R Z6576 u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3530,Z7526,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3829,(R Z7771 u99 99),(R u70 Z289 70)⟩,⟨(R u32 Z1203 32),Z4686,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z5349,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6866,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R Z533 u9 9),Z4050,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R Z1410 u89 89),Z4930,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2219,Z5771,Z2219,Z2219⟩,⟨(R u125 (R (R Z3153 u117 117) u121 121) 125),Z7170,(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩⟩,⟨⟨Z735,Z4210,Z735,Z735⟩,⟨(R u32 Z1580 32),Z5029,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R Z6367 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,Z7420,Z3397,Z3397⟩⟩,⟨⟨(R Z983 u67 67),Z4438,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1820,Z5185,Z1820,Z1820⟩,⟨(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121),Z6735,(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121),(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121)⟩,⟨Z3615,(R Z7578 u89 89),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3665,Z7609,(R u1 Z89 1)⟩,⟨(R u116 Z1025 116),Z4514,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1920 u117 117),Z5236,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2672 116),Z6783,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨Z1255,Z4753,Z1255,Z1255⟩,⟨(R (R Z2133 u73 73) u121 121),Z5380,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2990,Z7082,Z2990,Z2990⟩⟩,⟨⟨(R u74 Z594 74),Z4090,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1457 96),Z4951,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z6118,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3235 u55 55) u61 61),Z7322,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z770,Z4274,Z770,Z770⟩,⟨(R u32 Z1642 32),Z5066,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R (R Z6497 u89 89) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,Z7461,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3703,(R (R Z7702 u89 89) u99 99),Z158⟩,⟨(R u21 Z1096 21),Z4574,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u70 Z1960 70),Z5266,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6810,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z3978,Z378,Z378⟩,⟨(R u74 Z1350 74),Z4779,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2169 74),Z5545,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3022 u57 57),Z7105,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4136,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z4978,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,Z6296,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7357,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4338,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5091,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),(R Z6536 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3505,Z7498,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3762,(R Z7739 u99 99),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u21 Z1160 21),Z4646,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 Z2019 119),Z5304,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2823 119),Z6845,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4018,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1380,Z4913,Z1380,Z1380⟩,⟨Z2201,Z5710,Z2201,Z2201⟩,⟨(R u116 Z3086 116),(R Z7140 u99 99),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4174,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u96 Z1558 96),Z5004,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2341 125),Z6342,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3333,(R Z7402 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z933 u66 66),Z4398,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1762 u66 66),Z5145,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2477 112),(R Z6589 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3553,(R Z7532 u99 99),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3842,(R Z7779 u99 99),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u32 Z1215 32),Z4698,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z5356,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7057 u89 89),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4058,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1419 32),Z4934,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z5883,Z2231,Z2231⟩,⟨Z3158,Z7297,Z3158,Z3158⟩⟩,⟨⟨Z740,Z4218,Z740,Z740⟩,⟨(R u96 Z1600 96),Z5034,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),Z6373,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3425,(R Z7436 u89 89),Z3425,Z3425⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4458,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1856 116),Z5195,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6740,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3619,(R Z7583 u89 89),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3674,Z7616,(R u1 Z99 1)⟩,⟨(R u116 Z1030 116),Z4530,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1925,Z5242,Z1925,Z1925⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6791,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z346,Z3877,Z346,Z346⟩,⟨Z1307,Z4762,Z1307,Z1307⟩,⟨Z2141,Z5405,Z2141,Z2141⟩,⟨(R Z2996 u121 121),Z7087,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z601,Z4100,Z601,Z601⟩,⟨(R u21 Z1471 21),Z4960,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2274 112),(R Z6135 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 Z3250 125),Z7327,(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z774,Z4290,Z774,Z774⟩,⟨(R u96 Z1646 96),Z5070,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R Z6502 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,Z7469,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z165,Z3710,(R Z7709 u89 89),Z165⟩,⟨(R Z1121 u6 6),Z4592,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u70 Z1969 70),Z5270,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2775,Z6816,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z383 70),Z3986,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1360,Z4808,Z1360,Z1360⟩,⟨(R u74 Z2177 74),Z5588,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3044,(R Z7121 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z652,Z4146,Z652,Z652⟩,⟨(R u32 Z1530 32),Z4985,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u61 61),(R Z6306 u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3318,(R Z7365 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z897,Z4354,Z897,Z897⟩,⟨Z1723,Z5105,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z6551,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3514,(R Z7514 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3810,Z7746,(R u70 Z275 70)⟩,⟨(R u119 Z1181 119),Z4662,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2032 48),Z5328,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6851 u99 99),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,⟨Z1396,Z4922,Z1396,Z1396⟩,⟨Z2205,Z5720,Z2205,Z2205⟩,⟨Z3094,Z7147,Z3094,Z3094⟩⟩,⟨⟨(R u74 Z703 74),Z4190,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1572,Z5014,Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z6352,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z7408,Z3341,Z3341⟩⟩,⟨⟨Z942,Z4414,Z942,Z942⟩,⟨Z1772,Z5152,Z1772,Z1772⟩,⟨(R u112 Z2482 112),Z6612,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,Z7539,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z305,Z3849,(R Z7794 u99 99),Z305⟩,⟨(R u32 Z1221 32),Z4714,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z5362,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z7061,Z2958,Z2958⟩⟩,⟨⟨Z557,Z4066,Z557,Z557⟩,⟨(R u32 Z1426 32),Z4938,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨Z3184,Z7302,Z3184,Z3184⟩⟩,⟨⟨Z747,Z4230,Z747,Z747⟩,⟨(R u96 Z1604 96),Z5044,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z6412,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,(R Z7442 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z1003,Z4470,Z1003,Z1003⟩,⟨(R u116 Z1860 116),Z5199,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2556 113),Z6746,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,Z7589,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3651,(R Z7597 u99 99),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1017,Z4490,Z1017,Z1017⟩,⟨Z1873,Z5211,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6770 u99 99),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z318,Z3860,Z7815,Z318⟩,⟨(R u96 Z1238 96),Z4730,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z5368,Z2083,Z2083⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7071 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4076,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z4943,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6000,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3193 125),(R Z7311 u99 99),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z763,Z4242,Z763,Z763⟩,⟨(R u32 Z1628 32),Z5058,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z6417,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7450,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R Z7689 u89 89),(R u1 Z104 1)⟩,⟨(R u21 Z1044 21),Z4542,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1948 u6 6),Z5258,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2748,Z6799,Z2748,Z2748⟩⟩,⟨⟨(R Z352 u67 67),Z3882,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1328 u10 10),Z4770,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2159 u10 10),Z5467,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3006,(R Z7096 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,⟨(R u21 Z1480 21),Z4970,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2285 112),Z6254,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3255 119),(R Z7345 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4306,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5076,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z6515 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,Z7486,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3737,(R Z7724 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1139,Z4614,Z1139,Z1139⟩,⟨(R Z1998 u55 55),Z5280,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2780,(R Z6834 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u70 Z395 70),Z3998,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1372,Z4904,Z1372,Z1372⟩,⟨Z2183,Z5612,Z2183,Z2183⟩,⟨(R (R Z3051 u115 115) u121 121),Z7129,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z665 u73 73),Z4158,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1535 32),Z4995,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z6315 u99 99),Z2332,Z2332⟩,⟨Z3323,Z7375,Z3323,Z3323⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4374,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5128,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),(R Z6573 u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3524,(R Z7522 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3826,Z7761,(R u70 Z283 70)⟩,⟨(R u119 Z1194 119),Z4678,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2044 48),Z5345,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u55 55),Z6860,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z530,Z4042,Z530,Z530⟩,⟨(R Z1407 u89 89),Z4927,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2212,Z5745,Z2212,Z2212⟩,⟨(R u125 Z3141 125),Z7156,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4202,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1577 32),Z5019,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),Z6364,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,Z7415,Z3392,Z3392⟩⟩,⟨⟨(R u51 Z956 51),Z4432,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u51 Z1785 51),Z5178,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2509 113),Z6732,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,Z7558,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3660,(R Z7603 u99 99),(R u1 Z38 1)⟩,⟨(R u116 Z1022 116),Z4502,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1899,Z5225,Z1899,Z1899⟩,⟨(R u116 Z2669 116),Z6779,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3864,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1245 96),Z4737,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5376,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z7077,Z2985,Z2985⟩⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,⟨(R u96 Z1451 96),Z4947,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6110,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3211,Z7317,Z3211,Z3211⟩⟩,⟨⟨Z767,Z4262,Z767,Z767⟩,⟨(R u32 Z1635 32),Z5063,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2406 48),Z6432,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3451,(R Z7456 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z152,Z3697,(R (R Z7697 u89 89) u99 99),Z152⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4562,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1956,Z5263,Z1956,Z1956⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6807 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z374 u6 6),Z3886,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u74 Z1347 74),Z4775,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2166 74),Z5542,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u51 Z3017 51),Z7100,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,⟨(R u125 Z1508 125),Z4974,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2295,Z6287,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7351 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4326,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5082,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2453,(R Z6533 u99 99),Z2453,Z2453⟩,⟨Z3496,Z7493,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3759,(R Z7734 u99 99),(R Z192 u67 67)⟩,⟨Z1148,Z4634,Z1148,Z1148⟩,⟨(R u119 Z2013 119),Z5293,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2785 u117 117),Z6840,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R u74 Z501 74),Z4008,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1376,Z4910,Z1376,Z1376⟩,⟨Z2193,Z5666,Z2193,Z2193⟩,⟨(R Z3078 u52 52),Z7135,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z670 u73 73),Z4168,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1549 96),Z5000,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u125 Z2338 125),Z6323,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3327,Z7398,Z3327,Z3327⟩⟩,⟨⟨Z927,Z4386,Z927,Z927⟩,⟨Z1755,Z5140,Z1755,Z1755⟩,⟨(R u112 Z2474 112),(R Z6581 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3531,Z7528,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3830,(R Z7773 u99 99),(R u70 Z293 70)⟩,⟨(R u32 Z1206 32),Z4690,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z5351,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2869 119),Z6875,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z534 u9 9),Z4052,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R Z1412 u89 89),Z4931,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2225,Z5776,Z2225,Z2225⟩,⟨(R u125 (R Z3155 u117 117) 125),Z7293,(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z736,Z4212,Z736,Z736⟩,⟨(R u32 Z1581 32),Z5030,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z6368 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,Z7421,Z3399,Z3399⟩⟩,⟨⟨(R Z984 u115 115),Z4444,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1822,Z5186,Z1822,Z1822⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6737 u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3616,(R (R Z7579 u89 89) u99 99),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3666,Z7610,(R u1 Z90 1)⟩,⟨Z1027,Z4518,Z1027,Z1027⟩,⟨(R Z1922 u117 117),Z5237,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2673 116),(R Z6784 u99 99),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4756,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5394,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2993 u121 121),(R Z7084 u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z595 74),Z4092,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1458 96),Z4952,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z6130,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3236 u55 55),(R Z7323 u99 99),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z771,Z4276,Z771,Z771⟩,⟨(R u96 Z1643 96),Z5067,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R (R Z6498 u89 89) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,Z7463,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3704,(R (R Z7703 u89 89) u99 99),Z159⟩,⟨(R u21 Z1100 21),Z4578,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u70 Z1963 70),Z5267,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2771,Z6811,Z2771,Z2771⟩⟩,⟨⟨(R Z379 u6 6),Z3980,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u74 Z1352 74),Z4780,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2170,Z5546,Z2170,Z2170⟩,⟨Z3031,(R Z7118 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z646,Z4138,Z646,Z646⟩,⟨(R u32 Z1521 32),Z4979,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,Z6297,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7360,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z883,Z4346,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5092,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2459 48),Z6538,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3508,Z7499,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3763,Z7741,(R u65 Z231 65)⟩,⟨(R u21 Z1162 21),Z4650,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u119 Z2023 119),Z5305,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2833 119),Z6846,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4022,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1385,Z4915,Z1385,Z1385⟩,⟨Z2202,Z5711,Z2202,Z2202⟩,⟨(R u116 Z3087 116),(R Z7142 u99 99),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z694 u10 10),Z4178,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1559 96),Z5006,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,Z6343,Z2343,Z2343⟩,⟨Z3335,Z7403,Z3335,Z3335⟩⟩,⟨⟨(R Z934 u66 66),Z4400,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1763 u66 66),Z5146,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2478 112),(R Z6590 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3555,(R Z7534 u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3845,(R Z7780 u99 99),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u32 Z1216 32),Z4702,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),Z5357,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z2878 116),Z7058,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z544,Z4060,Z544,Z544⟩,⟨(R u32 Z1420 32),Z4935,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2234,Z5903,Z2234,Z2234⟩,⟨(R Z3180 u61 61),(R Z7298 u99 99),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z741,Z4222,Z741,Z741⟩,⟨(R u96 Z1601 96),Z5035,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z6406 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3427,(R Z7437 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z989,Z4462,Z989,Z989⟩,⟨Z1857,Z5196,Z1857,Z1857⟩,⟨(R u113 Z2553 113),Z6741,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R Z7585 u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3675,Z7624,(R u1 Z100 1)⟩,⟨(R u116 Z1031 116),Z4534,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1927,Z5247,Z1927,Z1927⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6793,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3878,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1309,Z4763,Z1309,Z1309⟩,⟨Z2144,Z5416,Z2144,Z2144⟩,⟨(R Z2997 u121 121),Z7088,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4102,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1472,Z4966,Z1472,Z1472⟩,⟨(R u112 Z2275 112),Z6137,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 (R u119 Z3251 119) 125),Z7329,(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩,⟨⟨Z775,Z4292,Z775,Z775⟩,⟨(R u96 Z1647 96),Z5071,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R Z6503 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3464,Z7471,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z184,Z3716,(R Z7710 u89 89),Z184⟩,⟨(R u70 Z1133 70),Z4598,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1970 70),Z5271,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2776,(R Z6829 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z386,Z3988,Z386,Z386⟩,⟨Z1362,Z4816,Z1362,Z1362⟩,⟨(R u74 Z2178 74),Z5592,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7123 u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z653,Z4148,Z653,Z653⟩,⟨(R u32 Z1531 32),Z4991,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3319,(R Z7367 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z900,Z4358,Z900,Z900⟩,⟨Z1727,Z5107,Z1727,Z1727⟩,⟨(R u48 Z2463 48),(R Z6569 u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3517,(R Z7515 u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3813,Z7749,(R u70 Z276 70)⟩,⟨(R u119 Z1184 119),Z4666,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2035 48),Z5337,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6853 u99 99),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z518,Z4030,Z518,Z518⟩,⟨Z1403,Z4923,Z1403,Z1403⟩,⟨Z2208,Z5727,Z2208,Z2208⟩,⟨(R u116 Z3098 116),Z7149,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u74 Z704 74),Z4192,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1573 32),Z5015,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R Z6357 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,Z7409,Z3352,Z3352⟩⟩,⟨⟨(R u51 Z943 51),Z4418,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u51 Z1773 51),Z5154,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2483 112),Z6633,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,Z7543,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z308,Z3854,Z7798,Z308⟩,⟨(R u96 Z1229 96),Z4716,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z5363,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z7065,Z2959,Z2959⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4068,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z4939,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2239 u99 99),Z5978,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u125 Z3189 125),Z7305,(R u125 Z3189 125),(R u125 Z3189 125)⟩⟩,⟨⟨Z748,Z4232,Z748,Z748⟩,⟨(R u96 Z1605 96),Z5045,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R Z6413 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,(R Z7444 u99 99),Z3436,Z3436⟩⟩,⟨⟨(R Z1011 u52 52),Z4474,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1863 116),Z5200,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2557 113),Z6765,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,Z7590,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R Z7598 u99 99),(R u65 Z29 65)⟩,⟨Z1018,Z4492,Z1018,Z1018⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5212,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z6772,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z320,Z3861,Z7824,Z320⟩,⟨(R u96 Z1241 96),Z4733,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z5373,Z2084,Z2084⟩,⟨(R (R Z2970 u50 50) u57 57),Z7072,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4078,Z565,Z565⟩,⟨(R u96 Z1445 96),Z4944,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z6022,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3201,Z7312,Z3201,Z3201⟩⟩,⟨⟨Z764,Z4246,Z764,Z764⟩,⟨(R u32 Z1630 32),Z5059,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2403 48),Z6418,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7451,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3683,(R Z7690 u89 89),Z141⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4550,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1950 u6 6),Z5260,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2749,Z6801,Z2749,Z2749⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨Z1329,Z4771,Z1329,Z1329⟩,⟨(R Z2162 u10 10),Z5470,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u51 Z3007 51),Z7097,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,⟨(R u21 Z1483 21),Z4971,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2286 112),Z6262,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,(R Z7346 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4310,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5077,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R Z6523 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,(R Z7490 u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3741,(R Z7725 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R u70 Z1140 70),Z4618,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2001 u55 55),Z5281,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2781 u117 117),(R Z6836 u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,⟨Z1373,Z4905,Z1373,Z1373⟩,⟨Z2189,Z5653,Z2189,Z2189⟩,⟨Z3052,Z7130,Z3052,Z3052⟩⟩,⟨⟨(R Z666 u73 73),Z4160,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1546 96),Z4996,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 Z2333 125),Z6317,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3324,Z7381,Z3324,Z3324⟩⟩,⟨⟨Z920,Z4378,Z920,Z920⟩,⟨(R (R Z1737 u33 33) u50 50),Z5133,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z6574 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3525,Z7523,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3827,Z7766,(R u70 Z287 70)⟩,⟨(R Z1195 u85 85),Z4680,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2045 48),Z5346,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6861,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,⟨(R Z1408 u89 89),Z4928,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2214,Z5746,Z2214,Z2214⟩,⟨(R u125 Z3147 125),Z7164,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R u74 Z716 74),Z4204,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1578 32),Z5020,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R Z6365 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,Z7416,Z3394,Z3394⟩⟩,⟨⟨(R Z957 u17 17),Z4434,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1787 u33 33),Z5183,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2510 113),Z6733,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7559,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3661,Z7605,(R u1 Z39 1)⟩,⟨Z1023,Z4506,Z1023,Z1023⟩,⟨Z1912,Z5230,Z1912,Z1912⟩,⟨(R u116 Z2670 116),Z6780,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨(R u96 Z1247 96),Z4740,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z5377,Z2110,Z2110⟩,⟨Z2988,Z7079,Z2988,Z2988⟩⟩,⟨⟨(R Z591 u10 10),Z4086,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1452 96),Z4949,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z6113,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3233 u55 55) u61 61),Z7318,(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z768,Z4266,Z768,Z768⟩,⟨(R u32 Z1637 32),Z5064,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2407 48),(R Z6494 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,(R Z7458 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z153,Z3699,(R (R Z7698 u89 89) u99 99),Z153⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4566,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1957 70),Z5264,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6808,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z375 u6 6),Z3974,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1348,Z4776,Z1348,Z1348⟩,⟨Z2167,Z5543,Z2167,Z2167⟩,⟨Z3018,Z7102,Z3018,Z3018⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4128,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4976,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2300,Z6293,Z2300,Z2300⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7353 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4330,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5083,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R Z6534 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3500,Z7494,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3760,(R Z7736 u99 99),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u21 Z1149 21),Z4638,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u119 Z2017 119),Z5298,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2821 119),Z6841,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 Z504 74),Z4010,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1377,Z4911,Z1377,Z1377⟩,⟨Z2198,Z5667,Z2198,Z2198⟩,⟨(R u116 Z3080 116),(R Z7137 u99 99),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z671,Z4170,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5001,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z6330,Z2339,Z2339⟩,⟨Z3328,(R Z7400 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z930 u66 66),Z4390,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1760 u66 66),Z5143,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2475 112),(R Z6583 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3533,Z7529,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3831,(R Z7774 u99 99),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u32 Z1209 32),Z4692,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z5353,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2870 119),Z7053,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z536 u9 9),Z4054,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1413,Z4932,Z1413,Z1413⟩,⟨Z2227,Z5787,Z2227,Z2227⟩,⟨(R u125 (R (R Z3156 u117 117) u121 121) 125),Z7294,(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩⟩,⟨⟨Z737,Z4214,Z737,Z737⟩,⟨(R u32 Z1582 32),Z5031,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z6370,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3422,(R Z7434 u89 89),Z3422,Z3422⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4446,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1831,Z5193,Z1831,Z1831⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6738,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3617,(R Z7580 u89 89),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3668,Z7613,(R u1 Z91 1)⟩,⟨(R u116 Z1028 116),Z4522,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1923 u117 117),Z5239,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2674 116),Z6785,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4757,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5397,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2994 u121 121),Z7085,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z599,Z4094,Z599,Z599⟩,⟨Z1463,Z4956,Z1463,Z1463⟩,⟨(R u112 Z2269 112),(R Z6133 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 (R u119 Z3248 119) 125),Z7324,(R u125 (R u119 Z3248 119) 125),(R u125 (R u119 Z3248 119) 125)⟩⟩,⟨⟨Z772,Z4278,Z772,Z772⟩,⟨(R u96 Z1644 96),Z5068,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R (R Z6499 u89 89) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7465,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3706,(R Z7705 u89 89),Z160⟩,⟨(R u21 Z1102 21),Z4582,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u70 Z1966 70),Z5268,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨(R u70 Z380 70),Z3982,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u74 Z1353 74),Z4802,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2171 74),Z5548,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3032,(R (R Z7119 u89 89) u99 99),Z3032,Z3032⟩⟩,⟨⟨Z647,Z4142,Z647,Z647⟩,⟨(R u32 Z1522 32),Z4981,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,Z6298,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7362 u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z894,Z4348,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5097,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2460 48),Z6542,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3510,(R Z7512 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3764,Z7743,(R u65 Z233 65)⟩,⟨(R Z1173 u55 55),Z4652,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2025 u99 99),Z5306,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6848 u99 99),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4024,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1394,Z4916,Z1394,Z1394⟩,⟨Z2203,Z5712,Z2203,Z2203⟩,⟨(R u116 Z3092 116),(R Z7143 u99 99),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4182,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1560 96),Z5007,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z6344,Z2348,Z2348⟩,⟨Z3337,Z7404,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4406,Z936,Z936⟩,⟨Z1770,Z5147,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z6591 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,(R Z7536 u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3847,(R Z7788 u99 99),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u32 Z1218 32),Z4706,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z5358,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z2879 116),(R Z7059 u99 99),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z545,Z4062,Z545,Z545⟩,⟨(R u32 Z1424 32),Z4936,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2236 u99 99),Z5958,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3181 u61 61),Z7299,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z742,Z4226,Z742,Z742⟩,⟨(R u96 Z1602 96),Z5036,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z6408 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,(R Z7439 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z990,Z4466,Z990,Z990⟩,⟨(R u116 Z1858 116),Z5197,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2554 113),Z6743,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R Z7586 u89 89),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3677,Z7625,(R u1 Z101 1)⟩,⟨(R u116 Z1034 116),Z4536,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1930,Z5248,Z1930,Z1930⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6795 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3879,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1312,Z4766,Z1312,Z1312⟩,⟨Z2150,Z5434,Z2150,Z2150⟩,⟨Z2999,Z7090,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z606 74),Z4104,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u21 Z1474 21),Z4967,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2279 112),Z6140,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 (R u119 Z3252 119) 125),Z7330,(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩,⟨⟨Z777,Z4294,Z777,Z777⟩,⟨(R u96 Z1648 96),Z5072,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R Z6504 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,Z7472,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z185,Z3719,(R Z7713 u89 89),Z185⟩,⟨Z1134,Z4600,Z1134,Z1134⟩,⟨Z1971,Z5272,Z1971,Z1971⟩,⟨Z2777,(R (R Z6830 u89 89) u99 99),Z2777,Z2777⟩⟩,⟨⟨Z389,Z3990,Z389,Z389⟩,⟨Z1363,Z4818,Z1363,Z1363⟩,⟨(R u74 Z2180 74),Z5603,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7125 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,⟨(R u32 Z1532 32),Z4992,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u125 Z2327 125),Z6312,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3320,(R Z7368 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4362,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1730,Z5110,Z1730,Z1730⟩,⟨(R u48 Z2466 48),(R Z6570 u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3519,(R Z7517 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3816,Z7751,(R u70 Z277 70)⟩,⟨Z1191,Z4670,Z1191,Z1191⟩,⟨(R u48 Z2038 48),Z5340,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6854 u99 99),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z519,Z4032,Z519,Z519⟩,⟨Z1404,Z4924,Z1404,Z1404⟩,⟨Z2209,Z5733,Z2209,Z2209⟩,⟨Z3101,Z7150,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z705 70),Z4194,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1574 32),Z5016,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R Z6359 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3384,(R Z7412 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u51 Z945 51),Z4422,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u51 Z1775 51),Z5160,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2484 112),Z6635,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,Z7544,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z309,Z3855,Z7801,Z309⟩,⟨(R u96 Z1232 96),Z4718,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z5365,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z7066,Z2962,Z2962⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4070,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z4940,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2240 u99 99),Z5990,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u125 Z3190 125),Z7307,(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨Z749,Z4234,Z749,Z749⟩,⟨(R u96 Z1606 96),Z5046,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),(R Z6414 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,Z7445,Z3437,Z3437⟩⟩,⟨⟨(R Z1014 u52 52),Z4478,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1864 116),Z5201,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2558 113),Z6766,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,Z7592,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R Z7600 u99 99),(R u65 Z30 65)⟩,⟨(R u116 Z1019 116),Z4494,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5217,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2666 116),Z6776,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R Z321 u5 5),Z3862,Z7825,(R Z321 u5 5)⟩,⟨(R u96 Z1242 96),Z4734,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5374,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7073 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4080,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1446 96),Z4945,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6105,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3202,Z7313,Z3202,Z3202⟩⟩,⟨⟨Z765,Z4250,Z765,Z765⟩,⟨(R u32 Z1631 32),Z5060,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2404 48),Z6420,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,(R Z7453 u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z146,Z3684,(R Z7692 u89 89),Z146⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4554,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1951,Z5261,Z1951,Z1951⟩,⟨Z2750,Z6803,Z2750,Z2750⟩⟩,⟨⟨Z359,Z3884,Z359,Z359⟩,⟨(R Z1330 u10 10),Z4773,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2164,Z5511,Z2164,Z2164⟩,⟨Z3009,(R Z7098 u99 99),Z3009,Z3009⟩⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,⟨(R Z1489 u61 61),Z4972,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2287 112),Z6266,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7348 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4314,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5078,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z6525 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,Z7491,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3756,(R Z7730 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u70 Z1141 70),Z4626,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2002 u55 55),Z5287,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2782 u117 117),(R Z6837 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R u74 Z497 74),Z4002,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1374,Z4906,Z1374,Z1374⟩,⟨Z2191,Z5658,Z2191,Z2191⟩,⟨Z3075,Z7132,Z3075,Z3075⟩⟩,⟨⟨(R Z667 u73 73),Z4162,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1547 96),Z4997,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 Z2335 125),Z6318,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3325,Z7390,Z3325,Z3325⟩⟩,⟨⟨Z922,Z4382,Z922,Z922⟩,⟨Z1749,Z5138,Z1749,Z1749⟩,⟨(R u112 Z2472 112),(R Z6575 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3528,Z7524,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3828,(R Z7769 u99 99),(R u70 Z288 70)⟩,⟨Z1201,Z4682,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z5347,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2866 u52 52),Z6864,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,⟨(R Z1409 u89 89),Z4929,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2218,Z5762,Z2218,Z2218⟩,⟨(R u125 (R (R Z3152 u117 117) u121 121) 125),Z7165,(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩⟩,⟨⟨Z724,Z4206,Z724,Z724⟩,⟨(R u32 Z1579 32),Z5021,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R Z6366 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z7418,Z3395,Z3395⟩⟩,⟨⟨Z967,Z4436,Z967,Z967⟩,⟨Z1818,Z5184,Z1818,Z1818⟩,⟨(R u113 Z2520 113),Z6734,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3614,Z7564,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3663,Z7607,(R u1 Z45 1)⟩,⟨(R u116 Z1024 116),Z4510,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1918 u117 117),Z5235,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2671 116),(R Z6782 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨Z1250,Z4751,Z1250,Z1250⟩,⟨(R Z2130 u121 121),Z5379,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2989,Z7080,Z2989,Z2989⟩⟩,⟨⟨(R u74 Z593 74),Z4088,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1456 96),Z4950,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6114,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3234 u61 61),(R Z7321 u89 89),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z769,Z4270,Z769,Z769⟩,⟨(R u32 Z1639 32),Z5065,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2408 48),(R Z6495 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,(R Z7459 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z154,Z3701,(R (R Z7700 u89 89) u99 99),Z154⟩,⟨Z1095,Z4568,Z1095,Z1095⟩,⟨(R u70 Z1959 70),Z5265,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6809 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z377 u6 6),Z3976,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u74 Z1349 74),Z4777,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2168,Z5544,Z2168,Z2168⟩,⟨(R u51 Z3019 51),Z7104,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4130,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1519,Z4977,Z1519,Z1519⟩,⟨Z2304,Z6294,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7355,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4334,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1658 96),Z5087,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R Z6535 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,Z7496,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3761,(R Z7738 u99 99),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u21 Z1151 21),Z4642,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2018,Z5303,Z2018,Z2018⟩,⟨(R u119 Z2822 119),Z6843,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4014,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1379,Z4912,Z1379,Z1379⟩,⟨Z2199,Z5669,Z2199,Z2199⟩,⟨Z3081,(R Z7138 u99 99),Z3081,Z3081⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4172,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u96 Z1557 96),Z5002,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2340 125),Z6341,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3331,Z7401,Z3331,Z3331⟩⟩,⟨⟨(R Z932 u66 66),Z4394,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1761 u66 66),Z5144,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2476 112),(R Z6584 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3536,(R Z7531 u99 99),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3832,(R Z7777 u99 99),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u32 Z1212 32),Z4694,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2061 112),Z5355,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7055,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z537,Z4056,Z537,Z537⟩,⟨(R u32 Z1414 32),Z4933,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2228,Z5790,Z2228,Z2228⟩,⟨(R u125 (R (R Z3157 u117 117) u121 121) 125),(R Z7296 u89 89),(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩⟩,⟨⟨Z739,Z4216,Z739,Z739⟩,⟨(R u96 Z1599 96),Z5033,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z6372,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3424,(R (R Z7435 u89 89) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4454,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1843 u52 52),Z5194,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6739 u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3618,(R Z7581 u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3670,Z7615,(R u1 Z92 1)⟩,⟨Z1029,Z4526,Z1029,Z1029⟩,⟨Z1924,Z5241,Z1924,Z1924⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6788,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z336,Z3876,Z336,Z336⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4760,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z5403,Z2136,Z2136⟩,⟨(R Z2995 u121 121),(R Z7086 u99 99),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z600,Z4098,Z600,Z600⟩,⟨Z1466,Z4958,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z6134 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 Z3249 125),Z7325,(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z773,Z4282,Z773,Z773⟩,⟨(R u96 Z1645 96),Z5069,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R Z6501 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,Z7466,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R Z7707 u89 89),Z161⟩,⟨(R u21 Z1104 21),Z4586,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1967,Z5269,Z1967,Z1967⟩,⟨Z2774,Z6815,Z2774,Z2774⟩⟩,⟨⟨(R u70 Z382 70),Z3984,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1355 u89 89),Z4807,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2172 74),Z5549,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3035,(R Z7120 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z648,Z4144,Z648,Z648⟩,⟨(R u32 Z1523 32),Z4983,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2318 u61 61),Z6299,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,(R Z7363 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z895,Z4350,Z895,Z895⟩,⟨Z1712,Z5100,Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z6549,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,(R (R Z7513 u89 89) u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3787,Z7745,(R u65 Z238 65)⟩,⟨Z1180,Z4658,Z1180,Z1180⟩,⟨Z2030,Z5327,Z2030,Z2030⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z6849 u99 99),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4026,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1395,Z4921,Z1395,Z1395⟩,⟨Z2204,Z5714,Z2204,Z2204⟩,⟨(R u116 Z3093 116),Z7145,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4186,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u96 Z1561 96),Z5013,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6350,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,Z7406,Z3339,Z3339⟩⟩,⟨⟨Z941,Z4410,Z941,Z941⟩,⟨(R u51 Z1771 51),Z5151,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2481 112),Z6609,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R Z7537 u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z300,Z3848,(R Z7789 u99 99),Z300⟩,⟨(R u32 Z1219 32),Z4710,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z5360,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z7060,Z2946,Z2946⟩⟩,⟨⟨Z548,Z4064,Z548,Z548⟩,⟨(R u32 Z1425 32),Z4937,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2237 u99 99),Z5970,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3182 u61 61),Z7300,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z746,Z4228,Z746,Z746⟩,⟨(R u96 Z1603 96),Z5042,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z6410,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,(R Z7441 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z992,Z4468,Z992,Z992⟩,⟨Z1859,Z5198,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6745,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R Z7588 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3679,Z7630,(R u1 Z102 1)⟩,⟨(R u116 Z1035 116),Z4538,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1932,Z5249,Z1932,Z1932⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6797 u99 99),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3880,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1316,Z4768,Z1316,Z1316⟩,⟨Z2153,Z5454,Z2153,Z2153⟩,⟨(R u51 Z3004 51),Z7092,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 Z607 74),Z4106,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u21 Z1477 21),Z4968,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2280 112),Z6234,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u125 Z3253 125),(R Z7343 u89 89),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4298,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5074,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R Z6505 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3467,Z7480,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z186,Z3733,(R Z7715 u89 89),Z186⟩,⟨(R u70 Z1137 70),Z4606,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1977,Z5274,Z1977,Z1977⟩,⟨Z2778,(R Z6831 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R u70 Z391 70),Z3992,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1368,Z4854,Z1368,Z1368⟩,⟨(R u74 Z2181 74),Z5610,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7126 u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z658,Z4152,Z658,Z658⟩,⟨(R u32 Z1533 32),Z4993,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 Z2329 125),(R Z6313 u99 99),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3321,Z7370,Z3321,Z3321⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4366,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5122,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z6571 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3521,(R Z7519 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3817,Z7752,(R u70 Z281 70)⟩,⟨(R u119 Z1192 119),Z4674,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2039 48),Z5342,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z6856,Z2840,Z2840⟩⟩,⟨⟨Z522,Z4034,Z522,Z522⟩,⟨Z1405,Z4925,Z1405,Z1405⟩,⟨Z2210,Z5743,Z2210,Z2210⟩,⟨(R u125 Z3134 125),Z7153,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z707,Z4196,Z707,Z707⟩,⟨(R u32 Z1575 32),Z5017,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z6361,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3385,Z7413,Z3385,Z3385⟩⟩,⟨⟨(R u51 Z946 51),Z4426,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u51 Z1782 51),Z5167,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2485 112),Z6641,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,Z7547,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z310,Z3858,Z7809,Z310⟩,⟨(R u96 Z1235 96),Z4722,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z5366,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,Z7068,Z2965,Z2965⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4072,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z4941,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2241 u99 99),(R Z5994 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u125 Z3191 125),(R Z7309 u89 89),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z761,Z4236,Z761,Z761⟩,⟨(R u96 Z1607 96),Z5055,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2399,(R Z6415 u99 99),Z2399,Z2399⟩,⟨Z3439,Z7446,Z3439,Z3439⟩⟩,⟨⟨(R Z1015 u52 52),Z4482,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1866 u99 99),Z5203,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6768 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3641,Z7594,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37761 ok37761)
