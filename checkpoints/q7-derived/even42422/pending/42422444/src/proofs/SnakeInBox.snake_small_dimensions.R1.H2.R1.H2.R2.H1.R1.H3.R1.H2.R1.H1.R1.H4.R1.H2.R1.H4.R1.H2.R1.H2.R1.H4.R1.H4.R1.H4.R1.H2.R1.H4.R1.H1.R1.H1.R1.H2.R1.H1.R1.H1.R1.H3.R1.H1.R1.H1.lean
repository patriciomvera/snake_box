import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27299 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 954852741804097566) (lf 2113540) (lf 2113540)) (node (lf 3154436111) (lf 6641539521041959993372) (lf 3154436111) (lf 3154436111)) (node (lf 16174948497) (lf 90170758299668) (lf 16174948497) (lf 16174948497)) (node (lf 138004481663163) (lf 180244) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 43433863667727) (lf 1116992774085738550) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 8855220868584682405918) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 17247862822) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 7748371185964799000602) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252200188107210772) (lf 6346391609265000529936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 9150548926545760272430) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 74769340989448) (lf 778333) (lf 778333)) (node (lf 3227975) (lf 134153707094086) (lf 3227975) (lf 3227975))) (node (node (lf 87971601793166) (lf 9150341748868272947224) (lf 87971601793166) (lf 87971601793166)) (node (lf 14564270217) (lf 88519813021704) (lf 14564270217) (lf 14564270217)) (node (lf 16846332147) (lf 1107962482066243596) (lf 16846332147) (lf 16846332147)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1080956280485314600) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 6862963500321660567580) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739747986) (lf 141303753916436) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445872513900345000124) (lf 135247849373716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7600842263877932630150) (lf 1080973872671359048) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228341787) (lf 9371783745845017919518) (lf 4228341787) (lf 4228341787)) (node (lf 67626072629275) (lf 17249026170) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522841) (lf 891802890870767652) (lf 3522841) (lf 3522841))) (node (node (lf 1270064576834289691) (lf 8855220860888101011472) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548473) (lf 9371900852629469298742) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 9127116808) (lf 1712289) (lf 1712289)) (node (lf 3195219) (lf 16509747308) (lf 3195219) (lf 3195219))) (node (node (lf 3020234789) (lf 7895990173451506008088) (lf 3020234789) (lf 3020234789)) (node (lf 1679437) (lf 1107974028146950152) (lf 1679437) (lf 1679437)) (node (lf 136905641074869) (lf 9076743917160580661260) (lf 136905641074869) (lf 136905641074869)) (lf 963859940119330832))) (node (node (node (lf 92919001391241) (lf 1135001675037114412) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 137449758998550) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1056893) (lf 135247849963540) (lf 1056893) (lf 1056893))) (node (node (lf 114908697059465) (lf 963886879429279828) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107771) (lf 8043618178033072422952) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 141300801060938) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 9002902910864219226148) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 7600761203478323494936) (lf 1286173) (lf 1286173)) (node (lf 1736908) (lf 9371927876426256826426) (lf 1736908) (lf 1736908)) (node (lf 15503794345) (lf 9076743914961557405704) (lf 15503794345) (lf 15503794345)) (node (lf 3490145) (lf 9076897071433748742214) (lf 3490145) (lf 3490145))) (node (node (lf 22542605918217) (lf 9150404799263056248856) (lf 22542605918217) (lf 22542605918217)) (node (lf 61029271330887) (lf 141296640294924) (lf 61029271330887) (lf 61029271330887)) (node (lf 135805995245751) (lf 738668406764765198) (lf 135805995245751) (lf 135805995245751)) (lf 963859940656201752))) (node (node (node (lf 42334217707533) (lf 900818892459933748) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307581975) (lf 9371927859933582409756) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 11006148641) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326211) (lf 13288128534) (lf 3326211) (lf 3326211))) (node (node (lf 10182981059645284720644) (lf 1144052854756982908) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16980091037) (lf 9371873825534146887724) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 141303619682414) (lf 16980353237) (lf 16980353237)) (node (lf 3424565) (lf 901158) (lf 3424565) (lf 3424565))) (node (node (lf 990895282853224588) (lf 8043492068447412797464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1646665) (lf 9372081014206750490710) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 9395421196) (lf 68727060930605) (lf 68727060930605)) (lf 3408249)) (node (node (lf 3020201997) (lf 7822347312344609701912) (lf 3020201997) (lf 3020201997)) (node (lf 5436465169) (lf 909815644944941070) (lf 5436465169) (lf 5436465169)) (node (lf 16712130745) (lf 9530343438) (lf 16712130745) (lf 16712130745)) (lf 954852741669879836)))) (node (node (node (node (lf 1204363) (lf 1116982328389730334) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 7526983236581629083676) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846528083) (lf 1318932) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372081034554964132026) (lf 84669643309076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87420906365063) (lf 918836589504331834) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416639157) (lf 8043591150937750011934) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 137449758998566) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 10335076378) (lf 3178773) (lf 3178773))) (node (node (lf 118757994471560) (lf 7600770206279531741200) (lf 118757994471560) (lf 118757994471560)) (node (lf 17114325167) (lf 9372062977818008420398) (lf 17114325167) (lf 17114325167)) (node (lf 1056861) (lf 74769341005832) (lf 1056861) (lf 1056861)) (node (lf 3424585) (lf 13556875338) (lf 3424585) (lf 3424585))) (node (node (lf 270367) (lf 7379472332187444281368) (lf 270367) (lf 270367)) (node (lf 181425459003467) (lf 141296371286024) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846315731) (lf 9396125708) (lf 16846315731) (lf 16846315731)) (lf 734170311808974864))) (node (node (node (lf 22541129293829) (lf 783720904101576748) (lf 22541129293829) (lf 22541129293829)) (node (lf 7583703081) (lf 9371720694350722990108) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 17247289366) (lf 1744981) (lf 1744981)) (node (lf 69827243729007) (lf 884756) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1187857) (lf 963882481382768716) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 8043735266125826129950) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139091) (lf 1157540566243360838) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326235) (lf 108862657576996) (lf 3326235) (lf 3326235))) (node (node (lf 120407194837147) (lf 7896125277042280857616) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515697) (lf 9372026953419035902006) (lf 1515697) (lf 1515697)) (node (lf 1892515) (lf 1107960283042988040) (lf 1892515) (lf 1892515)) (node (lf 3342675) (lf 16778215534) (lf 3342675) (lf 3342675))) (node (node (lf 99517413531813) (lf 9371729699350954491928) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432139) (lf 88520081440780) (lf 14027432139) (lf 14027432139)) (node (lf 1117027414004367540) (lf 1098955282677874700) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1134996725959720976))) (node (node (node (lf 900812294115631238) (lf 837765199141748782) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 134702591025317) (lf 9150422815860589019164) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 17248239642) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105597) (lf 90162503909398) (lf 2105597) (lf 2105597))) (node (node (lf 7674566190327676371080) (lf 981902377450422358) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 9298059825442386935848) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 1157560357721391178) (lf 6241869853) (lf 6241869853)) (node (lf 3424553) (lf 945846088949710884) (lf 3424553) (lf 3424553))) (node (node (lf 33537051025421) (lf 9371648634557661675544) (lf 33537051025421) (lf 33537051025421)) (node (lf 179225630408775) (lf 9372081006510169096264) (lf 179225630408775) (lf 179225630408775)) (node (lf 16711753897) (lf 639588120282644492) (lf 16711753897) (lf 16711753897)) (node (lf 3285391) (lf 9076897078030818508882) (lf 3285391) (lf 3285391))) (node (node (lf 101716168319113) (lf 7600896311467144855576) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300559) (lf 1107974028415385612) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372063017957968363734) (lf 7748371179367729233934) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1134996726496591896))) (node (node (node (lf 112710479093899) (lf 963869287243235380) (lf 112710479093899) (lf 112710479093899)) (node (lf 12752191671) (lf 7379454321087469649950) (lf 12752191671) (lf 12752191671)) (node (lf 135254360342726) (lf 90170758905892) (lf 135254360342726) (lf 135254360342726)) (node (lf 3482023) (lf 901142) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 6420151563962208682000) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 7600878309163263246382) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 1157560360539963508) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 945864778902454310) (lf 3359035) (lf 3359035))) (node (node (lf 52228882915351) (lf 9371657641756916432920) (lf 52228882915351) (lf 52228882915351)) (node (lf 14564270279) (lf 9372063014101892137072) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 90169349013516) (lf 69826572574799) (lf 69826572574799)) (lf 3506553)) (node (node (lf 90673421238059478307602444) (lf 9298086838244058185752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965257) (lf 141296774512654) (lf 7583965257) (lf 7583965257)) (node (lf 9445854497302812229816) (lf 7748524301755060109326) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116982328255512604)))) (node (node (node (node (lf 872488965) (lf 783718705078321192) (lf 872488965) (lf 872488965)) (node (lf 104465417232526) (lf 8043492070646436053020) (lf 104465417232526) (lf 104465417232526)) (node (lf 185823505596499) (lf 141300532297748) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727329366077) (lf 90167201529876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 113810124972175) (lf 981886984287633466) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622761) (lf 7527109338470707314718) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 2105452) (lf 16711884953) (lf 16711884953)) (node (lf 3227927) (lf 10335649818) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 6420241635954756255760) (lf 1269787) (lf 1269787)) (node (lf 499769) (lf 8043618184630142189620) (lf 499769) (lf 499769)) (node (lf 1810649) (lf 74774172844040) (lf 1810649) (lf 1810649)) (node (lf 3244363) (lf 137452510462026) (lf 3244363) (lf 3244363))) (node (node (lf 1319071) (lf 8043555118842196099096) (lf 1319071) (lf 1319071)) (node (lf 129207314784459) (lf 909815644542287880) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867093) (lf 137448349712396) (lf 68727597867093) (lf 68727597867093)) (lf 774708755769425936))) (node (node (node (lf 40133852274697) (lf 900814494413422636) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 6862999529118679597084) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230484) (lf 111061479538710) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 115457138711701987074490430) (lf 108859033698324) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 82208726765350394861289480) (lf 1135019267223158860) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1126004373065261210) (lf 9298140884738121613342) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410684874907) (lf 141300532625478) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 11006754852) (lf 3473693) (lf 3473693))) (node (node (lf 120407194820755) (lf 5829873772398985314328) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105521) (lf 9298077849736501100602) (lf 2105521) (lf 2105521)) (node (lf 133056612319394) (lf 9127690248) (lf 133056612319394) (lf 133056612319394)) (node (lf 3359067) (lf 7748542346939895201862) (lf 3359067) (lf 3359067))) (node (node (lf 30239724216359) (lf 7896017195049270280216) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 88520081588236) (lf 121509793849485) (lf 121509793849485)) (node (lf 69827109511255) (lf 738668406630432782) (lf 69827109511255) (lf 69827109511255)) (lf 774708756306296856))) (node (node (node (lf 10403029131) (lf 963865988708352046) (lf 10403029131) (lf 10403029131)) (node (lf 134153036562613) (lf 7600977378459460927516) (lf 134153036562613) (lf 134153036562613)) (node (lf 65427317907479) (lf 88521021685786) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 1107975676205760534) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 1144031964036055126) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 7600842279266732589100) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1108000967859552338) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 1098968476817391652) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280084) (lf 6641539518842936737816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 9371909873022863589454) (lf 127007486189767) (lf 127007486189767)) (node (lf 136354878521512) (lf 9395404812) (lf 136354878521512) (lf 136354878521512)) (lf 3408241)) (node (node (lf 828759099802157192) (lf 7822320290746845429784) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 936862535504150670) (lf 88520215674894) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9372063017957162926262) (lf 9529769998) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 774708756574732316))) (node (node (node (lf 918820095555379338) (lf 837769597188259894) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252682408119) (lf 7600833264370896437278) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901719) (lf 2105382) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 945864778902454294) (lf 3211529) (lf 3211529))) (node (node (lf 1252047979033067543) (lf 8043465042451602014224) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 7600896323561772761134) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 76974940848136) (lf 8523604059) (lf 8523604059)) (node (lf 3375425) (lf 1108000964973576230) (lf 3375425) (lf 3375425))) (node (node (lf 34636696838159) (lf 6862945483724127797272) (lf 34636696838159) (lf 34636696838159)) (node (lf 14564270279) (lf 10805583892) (lf 14564270279) (lf 14564270279)) (node (lf 1648379043718479918) (lf 738667311950757900) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3375485)) (node (node (lf 103365905588388) (lf 9150548914451132366872) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448521) (lf 1107974028549603342) (lf 14027448521) (lf 14027448521)) (node (lf 68727731871803) (lf 909805197302775822) (lf 68727731871803) (lf 68727731871803)) (lf 774708756708950046)))) (node (node (node (node (lf 2483134469) (lf 900812295390167080) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 9371657643955939688476) (lf 3288719405) (lf 3288719405)) (node (lf 133604958691475) (lf 17247879188) (lf 133604958691475) (lf 133604958691475)) (node (lf 114852675792886373586534460) (lf 311316) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 113811198697607) (lf 1144016570873266234) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622825) (lf 8043618172535514284062) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 16509747233) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 137449289236506) (lf 3408153) (lf 3408153))) (node (node (lf 50031738740763) (lf 6715398548333900709904) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 9371846809433940754486) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 7305649318299359805448) (lf 1777873) (lf 1777873)) (node (lf 3391821) (lf 135254024044626) (lf 3391821) (lf 3391821))) (node (node (lf 1351843) (lf 7379481339386699038744) (lf 1351843) (lf 1351843)) (node (lf 981897982156300426) (lf 141296371859464) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727329169461) (lf 9076689873965052117004) (lf 68727329169461) (lf 68727329169461)) (lf 837759150552727568))) (node (node (node (lf 9740205152083657170948) (lf 963864889196724268) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174686381) (lf 8043600157037493141532) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 17247862806) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754603163838) (lf 111057922768916) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 79724190736521) (lf 1080977171206242382) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 7379481348182792060968) (lf 1548349) (lf 1548349)) (node (lf 990912328639266970) (lf 945866983227408458) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440927) (lf 7453376408669798318116) (lf 3440927) (lf 3440927))) (node (node (lf 8043618172539944263826) (lf 6715317487938654404632) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 14228750536) (lf 8043735281518988918842) (lf 14228750536) (lf 14228750536)) (node (lf 2023655) (lf 137448081276936) (lf 2023655) (lf 2023655)) (node (lf 3375457) (lf 108859034009670) (lf 3375457) (lf 3375457))) (node (node (lf 161631833538599) (lf 7600878297068635340824) (lf 161631833538599) (lf 161631833538599)) (node (lf 1695823) (lf 909815644810723340) (lf 1695823) (lf 1695823)) (node (lf 140204444672215) (lf 909805195020648462) (lf 140204444672215) (lf 140204444672215)) (lf 837759151089598488))) (node (node (node (lf 13624369291) (lf 1135002774548742190) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 9371909845535072895004) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1107974029354909722) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 7248068630) (lf 3260675) (lf 3260675))) (node (node (lf 46730922074117) (lf 1135039058432458864) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685058205) (lf 9371765739143089799212) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 141303619682412) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 13288128550) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 7526983234382605828120) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575865450695) (lf 9372026969911710318676) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8389533805) (lf 76973061865484) (lf 8389533805) (lf 8389533805)) (lf 3506545)) (node (node (lf 19998916654) (lf 9150485864056349065240) (lf 19998916654) (lf 19998916654)) (node (lf 1712209) (lf 141296773939214) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259286072) (lf 78072707858446) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 837759151358033948))) (node (node (node (lf 1171471) (lf 954863187500105782) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 6862972508620426952734) (lf 3825655849) (lf 3825655849)) (node (lf 8120901705) (lf 141300800765990) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 134148204118038) (lf 3244303) (lf 3244303))) (node (node (lf 31337759301653) (lf 7600761199080276983824) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325111) (lf 9371783754641110941742) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 639585915353808904) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 111063962566726) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614550798350) (lf 7822176175558769311768) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1777865) (lf 725157614459142152) (lf 1777865) (lf 1777865)) (node (lf 13577380161132323012656) (lf 909804095509151756) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3473789)) (node (node (lf 846773498580074636) (lf 9372080980121890029592) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948557) (lf 17247158292) (lf 16174948557) (lf 16174948557)) (node (lf 140204713140411) (lf 78072708431886) (lf 140204713140411) (lf 140204713140411)) (lf 837759151492251678))))) (node (node (node (node (node (lf 1138823) (lf 963859941058854942) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 6715326497336932417564) (lf 7449468967) (lf 7449468967)) (node (lf 8855378520966094717072) (lf 141298250317844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372081034555501134042) (lf 134148203397140) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1215997190170869775) (lf 1135007172595253302) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825541145) (lf 6715425577628246376478) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 10805428262) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 738675008532152346) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 6715326490739862650896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 9371909855430677545006) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 9126969352) (lf 778329) (lf 778329)) (node (lf 3260743) (lf 135253218738246) (lf 3260743) (lf 3260743))) (node (node (lf 104464343359642) (lf 9297915701458217795608) (lf 104464343359642) (lf 104464343359642)) (node (lf 1663051) (lf 141296371154952) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547)) (lf 3441023))) (node (node (node (lf 108861181722759) (lf 1116985077504344104) (lf 108861181722759) (lf 108861181722759)) (node (lf 3288702993) (lf 7600833263271384809500) (lf 3288702993) (lf 3288702993)) (node (lf 1089988771796639890) (lf 137449758998548) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153060609606779068) (lf 13288128532) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7600842271574581174410) (lf 1117002669690388552) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8254906427) (lf 8043681222930297585694) (lf 8254906427) (lf 8254906427)) (node (lf 104576584825608357357961242) (lf 909835987185123398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195163) (lf 945846087204519972) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 9371765723749927010320) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548465) (lf 8855401025763917086774) (lf 1548465) (lf 1548465)) (node (lf 1153042465383121056) (lf 945830694041731080) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3227987) (lf 16778215532) (lf 3227987) (lf 3227987))) (node (node (lf 3557105701) (lf 8043564126041450856472) (lf 3557105701) (lf 3557105701)) (node (lf 59928551710733) (lf 1157560353292206088) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664330421) (lf 76973196804108) (lf 139104664330421) (lf 139104664330421)) (lf 981874338628845584))) (node (node (node (lf 110512261243017) (lf 1144008874291871788) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987297813) (lf 7896044218846057807900) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 88521021112346) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 1108019656671526932) (lf 1056889) (lf 1056889))) (node (node (lf 114910844559503) (lf 981901277938794580) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094074925) (lf 7822320299542938452008) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 1098989370558283850) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 9076689887159191650340) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 7895909108658213191704) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 16712081609) (lf 5682236762817187397644) (lf 16712081609) (lf 16712081609)) (node (lf 3514795) (lf 111058057265226) (lf 3514795) (lf 3514795))) (node (node (lf 10920724719606218129416) (lf 9297978751853001097240) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 61028197523471) (lf 88520082178060) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310323415) (lf 90169483231246) (lf 140204310323415) (lf 140204310323415)) (lf 981874339165716504))) (node (node (node (lf 42334217805837) (lf 918833290969448500) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161687) (lf 9372026939125384740892) (lf 65425170161687) (lf 65425170161687)) (node (lf 118761685926086) (lf 11007172644) (lf 118761685926086) (lf 118761685926086)) (node (lf 3350935) (lf 13556596758) (lf 3350935) (lf 3350935))) (node (node (lf 10182981059645553156100) (lf 5756068777307456864272) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564735) (lf 9298140892434703007788) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 135250735710318) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 16375513126) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039095304) (lf 9298239996915272777818) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129722466349) (lf 1107962482066112524) (lf 62129722466349) (lf 62129722466349)) (lf 3424633)) (node (node (lf 7315234853) (lf 7896134288639582126104) (lf 7315234853) (lf 7315234853)) (node (lf 5436448841) (lf 1157536164438687758) (lf 5436448841) (lf 5436448841)) (node (lf 16712114393) (lf 9530359822) (lf 16712114393) (lf 16712114393)) (lf 963859940924637212)))) (node (node (node (node (lf 1335435) (lf 1134996726899245086) (lf 1335435) (lf 1335435)) (node (lf 104465417232526) (lf 7600770212876601507868) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157846528083) (lf 1056788) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298289549712696230074) (lf 11006148628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 96216999387271) (lf 927843788759089210) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639145) (lf 7600878300367170224158) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 141304022384678) (lf 14564368537) (lf 14564368537)) (node (lf 3227925) (lf 108861986488346) (lf 3227925) (lf 3227925))) (node (node (lf 118759605141657) (lf 7895918111459421437968) (lf 118759605141657) (lf 118759605141657)) (node (lf 17114325151) (lf 9372080992216517935150) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 9126985736) (lf 1056857) (lf 1056857)) (node (lf 3457353) (lf 13556891722) (lf 3457353) (lf 3457353))) (node (node (lf 270365) (lf 7527046284777389129752) (lf 270365) (lf 270365)) (node (lf 181425459019851) (lf 10805641224) (lf 181425459019851) (lf 181425459019851)) (node (lf 1126035163149394130) (lf 9396142092) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 734172510832263184))) (node (node (node (lf 40133315338245) (lf 810742501865848876) (lf 40133315338245) (lf 40133315338245)) (node (lf 7583703057) (lf 6862972507520915324956) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 1318934) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975227999) (lf 901140) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 9346855575561) (lf 981896879892283468) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610971) (lf 8043744273325080887326) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139083) (lf 108862456561734) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375389) (lf 111061680865316) (lf 3375389) (lf 3375389))) (node (node (lf 120407060603027) (lf 8043744265628499492880) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515681) (lf 9372062982216054931510) (lf 1515681) (lf 1515681)) (node (lf 1990891) (lf 108860778528776) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 135256305746036) (lf 3391829) (lf 3391829))) (node (node (lf 94569275629730) (lf 6715425574329711493144) (lf 94569275629730) (lf 94569275629730)) (node (lf 114912724082829) (lf 141296639574028) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135041812513849524) (lf 1107962482066833420) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 734172511369134104))) (node (node (node (lf 900812294652502150) (lf 900815593925050414) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702859460773) (lf 9297996768450533867548) (lf 134702859460773) (lf 134702859460773)) (node (lf 47834326425623) (lf 891801247240732698) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 11006148630) (lf 2105593) (lf 2105593))) (node (node (lf 7674638256168252850316) (lf 1080981569252753494) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 9372026945722454507560) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 141301337915474) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 9076743930354720194596) (lf 3457321) (lf 3457321))) (node (node (lf 51129237069837) (lf 6198817661073102192664) (lf 51129237069837) (lf 51129237069837)) (node (lf 179226167279687) (lf 9372026965513663807564) (lf 179226167279687) (lf 179226167279687)) (node (lf 136355549855944) (lf 693631310173995020) (lf 136355549855944) (lf 136355549855944)) (lf 3309935)) (node (node (lf 12416524453) (lf 7896044216647034552344) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 1157562552583929868) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372063017957968363702) (lf 738668411462385678) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1144003925751349272))) (node (node (node (lf 112711552868493) (lf 981883685752750132) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252682408119) (lf 8043537107742221467678) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777753) (lf 141298250924068) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 16375513110) (lf 3514795) (lf 3514795))) (node (node (lf 47832447049751) (lf 7526956208386795044880) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 7896026214343152943150) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 1126035157578367094) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3391803) (lf 1107994367903711270) (lf 3391803) (lf 3391803))) (node (node (lf 34636696870927) (lf 6420223625954293252120) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646791) (lf 9372081028500401651824) (lf 1646791) (lf 1646791)) (node (lf 69826572574767) (lf 7305649320498383061004) (lf 69826572574767) (lf 69826572574767)) (lf 3539321)) (node (node (lf 97318390243469) (lf 9371873814539030609944) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 88520216395790) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 891790798793261070) (lf 2056315) (lf 2056315)) (lf 1134996726765027356)))) (node (node (node (node (lf 1409359877) (lf 810740302842593320) (lf 1409359877) (lf 1409359877)) (node (lf 104465417232526) (lf 8855148809891132719132) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410953392339) (lf 111061479538708) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658419804) (lf 90167335747604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 113811198713999) (lf 1080966176089964602) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 7600896314765679738910) (lf 12416622745) (lf 12416622745)) (node (lf 9150562459341049888920) (lf 1319022) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3277079) (lf 10335666202) (lf 3277079) (lf 3277079))) (node (node (lf 32437673631771) (lf 7600833256674315042832) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 9372026952319524274228) (lf 499761) (lf 499761)) (node (lf 1810641) (lf 1107960283042856968) (lf 1810641) (lf 1810641)) (node (lf 3260747) (lf 14093746258) (lf 3260747) (lf 3260747))) (node (node (lf 1319069) (lf 6641611576436974796824) (lf 1319069) (lf 1319069)) (node (lf 129207314800843) (lf 945844441561317384) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867061) (lf 891789699281633292) (lf 68727597867061) (lf 68727597867061)) (lf 783715955024183312))) (node (node (node (lf 40134926016521) (lf 918828892922937388) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686383) (lf 8043591149838238384156) (lf 16174686383) (lf 16174686383)) (node (lf 14564368595) (lf 141300800765974) (lf 14564368595) (lf 14564368595)) (node (lf 140204578889919) (lf 1098987168514752532) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 82209907429036952849072140) (lf 1144026466477916236) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 9371927861033094037534) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855771) (lf 1107994370789785670) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490077) (lf 134151425392676) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 6198808653873847435288) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 8855364999165921312826) (lf 2105505) (lf 2105505)) (node (lf 958573) (lf 9127706632) (lf 958573) (lf 958573)) (node (lf 3391835) (lf 909835983628353606) (lf 3391835) (lf 3391835))) (node (node (lf 1324087980348211239) (lf 6863008534118911098904) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027432077) (lf 141296639721484) (lf 14027432077) (lf 14027432077)) (node (lf 69827109511223) (lf 78067875889166) (lf 69827109511223) (lf 69827109511223)) (lf 783715955561054232))) (node (node (node (lf 13624254603) (lf 981880387217866798) (lf 13624254603) (lf 13624254603)) (node (lf 134152768102564) (lf 8043735265026314502172) (lf 134152768102564) (lf 134152768102564)) (node (lf 65426780905495) (lf 88521021702170) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 311318) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496389) (lf 1117012565295038554) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107357) (lf 8855220876281263800364) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1157560358258262098) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 1125990074984267812) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736280076) (lf 6715326495137909162008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113812943986823) (lf 9372026966613175435342) (lf 113812943986823) (lf 113812943986823)) (node (lf 136355549610152) (lf 891789696731086860) (lf 136355549610152) (lf 136355549610152)) (lf 3441009)) (node (node (lf 3959808045) (lf 7896107267041817853976) (lf 3959808045) (lf 3959808045)) (node (lf 114363102478478) (lf 141296773808142) (lf 114363102478478) (lf 114363102478478)) (node (lf 9372058511608756486326) (lf 891790796242862094) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 783715955829489692))) (node (node (node (lf 918828891648401546) (lf 900819991971561526) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16510337207) (lf 7895981169550786134046) (lf 16510337207) (lf 16510337207)) (node (lf 5973401625) (lf 108862456250406) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 1098987168514752534) (lf 3178765) (lf 3178765))) (node (node (lf 1252047979033116695) (lf 5829873768000938803216) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 8043618181331607306286) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 630578721870413832) (lf 6376087583) (lf 6376087583)) (node (lf 3408193) (lf 7382859814) (lf 3408193) (lf 3408193))) (node (node (lf 52228882882575) (lf 7379454317788934766616) (lf 52228882882575) (lf 52228882882575)) (node (lf 13490512009) (lf 137449759055994) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740299874350) (lf 738667312084975628) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3391869)) (node (node (lf 96768634421388) (lf 9371909843336049639448) (lf 96768634421388) (lf 96768634421388)) (node (lf 16174948559) (lf 1125988427059118094) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 909805197436993550) (lf 69827243499579) (lf 69827243499579)) (lf 783715955963707422)))) (node (node (node (node (lf 2483200005) (lf 927833893154439208) (lf 2483200005) (lf 2483200005)) (node (lf 3288719401) (lf 6862945485923151052828) (lf 3288719401) (lf 3288719401)) (node (lf 133605361377491) (lf 134151224066068) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067245789) (lf 115454224154644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 113811198828687) (lf 927851485340483656) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 8855274911780210950174) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 16510099574) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424537) (lf 945840591391571994) (lf 3424537) (lf 3424537))) (node (node (lf 1270046982769180699) (lf 7379481334988652527632) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564849) (lf 9371864823832450269238) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 7453223270889304653832) (lf 2105561) (lf 2105561)) (node (lf 3457357) (lf 137453047332946) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 7527055291976643887128) (lf 1351717) (lf 1351717)) (node (lf 1053955576194228362) (lf 88519813742600) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104664576213) (lf 909804097791148044) (lf 139104664576213) (lf 139104664576213)) (lf 900809545336029200))) (node (node (node (lf 92918464454791) (lf 981879287706239020) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653521) (lf 9371765730346996776988) (lf 11879653521) (lf 11879653521)) (node (lf 16443416787) (lf 17247879190) (lf 16443416787) (lf 16443416787)) (node (lf 140754603131070) (lf 1107996566926999572) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 97316511015053) (lf 1117005968225271886) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094124085) (lf 7379508369780556333096) (lf 4094124085) (lf 4094124085)) (node (lf 1126020867820241050) (lf 1157540566511796298) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490079) (lf 7748524313849688014884) (lf 3490079) (lf 3490079))) (node (node (lf 8043618172539944263818) (lf 6862891440528599253016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14228750536) (lf 8855419042361449857082) (lf 14228750536) (lf 14228750536)) (node (lf 1892551) (lf 7453376393276635529224) (lf 1892551) (lf 1892551)) (node (lf 3408225) (lf 1098987168515063878) (lf 3408225) (lf 3408225))) (node (node (lf 1384489) (lf 7822239225953552613400) (lf 1384489) (lf 1384489)) (node (lf 61028197556295) (lf 945844441829752844) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204444672183) (lf 945833992576483342) (lf 140204444672183) (lf 140204444672183)) (lf 900809545872900120))) (node (node (node (lf 1155085) (lf 1144009973803499566) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 8855419025868775440412) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 1157562553523453978) (lf 135804250415315) (lf 135804250415315)) (node (lf 3285391) (lf 7382286358) (lf 3285391) (lf 3285391))) (node (node (lf 46732801155093) (lf 1144046257687216240) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 135250735710316) (lf 16980353243) (lf 16980353243)) (node (lf 3440941) (lf 13556596774) (lf 3440941) (lf 3440941))) (node (node (lf 990879889489084556) (lf 7600770210677578252312) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177416278150) (lf 9372081013107238862932) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584194637) (lf 76973196083212) (lf 7584194637) (lf 7584194637)) (lf 3539313)) (node (node (lf 1417261) (lf 9298059816646293913624) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 10805690382) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710125068344) (lf 108861181181966) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 900809546141335580))) (node (node (node (lf 25840603766799) (lf 963870386754863158) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 7379481342685233922078) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 115459526115366) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 135247849963542) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346069) (lf 7895909104260166680592) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 9371864819434403758126) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 6051171642093026263048) (lf 8523604047) (lf 8523604047)) (node (lf 3522881) (lf 115462009143366) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550765582) (lf 7895963151853741735960) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14564270217) (lf 1157503178686709768) (lf 14564270217) (lf 14564270217)) (node (lf 13577380161132188794928) (lf 945832893064986636) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506557)) (node (node (lf 1433647) (lf 6198817663272125448220) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 88521021014036) (lf 14027432081) (lf 14027432081)) (node (lf 139105067032763) (lf 1125977980356362254) (lf 139105067032763) (lf 139105067032763)) (lf 900809546275553310))))) (node (node (node (node (node (lf 1204359) (lf 981874339568369694) (lf 1204359) (lf 1204359)) (node (lf 4228243471) (lf 6862900449926877265948) (lf 4228243471) (lf 4228243471)) (node (lf 1728595) (lf 10804838420) (lf 1728595) (lf 1728595)) (node (lf 9372081034555501134010) (lf 738675003700232212) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1216014783430656015) (lf 1144014371850010678) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639529) (lf 6862999530218191224862) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 17247879206) (lf 14564384921) (lf 14564384921)) (node (lf 3490065) (lf 738675008666370074) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 6862900443329807499280) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 9298239972726016966702) (lf 17114325175) (lf 17114325175)) (node (lf 778321) (lf 74774172827656) (lf 778321) (lf 778321)) (node (lf 3293511) (lf 137452242026566) (lf 3293511) (lf 3293511))) (node (node (lf 104464343359630) (lf 9371702677753190219800) (lf 104464343359630) (lf 104464343359630)) (node (lf 50033081294923) (lf 738678858701897736) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846348531) (lf 111060070252556) (lf 16846348531) (lf 16846348531)) (lf 3506559))) (node (node (node (lf 1122313) (lf 1134999476013858856) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 8043555121041219354652) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970819895442) (lf 88521021014038) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1153060609204125884) (lf 13556596756) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7600842271574581174406) (lf 1144024267454660680) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8254873627) (lf 7600977379558972555294) (lf 8254873627) (lf 8254873627)) (node (lf 104576584825608357357895706) (lf 1157536168196784198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244315) (lf 90167335764004) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769739) (lf 8043618164838932889616) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548449) (lf 9298122883533751631926) (lf 1548449) (lf 1548449)) (node (lf 1925351) (lf 74774038757384) (lf 1925351) (lf 1925351)) (node (lf 3277139) (lf 16375513198) (lf 3277139) (lf 3277139))) (node (node (lf 2751766533) (lf 9150368770466037219352) (lf 2751766533) (lf 2751766533)) (node (lf 12249052440094493458444) (lf 1125988426656464904) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135043461982863572) (lf 1098955282677858316) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1080953530431176720))) (node (node (node (lf 756688309946753158) (lf 810743601377476654) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11363464596172608667668) (lf 8043618171436002656284) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48934106587207) (lf 10805788698) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056881) (lf 1126034055449444372) (lf 1056881) (lf 1056881))) (node (node (lf 114908697043081) (lf 1117009266760155220) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 7896107275837910876200) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1157559258209747018) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 7748542328248197529636) (lf 3309863) (lf 3309863))) (node (node (lf 33537051025429) (lf 8043483061248158040088) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834058006599) (lf 9372026955618059157562) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081577) (lf 78074720927756) (lf 16712081577) (lf 16712081577)) (node (lf 3539297) (lf 1107996566927294538) (lf 3539297) (lf 3539297))) (node (node (lf 97318121808009) (lf 9371765728147973521432) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929432590) (lf 141296640311308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204310323383) (lf 7305649321597894688782) (lf 140204310323383) (lf 140204310323383)) (lf 1080953530968047640))) (node (node (node (lf 9887797121271134789636) (lf 927840490224205876) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 65424633159703) (lf 9372080982320913285148) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254427492562) (lf 11006910500) (lf 135254427492562) (lf 135254427492562)) (node (lf 3416479) (lf 14093533206) (lf 3416479) (lf 3416479))) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 9372026947921477763116) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 141304022384750) (lf 16980353229) (lf 16980353229)) (node (lf 3424567) (lf 16509747238) (lf 3424567) (lf 3424567))) (node (node (lf 17044242358287) (lf 9150296712871999160344) (lf 17044242358287) (lf 17044242358287)) (node (lf 1477229061658451976) (lf 9372026973210245202010) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7315497005) (lf 84671790792716) (lf 7315497005) (lf 7315497005)) (lf 3449251)) (node (node (lf 7315234829) (lf 8043708241229526974488) (lf 7315234829) (lf 7315234829)) (node (lf 7583965261) (lf 945844441963970574) (lf 7583965261) (lf 7583965261)) (node (lf 16712114361) (lf 134149948997646) (lf 16712114361) (lf 16712114361)) (lf 981874339434151964)))) (node (node (node (node (lf 1335443) (lf 1144003926154002462) (lf 1335443) (lf 1335443)) (node (lf 12752126127) (lf 7822131141761518780444) (lf 12752126127) (lf 12752126127)) (node (lf 185823237144659) (lf 2105364) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372076526007534436538) (lf 891802890870751252) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 113809185431687) (lf 954865386523361338) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639129) (lf 8043600158137004769310) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 13288874054) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 111061009776666) (lf 3277077) (lf 3277077))) (node (node (lf 972878685320454280) (lf 8043492064049366286352) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516153) (lf 7896026217641687826484) (lf 516153) (lf 516153)) (node (lf 729121) (lf 891787497707847688) (lf 729121) (lf 729121)) (node (lf 3539273) (lf 134153975529546) (lf 3539273) (lf 3539273))) (node (node (lf 270361) (lf 7600833261072361553944) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 891801246032773128) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157)) (lf 734173610343907344))) (node (node (node (lf 22541666164741) (lf 819749701120606252) (lf 22541666164741) (lf 22541666164741)) (node (lf 11879702701) (lf 7527055294175667142684) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 2105366) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 115457138711704186634616894) (lf 16375513108) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26939175854089) (lf 1080976071694614604) (lf 26939175854089) (lf 26939175854089)) (node (lf 104466222637210) (lf 8855419026968287068190) (lf 104466222637210) (lf 104466222637210)) (node (lf 121510733373595) (lf 141300532609094) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 115459727441956) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603019) (lf 9372026932528314974224) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105529) (lf 9372080996614564446262) (lf 2105529) (lf 2105529)) (node (lf 1925283) (lf 111059801817096) (lf 1925283) (lf 1925283)) (node (lf 3424597) (lf 137455329034356) (lf 3424597) (lf 3424597))) (node (node (lf 98967322140834) (lf 7379508360984463310872) (lf 98967322140834) (lf 98967322140834)) (node (lf 14832738507) (lf 738678858970333196) (lf 14832738507) (lf 14832738507)) (node (lf 1135043461982617780) (lf 738668406630416398) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 734173610880778264))) (node (node (node (lf 900812294652559497) (lf 918829992434565166) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103366442524836) (lf 9371783744745506291740) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426781003799) (lf 909815645750247450) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105585) (lf 891802890870751254) (lf 2105585) (lf 2105585))) (node (node (lf 7674638256168252850312) (lf 1117010366271782998) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 9372080988917983051816) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 115459526344786) (lf 8389369941) (lf 8389369941)) (node (lf 3506473) (lf 9224317882944665042980) (lf 3506473) (lf 3506473))) (node (node (lf 85835946946058649289785356) (lf 6346391613663047041048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 179226167328839) (lf 9372081008709192351820) (lf 179226167328839) (lf 179226167328839)) (node (lf 136355549855912) (lf 738667307118788620) (lf 136355549855912) (lf 136355549855912)) (lf 3342703)) (node (node (lf 11342749833) (lf 8043618169236979400728) (lf 11342749833) (lf 11342749833)) (node (lf 113813078204559) (lf 88520215658510) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372063017957968232630) (lf 738668411596603406) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 734173611149213724))) (node (node (node (lf 112711552966797) (lf 1116991674574110772) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682408119) (lf 6862963501421172195358) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401685) (lf 1107975679092113444) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 16509747222) (lf 3547567) (lf 3547567))) (node (node (lf 1252030385236410391) (lf 7600743184681767469072) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 9150404811357684154414) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 630578715964833800) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 115455969345574) (lf 3506491) (lf 3506491))) (node (node (lf 52228882915343) (lf 6641584554839210524696) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512009) (lf 9372081032898448162936) (lf 13490512009) (lf 13490512009)) (node (lf 62129856700463) (lf 7453223273088327909388) (lf 62129856700463) (lf 62129856700463)) (lf 3187075)) (node (node (lf 103915460010125) (lf 7896161310237346398232) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965201) (lf 141296774529038) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 891790798927478798) (lf 69827377979483) (lf 69827377979483)) (lf 1144003926019784732)))) (node (node (node (node (lf 2483101701) (lf 819747502097350696) (lf 2483101701) (lf 2483101701)) (node (lf 12752117902) (lf 9150296715071022415900) (lf 12752117902) (lf 12752117902)) (node (lf 118211795902611) (lf 10805411860) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672658288700) (lf 1098968476816801812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96217938911367) (lf 1116994973108994106) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622837) (lf 7822257243650597011486) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 2105454) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 134150754304026) (lf 3293463) (lf 3293463))) (node (node (lf 50029859676187) (lf 7895981161854204739600) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 9372080995515052818484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 84671522357256) (lf 2105565) (lf 2105565)) (node (lf 3293515) (lf 14093762642) (lf 3293515) (lf 3293515))) (node (node (lf 1319065) (lf 6715398552731947221016) (lf 1319065) (lf 1319065)) (node (lf 120410416439435) (lf 1157540562082611208) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528305913909) (lf 891789699415851020) (lf 66528305913909) (lf 66528305913909)) (lf 810737552788455440))) (node (node (node (lf 40134926082057) (lf 927836092177694764) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 6863008536317934354460) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 141301337702422) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754603163894) (lf 1107994367903711252) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 82209907429036952849072136) (lf 963883580894396494) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451571470490) (lf 9372026940224896368670) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407790235) (lf 1157560357452955718) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359007) (lf 135250937036836) (lf 3359007) (lf 3359007))) (node (node (lf 6862900449933387776138) (lf 6346382606463792283672) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445588753034933305504) (lf 9298086856935755857978) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 892965) (lf 134149546344456) (lf 892965) (lf 892965)) (node (lf 3539291) (lf 909835983762571334) (lf 3539291) (lf 3539291))) (node (node (lf 161631296618535) (lf 7379517368183718068248) (lf 161631296618535) (lf 161631296618535)) (node (lf 14832738445) (lf 10805673996) (lf 14832738445) (lf 14832738445)) (node (lf 66528440148023) (lf 9529638926) (lf 66528440148023) (lf 66528440148023)) (lf 810737553325326360))) (node (node (node (lf 10403045515) (lf 1080959579020197934) (lf 10403045515) (lf 10403045515)) (node (lf 134153036538020) (lf 8043744272225569259548) (lf 134153036538020) (lf 134153036538020)) (node (lf 103367511432038939215151174) (lf 141297579835418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 108856349081622) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 1135026963804553306) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 9371729710346070769708) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 10805428332) (lf 8389369885) (lf 8389369885)) (node (lf 3309867) (lf 1098968476817408036) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736230924) (lf 6862900447727854010392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118210990497927) (lf 9372062995410194464846) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 909804095509004300) (lf 16846250187) (lf 16846250187)) (lf 3457393)) (node (node (lf 19998818348) (lf 8043681219631762702360) (lf 19998818348) (lf 19998818348)) (node (lf 114363102445710) (lf 725164211931660302) (lf 114363102445710) (lf 114363102445710)) (node (lf 2039929) (lf 909805195020779534) (lf 2039929) (lf 2039929)) (lf 810737553593761820))) (node (node (node (lf 918828892453707914) (lf 918834390481076278) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515577) (lf 8043555122140730982430) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 141300532297766) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 1108000964973576214) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 6420169578360718196752) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 8855274920576303972398) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 9076428662987640897544) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 134148204101670) (lf 3440961) (lf 3440961))) (node (node (lf 86440483642843358226989070) (lf 7527028270378879615000) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1712329) (lf 725156514947497992) (lf 1712329) (lf 1712329)) (node (lf 1974385) (lf 9002749775282748817420) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 103365905588364) (lf 9372026936926361485336) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448465) (lf 1157562552718147598) (lf 14027448465) (lf 14027448465)) (node (lf 140204713140459) (lf 945833994321805326) (lf 140204713140459) (lf 140204713140459)) (lf 810737553727979550)))) (node (node (node (node (lf 9597689991) (lf 963862690173468712) (lf 9597689991) (lf 9597689991)) (node (lf 3288719377) (lf 7379454319987958022172) (lf 3288719377) (lf 3288719377)) (node (lf 133605361344659) (lf 141303619682324) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067245757) (lf 7248068628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6420178585566483398790) (lf 963880282359513160) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 17248993398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473689) (lf 1125984577426128922) (lf 3473689) (lf 3473689))) (node (node (lf 1270064574955225115) (lf 7527055287578597376016) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564833) (lf 7896134305132256542774) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 738665113061720072) (lf 1777825) (lf 1777825)) (node (lf 3490125) (lf 901228) (lf 3490125) (lf 3490125))) (node (node (lf 29140078370853) (lf 7600842268271616311320) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173263995018) (lf 141296371875848) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104933028053) (lf 945832894810177548) (lf 139104933028053) (lf 139104933028053)) (lf 918823943845543952))) (node (node (node (lf 110510650499207) (lf 1080958479508570156) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686377) (lf 7379535384781250838556) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 134151224066070) (lf 16443449557) (lf 16443449557)) (node (lf 2105473) (lf 1108000964973576212) (lf 2105473) (lf 2105473))) (node (node (lf 114908697059469) (lf 1135020366734786638) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124077) (lf 7379517376979811090472) (lf 4094124077) (lf 4094124077)) (node (lf 1126020867820175514) (lf 141300801044554) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3522847) (lf 891802893421166628) (lf 3522847) (lf 3522847))) (node (node (lf 8043618171440365453450) (lf 7379400274593406222360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1671368) (lf 9150566947541339553850) (lf 1671368) (lf 1671368)) (node (lf 16577781959) (lf 9002902895471056437256) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 1107994367904022598) (lf 3440993) (lf 3440993))) (node (node (lf 26940786663461) (lf 7896026202248525037592) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435743043599) (lf 1157540562351046668) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775308983) (lf 78072707727374) (lf 136905775308983) (lf 136905775308983)) (lf 927831143637172248))) (node (node (node (lf 24740957921293) (lf 819754099167117364) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 9150566931048665137180) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 90170758316068) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293443) (lf 134148203528214) (lf 3293443) (lf 3293443))) (node (node (lf 46731190509573) (lf 1135043456478969976) (lf 46731190509573) (lf 46731190509573)) (node (lf 12684992669) (lf 7600977387255553949740) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 141303753916524) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 14093533222) (lf 3506477) (lf 3506477))) (node (node (lf 990895282853224602) (lf 7822131139562495524888) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1035945575462789254) (lf 9150666042126304673878) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194605) (lf 1098955282677137420) (lf 7584194605) (lf 7584194605)) (lf 3252619)) (node (node (lf 3288703013) (lf 9371846792941266337816) (lf 3288703013) (lf 3288703013)) (node (lf 5436465225) (lf 891801246435426318) (lf 5436465225) (lf 5436465225)) (node (lf 16712130805) (lf 111060204470286) (lf 16712130805) (lf 16712130805)) (lf 918823944650850332))) (node (node (node (lf 43432789811215) (lf 981884785264377910) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 7600842271570151194654) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 141301337702438) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 90170288537626) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 8043483056850111528976) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325087) (lf 8855364992568851546158) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 639585916427550728) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 13288439878) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 8043537104443686584344) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646729) (lf 88519813005320) (lf 1646729) (lf 1646729)) (node (lf 140753663295664) (lf 76973062012940) (lf 140753663295664) (lf 140753663295664)) (lf 3539325)) (node (node (lf 3288719375) (lf 6346391615862070296604) (lf 3288719375) (lf 3288719375)) (node (lf 16174948553) (lf 84671052595220) (lf 16174948553) (lf 16174948553)) (node (lf 140204578791643) (lf 1107963581578461198) (lf 140204578791643) (lf 140204578791643)) (lf 918823944785068062))))) (node (node (node (node (node (lf 1335431) (lf 1080953531370700830) (lf 1335431) (lf 1335431)) (node (lf 7449468943) (lf 7379409283991684235292) (lf 7449468943) (lf 7449468943)) (node (lf 50033618231379) (lf 17247289364) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372081034555501002938) (lf 10334978068) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1216014783430770703) (lf 900822190994817082) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639513) (lf 7896017198347805163550) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 134151224066086) (lf 14564368585) (lf 14564368585)) (node (lf 3522833) (lf 9224110711864247484442) (lf 3522833) (lf 3522833))) (node (node (lf 101165808427144) (lf 7526983229984559317008) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819226783) (lf 9372026949020989390894) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 738665108095549448) (lf 761945) (lf 761945)) (node (lf 3342663) (lf 115462277578826) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 6420241640352802766872) (lf 1318945) (lf 1318945)) (node (lf 181424653697099) (lf 88519813152776) (lf 181424653697099) (lf 181424653697099)) (node (lf 16577880275) (lf 115458116829196) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 13745036271621) (lf 1144006675268616232) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288670225) (lf 9297933718055750565916) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954113170) (lf 141298250317846) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2089087) (lf 14093533204) (lf 2089087) (lf 2089087))) (node (node (lf 7600842271574514024582) (lf 927853684363739212) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11585104751533025091610) (lf 7896134291938117009438) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439179) (lf 945864784204152902) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 1098968476816818212) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 7600977371862391160848) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105533) (lf 9371909859828724056118) (lf 2105533) (lf 2105533)) (node (lf 1990887) (lf 74774172975112) (lf 1990887) (lf 1990887)) (node (lf 3293523) (lf 16509747310) (lf 3293523) (lf 3293523))) (node (node (lf 3020201989) (lf 9297942723055982067736) (lf 3020201989) (lf 3020201989)) (node (lf 12249124504285802504204) (lf 725157614727577612) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135043461982863540) (lf 1107962482066817036) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1116982327450206224))) (node (node (node (lf 900803498022609030) (lf 819750800632234030) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 93091568025198314593222676) (lf 8855274910680699322396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 10335821850) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105599) (lf 10334978070) (lf 2105599) (lf 2105599))) (node (node (lf 114910844559497) (lf 1135023665269669972) (lf 114910844559497) (lf 114910844559497)) (node (lf 8389107765) (lf 9150485872852442087464) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 1107996569813041226) (lf 8389369947) (lf 8389369947)) (node (lf 3326247) (lf 9224281854147646013476) (lf 3326247) (lf 3326247))) (node (node (lf 51129237069845) (lf 9297861658262689251352) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762757857351) (lf 9372026963314640552008) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16174882985) (lf 639588120148426764) (lf 16174882985) (lf 16174882985)) (node (lf 3211631) (lf 1108000964973805650) (lf 3211631) (lf 3211631))) (node (node (lf 11879653541) (lf 7379535382582227583000) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 1098966829160628236) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204310192311) (lf 7453223274187839537166) (lf 140204310192311) (lf 140204310192311)) (lf 1116982327987077144))) (node (node (node (lf 95118293049483) (lf 954862087988478004) (lf 95118293049483) (lf 95118293049483)) (node (lf 11437512784544570728470) (lf 6862945487022662680606) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135254427492550) (lf 891802896977936420) (lf 135254427492550) (lf 135254427492550)) (node (lf 3449251) (lf 884758) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 9372080991117006307372) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 1108019659557224564) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 16778215462) (lf 3522871) (lf 3522871))) (node (node (lf 34636696870935) (lf 9297870665461944008728) (lf 34636696870935) (lf 34636696870935)) (node (lf 14027399367) (lf 9372081016405773746266) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 693631315676971020) (lf 68726792233005) (lf 68726792233005)) (lf 3473785)) (node (node (lf 59926403915789) (lf 9150512885654113337368) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 88520216379406) (lf 5436448785) (lf 5436448785)) (node (lf 16711884985) (lf 135249460641806) (lf 16711884985) (lf 16711884985)) (lf 1080953531236483100)))) (node (node (node (node (lf 89070240874630) (lf 774711505823563816) (lf 89070240874630) (lf 89070240874630)) (node (lf 11812593806) (lf 7895918118056491204636) (lf 11812593806) (lf 11812593806)) (node (lf 185823505580115) (lf 108862456250388) (lf 185823505580115) (lf 185823505580115)) (node (lf 2072701) (lf 909817289648668692) (lf 2072701) (lf 2072701))) (node (node (lf 96217938927759) (lf 963872585778118714) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 7379535385880762466334) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 14094180434) (lf 14564270233) (lf 14564270233)) (node (lf 3211543) (lf 115459056353306) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320454280) (lf 6420223621556246741008) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516145) (lf 9371765743541136310324) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 909801896485765128) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195211) (lf 135253487173706) (lf 3195211) (lf 3195211))) (node (node (lf 270353) (lf 7895981166252251250712) (lf 270353) (lf 270353)) (node (lf 129206509478091) (lf 1157533965012746248) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389599349) (lf 135249326424076) (lf 8389599349) (lf 8389599349)) (lf 756694357259911184))) (node (node (node (lf 22541666230281) (lf 837764099630121004) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 7600842270470639566876) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 141300532297750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 115457138711704186097745982) (lf 16509747220) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 44531361898505) (lf 1117004868713644108) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451705696443) (lf 9150566932148176764958) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407855819) (lf 108862456578118) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 11006738468) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 9372080975723843518480) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450145) (lf 8043681238323460374586) (lf 1450145) (lf 1450145)) (node (lf 1990819) (lf 115457848393736) (lf 1990819) (lf 1990819)) (node (lf 3359063) (lf 137455463252086) (lf 3359063) (lf 3359063))) (node (node (lf 98967590576290) (lf 7600869289869380583448) (lf 98967590576290) (lf 98967590576290)) (node (lf 13758980237) (lf 1157515273583230988) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 9529622542) (lf 2023543) (lf 2023543)) (lf 756694357796782104))) (node (node (node (lf 9597722763) (lf 927837191689322542) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520925860) (lf 8043681221830785957916) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907527) (lf 945844442769276954) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 90167335747606) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252833928) (lf 1135024764781297750) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 7527055302971760164908) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 141301337931858) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 90167336337444) (lf 3195179) (lf 3195179))) (node (node (lf 85837127537679366701088780) (lf 6420178589958019465240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 9150548944137946316878) (lf 118211393167559) (lf 118211393167559)) (node (lf 131956832010408) (lf 76968364245004) (lf 131956832010408) (lf 131956832010408)) (lf 3375473)) (node (node (lf 12416524425) (lf 7600959361861928157208) (lf 12416524425) (lf 12416524425)) (node (lf 114363102478534) (lf 141296773791758) (lf 114363102478534) (lf 114363102478534)) (node (lf 9150697582724241866934) (lf 9002749776382260445198) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 756694358065217564))) (node (node (node (lf 774704907479523466) (lf 1135006073083625524) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16510288055) (lf 7527046288075924013086) (lf 16510288055) (lf 16510288055)) (node (lf 5973401673) (lf 1318950) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 16778215446) (lf 3383707) (lf 3383707))) (node (node (lf 1252047977422454807) (lf 7895891089861657165840) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309023) (lf 9371765740242601426990) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 630578717172793352) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 115456103563302) (lf 3350935) (lf 3350935))) (node (node (lf 52231030431771) (lf 6715371531134182948888) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399367) (lf 88520082333708) (lf 14027399367) (lf 14027399367)) (node (lf 69826438094895) (lf 7748371178268217606156) (lf 69826438094895) (lf 69826438094895)) (lf 3219847)) (node (node (lf 846773498580074636) (lf 8043744270026546003992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 1098966829294845966) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 9076689875064563744782) (lf 69827377979451) (lf 69827377979451)) (lf 756694358199435294)))) (node (node (node (node (lf 1409392645) (lf 837761900606865448) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 9297870667660967264284) (lf 1450033) (lf 1450033)) (node (lf 120410819158163) (lf 17247862804) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792889672121417788) (lf 1107975676205760532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 113810124955783) (lf 1135009371618508858) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416524441) (lf 7896044219945569435678) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 17248977012) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375385) (lf 135250265948186) (lf 3375385) (lf 3375385))) (node (node (lf 50031738724379) (lf 9371720687753653223440) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 8043618185729653817398) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 90169080578056) (lf 1810593) (lf 1810593)) (node (lf 3342667) (lf 134154512400466) (lf 3342667) (lf 3342667))) (node (node (lf 1319057) (lf 6862972505321892069400) (lf 1319057) (lf 1319057)) (node (lf 1053962173398221003) (lf 88519813726216) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8389566517) (lf 9002902897670079692812) (lf 8389566517) (lf 8389566517)) (lf 819744752043212816))) (node (node (node (lf 9740205143287027277828) (lf 954857689941966892) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879686289) (lf 7896026204447548293148) (lf 11879686289) (lf 11879686289)) (node (lf 14832804051) (lf 10805411862) (lf 14832804051) (lf 14832804051)) (node (lf 1153061709118619838) (lf 945866977925742612) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 82209907429036952849055752) (lf 981897979403911246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451705688218) (lf 9372080983420424912926) (lf 137451705688218) (lf 137451705688218)) (node (lf 1126020867820241098) (lf 1126008769299300422) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408159) (lf 137449960325156) (lf 3408159) (lf 3408159))) (node (node (lf 8043492070650799079562) (lf 6420169582758764707864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295867593) (lf 9371873833230728282170) (lf 14295867593) (lf 14295867593)) (node (lf 958501) (lf 135249057988616) (lf 958501) (lf 958501)) (node (lf 3318163) (lf 945864780647383110) (lf 3318163) (lf 3318163))) (node (node (lf 161631833489447) (lf 7527091320773662916632) (lf 161631833489447) (lf 161631833489447)) (node (lf 990906280989769868) (lf 891801246301208588) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826975031351) (lf 891790796242731022) (lf 69826975031351) (lf 69826975031351)) (lf 819744752580083736))) (node (node (node (lf 13624270987) (lf 1116988376039227438) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520925860) (lf 9298122869240100470812) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151126) (lf 1098966830100152346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 115454224154646) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 1144034163059310682) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 6862999537914772619308) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 17247879276) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 9224480012531250675748) (lf 3326251) (lf 3326251))) (node (node (lf 103914386186381) (lf 7379409281792660979736) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 9372081009808703979598) (lf 118211393151111) (lf 118211393151111)) (node (lf 16779141322) (lf 945832893064839180) (lf 16779141322) (lf 16779141322)) (lf 3482023)) (node (node (lf 19998916652) (lf 8855337958876459368472) (lf 19998916652) (lf 19998916652)) (node (lf 113813011087502) (lf 88520215805966) (lf 113813011087502) (lf 113813011087502)) (node (lf 113643749955258445950812216) (lf 945833992576614414) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819744752848519196))) (node (node (node (lf 918828892453732493) (lf 927841589735833654) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655861) (lf 6715398556030482104350) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 111061479538726) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 135247849947158) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 6862891436130552741904) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 9297996778346138517550) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 639585915219591176) (lf 8523604055) (lf 8523604055)) (node (lf 3473729) (lf 135247849963558) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614550798358) (lf 7600815246673852039192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027399305) (lf 1157502079175065608) (lf 14027399305) (lf 14027399305)) (node (lf 111225898279995991998988336) (lf 9076536751577721241612) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3441021)) (node (node (lf 103365704188044) (lf 9372062965723380514840) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027432137) (lf 10804707348) (lf 14027432137) (lf 14027432137)) (node (lf 140204713140443) (lf 945833994456023054) (lf 140204713140443) (lf 140204713140443)) (lf 819744752982736926)))) (node (node (node (node (lf 13355786375) (lf 981877088682983464) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 8043537106642709839900) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970954121427) (lf 135250735710228) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1153060609606975708) (lf 7382286356) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7600770206283894702214) (lf 981894680869027912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094124059) (lf 9297996769550045495326) (lf 4094124059) (lf 4094124059)) (node (lf 67626072694811) (lf 16778215457) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490073) (lf 11006165028) (lf 3490073) (lf 3490073))) (node (node (lf 1270064576834273307) (lf 7600842263873569800208) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105535) (lf 9150512902146787754038) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 9076536749378697986056) (lf 2105553) (lf 2105553)) (node (lf 3359055) (lf 16375513196) (lf 3359055) (lf 3359055))) (node (node (lf 24741763391493) (lf 7822203197156533583896) (lf 24741763391493) (lf 24741763391493)) (node (lf 1053962173398212746) (lf 1157559253780561928) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104933028021) (lf 945832894944395276) (lf 139104933028021) (lf 139104933028021)) (lf 927831143100301328))) (node (node (node (lf 110512261111943) (lf 1116987276527599660) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686353) (lf 7527109337371195686940) (lf 16174686353) (lf 16174686353)) (node (lf 16443482325) (lf 141303753916438) (lf 16443482325) (lf 16443482325)) (node (lf 1056895) (lf 137447141638164) (lf 1056895) (lf 1056895))) (node (node (lf 97316511015049) (lf 1144027565989544014) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124061) (lf 9371765736944066543656) (lf 4094124061) (lf 4094124061)) (node (lf 1126020317460381850) (lf 111061479833674) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 891802893555384356) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 7526974227183351070744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1736904) (lf 9298140900131284402234) (lf 1736904) (lf 1736904)) (node (lf 16711999689) (lf 9076689871766028861448) (lf 16711999689) (lf 16711999689)) (node (lf 3473761) (lf 1107994367904038982) (lf 3473761) (lf 3473761))) (node (node (lf 31338833174565) (lf 8043600154838469885976) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556239) (lf 88520082161676) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204310421719) (lf 693632415322816526) (lf 140204310421719) (lf 140204310421719)) (lf 954852741401444376))) (node (node (node (lf 42333143965709) (lf 837768497676632116) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508503) (lf 9298140883638609985564) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 141298250334244) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 135247849373718) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 1144050655733727352) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 8855364991469339918380) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 137449758998636) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 884774) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615939724) (lf 7895918115857467949080) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575865442438) (lf 9372026971011221946454) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727060930637) (lf 1107962482066096140) (lf 68727060930637) (lf 68727060930637)) (lf 3375481)) (node (node (lf 4094009381) (lf 7600977376260437671960) (lf 4094009381) (lf 4094009381)) (node (lf 7583965263) (lf 1157533965415399438) (lf 7583965263) (lf 7583965263)) (node (lf 16712130777) (lf 115458251046926) (lf 16712130777) (lf 16712130777)) (lf 927831143905607708))) (node (node (node (lf 43433863553039) (lf 1080963977066709046) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 8043564129339985739806) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 10805411878) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 7453223280784909303834) (lf 3408145) (lf 3408145))) (node (node (lf 48929945329673) (lf 9371648630159615164432) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325179) (lf 9298086850338686091310) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 738665108095533064) (lf 8523603999) (lf 8523603999)) (node (lf 3211591) (lf 13288456262) (lf 3211591) (lf 3211591))) (node (node (lf 855771900802187406) (lf 8855193843688383250456) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14027399305) (lf 141296371138568) (lf 14027399305) (lf 14027399305)) (node (lf 16577896691) (lf 76973196230668) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 4228243495) (lf 6420178592157042720796) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 141297579147284) (lf 14027399313) (lf 14027399313)) (node (lf 140204578660539) (lf 90162369576980) (lf 140204578660539) (lf 140204578660539)) (lf 927831144039825438))))))
set_option maxRecDepth 524288 in
private def p27299 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40661f8836b07a9405e0c78fe5132e3f7c7f086af84ee1aba80ac19100f206122e6c5cd0a4e1742809cfe31a994046028806e931b16142e44987930e01fc4c649f78c7e190c4fb4fd9801201bc7ec500f8cda1d12806c63f201726d44d68245138d40260378fd503323532329c19100f20094329900786320612802c5d91f9b199c3b146a3829e1a3e28786ad0eea1cea329c191020d10b6261842c82833efc0a640ed8056009c01480ad015e063c03c8013002a04440b2814101da0c64190832b02fe3f34498894b05220a2c14c895112a62594321824502361a8c329868f01de057426084dd09c625844ae842d89da10b27f4c33700e5091617282449f9b0cac0128fcc84c7190c12386df0cca1bcc3b0831504c6175a076c14102ca044401380251f8e3fa4498819301da0c5c0ae900389c6400627383409fff0fdc1ea4ffd8326139c036815e885b11b4203850f085a3fee39d87418eea1caa335c66b0e82143a7fcc2fb12aa0b8c180830912a625a47fbc63f048903b60b28027004a005400880af015a00a408881411f8e3fa44988193129603b416c815d09c6139c2748fd312b2259c4a682cb0db91b6e324864b0c9a259c4b28963099a0b2c2c884750ac210c40f4872d0eca1b6a7e9cfd300da0d02076c025002a0044009818f015e02b40148027005604440b281411f8e3fa44ab894b0f5a24c44a880ed1ff20ae416e82e1129a259c36e8959066e25742cc81af1fee38527fcc19302ba0cd427384e9046a25644b3894d058e1b727fbc5490b591c762358481091a121c4af896512ba0a042ca84cd08a11b76268856703d20e9c36e87430e393fd613b85b7062a3e8c7f9c6f11fe31e043bf4fef871a12e2076c013002a18f432386490c9625a44b38965058e164c14082470dbe1994379831505d60bc408d80ed0d463fb63b7868e85eb18f432386490c9625a44b3896505ea3fae16382811fbb164c7ee4fe9822201e47f3c19103013f6e4cc807f139d3b362d985b713e13b1e766849d1d8d091615d8277062a3f6c12249a9935201fc4f54fe5932a01fc4dc4fe383320dac7c34fe1932601fc4d74fdf926e01fc4a04fdd848e0c547edc6df0eea1bca228c64308621cac332873b0ec2143c22885d68d4b1d743524fd99a9a00340d74fd78a9225927eac1af1a993f4e11a82d703522ebe5d78bad06691abe16286ae9fa306547d9851b06693f3e2c285309f9b0a5c7e24fcb83520b5c12746af85ca1abc1224fc9862e0c6c0f84fc7832a041a0bfc19102fd265e4e4807f132d3f165348fc3891e04227e0ca67052e25520a0c013028238627dfc6b3062a19ac37c4fbd980a301c19a4fbb89ca1892564c9831f6a2b227dccee30a663b7a53dca7b1f6a253a369c6a70e921b4a7dbc3a107113ed60ca848f02193ece0ca810c8cef021c1c386770ede1c3a7d8c53d1f0f008c00746bf9f0e1afa7d7c3891f5b1c443914f8b88963e2c1a54fa1859a3e827d5c75d0cf13ea61a48fa78dfe194c38783868cb7099432d4fa586d614f41ac46318c7e13ec3184fa38c7e18c27d0c64109aa0c540aa86f31ecb1dd43564c0b8c8a15e4361c3150eaa1d5c37b469386d60d6232dc0ed0d26196c36181b68e5f000c1af471f8f021cba370c74f0a131e0438f450180a60ebc0384141828200a422ac20103673d940ea41418052009c0b282010366098412d80ad031e004c00882c90282055435686650de60c540098c0a828305940138029040206cc132825b04c21b8407782c9002600440c780ad03b6050405484c909a606d435f86c10ca6195c38787210cf20e24043845507863e846c544558992142418a86f10cde1cbc26785070a02103c22a4fa180de014c71246e1840200a4349865b0d8606d2357c6df0dc2199433386f30d5e0c542848154836706cc07686c31f3f1d24349413186660c7c09881829f3b0cc418f820c9eef161c7bb47058e6e1c1236bcf8300023db435246638cc61b5a7cdc6d50cbb000432f865c9ecf0e2c7b381d89f33198c3634f978d8e0d347cac6630e0d3e4e3b786769f231934325854b0a9a0d840dd8349036a1c1439b86c49f1f3e241a64f8d88920d347c5c4111f131bfc7c3c76f0e411c463ae87109ec70dac1ae4b05960a3d8c3b6c5810ed93e161d783408edb325c2998c908d131db43444f838286047a393c7370e4d3e061c683409eff1d243924f7d86d6152a7bdc20303a93d8e32486471ec53de610481b89ec73d8c3024f778c963dd6323832d063e09a42e540e38286005c0714f73849a169a339c76d0ce53dc61c48f6f80021c447b6c75d0ca93dae01e80cc9ed302e400e804f01412c262db8b0896ab16d45aa4f678daa3d6639b8714960b1924323852b0aaa3d8c3038b05192133861dd8cc5871632f61a68f570e1d2c1665e851509720c7c198820d0a56192c3248b050a663d9c6704b05892a14941018b050ca61afc326864b1eb206d2582c6cf0e1e07541c4864d0c92158c2b38b04997b145425c852b197a192c3248533198a3d9e21d85a49ecb1b3c32986bf03693d8e193831f05593d860a180649ebf013c00e800e9ebb013c0074f5b8c960cc4196854b0a9a0df40e84f59837615327abc76f0dfd1b463ae86d09eab06e43678f538ede1afa7a8c3bb069930ee1018c3a9e9f080c0ec4f4d840606e27a5c3bb0715) (q (ReplayFast.packedGroup 6 0x60431842f592a21eb40c9818f00f212b453d82f508d61444240848d090e1c744af896512ba259c32182810b2a10b4170845112c20574265812b025a3f844ac42f592a20bd4499493d8326148a49bcffd12b10cee15d85f3067524ce1f881932006148a083c193020d1a8e18082688843108425c413b824603b40158027005202b40c78013002204ec13a8937126625cc5348a1d05260a6c0b88abb0d462b1a499c27505220a5c14c89ad12ae24f449989d8926f04ec19483190246009c0148079004a24dc4b8894b00f608444b549858c8619144c0854312fd25c61958fc2926f04ec194831904ea048c0768027015a01e4009801105220a2c14b8299041624da4a7c079024924de0c7865b126e01ec176893112a21a8c4b24937929e24dc4c989a5126705c4351c2c50c8605020a6c07f00fa253a09dc12301da00ac0138029015e063c0098011004a04ec0a6897314d228747d9817308d6122c2488ac3158e133c32186a2829b04ec09180ed004e00a40c780a900f2004c0088015004a3ed44a587af126601ec0b8817300fa25ac4bb814d12e22eac6a68ba9035a06ac32f82d7045a04e44c1c2fb066925c600a8011002600947da894b126625dc0a683f100a201c44b8831d063e0bec180813912de13640758523090225ea4b8d0110eff08b410846538b0214c20a7c38d07a505363d78bfb1c0a2ffc5fe81ad0356197c11682d712fa0cd4264830905f60c040a7898512e225bc35585f301d619bc4bd877f09020d3c23385af0c5904ee09180ed0056009c056818f015201e40098011002a194c4ca813b12ae01ec0b88999029a2eac4c18317132d05360098015202236847c08fda82770534054899502763e040098fd9802235427eac6ff06953e0618b90111aab06a4126413b829a00540088013015226545e3813a982b121c22044ad895a38ea5e3c235178d04ee8088d50827304ec00481388cbf0fc432f4bc783520b5c6014bbf977e14cc5e34715845e3f8c0e846af8b0a09b20a6c9950ca6048c01380ad031e01e40098011002a05340048715182a0c7418f82fb060204ec7c0807d0d5e0fc460d83411fe626a260dc31f063a355260ac715002a004400980a9029a3f6403c8da0928330542998c1a8d5f25044d789c90d5e26e27c0c93112a6255435789509b4308d410547158022004c38a8d509aab136433bc38d0ced1c56054814d001201e40918653004a009c01584ad1c760dac7ff465f9fe63e0433b44ad80fe01f453d414d8ca6265409180ed004e02b40c78013002200540128fdf06363ec40a681fb05f604e409a849500a201647ea8d5503b6075436a865f0e2a36841c5414d829a01446a8414d86363ec418f831d00f204dc09a82ff029a0fc480d83d1095a3e067c089a9890e148a0a6c14d0c7e26a27efc653132a048c01380ad00f2004c0088015004a260c03c8fdf0016014402c8bab1faa2ea411a833505a204e47f286771fe7135c26c83409fcb09a480b4fdf815204d480482d1046a3f7c601cc0318020cd27f0c3f720360e341e84fdf80f23f8a7edc30905f60c048064e3b92b601ec4ce4da180fa3fe44a84d998de60c524cbc30905f60c04811900c932b03b40098e06930f03ac4dc414d85c6063c7ef8fe1058a053435686650de60c541409020930708bc108467787e24074291465b92a601ec4ca4653804a3f1a210c4210846162425e44db871a0eda091c0790322401c091433b8c5a06067f98314824b0ca418c820a8247194c0c8802b004e00a403c9015060e136c19d89730f5e25ac03f897707e2060409181250ced0cee26d901506160c1c18182fd063e0c6c1718653032200ac01380ad015e063c03c8013002a00947d8865b0302048c0928129130627744e38999136a40344ea863f0be613c419d89870a4611ac4cb89d90b6609f4316877f0cde1bc43af83150bae0af42c68fcb1311265e244848313a210b44e9498789e218fc1f989d70ad618bc273c77f0cde1d3c2bc433b89c6139c19d498387e219de80d83d48cb7009c3299015060e0054009818f015a0bf44cb83031fca0c2c4d4863f048a3f840158fdb004a0c6c26d831f0322058c05480790022060409181250252196c240848d090e3b342e686e90742260c036898706d23e1471a8e3b03a60ef433b4983890e12044cb8d7706d206a42108d99130e368422581d31341196e4d48fe51f6202a403c85490cb6407c4c183f70b661ba27d8c19903a1260e2e68fb10b96161c007835508c51ba670b8d5f035201ca32dc52302b2404a26dd01506160c1c18182fd063e0b8c329819101da00ac0138029015a063c00980110cb625cc499898512e225bc4b5863f057e01fc0a689770d561ab41f8866f0cca1ba4379831504fa2604153848d0be617bc291897d09b6260a32dd01506160c0c17e831f062e0b8c329819102c603b40158027015a063c03c801300224064811865b0301408e49e89dd138e26d431f82bf029a1aac356866f0cca1ba4379831504fa276415385eb0be617bc4ea89db0b3e136c310465b8cb609442a085490afe172a32dc027005202a40098011049a06a48088d4f0cb6357a810c549203f279c03f89a4a0334054185830706060bf4329802b004e02b40c780790026004400a90172032403680689dc9fff3ffc038501d86d20f4280dc353001d) (ReplayFast.packedGroup 6 0x253c145810700f2053432d8e3b029e01ec07589990c6226820a7c107029a38ec145865b05320a44196832104ea063c4ab895112ca190c1228fc1029e257423a859504c60b0c4a689330902257c216845112c2132c0978936829f053471d812d87e20cb417a410783260a5c146812d020e2af40758ac5090a0422096c29703263f12083c1931f8503b609d81230056009c01480ad015e063c05480790026005401280ed020e252c4b9807b02e205cc03e896b12ee053c096863d0c92192c5648981072a1c544bc43958c9a25fc19b89750abe305a096c2d90f5e064c4c286a312f20cec288848112f603ac216896f12fa0c044c38335045a0e540968970872b064c210815f072a0e3403946a387e20bd60c984e31351053e4b6814f0c7a19243258ac91fd626020a7c96d12e60fc44c282f512f20cec2358481091a25ec4c0842d050216544be84510996053c4ba42f592e6121c17a433b87e2064c800852285eb25cc1f8819309c6148a123c05100e503b609d8193024600ac01380ad015e063c03c8013002a009408380ed12ae1eec03d817102e601f44cc89cf045e091c16c833b066a0bd418482fb060211ac28889dd138e26d407589d308fe120c4e889d90b6626bc4ea89870d4604b4007835700451a8e28882d9095b064c0ae433b8c9a275c32489db063e2f1c4c48561182d0bd616c822f03260cd418482fb060227744e389b5067627642d986a313a211d44d789d5095a0bd2351c19309c6148c273c3ef06790cee19d833e895b0fbc1a0433b85b216841284247845e064c4d68fdb048e0cd431e86490c96276c7f589d8848f0b4c17089db0c821a8c80540ed804a00540088013015e02b4013802b024604ec083819301da063c0548079048e0b64273817102e601f419d846b0a22146c240848d090e12b41178967066a0c2417d83010b9a254c36f89bd13e6272c76689af13de261c60d86da8dbf0c2418085cd13ee0b64075871d138a27044c38c1b0b621b6e36f812d0dd112b603d818f00f212b43d989a1134a267c321842d1346261c4c9433b80fa05cc0b8818f015201e436d893d0c7a1924325833b0de618c44f389e913c21c5623a87148de71a8c32586470b9a1bcc4de89f31d9a3082379c64b0c8e03ac4e286f31381254e4dd80eb13d90cee18f8bab06762ffa49ec22f05b2064c19a830905f60c042a489f712a618c44f589c91372279c2d9827d127a278423a89af13ca137429183f713be132c4acc50f200a1cf24a9c2d9032608bc19a830905f60c042a489f712ce0fc417a893d0e3a26f44f889f3139627b44f784751d9a26ba38ec0eb137610b44df46db82e601ec0c780a900f212b431889a1127a267c23686db0c7a192432589a7134a1c562c884cd0a1e3fec21846db87e20bd44d1842d0c8615244d244e785b2063c05480790db6139c2888481091a121c4af896512ba190c2168961130e266c36fc19302be1084029871489cf1a8c4a984e712b618c44af854912ca16d438e895312be25942da864307e208bc16c8193066a0bd418489610b9a10b44c1895c89cf1a8c4a986df0c7a191c325864d12d225944b184fb05e216cc2b484e71f451b7e3518953045e0b640c9833505c60c2417d896912aa13ec2a489650b6624f44ae847512b226bc36f8960935f18fc26185f3132b143c4ca862c933704b438a495989f618fc1fb83fd12b2258c2658569132f143c7d189959fe21ce24c1c2d90326138c0ae816100a20cdc37446db831e02a403c84ad0db6146c240848d090e257c4b2895d0c8610b44c18960932725c409683950841261e16c8193025605724c1c1930cbd1b6e1f8863112be15244b28643127a2574216896105ea0c7c36d8fd3129924f616c819309c6057449e816092e3406c7c3493d80a209340d48fe88e3b191c2e68c2086772f1c0288fe885eb064c36f4247804a005400980af015a009c01581230276041c0c7807905ea05c40b9807d0e3a0cec235851b09021234243893d12ce1a8c1178193048e26f44f889ed04ee190c2ca824504c6272c15c8982848f08bc0c980eb138226ec3218281048e1654216833508a226fc2658c1b136d259e4f186a3130d0cee117897112ce0fc42a486310d46064c19d89bd13e2190c12289cb05a60bec19a86470b9a27cc2d98c20867703ac4e082470676191c4e285cd0de716c4610433b83260cd418482fb138a26cc2d8833b137e1b7e26e8522848f0a0432182b905c20c544e186f30b26199436f824692cf08bc0c986a3137209dc4c9854913ce190c12289c905a60cd4324896713d1264e18482fb13d63fdc4e44971935e18c449ec9b101d61a8c4d5471d80f6064c0c78079095a264c38e846b0a22146c240848d090e26844d2899f0c860a042ca842d08a2268c265867713351c761f8807b02e2063c03c8549134a190c140863113421c7449e8649134e259e1638fdc8e3b137427189a3085a267a348c315200a1bd232bc7630bb10cee1408643067518c61f8834f07a90bd60128015002602bc05680270056048c09d8107031e254417a81fb045e3fe413489531fae04ec0c98123004e02b40c78013002a190c14082450c62255404382d30cf20cd432b86490d22259c07782c70b2611c413146318502190c0c9824512aa0b4c19a86470c9219344b4896712c60bc42d982c70ad2))) (q (q (ReplayFast.packedGroup 6 0x3034323864d125a192c5b482f513ea0a1c23e818d0c922dac31e851506660cb419383c100f202645a983e10d062c1c04a8ab509fa1414187822315ca02bc589859301aa176c531875f02ba19bc088874e8a0b191c325864d16d20bd44fa828708fa063402d863d065a0c7c05986810cd2199c17785048d07191c325864d16d20bd44fa828708fa063402d863d065a0c7c10e80b30d0219a433382ed0a0b1d8c0f485d90b5e09c204cc3c100f22594323864d05ea27d44968c0d0c962da4143847d031a016c3248b6b0c7a025c04c8ab5160e0bcc10e8669016602c428283e701ee1b1c0bd83370d6a2d6433785910ebe176a334c6470c9619345b4828708fa06343248b6b0c7a0cb434086830cce19a43b186f70bb60c542c982cb162602bc57243c18c8e193417a89f5125a0d5c28f894f07aa191c326892d0c962da417a89f508fa063402d864916d618f45a98967160e01fc10e8bed17be02cc1e083bb0d062f8c33483af0e7e1b1c268850e92cf0cc418f820a86af0014001864d0c8e236c3258333063e00840c28ab50a760d5c2a58b5f2036039c5a9807d17a52596323864d125a001400182f513ea063402d88db159600bc11389670dd225943338681016e02c41f0807916a6406c4a74965805e191c325864d16d20a1c23e818d0c7a1a6c3b1810312ca0014001864d0c8e236c199831f203600845a98b7b030a01f455a49678c8e19344968acb044e0bd44fa802f0c962da4143847d031a016c31e801d003e259c05b86810cce1a6c3b189650205259e323864d0a3e0f841ea8b5292cb25742d785d892c7063408280b70d361d94340495d8c9a191c28d832d063e119c138895796be03a40f4495389422d921abc64d0c8e147c199833106ae007c1aa8b53019a2d1c496803100fa2dea4a7c6470c9a147c1988333019a24b41f083e716a61b1c1d783d08dcf19b4373478185662d12371c7810dc525362c6859304a22c4a4a5c18b022a13cc347c68f02a524f62258b5e8d3f1d0c34f493798ea080c6584933859a055233bc5930ced248e2a5803f0a991d5634d87650e791d4e33486828ea3146c199832d063e3ecc00e81848e6b19b439a474f8d6a05e2392c74f0e3b1e0435a471b8c96191c29e85ca8e2b07340d646f38a52152a36fc64d0c92191c36f86f316d506b60cc81ac8e17192c324864716da16d45b047098a1e176c7e6873c8de7158c57346df8c9a191c36f46e98c9a192c2a946df8abe159c57246db86fa0cf236cc66d0d0d1b1e3238649169a19345a58331063e083457d85590489196e3b085da8b5b1ab43ba8698899b19a43aa4451865a0c9c2c68256874f176c189c36505871d9c3ab870a844b1c243b2875283d3193432586490c8e18f45968b2916560b0c58c83e908f20e9c56c82250ac215ec3a986670e120d940f4805b0c8e0bd44e282c31632147c1998331004a00c4067892283d3191c3268b2905862c641f4864b1656192459683a715b2158431e82250af61d4433286d9062633642c98b0f05960cb419381e9085b066c12b43a78c8e0c4c3258b2b05861924596832d064e0e9c2c98b0f04ae193432581a90aa50e9e323864b16560bd44e282870626193459482c3163211e41f48649165a18f466c85db0abe1d9c58d86690e160d9432382f5138a0b0c58c8025006210b449143138c8e1934594864b16560b0c58c847907d21924596863d0a360ccc196858d06262b6411285610af61d4c33387630bb60a1c08589c48627192c324864d0586152c29385a70aa60cb41938d548587191c3268b2908a22c6c1f28649165a157c268864b165618f419683270586016c1d387190e36199433487510ef215ec18982250452186456c8abf0b1a164c58781a904ad0b0e3238451163616b4012851f06660cc406782c31245114622884cd19b20cdc323864b0c92146c2d2857f0b063374665836b195a11842248b26899b191c3258b2b0c922cb42c8833716411146323864d16521924596856115b211442d680250c962cac31e851b0a2a0ccc1968327066e2c842c88475099a176c3b086650e5610c408789c501ae196a161c6470c9a2ca43248b2d0abe2f0402f82c3147516b622886df0b591146323864b1656146c199832d050e1ba422845ad8c8e192c5958b2108ea192459685910c9a2ca436d855f1636158456c863d06620c9c2ed87630cce1a041be842d173e248c11585ad0b4a1b1c293833b03f11b1e02d806b1246063c36346e9850a0a1c55f804313891b7e323864d1652192459683371636157c36dc37d17311b1e1f680b68d4708ac1f6857a8cef0b1c30c465b947601b40b046318ec2132e3ba877288a3043c4e2442d8a3e0ccc198806b019d0e5633686a0867706a42a642f58a360ccc196810a85871454199832702c1098e193831f160a0ac2122ccd7040632020b9c055027d05c6208814f80021c943a4865882771b1c7ca834a825b0dac1ad412381a2015400741078936103a076c6470a4502be11a81a903a102b605682c1057a289a056ca210596292a015c4710c8609f417685b50d2100a67e686f4804f00ac0138029015a02bc0c780790026005401281230276064c0768275065a041c0a7894b12e601f44bb8985025a25e419d846b0a221204246897b130203ac216896f12fa0a244b6859508a2132c33b8974829f) (ReplayFast.packedGroup 6 0xbd44fa864b16d211f4143809507c2163406a8b1308a30cb4193825087c31ab433287610c8e193417a89f50c962da423e82870a0902560c58094826300fc32686470a361454199832d063e04440c18ab5022604545a28b65097a18043414099807e1924323864d16d60b3426a864b16d218f428d851506660cb418f859108ea02640888183156a04545b284bd097217ac20286150eee199c396842f01ae19a204cc6470c9619345b4864916d60b3426a851b06660cb4334847503160a1c06b8095820a16b40a8403f807e0f84326864708a22d942588059074a0254326864711b6146c199832d063e003c00e801f030a118c55a8b5f01ce19a204ac64d0c8e146c199832d0262042c55a809513e900fe326864708a22d941d28331065a0c9c18f8fd113ea00fc098809886af01f45f4403f8c9a191c01f8b590c960d5c293854b0c9a191c01f8b590cde193432383e1022200fc5ac83570c962da4198831f064e0cb41d28fd113ea0a1c23e845116ca12c425a864916d60b3426a818b0c7a03dc0a886ad0cca1d842ed85d90b1a16bc2c5403f8c8e192c3268b6906620c7c193832d1fa227d4143847d0c922dac31e8591007e195a1abc6470c9a0cc418f8327065a0e947e889f50a3e0ccc01e80cf125a0f842288b650962016446d851b001e1704337802f15960d5c2a084630d322d7c0738ab48cdf191c326851f06620ccc01e80cf125a2ddc02f83370d8d1706323864d06620c7c193832d1fa227d428f8333007a033c496851b168e00c41ab8b9508c624f45c7445187c20164323864d11b6146c199831f08a213bc27984ed16a62ad45af8185012e0f3423180d1001d114632486470c9a2dac2288b450be21702228c4510cdd1a6618f8333030a193432586470a361d4401089f508c617244ae466f864e0c7c157465b865a0c7c13445c187c204441c186490c8e19345b582cd09aa192c5b4863d065a0c9c25287310cde1dc44a6861488a312541d286490c8e193428d8333065a0c7c2aa86030b0a1624136846503d22d7c074866887c30e9432686490c8e0ccc196831f03062ad41f08b65022a0bd44fa80e503d2114462d85550d5e180a228c6490c8e19345b58327063e17ac2f8878087c3191c326851b06660cb4334865b0c8e193418f83a50666060c55a86490a36145407380e516be07a41f0869916b2104c25d84650aaa170430243e18c8e193432d845107c22d6434cc0d717fd196e323864d063e0ccc0c18ab5064e044c5a2869916b20bd44fa80d70cb617ac15946998c8e193418f833303062ad40898b4508a2146c196868387c219a608589f487c3191c326831f074a0ccc0c18ab511b6146c07380e516be07a420983e108c918c616684d50c2a18c42eb465b8c92191c3268b6b059a13543258b690c7a164423a86150eee199c396843088a30c9c18f855505650f8629c85c10a610e961d2803d0c9a191c198832d064e0c7c0fc8ae507c211440f18bae88a30f84323864d007a0c9c19883a503f2079457243e18c8e19341d283e10cca1dcc3248b6b059a13543258b690c7a19dc30c845116250e961d2837d074a073437443a58c9a191c1f086650cae2d643568669074a191c3268333065a146c08789f501aa2c4c28f8331007a033c4968b470dd2196c0d4805d15c919a6323864d0a3e0cc4199803d019e24b43248b6b09aa062c499805f0d8e0cdc5a386470c9a147c1988333007a033c496851b065a043c5bf803113e9195e323864d0e5619245b584d50c962da42c8847508621934323851b06660cb406b86568cb7191c326851f06620ccc01e80cf125a146c1968b770062195e08789f4874b191c326851f06620ccc01e80cf125a0f8433287190d5a19245b582cd09aa062c28a83370d8e017c1f3815317660e940888b0507062f2c25e895287c31924323864d16d60b340c5803d0c962da428f833306621a643b083e116260bd44fa847d050e040c080802501ae033c5ac892d005e00c45658b470cae066c0d48ae500ba088c19b86c707ce1b7232bc63d065a0c9c12b858d0bb50f8634c86470c9a192c5b483e105ea27d2282c63d0bb50f86140818b08fa035408043c18eae1b2a187c64b0c9210ec2c185a4815f1d9434d40898dea0c5201fc6650cb500f601f86470c9a0bd44fa88db065a0c9c044803d015e003c1e082510c9a192c32486470a360cb418f830f04d216940f480e916be1054231871b08c90f06326864b0c92191c58983c10c92191c3268b6b0c962da42c98c968783169c187c64d0c8e146c196831f0afe160c138846512ad02be32486470c9a2dac28a8327063e013c028805317b22c1415984bd17ea2d142f88b64807b0224323864d05ea27d4199832d063e01e40c2803d1569022e326864b0a763df2044cf9d1852191c3268c3b160d00a60148314807f191c326803f0076022c5838089187630a2044c6470c9a00fc17a89f50076022404ccab5012b0cb418f803d81ca09a40f4403b8c96193428f83330662033401e803b0aa500fe323864d06620c7c4968965012a009400e801f007e2d1c1f5809904262c1a04cc6470c9a0c7c1998185156a192c5b482f513ea0a1c23e818d00b618f410e807b016e2f4c340895d0cce16bc32b40958c8e193449682f513ea0d5c04a8b47006219343258b8312ba14e42a5409592ca)) (q (ReplayFast.packedGroup 6 0x245e58e85b3169d23fe326864b16ba16cc59147819952113461747738892114c61a47638002076436886548ec3112c3a3472d8e5a31c23abccd3089630fa3aacc29089631f23a8c4530e8d1d3e35e864d0c8e2ccc2b58b368e8f0d3437fc0010dfe1dbc328473584063252398c76f1fa91cb664e826518591c6e29c871a8e5714a400746878c96191c343471b8c96191c28d8331065a0c7c106853b08ce09c438d8c9d0d0f1a1c39585b30b622baa395c6470c961a1c0f485b516051c6e64a820318e11c663b787468e1b3e5c0dc470b99d20c3c66946f78be617c403346f599ae0eec65646e98ad2248403e8a808dbf2b4c2b48ad08d97191c570851f070614541db864d15ba2b7c568856b0d951b76103820119091b2e5e283a319ad1b0e56d85ef15c51af62b7856d00791ad662a84a119c91ace62a82a519c91ab648e89270102241a1a8c351067919e604380011eda19e2350c18b01ae0a0c082406980d21a8234dc031044601744b1459b8b3614c234cc23701951a5e2b883871eb21d2a343caed16122c02341c401047e0332336c2e10c4518f61fb84d90a4515e632285788c43087c2bb458b8b46138431045418c920a542cf85e882c3064c0b044a3859a185a20cc71d0d2d0fa624083f10a450e9e2a1854500910d960c582bf022e05421a9c17709461cd435e43338486388a0e2c28708fa143c3aa8100821b014c1cc40bf890a042a04ac01d017e0714024406780ce0ccc28f851506620c9c086804f00aa015c0af8353019e147c28a8331064e07d41db809486af07fc605435386fa043e1db833c821b192432388e1021e04340074313985e03dc5c7415d827606da086c6470c920ccc19680670a36007408689f901160c7c1348b2d185a03a45b0846308ce04ae29c8f76821f0d4c2c586490c8e192c5b683330a360cb4193812b183a0df408789f906262d6c2ca815c86a7001432486470666146c28a832d064e04ac1be810f13f20c4c5ad80d714ca0fa40b043138b16146c28a844108321054341866c8257162c32486470c9a192c199851b0a2a0cb419f854b088214e420a866d021627e2033c06706d604aa17ac5870d050a1614281c28257019c326864b0a76152a033c58b0c92191c199851f0a361454198832d064e0bd4066892f00ce043c0b089f914ca04ac06a815d84a22c52095cbab16fe02ac5e740678c92191c199831f00ce061455b40678c92191c033805b0a3e0cc419982f5019a24bc3258b6d007a146c196810f13f204ac5a4815d005e2b342a083a7179e304403d807d1f22301a0aec2f516f62e3c1898b9c825711f41f6822b031e00c405b83650d0e01a637e870c80cf0d4c324864711c201a40958ab700ce003a095c333063e0612034c6490c8e18f45a4851f06620ccc17a80cd125e162c32486470666146c28a832d064e043c0ae89f901a204ac018844108c62d9c5ca8b5b080e2d82033c6470c92147c198833305ea0334497803d00a6019c03483d115ce2d345ab856306ad18f61a982f507d22f3c608831318310fa62c586490c8e2384199851b0a2a0cb4193810f02ba27e4028800f01a230541288b5b01b62c521d3c58b0c92191c196832714ca035c06a8b5b162a0cdc12b81a900ed0bd61be82f486271924323851f07860f545ab42f58c8e192417a89f916920094326864b0aa6073418986490c8e192c5b682870b1600f431e832d064e095c58a83e9074d0c4e323864905ea27e418f8333030a2adc5a480250626309a1f4c6490c8e0c7c1998185156e090c5fc83138c92191c3258b6d08f200f41f4863d0a360a1c0738b6108ce16bc18985d886a71924323831f06a6007c28f833100761a6c49743538c92191c1a98b490666147c28d8331065a0c7c066892f021a06144fc8ab700622dec03d86988d370f5410586490c8e2d5c01e8b0b0ada1ab21a9c3530d351ab6324864716ae2c2c03f8bec8d3719243238b570d361ab44978333063e061455b807d17d91abe3ac86858e861a12356c3330a3e0cc47b5469b8c92191c01e8331063e15b434cc21316150d4e28f835307a9196e11583ed0165162e2c5837d0b161924325864d065a0c9c2a9854b039a149c7b9458b8b160dac324864706660cb428d810f13f20c3c32d46838c96191c29c85c88cdb1924323832d063e19b22c5c6490c8e192c199832d0a36043c4fc864d063e152c29c853b04d62cb4233858a874f0fa423c83a68cdb09b4336466f83a2153232dc64b0c92191c28d84630cb62cb42e6858a8cdb162c59646698afe199e29c85308ccb0db419e458b8c92191c385858b16c1195e3bd85c18e861aca2d6c36d0095162e0748c3e826304c45308a4d02322862098c131154204545a0457b8a7614c2282cc49054a32821f0c66d0d79025636386df01290e96361857a8263045c0898ab2813314ec09640958c8e0cc41938bc103ea025447f8063122d025602f8061145100fe1b5833e807b1934323851506660c9c01e803f02c2298a01fc03d0c8e193428f833306620cb4193831f074a00fc0678fd1125a27d428286c700be2ddc07b8baa807f00fc01e851f0a2a0f840c586490c8e19345b584d5059a009404c8b59026202540a9803d06620c9c03181f515c9141628a803f007a147c1db43e1876e1b1a04ac6490c8e19345b584d5059a009404c8b590262) (ReplayFast.packedGroup 6 0x27cc01689f51d760eec4e089f984063a8a4fbc2ab0e0d27064e0855b0aca15c40ea86630e9927d629a802d1d4627cc499c20313ea07542b289c10a760dac49949f58daa3d6429d89a693af0eec7a889d7071527ce29a8eb093e307ec0ec49ef8b12109421184590951274e2c4842313a60cfa4f6c60d0c060b5431249eb851e17a24f4c9dd00e1269e1b589a706b51dbe1de876e93cf0e244f2c3a1068109ce20f84430d2d09be139831904dd1dbe3b7834893c307ec0dc49df884a0ce424a8fb693bb0b740f849db88760cfa4ecc43b007d0d4e279835293af125422189c893ab0a642f449d38902119a254c4a90a4527460068530934f0ee44d349cf86d60cf24e5c43b068127262c48426817702ec03749c783ca35a24e2c0130cb126ce7ab8f5092e325c44a749a387e615f24bfcfad081d259e3898f7f06d6110c4d1475d8cc21ca420684290e4f19843838697869619ee1b0833e82b304dc0c981590a45102633d86d481b3053c206402d8eba14d401682030812259c4bf80d90d9e1b547a98f59070e0eec4d940d9840607542ae8697077639341328e0d03721b1434a872701b126ce4da8e4c92ff080c1d085650ab6075436786d50e321c9c4bf857092cf10244b3470386fa0cfa204c2030e0610244d989c1870e1a5c38b855d137f198c0ea49b386d614ec1dc83bf06b6008400f89b719f609944ba8dac935f0d9c1ad4409874215942ad81d50d9e1b5438c87270ae20e1420484290c130dac19c46078c1214ac30347038886113429d836b13760d6400f83b9067a341c1d083871bfe0aac38b402d8a6a26cc75f8449135a25ec6e6802d003a2702016c53513663afc29984491daa26b44d789651d0a00b44bd8dcd18d631a438181e51ae60cf419f83b5076610f429149af889200b436a872713451c0e02a8ebf089207540fd8e4f04ca0cfc214840d0e423d5c7f689af069900b6224836106fa0d2c68e87030e0e3d5c7cf8f991c9e099407881b7005a19424d9c535136614ec4df801f1383393c68e826512ea384a4dfc36b18d631a44df49b38a6a1134727475d938214d475289b30eba3a844d2c3bb1ea21c0438889ad070d1d760108dc1077e0dac3ae89a49387081c0ea49c18a6a3a944e08ea112f30eec22489ad12f125c638183411efe25c24e0c53518ba317c29d836b137f26ec1ad84e7133526ee29d8f62936f00846d849b584ca06e24d9c44d1c91085610a8388935f03cc4c9c3b902c6029a3a2c7050e4e264c1a54723893a1d1439087231eae1c441a58765071126b61d0897693533f343c149a78eba0e1a4d2c3870e263dfc4d1c971067d268610081b8933f3d540ea499b867e0cf423f84df0a45264e206898986c2261e214833e930b005c32e4983892a0e224c0c20103a925fe1c28341085210224bec1bb035525ee1de8979997a0e1a4bbc33d06820d84214834b1f1210324bac0f7002625ce0788f9f0cb125c6214840c92df198438b83868557004c33042a985520aac19a496d876a0d024b4c0130cb90366206865d01b203c24b3c449089a39324b2c49d1f5e1d124a5c1bb009524ce1dc835a91ff160430d860a8eeb19ac3c2476f870e1d961b0875d87420cf2398c7310ca11d261b6801f008d1d1624e84108e870ef41a6473f85e23fd21a9c18906a505060c581408d370fac34d46e98ade1ba2318c6410c6107160c681c48e7b13244a5414d829a38ea2e8c18b1f4104ae09585d08d4311dc35046218c8a188239bc8ff0079128e32084a28cef190c33b46ef831624ca2edc6430bb5176632185d882a7062c0a94151831605420aac18b02a918b631f862c8c5f18fc31740b1831e02c22ebc6430bad02de0c780b68167063c0594105831a0412080c18d0201040e0c681028c2b190430a46198c821862309c6410c25185e32086168aef19142bb46bb8e861aea330c6ef0cc11aa637786a88d2b1cdc34a46e58eca1b92399c7750e651bae3ba86ea8d4f1d24353468d8e921a3233ac75d0ce919c63b786708a1f1d14287473b8e7e143a39cc73d0a1d1be639d850e8c9f1ce428743158df20c52000c64f0001198633080008ca319440004177831205da0bcc18902f105d60c48174816b063c05a417b831205ea2c5c6490b1519b6324866c8d33065c34c40bf832a02fa32dc18f0cb50d9626483648d471914351495d8c923eea48bc2911f95033e0cb80ce8193065c06440cd832e0332065c1970195056e0c9815a82bf064c0af4185832206120c1c191030515f6326857c82130654084410b832a042a312c6490c4918ee323863a8bd3192c2f441ab833206aa0d7c199035d18e632386388c6f191c31b46358c8e18d2311c6490c45187e324861e8d07065c34146c98eca1b2237dc3150a1e403c37d46f18de20c5237ec3150dfa1bea343c02106bd08567d68410841f083c18d821483d307a435e868683d307a43258647122d196632c800092af02ac04245d18e36192c323851b065a0c7c13484630ba1254e38d8f908cf71cdc33d494f88a60d320f4c64b0c8e253c5aa81e8929f16c42db8b1e8cab19540004917922e2d4249ec94f127a32c24a7c3bf078632924a6cc7504ca30ba49ec3bd198124be3268649007a2d8c2f78b3a925b3dbc1c5492180ce24762ac803c8f030ee43a347738cba1b123abc7570f0232d23abc7730ead)))) (q (q (ReplayFast.packedGroup 6 0x19c298819903e20abc41788930ac2225a033cca1007a019c2f6891c80cf019c650803d0dee008c3268649064e0c7c1578b430ad22cd41c7855b166100f62998ca10e36192c323808b0b92327438d86470c9617240118331065a0c7c314803d04d608340f4838f071a235c298408b8aba2484650851b0c521c2c202808b08c11576325871b1ee9147e1d786da8a2b07940ea450589fe0bdc4ca44518c0204d2189ca0f01ca250a187ca0301ce24e217ac0d1096604da131c9fd14ea045c5364259882612e20d9c52d0a5e180c0998604825702e4023403d807a1b1a091c28708fa17642bc84cd0ecd008e0458331063e0834011403b854a0762011c1230076096401181b304c6147c09583cf0a0a1d3a095c515024600ec12c8023097a06cc13182f50c921ad466b8ce50d662cfc2ac892e824700ec0918258807706cc17a851f07a204ac198831f04161934324803b12a62bf457f8cad0ac21142095c2f5154224f45f6412383662c14011c1990366008c38d864d0c96146c196831f0a9a152c0e681bb06c2048c7d9846304d204ac3ab872d137a05741898c1083671c6c326864b0a9a152c0dd836104b207340d981db035e0c3c63a851b08c61d542ae41b38c96193438d854d063e0cb4193833104b207345c481b303aa1b5432e80131f7906ce0fd81b28b9b0eec7d442598c9a1c6c7ad4245888609640ae402381160cc418f820d0046076c0d9c1b305ea091438d864d0c961924323851f079e173449b854b06c21cd41a487010da21c440eb838b053a125437b860719151736326864908a22bfa0d9c2f50e361934325854d0376173463a8937036517361dd8c94848b32b437a8c81048a254a228c9bf0abe2bf2011c0230e36193432589230cdd00ee36f8ac48047022c0d581cd0076008a187c30f08a100ee01d871b0c9a192c323851b0042007433781ab03761af42a583610aba119c23185870b960964365455d865a0c7c2e682710dba1cdc4a68ad10aba32024a6c32d063e173413887370c9232b44a6856116492b460ae82650aba30e236ecba3196a0d2c38382ab184119be38d864d0c960cc4196866e8d7b008422185cd0eae0c3c22881ae80770cc418f820d0076008435e46cb8d9605746178b8f12ea3042365c331065a0c9c18f8c29171225d47de46bd8a3e0f3c35e8c948077022c28f83d100060bd4198831f15a208445f6893d00761b2c36e807285eb31e417a8203198117363258647065a0c7c13485cc85eb31e438d864d0c96022c652854d0a9606ec1b081b50d8a1c141a58c330886112c2298cbb05ea3322569cb3f0226297a568c51f06620c7c1e982110d792b360b181fb014d00f601e855f00cd2b2e00e812295670164258839c88131024043474f8e9e2aca564c053075e0e6a563c1f100dd1b761d08bed0dba26fa562c6dd17d92b0e02781f48d1f062c16480630d1d2afe0088f9a937f26fc1c34abd803e0d7255dc85b0ad2215255bc4cb0df12ad635186af0cb52ace578864d0c8e2acc57c46318bda18c2559c56915e9085624d821495430efc1dd8bde8dbf081c1018bd88d7b193432386bd0dbe2b5235ec6bd0c9a191c56f856b15c12a0626b84bc94f7015c0074a6980860a5c7d94a658b1212cc068842494c71bfc1a449c186c2153a4b8c28d04d524ce1dd8386812b025434a89331dba3bec101896787762702499c08b013226ec1b583b9067e0cf44e0847f09be0fbc10189328d2b00b404a896712e2080c4e083bb1c4639842268265037225d43628d2b0d2a07341be80f101ea012a4b8ced91ca611241dd8971129e0e847d34a61877e081c4e049f78c2a10562658d98812b00b404a8533070610544fb4a4d9f36075a4fbcc9513ed28ee33a865493ef16246498eff1e4a10ec19f837d06ea0de469984a904e627dc7154a2983ca005c50e4415833202644dd836b067e0cf420a843707de0edc7ae83d2944f0bf41564a21896603444e4497d83b625f23a2c2cf0559047632c86a702391b86259860c812b025478a46c1977a2eec19a4565878a1b842bc40958e8a3b844b38a21037606d436286c11eb21b440ea8565070e3bfc1de8094944300b477089670356076c0ea86cf1eae3bfc2248743012928767cd81d48e8b1d1478a49b388a626ca50cc1cd06fa012c0d6833f13f30a4c4fac48b0215269e11c857c8e8b269c77f8449135a3b8404ac02d08921d143628de31c5639a413281b712ea06ec04a8d32935b26b44bd40958db60df404a81ab035a012416b806b03e927ce7e685da93cb184426386fa93bf113413280f293a711241a549a792ce33346678eef040237dc04c89bb06d60f2c4cd49678a7626ec4b389a6936f060431749b384ca25d20e5c1cb049206b234cc3fb0d3124ce63d8522805b00b44f98535126627e429980050b5e26cc4e083bb077e26dc4e98ec0936f16240028021136e373c362836b08763d644ef49b38b120014101820713ea26ca4e9c43b13a526ce75389b3087627924fcc9f913820eec1df8ebb004237224dbc9f5136a26da4fac0211b81275e7b786ff13ad24ce499853513e627d44e083bb1d5126fe4df871693eb24cc4fa853513e6080c50c8ea11c920eec7d3894e93673a8475383bb08760e1c211870f088626ca50cc5330742272c75349338a6627d429a89f31266276475349f58a6a) (q (ReplayFast.packedGroup 6 0x183c48b830d04f60a1c13f8a8d155e2a242a28aad07da296c09885410b5e16f455584f70c5a1e1433586c30c57167c31245418322064c0898a5b0262065c48683ed057e14740c3854113d61b0c55886070b1a33ac30a87790ef61334335862b12a5296e18e85bb0c75245e03381130322245c1738b0514fd15662ac8cde94a72c24312491780ce044c0cb8191121a148419789170456293e2be8aac922f019c089860f032e064448682bf0b1e061c0448315015e1a145088aa3122e15245574a338c2a2ac248bc067022606442c78197121a061c30782bf011202bc18a868514222a8c2a38aad0dfa1df43b583250a2e245c3128a1f8b1a176a48bc067057e044c045819103261b0c55884a30c2a164c2b0858d1512245c1314a1180620fac08288fd828602da307c1910c8a190c5568545155d019e2c781970322061c0c983250a2e284447e82e90c1e297c31280670b3e16745198a53057609fc06d847716e2289450f854514b608ac04480af020a00c42a48a4e944b00bc11389f70209019e0c9860f14be163c52e828708fa064c52e86430a2e0c9431186250b0216340c88a1105d2065c47e87e5030e148419785db0afa1dac52d822b0dfa0af415d8a2514662c24306852500cd2c2618e85f50dc719a431d460f8322064c50882e9032e23f42c785210582183c52e86e308fa0a1c32081930656061c19286fd0ed6176c2c6859304a228ca581c521065e15f2371c223045628944d38a5a8c1f183c2c786e30c0e022c0c9819711fa06445088a39174a00c40178a4f0a92287a51cca39153b0df40cb8195008d28e600e8bf302ca3102371c31d0c760b04320819103262844174819711fa163c0c38521065e16bc2dd8a3901ca09ec2be8a5b04561bc437182669493065c0c8890504562a6a4b0c19103262a7408a8a4883d306440c981e892ab06440c98195127604544aa4959830e0cb23adc65b02860402045c5eb063a18e404546c382261354558458f8322064c0ca896102262512196c643050e11f44ac408b8a2e0c942f58623032e06440c9852102620cb458189250116163c111822b0d86269c59d458f8326291428b83250bd6188c59f84d5059a064454c84ff05ee06544e68197124a18fc0c38b090dfa1dac3ad8b3b0b1e2cf42a18b2f07d611ec37d458f8a2e0c942f58623167e06544e6847d0b1e176a3adc1870dfa1d6c0cb895312492c260c88a9909fe06544e68197124a18fc0c38283050e2b0459e854516760fb42a48579165e1d6423d866a8117145c19285eb0c4606440c98131065a2c0c290832f0afa2cec2b5808b160b0cbc18e820c865b06440c985f30bde0cb2581c191032617b40f4c1e9153d2c061d78ac9073a24dc18f833c95ff0c2410948ff89b223fa57ec4dd09592bee26e864c95f30a4c2458fb295ef081c2b84af5887a10fc15b4af386ba0fc41af440985ae09320ecc40903b12bc61ce83ef073d2bb626c83b6957b0db455e4aeb877e24b2573c1f310651cde26c833f07ee1cda295c52b084d0e661d7839893db15544f64ae587de1624254858913921acc2124ae388660cfa570c4e115bf13941a04ad98a760dac2a74ad5832e0644197831d15a308340514ac7832e064c192832f158d2b160c8819512b603a45534aa18376154219cc51d0a2e110419c4a75832e0644536c021079a027a4fbc0af011127be27f82f702f1278e166861484b317742a840a589ae0962051c0a3000602924dec4dd02c10dce1b9801f06b507de63b8265186107ce0f9832303ed266e1de8746932b012c022848107fe0ada4a9c22b07da15e24a6c07b05e605ea49ec2870bad24e61d7833c83db121c23f835c83d707ac0f682b48b170b6c2c5493780ae0f341cd492f88961032491c3ff0a9d224e4498923077e0f0c77c49239e160ef477f4921861605fa48ec5931cd5224e6f18ddb077637723b6c5ff0c6d1d9e246875789120cfa3aac3090c751d3e303860d0b02189239bc2b70e6b120423f833e8e5b0c9c359833e8e370d041ce833d090e135c1f882b68e232adc30a41c989c605820d6c1c903591aa635487168e170fbc1e9403981ee00e2380c4af13911bde200823f0af90cd6240833486d30eb41b482b68deb0c0c0c246df846a0b4415a46dd9886050c60246cb864a0cbc0f846c7855e04d235ec197032206544f188ef00fa257a35ac525003e0db4332833f06ba0d6c1da83ef0d6711fc15b466f895e0e7232fc2fd0266060a326c2dd0959192e23f841308c91436283850b0a1a17bc17589f68c930b9413b8d988c8f1354031856702a6195c30b463d8502164c2eb45c7860a171c31b460185be188a2aec49105363eca2adc4910215148e1bc85508a3714a42a644a989b2137c21243e980ea01c411b80cc8047008c4cd4159804605621c7c02313dd0cee01184a88553008c1544335804618f2193c02307d10c7e011865e856f008c29142b580460cd212ac2a51c0d094e15a8317056d00f612a832104a5008e01e876d004600f42aa86490c8e0c9c18f86030c0a12d4156403d807a0cea198c49507720e7a01ecc91007a0cc42bf8533192d0cc6650833119290cee4908c90866318a464e432d95a62ac20f4c115149500f601e8c9081172bdc57c85ed15e500f601e8c9480cf0cec0f8403d99421c6c326864906620c9c18f803d0dee) (ReplayFast.packedGroup 6 0x196c02d83b703ea28240308262828b064c0c88517064a188c2c087cd0bea14c2082c067011204640c98191022e1f3418e84ed09e2126424b84ef141e04c40a38a0a8113065c0c88521065e0224482810507da15f454d41058a420cbc2be806712aa04144b0847d030e06440c98089140a13240a48145026213c433587590ed20a1c0cb89051536176c29986a2828b019c4aa810512c206440c98089140a13240c3831d028a18ec2d7832c828f18ec31c85c30b7e051c2aa8530828f14841e7845f19710516044819100ce13bc5498b03149213b454b8955020a258423e82870ff2065c4828193140a0c942908517063a18ec31c85af0b7e17643b482bf151e0d3c1e785550cd218943054105829206440448067032605140a3810509da13c454b83c1026105260c880890ff2022c0c983250a2e18fc3208b730262294c54f4147832202240c9806712aa11dc239847b152a2a5c54783c10262051c2a18a4903222a6c0a28197120a0cbc18e854914ce00bc05b86850eb215e42b5820d14f1051e0c88197120a064c502805f066e2a420a2c191032e24141f683eb1536150c547410580ce06440c98089140a13240cb890512aa061c33586f90a1e1dec3668f650e821b641ca8105153615142a18a67151e089c1418a10820b019c0c88193011228142648197120a2554045851d06560c9428b8575045604142c686250bd207a429c84a30abe15845488263028a2a540a38a8504fe284419b8a8e828f06440cb890506560c940a3805b016e00bc12b81a914cd051e192832f03f206a419b854e828b06440cb890503262814192832f01ae16643778a8500b607e40cd81a914ce00bc14181c2820b06440c98a05064a145c4f18a9f0c4a167454a80d7086102260338955032e06440c38193064a145c08a84f311ee0414098863f1606291c1f680890c4618943a7858d0aaa05144b0859d0b3e290451884c308ee036c37c8c130e82127421741458326019c08a8b0309e6064408281310c7e145c19280890c4a1634311874f12aa0a1c23e85250baa065c0c988f7148e0fb40c3854b0bb61da433584c5098628fc19b8a408113065c0c98067022a23dc5818a4707da08ac0c88105026218fc04484f312aa022c0c381e90c0e131c66f814512c20a1c23e86fb0cd618443b485da828b065c0c988f714722e94018802f147a152450d41058326019c08a8521065e04142be8a46820b019c08a8193029228ac044819711ee13cc4aa83250a2e0c7431d8639028a16bc4b0847d028e131c52586250bea1634082893d0b8617143af8a43146a1c74075894c8293022403384f3022a25540c983250a2e0cbc18e863b0c7216bc0a2896108fa051c2638a4b0c4a17d42c68105127a170c57f85c50ebe290c03c8a350e3a03ac0bd414780ce25540cb8193022a23dc1f684f312b1051618e863b032e064c08a88f707da08ac32284f312aa061c192851714b60f0451a8a4301ca09ec61b84730bba189461e89e503d104160c987d9064a145c26384c3149629042cd86248113064c033811505e62c14515406780ce14841978105032a019c4e68089167a11f41438285032629140cb892503222a640c383250a2e0cbc11583ed02ce2b4c31186250296051c16282c9028a05245888adb12c600bc56081a903e1052e44881911532064c17b8b090261051e0b483ed04561bec18a814702961a1434f865b02ca04020b4c22b02d1059e115847d050e0b340b3816982de05b40b483150d0a1a7c3ad4167859a13541f6822b08fa0a1c37d850f02d6059c36c865b02860712044c28500ce06544e68193148a065c49281911532022c28e832b030e0c9428b850301120a0c13d827f15822c5c588854514b62cec09883ed09fe10b431285e90a922b4c2d78b2f09aa11ec282442d832a27340c98a4503222a640c3858d0b42167c59c8ad3099e11dc388428580ce14841978645020b15f459d408980ce141c2818105032a27340c98a45032e24940c88a990116061c1928517065e0c546cc80890d0a1a7c15f84cb0d922cbc2168ac1005e1a8459c82850c4a2b4c2a184d50946070c59d819b07da158405b8adb00b607e2216c0670a0e140c082842c8a0f064454c819305ee0bbc0988a5b162d140e0c98067148a064454c83250a2e0b141668b110c562b4a216c195139a064c5228197124a061c18a82bf0a922cba15fc69f0d0a11ec50842858b1a167456984d50c2904160cb8925044e08ac56085451675019e04581970322061c0c9858f00ce044c15f890d020a140c285850708ee11cc23d847d15522aac5518aaf050a0f04098842d0a821bf4113822b14d6151c556454183220a0c2a48a6a885b147419581910f0e1df431685af0bd216342ce8a3287830c74186c5b90c750a160c8819305ca0bac5468a5b026104160c880670226065c48682bf0b1e0cac0c38193064a0c34535802f044e0a0c2a0813116062ab432283ed0c1e0b945468a5b155e04144b180b701aa1a045448fcd0d92176c142858d085904161418227005e06440c98325065e016c02e814304c604140fc869d03360f04142460f8506089c0178315144a1a1447e45418b1e0a0c0cb819102262434113802f057e061c290832f0c7e0bac512831502861a1405b83ed149d0c360c880670226065c486858f0116061c0c983250a2e))) (q (q (ReplayFast.packedGroup 6 0x81c77749579f56255a4d5c53b0ab5106620c817891ef14e447b455989ee15620b5c64502d5141631f85048073004c01c45a38aaa168a39bc737068107161ef81c48df3016437c469b80b21a6a4d0c53b15791cae01080570e5524f614e8163027d1cae395855a92630ff44d3455b80ae0f34010855a8d0f0f343434249926224f20d6c249035924f67ab8f53069224f40da46f98aaa1be234dc5550d35260613289a092ff14e47e7497788fe173a4acc3f912b125860dd854e92bb15444acc23d0af925562bf85dd0b49254624e838a929b12547c1493d837627022dfc3a10b7d24de185863a926315d42b849258ee63de248bc4b900cd04860b281208b7f12744bf85be8af3080c7b342b1863a145c19282b10af1241624d8aea8c8f08dc32348fd82ca03ce07986588ab70d6c2ad835e91ef17740988551047a268a079cf9f01e51f3626f876d89c60fa23b4c2070ec51d7e15880668eb315fc3ac43e187c21e1a3a0c2030cba1b1436a87408eb715547e747598bba16a22adc431079a156c49b474f84061d060ea897d03691cfe2ee85c88e7312841c442578bba06bc2d482570b4d1c6e1e68372836f09940db46e38b9e1b8c2e446e78dce1daa388c2651c5d0b0e2ec82c306c51c260f181d48df70f2c15b46a987121aa40904285850a012237cc4b507391a4632e86908ddf081c50e46e3860a18e2207c42b081d1b6617e81828d9b0ef466246c99eae19aa361c71712651a8e0f280648d4307940eb469d82ca1a7234fc2431e3d059e12181668c9f193c7c4892e8d3b114c079469b896a0e7a348c6d513011a3e05c80448d1302e403743318e0e1ca4198468583760112340c44b0e6104262428108825702e4002812b04c7098c02446498c920112337c95d0c1519b60fd8f688cd7112c1a646698406287232dc44b1f1e24ba205c49d0cc21ca4205464f88960d2a324cfc70216123c024423f847208fc039464785ae07c231ec193032e01ba317c2cf049d18ae1bf80488b1f0be415a43ab8756163a314c2d30959184657882b68c1f2c3454180e713551806268866a8bb7176c54380e51361176e07580e912a117161dd8df08b870c2431c45bf893a0e222d6c2a51e9d104626b84df07390cc61a683310821168e25784a315ca0e7a2cdc49d1ee1163e1d882b68af312ec033455b866a0e7a06cc44b01b1156631f873e82d7063c0b54089831a0222282c1890a09150e269868e82b301440ac454180a62c02287c2bb0c910da61b383688a1b1c6c1cd450b88f61a6a113c3ef044d071610f81c48a0f066457345038596191a098c5390261041629c810489df13544f144cf86f22b8a264c47d1279130e02b8a6c8733014c1cc44a38aaa19ba24bc01f0b5911de26a84a28863015c53a43738a760dca217c30b0c6d10b6185818487830a6c2ad43a585fe1db21cac4e50c010cb62478a68857f13a43364285808e098e14b810a84af0b7c2708622844f0fc419e41f986360ca413441e988a60d2a0e2c56d0af1070e1948323049906a629283a9067a0fc41cd416f815e040a0b6c19103260cbc18e80790412084c4ff416b84560fb41d24169974a2e843148b9a82cf038c344800082bb014c1ce414b889225da0a4c32f063a08420a3c52107a5019e0338191032604e46224145839a06aa098c5dd0a9504162ee854c816f14cc628408b877e081c4df4089850e11f434840678322064c03380890232045c3e6831d028a149405b86e3016e16340a28525020a064c03380890232065c0c8811711e62c0c50983ed045619140ca89310116061c192851702621d3c1758623142e131c16086150ef61df429d866b0dfa322465b847308f60a0c13d815c816f0514082819300ce022408c81970322045c4798b0314260fb41158645032a24c4045851d06560c9428b8625016e285c09884c705820bac0a3847d0a7217a450a4145820a064c03380890232065c0c8811711e62c0c50983ed045619140ca893101160c9428b81450c4a285c26382c1016e04c430382eb19be157c504814708ee11ec5068337140d051e0c88195032624c428e81870c9e1bec7f8827b050e18b45018a150b5e27aa05bc19300ce022408c8191022e051c5008517064a189450b82c1098e04140cb88f31606284c1f6822b0c8a0654498808b030e1484197831d0c7618e40a485850c161be439d855509961d4c30b855f0ac2282413183b703e2016c0d480b7005e27ea0a3c0890322019c08c81170326145c1928625142e0b042638105032e23cc5818a1307da08ac32281951262061c18e827f028e18ec2d781490e721bec7e682e50c7a280c52d8a148293064c0c88195126211cc23e8a0f078228520a3c067011204640c88193022e145c1928625142e2c0c509808b0c0e15620a2c1050326019c0448119032e064408b88f31606284c1f6822b0c8a0654498808b030e16340a28a17098e0b0430a877b0cd611dc239847d141a283c50a85a107822804098827f0a1905162c681050326019c0448119032e064408b88f31606284c1f68645032a24c40c381450b3e168c50a8a0d050e11f42618708828b145c1928623020a064c03380890232065c0c8811711e62c0c509822b0c8a0654498808b030e1484197831d14020aec13f814502621d3c1758555062a1bf434287870c5e15ac4ff821100f2) (ReplayFast.packedGroup 6 0xefc0b2820714f9034e48188f5032e064c280808b0c7a4044027800318560644290832f063a06541058a0907a60804534891714fa2674517816501a62fea534c53d14d12826197831d11ea064c0cb8501011618f4027820b035606ec48083a118560cac290827107a608040da86c70d8a09947ac8cc719c6262e1df83869207064c0cb88f50a02022c808890291eb23d44c58017003230024c5c8f5175a006c5d448f5927e29dc47a493f832e06541be8a7e926b23ac471805f11cf018c47348e3832e064c0ca88eb126a0184471411b98561964353811a9203065c0c9808b00ed23ce479890091d7064c0ca893f032e06544c5805d11d5241e0f28be6823b30ac6098be10286046e0b2811b14d60472479c1970322064c4798a0900ba241a479c1970322064c031806111e52a7e24d8f7094df12847b849fd832e064433087630e2e07ec1c583b9014524060cb8191032629bc4fe805f120129460408762924f065c0c9892715ba01745284a9b8326065449a805f131504760b2811c9533310c1528c8892af255c32a4a97840220a2533c0d114cd2a560458149009e18f2549c3b915a12a46157806694cf06440c984b100b204da481c1970326140422842098836240c363820918a5240e0cb819108362a340b286c700fe240a516cc2508a631620dcc01b16f904ee09d81b88ee71dcc0da496b8322064c53349298032078452648fb832e318c5c58c6f040223ea48acc4b181e050c5db491180261d02487cab9121e00c44b548fb8156078448846c7832e064436346cb91f6245403189288d5b065c0c881930d961ab45488acf00ba28b2548c07b00fe2a92547c49507120e2c1dc86ca83ef0c9418e84af00ce0ab454781f6825b04b463b4a8f864a0c7402c82ac91eb2df40088ba88eb70ac43ad845082db31cc657819703261484197831d17ba0f54109820902da23d403e8a2e951312540b84a878376013253bc013002e2dd2534c45f1ec51b2e0cb81910d9629a453b8063120202044884a77832e06440c988f5010223ca534c1910326018403e805f13f91b2e489805f0d95244e0cb81931226018c47c4a6780aa04da4dfc44b08a633424b4cb9101ee304a48fc52107a2064448b86bd163a039455346ef97a22de44ba8bcc8837099464d412d877a2f5a045c08b025a076c0cb81910a420f3c197831d041a028c001841b122e1bbc48f8201040e320a48fc003032e06440ca81d5133a247c53e86cf1eae0d241a683610062039c0238b808ddf0cbc18e820d032606546578207181e28bc4ce80d30ddd245e48b8ca3151232ba48bc3bd078632fa397c0e70e8d106e0cb81910a420f3c197831d041a028c5eb841b17d51ba601a803311d11b2e0c88193145e01ec505408b864a0cbc0fa8197032601c41d08521025a0f3c56a831d041a076c0458caf197e299c5f5408b8a420f3c365808b137e2f72365c193032a328c63b8be1078608243488a2f133a034c609412d825a324a363cae9123201f453b4685864a145c18e82af096e019a228c3250a2e0c7448b41f78322064c192831d01a20bd4363412d864a0cbc3428ac303b604b40fb84508d0b076c09681f7065e0c74106819703220274228cbd708372f3410181d50d9e3d4c36a8197032a25a4307868516f107de00f802116f22f5c5e680130cd104b6290807907a607dc29e832b064a145c18e8269025a18e4157841b0ba6019c22f84b6883b002428b8051150d04b6290807907a607dc29e85851f4a117c09686cb033214c400280030322064c1928517065e07d45348451097107de29089a703ed106e0c88193064a145c18e82af00ce12dc25e841d08361cbc09a41f7863a18ec103852100f20f4c197820d065606440ca827103ee267453e8ae901ca30aa0fbc32b063a09c40cb8191077e1ba466381f715dd2a360b28a8b83222b145454a8987760efc5ee4a87897229a2542c1d10a9d2a0e28b84bd14f5245e156891694ff07340264a7986560644192832f063a2f347de8c2317ee2fec10082a502ca29e253dc06714eb0c9418e82ae94db0f3c04f4a6b892a0a740334a698a3a06441928521063a019c0ac82ac883b0c9418e841c937f299c5f58bd704060eec4df4a67877a022c4df820119051076068841d14bf0ab40334a5d803a29ea05fc297017d110626f844094b712242114a53890a122c2114a4f9baa37641dd8dd294970a9473e4a4988fe138415b4a4780a2014c25e4a45862e0932521c5f9085d0d8e1a28362878b0d141e24a4180a6003a51fc7b9001d28f60858a3989160cfa4f9c7f9001d1dde16982ac8d1727cc3bb42d985b2093233ac6750d15188626682030c41163e144858e8c1f080c0da45db8bb6183a51ac3750a9d28ce26b82b6946328c47438e81093639fa518cec70942127c762461188221842515c4d9071a12f2234c46908ca12041ad4a258a22119a50dc0911fcd285e2c1800513ca108a50ac5830849038607b801301c1284e2c1843b0845184623f86108d67135c3594a05940a16924f2c9e5067d284645885070ac222b2507c3f907ee1bca506c551140f152c11e8fb0940b0b6c1264a03860609aa500caf101d927fe12982af05fa04da4fdc2cf049927ae19a83ad064e0e7a4f2c341066a10924f1c52905220a542a849cd90c221941a288689383079c41849b18402)) (q (ReplayFast.packedGroup 6 0x47622f864b0c11046e0ca81970e92064c1c483a100ee2dd41d18b96814b323434280211376028c02a81970322008404f80d112d6117c325834f067d028e1928517063a028c052875e816f126c0b840a581460294069819703260c9418e8501016e33ac62c8bc90caa1a9460f82b300ce0a944a640b7816e05a40c981970a02046c5db80d31856195435280a3196e0c740528637064a145c0ca8915181e188c655853518ce24fc5c680f71292251c2f785ed1f05046e61580b70326065c28080a301a60c9428b831d08a61cc41b082b300ce125425d89db177e046c195851d014a05a423380a3063a30ac0c88193032a308c0a1826c8237028c28b83250c46250418e80a5014618dc28e816908ce034c0c981430dae29642f78a56816f028c15880a502d2312c51680d30e620d844ed80b718ad028e05180a502d2312c615811d01a607dc62782110cb20d847bf8987125d028e08e80a502d2034c615811b03ee059c6688cb30896084c36a87810326065c2808bc90322028c0fd851519b5059e052811d023607dc6158193032e1404069819102ce26fc10987470d8a1b541dc80a303f626d45d8851518fd059e0b4811d03ee30ac653844d194e064c0cb8501176e034c10981710daa1254033829d025b1a84655411b814a14740b48467023a064c0cb850102ce06e40b68c2b02ca064c0cb85010706034c0c881950cc2114c08d87290e8e1cc447e895f0772097c09681e90286035c206845083d306440cb890b032a257c192832f0a1607d453941b98326065c08e8501014a06e20b3cc2b023a029428e816908ce034c5ee8bf108a6194432c87471eae3dfc1dc812d17ca10342148c2b08a61a5a096c5550e0212bc004839e823b02940b480d31856047448083a103d208240968bdd17c22fc45f384530cc21cc42cd870706c22f944ed853302cd04b60b480a501a6198438b812d198e32cc1de8386825b034c0b482090ca23fb43308707191a30ac34e894f04ca04b2104c169014a30ac62c8c4b189a2f54229897a83d3013c045863c823b05a405280d31856047462c8c4b189a114c3a383bb18a506e60698bc917e2307c0a1811a82cf30ac2298cc30e862fba08ec0d3041230ac13886511eae197436281b9087602940b3811d19ce321c187898117dd059e0528c2b17622f244c0830f174d047605282710116034c61586590d1a19447ab86550d4a197436281b90852065c0ca816708a607a44a7830f06c204b408e8265036e1d0c54386ee82cf034c60f816701c631b412081ae861f30ac0cb8191065e0c74549894e84e30cac0528169185606440c9831d032a32cc48a831304e231cc132830e862705a4052851d08ce30ac195819103260c740ca826d862609c451b4209837210a40b480a501a630ac1048cb3194e312c651844d081508260528c2b137e145c25c8067053a034c32e86510cb21b547ab8f7f04121034069819703221d1c1dc874317ca27c40514209881a32e20dcc0a50a3a05a423381b9041230ac0cb819304da32cc6538c4b19462edc226849d12ca24ac02f8a5484db30ac05280d3137e1c9a108c0d3185626fc39842098b12107a0b6c16902d906e6052851d02d2119c28b8421097214841db841682d30c9418e8a5f014a145c1048169097a12e42c4803f0af6192c48f41698a7605a428e80a5095e11940dc858106d60ce41c68358837308240b4851d014a12bc232899c82d30c7405286370862064c0cb8501065609b40ca874918560cbc1088bdb0372080420d891915de2ed4055816884130c74052832b04da06540cb87491856064c2fe850108620e4c2aa8391041e0d043258bdb041206e22fec5210bfa2bb44e745fd81160c74052832b04da30ac290863d009e2a541e985fd17b6106c10086c68bfb065c0c8832f063a0834051890317ad16160fd876288a30cac0cb8193064a0cbc18e8cb90a021b02109c0d30cb9047e353811e83730c7419282b318560cac0c9832f032a2ec47de8b870dba2a6407b893a814b06e42c380a5063a0c941978213055a083456a806707261142109c193032e1404197831d0426034c19282ad03ee2f6c5da8c450236050c53c41b9814a0cac18e826918561474290832f056216142aa820d03720d0c231845117b60f546228a8d0786324a228c1970322015c04e80070ccd06e605281b9086232320dcc32f063a08341928193032e02942808195176a2f6c64687490a7a1d6c0cc81ef11f505b65da816d1896050c60740a588a20cac18e8269064a161c1568a8300ce02941a0833f07420d840dc845f0bf906e6192831d055a019c24a80d30cc21c1c38b81b908860d2c1c48ca283730cac18e8269032e0644290832f041a0f3c05181b8814b0c9418e82ad00ce2a0c2c3832b04d2065c0c88521065e029410685fd079e028c47a45fd8a7a174c2fe899d8a62247e00389ba91eb0cac18e8269014a06e60dc8bda882f105c1a0475f897a1d7a0dcc9170a420f4c61581951516247c07580e71371034e06988f5158e000c54e80d3133a06e45c2499d81a60cac192832f063a00540098c0281a723d40c981970a0224041d08195011618f4001804f01a62f345f0801316f21d240238bdd06c23ea41dd8bea81a723d40c981970a02022c31e804f20221484197831d01a6082c1e989039856064463b8c431906) (ReplayFast.packedGroup 6 0xb2c1c5834709b20f8c26088910ff217b427981151132054c31b86ab0b5e16e42dd871f111e21c420380eb08da115a193c155068e13641a783250656105c2f885ef064e235a20bc38b068e13641f1834f064a0cac44885ed11320c9e4aa842e82ab0eac165800b001a0e2c1a384d907c604f4297834f064a0cac2d282950b1a0c9c28884c1033213bc3bd85c102a6055406b824d062e105c44887c302263ecc402817f071e10760058688882f0034003800b022e0f0451f43ab868e13641c5834f064e210420b83aa8837195c27743e3801a002c1f14417869e0d1c29783250656169414a852d0332102e4fd88fe8757003400583ab105e0f8e16789fe875720ec3e8800d00160a7408b85f1027a3a621c7cd91054a35921c5c52f069e0c9419585a5052a0b660cc82d88677066419d8e828707066474e81e31d0d0da608b8e94869f13941a3c32506810cee0f081e31acd0ce602e805f10650c9e0cc832b06721394274832686730b5c192852f0332169414a824c866b14a42a7432f833207ca193c32703e50cae0cc803c864f002c0cc80710c8e01d2192c5130332064401e41c38332070a18fc7eb0ace1f7218ec2fd0e890c5611580b484a30c8c1948250832f135c21981970146034c2734313826e0b4c157430f89d20b8425642f59a2e34d41218d02856f0dd419e42b5867a0ace1f780228563108c54084268553160c21d803684e30ecc01141d984020762136c5550ab500de01b842284bf3e5c0da4037806e2792109c0371491084601b8610841300dc5004205806e285a0fbc037146507ae01b86b283d300dc2c741b9806e27aa0cbc0370df5065601b85a2832700dc1d54191806e2bd20c3c0370a8105b601b81ea82d300dc4ca4167806e0cd20acc0370e6d052601b8ae4828f00dc36f4139806e1ad2096c0370e59047601b8368823700dc2864023806e008a087c037071d03ee01b833a81f300dc15440ed806e0c9a069c037063d029601b80ec814700dc15b408b806e0ad2043c36707520cf2033c9b50d7e1032028c9df159a26d201bc0a30326065c01b850100a2022c03740378a2e019c29083b70146299c647803701a630ac33087070146112c043869b077219aa01bc0670a42145c1db80d30cba1b540c88193014600dc24a8139053a2ed40968bb5032e064426180d30cba1b540eb890701a6197436a876303ae081c0f28cd4810f034c5448a7a80cf02945ed811b014a034c615811d176e021c0338bbb0896043c4cd8bb880cf2edc5b780a301a630ac0cb8191032614840ca8a6707a22ee45d483bd00ce197433084950daa1c5c09c8387053a1d8c0eb807b11da23e40a480fb05920f8c39e4087823604745db8b6f014a028c08880d31856065c0c88187032614840ca814714ce022c1e88bb917520ef45528a7100ce2424505865504460b242628fab02a6021c4ad85c1040a03e418a4147823604745db80a5185614740c885211776118c225810f07a22ee41de8aa6821f046c5db8c2b0896034c544810e823b046c05280a30a3a0c94197811d14ce043c231849503ea051a0a4c0d31856039c3308707068d051e01b80d3185623cc0a3807d0e5e052208ec52101160f4448b811c828f30ac479815901ce065c0c986ca8237046c1a18037092a06440c980a302720a7406981470ec6081c5e14147868600dc24a81910326028c09c829d01a6051c3b14159832e065447588e711c5051e08d8343006e1254087808b03f61ab40528146823702945ed410f81461be453d40a58146034c0cb8191032601540528139026e0a740028585013902960528495006e043c08d801d053a034c0ac89fd1771056601b810f053a022c0cb8195126a30ac06989fd12d105264758061153504760c989271226018402f8a22823702942908495006e0d0c0518055032e0644536410f8686028c02a81970322064c2908135000a29b2052c0a300aa065c0c88193065e0c740528135000a083404e40a581461be453a4037806e0294646406781a63dbc03340a5814a110c00189ba814b043c22180a4821f022c05181970326148428b836b2022043a077c53b0d2502964dd80a30326110c0c88005026e14ec1b58359071a0cf203bc0211375019e1c58bb8806f028c01b8a6701a605c46474037806e028c06981970322064c033805505ea198438b80770042027c1dc8171071632e203bc0d302e2329a033cc09006e034c0338ca317ba198438b89170715019e5ed8195032e1d2404580a300ee0a7403380a50966107431e407781a6198438b80a3032e064403b80d1096603bc08d838b0ec601fc48640ef985625a408e407781a630ac3288fed00ee03dc077811b02e232e208dc6610e2e29441c540a581a6198438b808b0146019c25980a519722eec0a48a8e814b034c0b8407781a605c45c9403781a6065c0c980a5006e328c330871707120e840458077176e0e8c65540379812022c0ca81970e92028c34280d11856145c08d8be112d2047401b8bb9148e18f201bc195032e1d245c88c2b12d2034c05588ef0ca2117c32586710cf600da08ec0a30a3a065c0c881930a4206540ac894511e2264402e8bb882370c9418e8a911856034c33087170116046c07b86850116034c0cb86610e2e064c1c4838b07420ee403b811d032e064c0ca894311de263c35e805d174d))))) (q (q (q (ReplayFast.packedGroup 6 0xcaa20ac40b02aa14bc2d580b103323b440cc81550a5e16ac058840b03ca25b46ba440b92da102a1c5c1990715102e80083690816165c463440b86d202c40cc85990fd6037c0f983b110810ed605881991ad10eae05881991d550da6570836920023fcc1b481550faa219c29785ab10de02c40cc84eb076a07cc41583b101ae1ed4058815503320eac14d886d0b223aca1d8ce1103ca35321d5c51102150e2e525838383323ada1b4c15509ae138c1b4815510de055427187d509be218c058800b033208dc41580750ace018c6b8436990be1f54437852f001a002c296886b027a182c1c54365848635421abc1e70746141a1a7c4a1064d0cae41b80df0fa10c9e152889082a312ac1ce40b18a6a400c0cc815101620b8e4b681f28163055419381510a5e2b842d5886f016220ac0f082e312da3692171c8670b2221b42a4833e82a305445708155064e002c26f84d706560b8c415807503450cae435886f0a5e0034005852d10be182c09e81170be23a72171c52f0a5a0b441a3860305fe0b8a193c15515c2144c193819103b10546058815509821f540a88ae10fd615142a387e90fb611e414086770b261a2a0a8c1550faa2b84058832709be054419183210db63ec2193c52f0b5607620a8c7e70fba0f940aa87d515c21fac16380b1098214bc005852d03b216342d585a70c32135c14c877902a2182c30182ff028e022c03a87d1045e07843e986211af9054626b852d001610440068347027a0d3c0a840b195c202c2192c2df0547066411c81f083b31a7c71441519c1238e471f84a104aa2242058c15509820034005852d064a0cac20884df09ae054414e82a310de1f54409886310d60b340c581bd037e0704193835704a60d1c088813705a2058c03a882b03c2366c0a983850d62076443287530162351c048879486af05544378641098214bc29685eb0c06185c17f877d0dfa07fc1068844864f05543ea831b06460d1c171c2ad02220c9a151c1510656135c26f832509820a8c0de81bf033a08dc42087d110661904163818b06ae0bfc1718323068e0ab42f581110c2e1dec3be85c10dfa054c0ff805f105208c43c8435790762104297852d1086180c2f68f2285c70b1c28982ff0afa083441e882907ca080c1ab423780160664168832f00e208dc0f842a38a5e14b441287cf058e0a8c17182d1068e17ac301861705fe1dec15685c10222054a1a3c00d001627fa171c00b00ea3622151c05b03c20cbc40741518656135c192852f001a002c296860b027a054441287cf102e0e2c40f41518016003426b813d0a5a14bc30584df02aa054403a82a3033a21043e8882f071620ea151c82b034707846c44151837e06f426b815509820b8c0d1886f0faa217c166800b001a04f4296852f0c160a8c1b2864102a20d1c3f241518c82062c6cc84cb1eca11dc152815086cb1fac46a818b022e0d946238fbe85c7135c0de81bf05c6002c006813d0a5a14bc305841102aa0e0c43787eb112e235412181171d1a3a641b4849b08723a3a1c1c00b001a135c09e815509820d3c0c582cd0706217c435838b822e17c474c43838c8206fc0de82430c321df437e81ff05460cec42442a385420a8c74c434f8016003426b813d0a5a10440aa87d50fb21f9412185f11e223a64796849d08723c6a171c52d0a5e182c0aa84c105c60cbc02d834f070619041c587d50fb21f9416382430be2327c20a8618871719040aa84c103160b346cc84cb1eca186423b815304860a9442f43838016003409e8155098221bc3f5889711aa0b140c58117188e3efc0a9434f8016003409e852d0a5e182c0aa834f10de1fac44b88d5058a045c6238140869f055426086410ba21f543ec87e5058e0d1e2f886170efa327c37e432b8a6e0caa19dc22d04190cae0aa852f0b563c7a192c53706490c9e0aa886310de0b3426085eb0a0611dc415877b065e170402d8152864b144c19281911dc50c960aa852f0b563bd20aac52f0a5a0664192834f0656169414a834708160ec419382a5068e13641c58155001600341f1813d0756016c19d432787620e2c1a384d907560f8c0aa8327082e0e0c02d800b001a04f429784a90fb201743cc84310677079419d443191220034003800b0a5a128424f8143022a27cc4908091073e38da1c1c00b001a04f43f688d71132045c2f88382882f0c9c1c5834709b20f8c1d885ef0bda22421d8c3ab02aa06640f281e11da50e0e0cc8382864f0554005800d07160d1c26c83e3027a0eac1a781990fd6225c46a8117064e23842f9838383c23a1a193c34f064a231c1a384d911aa002c006838b07c604f429784a9112e1fac08b8e8f080e233c19585a5052a06642dc8a450c6d0556005800d07160d1c26c83e3027a14bc254834f064a0cac2d2851102aa1fac463889711aa045c7478327080e17cc46788e10b7211920aac38b068e13641f183250706055444688c3022e17c41934383801600341c5834709b20f8c09e83ab0a5e12a40cc87d90fca17c41c783b11462078c7914327801600341c5834709b20f8c09e8383075505561d582cb068e1364297834f064a0cac2d28295098206640aa8327049a0c5c20b85f10bde201446b82e9022618dc0a985b90b761aac464887d0e3a13e40758176882f0664297834f064a0cac2d2829502aa0c9c12683170756) (q (ReplayFast.packedGroup 6 0x16dc13787f68e93003429784290846200c39e87451cda3c64261844b0f5a3c0c4d0855c8e8b1cf413747438792083a39ec529131a011429785d30e7a0c5c134473d8a52263439f873c80db01b40f9473f81621774312473d8a522634022852f0ba614b4302873785f209a2097c12f0eed1cbe2b1856711b107660cc81d91d5d13862708abb0ade15b446d462f833218ba17dc30905f61812396c2fd026605fa393c2ed05e22c1a135c2f904d51c9618580a682c7058c22184c301d61eda38fc44d04ca21ea0a6c14d11da239404088e88df713647f746ef893a2baa1cbc555095e0e5a375c00500460d7236fc6db0e060df40a28715039a01ac36ec9f900991b5e29d836b0a96122401f461b8c360eda365c36b0d391b1e00482a88d8302440c246bf868a01f46f746198062186235ec2431cd5093e16d824e8a2f035406b88668a1b03d428685168b3f18fc4db441b9b36078c6b6424f852a167c12742f785ee18b20a9c41b02a509c6275839a82cf059c13846b58752028a359c555159224e47c283f103211ac621d8a148d5f10dc05146ad80e22bec03946ab8a4e16a2033c44d00cd1a9e1f883ff013d1a9619f813107f2064234fc5130f991a761ae82b506b51a5e1fc80228d270fec19e440d879a026205dc4490819013e02780ba8af70d7c4d7857a89af2bcc26b81ed0145143e15d850f0dd60a9a345c48f147107a616781e88d130fbc051437393421c0c332837308fe117e26f82270145065e1b5853b08be161c1ae8359000a00fc0cb84268d0b12244bb467f8a721cfa2dfc4290b7d19ee18b8323041500e60d781ab048206ec0708989007119de51e804a8cd70dfc0234657826e174409e421184221092303caf301491796185818289bb0c3c25684dd0c0d13d627b85e488eb13dc27a41518aaa05421eec3eb08e90f161ee83c48acb0a5c0e843df87be1592325c4f105e216cc323c62d135217620a9c4d5059a054a27ec2ef09fa05ea31ec9ef0e4a254a310c5371e0111ee1f5847b006209fc06a89628c33017c06a8cec862b254c357831488ef062c26a8ab708ed18461bc833e8c130fe41fe833c8bfb177c05145e78bc6028a19bc3370e0517962d8862c8bc316742f4447580f6087405a410381ca09ec081428188ea0a022e8c2fd0309170626f857787ee028a27ac5b70c590f961f28576878b13d41e2431587da0c520f2c5b91d7a07946b545b983c607846c944db87de136a2d1c0e70205166e4d88dd68b2f10cc051457b9f0a07ac1cc4579875e046a2a0c3bb0af103c6132845301e1081621d820489d7123414cc3f10145011602280b10a520a642f3857b014500ce27580330f1113be17a885c88af115c68544e1909e22e42b588be88af099469b436f90ee06c4427429b88ae1eda022c0450a810a3e10680a0808b0dbc14c85290b360114200854e808b0a6c14a8299008a13bc147885d0b2e13822cdc29b052a0a6402284ef051e217427083ff0b2f165c3ca8865000e002c42280a1036201fc67e45978652161618c820c808b001c02283ff0095156e3d9802f0f250dbe14d829909c20ca418c820d051e16142ad8007001614b42cb836107fe0fdc1b780a10736166c44984fe8b3700bc3de858f0f65165e003800b0a5a14a42a7835b08020fe427580a107361ef43d987890b1f01fc52745858f6e138c01783ff0f2d156e22b81b1006a00bc42583ff0f2513be2f2819905e91386058800705320a3c14d8329063213bc2f084e11036156c0b4820d0c762044413856f1a65138627082990a5215ec28e44e189de0a64003828f0536120c246804b09c115ee1f883f30a9d145e3c78007008a206c3d7881500161fbc04f80e500fa33e2270c7af09c2342a277c29905361ebc2a085170a520ca418c820d0af6153c40c840109dd15ee40d8007001614b41ff83f706de02841cd88928ab71ebc40a8319103a138473685b70c76209a2a0c5e70a39148673084491cc9147605880a28a2f0fd41f8850d8f1e1406018881889ff226c1ff879e806700cc3dd44ef80621e3a275c02f006a1e6a274c1131c8d138e40a803510e5138640a80e91039131641a83451071130e261887b01ca200a261c0e701d21fda260c7db0fc60d143ef44ab81b603543f044a99caa397c2248e5688af1ebc0d887b28453191411486f088a313e427f88d08503165414085d688730664126443188963d1a189c00d0016094c17d8312882f0dd405143e187c23e8a205c52f001a102a20ac87b068a21ca205c4870902108a1f3c37901450ed60cc8e510a6a39da1d5c1c1002a1dca1c1c1e100322872059c3e709a202cc30b84cb0cfd037e06f80db0f550cae195882a86d32374463859510dd0c7e2978199007a0a4c50242e3846a3ec20aac8bb068a228a058c15509be13841c182e301620da4458884100c60eaa058c15509c2137c1c182e309c602c40cc87d1063e3aba1b4c3b507560da405881990816165c768440b87060b8c296800b02aa104426f80b10332079441983a31d550ed621f81548757002c0aa84df09c60e0c171807507690e0e0aa84d708160e0c1a781550a5a002c20883aa8707055426b852f0a5a138430580b10705102e006815509ae002c271813d0162066473e42e382aa138c26f823682ab2b7c1b480b102aa14bc0cc85ab2002102c70a841505c6) (ReplayFast.packedGroup 6 0x454022828b014614a42914115815e0c1413441018a5215441fe851a81cb039408a8dd081cb08041038ee0818f001c00581248113031c1064029900602bc297852901120404319826910f6173c0728028824b030404e41158406378a063c0c7000e002c107822f0d4e0122014c089015e0404319826910f6200c014888f05d206647258e531cd2080c428820d067608bc1188233107220743d088cb03c6077c13c816a820300a408a88cd015e05e42fb8165111e233c160864102021254137887b10060ba40c481991cda392c7298e6104ba05d408987e303d2049438e86f1042e07744ee883883d308043aa8850824b39b4137887b100602c4297800d1b6a13f47c68125014a296c7324175892a0ba42f58e47054e12d43768e630d761b340ba416584de10aa072c0e5080d0456137887b011200a405781e902ca17dc08a41658baa09bc43d852f119e07f443485a70b2605920fec8cf100609bc43d80e50f821754447852f001a002c4fc82d91182169409a87e30b22044c74a41e9811200a44478803015e003400581790bee07a416c813509d21f8a0f4c8cf0baa14bc0f4886882f309bc08a887a8113200c014888f05d206242948319065209d402288cd02f21f0404488690522207410d81fd057a0b0441c88cf064a153210dc21b041a21420fec47d0c86066437e876b143e00f2044c1790f820114466864306520c644018029111e0ba415d81fd04de0a2c2d7881d041a214410d808883fb09040bc87c1008a233401480af0a5e14a443d84c30b9e04542fb88cf03d3169c48e4179808a233401480af0a5e14a4146829310f6173c43481150bee233c2d385931cd6059677182651e5504564478803001a002c464813f02323a5c72382651d1100a605785f9119e0a74014835309861f0408a804505260c4208ac29d015e17e4467802906a6130c3e0858d0c5e21a42cc89f5118100a640180af05fe17fc464811509e617e446784c70bd600a4466804504d221ec177817910d20b1c13b816482f30b3c21c4029853a200c05782ff0bfe232408a84f30bf2233c26385eb005221ec26182ef04fa1f040f4816505720b1c21c886882cb19040c486150ee21df438e86fd02f2085c03c81fd02c907a6320818905260a5c434881d058e18543b8877d0e3a1bf40bc821b044201e4428877f107100a62fc88cf0c820bfc0c4826f03f209a414585af03d2083413a828d103a21a442887c1058e0bcc10d8029099110ae261840787821f021a9c26f03f216ec0f48311919a164c434429d900602bc17f85ff119204542fc88cf098e001c2f5829d080e21ec2c682ef06220d4a08ac111022a0ab416987e286230bbc27984c70bd605dc35b86b909961ccc37286150c261294188869504cd101e0cc8e4b063f14dc735429d8bfe23242fc88cf098e0bfc0c4852f0bd609bc0fc82690b7607a41068275119a21a42d388510b260b1c1798e5d0c82185473c877d04061bf4428821704190596045867b10a103ee44c85b1112902be39e80fb02ca02bc22484530a5e00341378e6505ee108c1758489008a284c2f440af82ca03ec057873d0162001c294826f053a0d741af82f709d60baa17bc5b10b6a2212175c8df0b6e220214ec26f1cc20a040b188850b620f0444042819cc2099476c4101800e14a41ae848d0201059605788d101f61cf414088d104de21ec2d988cd008a059407281991c9614d4733428184de21ec2d98767119906f6246833e82cb042c3e04125800e002c353831e81f702bc228873d016217ac77287451cda130c07d80eb04b61f0446882f70f063f340de81011e0604940b28de705020a7478780a305d60c7e27388b485d70eec793429d8162001c005852d053a1d1c1dc839b013e0fec051429d83323ad400c89391b1d0a060cc8eb506c21cc400d8e2e824b1d1439e8e6d098602bc07d80eb0f8211442f588d105ee1e1435d89ef00f23b941008851024a096c3c18fcd021606f623584910bb2233207dc73d000e1d1473680af0a5221ec0b180fb1d2e288478c844b037a3c0a07dc73d015e1d140068e6d053a17ac442887b02c614bc08882eb0fae045443e85fb0502220c78184d50896111c2828f1907b2294c07d42eb816218a214ec87b02c614bc296860510e20a04781844b1e32288474b8113061e1f5a140c0070a5206f2135c48f014506f61ae848f020102be39e880d015e20040de829d100617ac13787f705e211d43c285b70c7e13dc0068c991cda130c3d6848b02023c0c225844704d6288438089c901f63a5c78784950bf60f643548601101506f640185eb101a1cf413787f705e211d43c385b7015e200431f852f001a001c005852d033218144f98e6d09861eb44fc87f5057609dc64c8ee51d6a1bf410b81dd037a1fc43f783250aca0104403822b0f19040605880070a522bcc05140af901a200c39e852f001a10a42118101015e2014203826f04d7200c3fb85b71e31040640688030e7a14bc296860510160404022826b0fee16dc140858d0b3218bc3fa4281885214bc0cc8f2b13f616aa080c80b0852200c29785a5101216442d88f2a815f003429784290846200c236880d0e7a001c00585eb0bf627cc1758749101216c427a87831f9a02bc14087f5063e1eb413784c309920a1c73a842b02010c7e214831e8e932034401873d0e92))) (q (q (ReplayFast.packedGroup 6 0x12746ce40ad8a5214bc04a85cf036200a4185800715e602c4005852d0bd602b41ff83f107ee09c403881d3038a1e3c0408224838b06640f9820b0fa21f7c0f2872f00c20712105c19903e60ce4105825d908222f40f2872f0389082e0cc81f304ba01e410789210222140c41a807f1051074e0cc800b00e207cc3ce88ad114e22c43ee85070ac20ce40f281c588360eec6d140ad8a5e14b430581b10a52001c5798029001617ac0e283ef07ea01c41058079013602b4444884d03a6141a056c199001601c40f9822505021f4405687eb00c208c2140c19903e60ce412e88410e5e362212ec19903e60ce41668231107a157c6c4423184461cbc0594225833207cc3c9879903a61e4210fc1d304371e4401887b08417248425a83d6838b14a429780950b9e011401481c501d710b4294800715e6066406180c1017a3ec40f980ea838b00a4003852915e60c2c0f481c483fb06643e884c103c907a6106820f067608bc02780ea838b00a4003800b031106c6014830b000e002c1f9840102de0626050842c81d7066440e880f103603ac40c416f846608320aac1270c15053641e855f1081045614b8100820706643d087910f3e1e6c075c34503c902d60748154815f14a41ba854a812b24dc0144089801a002c52185f7027901a643788631056140c3ea404385ca143a020cf0308963c62014c029012a07a4020826f076a0f04092404183d201142948007022a2bcc01480af0c6616ec0218089016a01040348081845e0832034c3f507e20fbc1ec800b0a5a17ac04e83d715e217dc2ff8069100e1ff4405855f1ccd01a604080eb00d205bc424406989f206246da807b1096213442c846f058201a2075c16f10a9020627c81890f3a1e6c3d4879908de0b043d2806989a219142af8ab70c2d01060b2809d00d21ffc42788b90c8a087c020816f0f3d010643b884f05da06240cc80a9047613fc0e8808b08de009402082b90f7a040c13d89f680d3059404e83d9033203ac03e83ff04760744045802500820ae40a68081108e212c3d9846f06c601a4081414d8fee1fcc40387ad05da087c2b6818d04f6302a03ec07d0fe601fc3c640eb801614b46db8db31b7a0d141dd82031b72212c063c3f7073502d608a8529000e2bcc0f480af0c6616ec0218089016a031c315407d810201f43c940c783d20454294800715e602bc2dd80430c66022449140b58a5215744918007001614b419a86a707e20fdc107839b016a03ac0a680c7005e156c3cf856d0f49031e6848d0d018e343a0a6c29b029a36ca075c1991cb6393c0e08d10816b083c3f7878f1042206c408856d00fa36f2044c00b0a5a0fcc1fc840107fa05941cd80890aba151405a80331a1234346878d11018f0eec1b740b58a1a1eba044c401000e0e9a021c0af03d216ec3198529000e04545798029024a15740128089018e06c402180410a8a03ac3f987fb0f1a201c05a87ff0ada0d1403f8dec816b08741ec800d000e002c29685eb07de0f5c3fe8af10bee17fc40589f309a2157c16086170ef21d4c26680b5040e0f92075c3d9001614b40c484f901d6211c43f88730f2e1914237807b07ba19f43a985090e76071443b83ef07ae21d457884d10bee220a0e2c56d078906c6063802507b2001c11881fd036203ac423887f0416012443983f508de21dc1b182250389082e1ff83f10f2e21dc03d856d062906c6005852d0fee1fcc0d8833507fe0fc41fb878d0ffe0e6c2c741fd800e10041fe804883d314a408a80af0a5e07f4105821b012a14a4003811515e61464014826f024a040414b8fb3004a010c02081e901d621cc3cb86f307e61afc43b41e983d214a43fb88090ff609f42a583d907e61ffc1a282c28417045410580ae8463205407587ee84170274184820a843702547368115015e14bc29481fd8c6607f2105c52f0a5218ec10681f90b9d0276003800b013a0fd405341fd8b9e09a4145810083d311c423788a282270fc42a540958b5e14a4003811515e600a4057852f001a09bc04a8a210e02272421185ff03d2049422981fd05023a2c3fb887102261f5a0fecafd064227d20f4c1991cc600b4733416f80f636d204ac5af04de14a4003811515e600a4057800b033205ec0bc87f7012a05bc22481e910ee07f404f80bd03ca07cc41641fd9b6e080403e88470f2e0c24118820a83d309bc003800b0eaa0fd4423809d040236da0b7c17b04de001c0058e7102de21cc1a288770eaa0fd4423809d040236ea0b7c7f7000e002c35383ff07e205bc6dd40958fee14a4003811515e600a4005871f08a6025419e86a707fe0fc46f4816f8f2e01f443b409587523cc404a8f36822b04540b781dd947214720bdc4a902f63bac2258ef082f711342298ee882f30994290416f822a02c413541558a420ed208ac0af0162001c294811506ba0dc43034115822a058c014812502de05ec0ba8179022a058c0148125001a39b4730852102aa1c041e7417b8b6a39b20b7c1150f6e05d44408287005211cc3fb84f902f221cc29485510a9608f40578163024a066428e849303ba21dc3aa88470c760f54179831900f207440bd802502de1ae20eec199068a393429b843d1ce505e605883e682cb001c005816482eb02c43b380a282cb08341078231013d058e058852f0a5217f42e7412582c6130c3d641158162) (ReplayFast.packedGroup 6 0x10b4294807f0162028c08185df131905d60fe85170f69040e0ba8029036201fc05880a300d2280c0c2831706360c1c345829d00fe02c4051848902050a7605880a30a5e0664126833f091a16a406d4175805201fc03485af140605d408941898b5e12440c48112851b00cc3c785010f5d036e294852f0b9e037c06d87c70f6a1efc2ca81fd1c59036e057888110ba21e42ca80db1c85037e46688c110d2165406f8e2c850302d4440885d10f2165406d8e331c06114c72142718a5214bc2e787c10f8e1ed43df87b70b2a16d47a08f49089639aa034c32900fe15f4034425d8a52001c1af817b02f202be0748e6c80d301a419080290162097431280af02aa179212ec25d0a5e011414885a900fe02c429480a3090e152a12ec0450a3508de3e287b10ac21f22116c5290aa107f606f84ab0f7d01a60348045065201fc2be851a83b301142a840cf890e1542034c319005201a436080ce820715f408140cf8a52001c1af819906420ca40f8802900fe0a4403480cf051614bc02285cf063202c40518183030a288405c861106f210a40c881fd0456076429a81991c963a7c38f8eac845721a442e817902f507f6294800706be06640fe8ec31a3e3b2c70b8e51002603620fec1fd0a6a07620fec529000e0d7c41589cd03c63cf2067c329039e033a081c5290a5e173c08984e11e4d01a6148828b0a5214bc02285cf03320c8419481f100fe00a4005806f020607f403080690226369c29a8d7683fb011418c80b10a5e136c1db863b011227b2081c00b03320c8419481f100de0c6403f80290162040c1db869b0305040e294800b03320c8419481f100de14bc02285cf00fe00a4058806100d202bc3128089832216a2034c52f033217ac2f28111011201a42d380c79b1a0d946b4407f8c1201fa057c321063214bc29686050c0604cc156407f80fe02b61ff869280ff031c1fb80ad015e0114294800b00fe040c037815f028f153c297852d028e08d430282df0115057e0cc8fc882070fdc1f780ad005202c4003800b0362040c050817f062e12b2081c0290a52040a03fc0c707ee00a4294807f020702042a7407f805214a40038af3015a031c1f783f7045a06640f981030162002c050807f00ba07f40d8815f062e05fa03fc4e1108620e441e8835106220a427b822b098a01fc1ef422d833207cc19a808109c2365411b820b833209c2063c029015a02bc02285190a5e066429485eb018e174c2f4822d03e60a04030820b04ba09c66b981e31b4509760cc8529000e2bcc0f98061041607941ec825d09c20fc46c4827111b6232c3d288a1115a21fc39387e70c7e13dc0c7846f08ea134c3ba42718ac622cc2b5884c84bb002c2968199041e09c403c839b08360eec3cf88b9114e158c55a420b8a5214bc2e98843107220f441685b71b5609742b4827110690186030820b10650a06058852f0a5a06c40af861d05a61812116c00700160664294807300e20b740d881f1063608d4116817f0a9e0fc405041c585c6153a0d8c52f0a5a04a4093860c818f00a40578045060609a2057c0ad005214a429785c9015e062408981c5018e0a040d884e085030fc437942718136083a12ec843107a15ac41440c78362089c06341b18102146a063c007001602840634189860625c2063c529000e2bcc005852d1bfa3cfc77b820110a2213c1a283bd1096031c7a2411382260bac46640af8a52062401480070a3619ac0cc8081015e061418c831b03a1044e17b88d10b6621ea040c307010102be003800b0a52044c05040ad812a02b42dd81b1015d08c6006800b046108de2628830846317dc2fc813c844b1f4441580d50f61082e030820b0fa10716294818987fe152a056c0290616003400580ad0bee17e40c4813d03050186030805d038901863c580610fb907a61d881e103c63562036c19900d9062604a81890159074e058859d0c490626294852f0b9e0b8439f40ad80520c2c05681551242062405881d3017a056a0e9c0b10016074c039815a83a702c4003800b07de0284106819f864612b20c4c02902aa02c432641558a5e14b40948154815b14a40d8800b033202b40dd8189033e07cc4918070833f06c429480ad0376067c1f8854e838b082c3ce414d8e5e05320cfc5eb005206c429480ad0312002c03a800715e614b40cc839b03d20d841ff81d3033e1e2c3e887df0fd6079403082cb08360ef4118419f8a5a002c1cd81d300ea0664105825d0a5a002c1cd81d3041601d40cc81c503ca106c2b38da31ae20eec0cf8a62838b14b4005839b03a601d42f581c50f21082e19c80630f2107a60d8852912c202b20c4c1bb0a5202ce1fb854e815b002c05685ff0a5214bc04a85cf036200a4185800715e617ac05983ef07ee0fec0f4818881d708d419a40b3801a14bc21380450a52001c57983d90016066411b807501d602cc3ce88ad115222c43ee88ab0a0e19142b0833909da07946ce844508ed02ce022800b00ea03ac2968af1001a14bc2138529000e2bcc105822507ae01e404d82710fa21fac111872f00c20b2c0594271867209c441e88410456157c16680b284e3088c39782c91b4635f4059820310b10896022800b00ea03ac2968af10332100c2a4881b0f9e203c40f83850672106a075c3ff07ea03aa105c1990f4a1ea43c587a30f22157c031841b0a06)) (q (ReplayFast.packedGroup 6 0xc942a5406f804a0c3c019c02502c6055401480b10a5e14b40ad86290c16059c19e4025800e058c02380290162002c0cc8529004a01c4037803304720fe40f880a30642120c05a403381d600ca03fc52f0332169401e405d87e60fe41cd4033800e0172012c033004a001c0b1805d808e010e0cc85290de60114542403382c600a4058803308fe028c1fc833c8067058c19f4025804a001c0b180290162002c294831b02fe00cc11e823301420fcc05184830aa100ce0128323144e00a418d8163016214bc29686f3061a1814312859d067d00960038163008e01fc0cc81110086011402780250f6e1e243d587b504ee0b1409981db044601740f780330f5e15140e8822f0f8a0c8c3d9864505da05040b580df03a608da099c025033207cc3d8402582c6010c0278025026606cc0ba85dd008a001c023852903060c940e24183800e011c0cc88311056086c17a41758052120c02285e114ca1192099c029012b0c2c186404f805201140cc824f049a06cc18b830c804b01140038047009e21843ea8795004a062a027c007008e013c0f7803104161e2a027c20b0fb5010e0038163008e05d40c4818f009e08f4190829103ea077402187bb0fb6082c430404382c605d40c4818f000e011c0278291047a0c840fa81dd00861f1c3d387e9030621b4111847a808701fc0038163008e17ac08881750312063c0278275052208f419081f503ba07f4081864308f207bc112878904321ed411180430f7204cc3e1864b0f9608c404a85930f910896018878b0f2a082e06a819903d107f63db87970fae217406a850a83df066468b81e119e1077600380471062089410d8d02831f001c023819910321ebc3c787cf0062062c0f9880e83170174678418982c614a4550418383321e9c3f4805d03e620fa0bac6f302c700a40588481082d054e0cc81f31a92082c54b8d7e81bf07f40ba87d481b30dfc05140958f92054c3d5408f8a5e14b47f3842d0ba21b8203fc0290162001c00586f5060607e403f80ed0902028c1ff828e80ff00a4137830304d20a2c2de822c80db001c29483cb06b501a678083331d51018e0cc803d0f821f1c3da87bb0f921ef42c983451e01013e2948a06804b009401a803110261e5411d8fb08053013c03f80b1014600a4297800d0a5a14a42f281830db2181418b831b06060c1c30685d300c601a4380808f14361bec03680951e323b947818e6d0406112c42840958a52179429785d30162002c0cc818902261234244824f095a1ab40f78061031501b600680690e0214bc014804f0bca14a40c183030ba601b2047c5290bca14bc0c183030ba60c1c18d857d09c201b67938e691e2a1c7c77040698052013c2f2852f030614b436c860d062e181403f80b10146003425c8421086a1892031c52d0a5e00a402785e50db218347f3807f0162028c00680070a5207b41368420809f01fc05880a30052001c294804f00c601a40d8806d06161be41e7863b06ba12340c7406980d201fc05880a3011e013c1b883d480d301fc05880a3011e121c297848d00d2018c0cc8095081216a4014817d04d2063c06d863b022502d61718550811f01a403f80070a520d7401480d902fa09a40b1806300d2001c04a804f005214a41ae80d90122011c171817d0a9e18ec047409580fe02c4051848f0169018e03f80b10146001c294806306e20d72031c06300fe02c405180690a5e066404a848f091a121c06f803d049a18742d240df80d200a406c817d04d2288429785a901bd0256034802900c603640be826900fe058c031804f00520364048807f0162028c3ab80948317001c023800b00de062c11581fd1aa10366027807f001a002c1e884b50cad0256014809500d2280c08980b500fe02c405184930852018c02783b91442001c005806f008e062c10c8e6d01b2077210cc7ab0f6201743c441dd9a82196c69f40d9802203dc71e80d91c69062e0c58d6319ea03dc6af418f80d214bc294898d0c6609a42e740b580fe0772031c07f0162028c03480290a5e055405a80630922122c21c818d8b521892031c07f0162028c031848d005206c4185806904e1062e3e087b7053a05ea081c18f0205018e01481b1061601a405a815500fe02c4051826900c60c2c29785290d0a18ea031c07f0162028c0318492820706343c440b585c20552027c07f0162028c3b3804e80c701fc05880a30162178c312404f8a5214bc014810302fa01a413485cf000e0d7c510807f0162028c23585eb0502044c0278063011e0cec2708f3f086239ea047c52f0a5a0c9411c80f90c09018e0898062809f00a4081817d00d209a4140811300fe02c4051846b0bd6013c031c8cd10f6234445a827d05e213ec323404f80520a040d88529020605f403482690d362884088807f0162028c2f58063076e013c20e8fb10a45018e294852f0b9e044c235800b00ea0a9c6c78061011e02d441f87e900c622ba05ac00b00ea363c235864304fa02d441a87d1105220cc42184fb03160bb42b783db09a6265a05ac529000e0d7c0cc81e50432130424780b50f5508660c582c900c6229c42688b309f60bb42b782190b3d0a9e4408877110a1f5c41688750c8613ec1ed8542853b05e46c740df8a5214bc2e780de850300a4034810302fa09c6294852f04d2173c31d40df84e20a0406f41038052) (ReplayFast.packedGroup 6 0x946119802504a600340cc8e8d054a224409986b11c4a00f41288f0c84e3009405884bc84a3090c42f424b833200f4012825303ea01a442f423f804a02c425e8236847314dc71642378466009412981991cfa0d3c755423584660094129834f1c0d02fe01280b10a5e003400384bd046a00dc21381c506ee0cf41fd8049017e011a11ac0b1004a12f41198253046a3a340998326846b066411a8e7d0036381a11ac233004a094c1a74233804a3c8c01281990a6a3ada118cf23054a3a42028c44d000a00247ab8fed1ea60d341dc8050845700fc112c3a108520e247d681068447078422a421b80a61ab210cc0d10a562aca109c3c9014505560aa8f5c841b1004050420b89be165a0f8c5270d5607c42d241fd886603e20fbc3950c460b6c0d741f59d160a9478241f185b6188a0f7c25103db0b5c0fa41e58876160c20f40978122025c02341dd8ece062a0e9c2390aa5071623f86ae836711640bf81b306ce0cf20d9c45902fe1abc1a0410d80a604340d9800f06aa24e20d9c3af00a614b4058839b036303b449c41a9821a29020cac0a3031f10dc4b6418d86ce0cfa0c5c53b06d604020c4c17f086e0e5c14c833c830f1b1c4e581b913b5060e012853b0ca505fe1d686b482430a9401d86d30241059e29d8af302ce0d720bac0170032004467f41698a6a36720b3c37101450596125808a82c70cfc220833c82bf1124198406b80d61a620a1c2010ee504be1d18143002e1a8a086c00500120ebc7c28939025e0434332835103da0d9c1e6876d014504be00281870a4a0e4c2bd40f58a4a01b400280091c96382c75481a90a723ad474f845304ca05546b48985002e1cc44b989750d8a0d8407a812f1a2d05560048f851272051e20884870145050621a845b083d04ce0998f1b09423c1a099c49d093e3c42098c3af0df104be4a581b681c3271434680e0825b15444ac854a820325742a5402f921e1ba448d802f133103e625380a281d7121c0fb40c989b212f2061c227135d01f6214807c816b016c1ab40b388e6168a04fc57f0cfd01ce178847480e3121c2e0406f8bba15fc2d282db0eb101b600280618a761b2a02ec6a50679010e1d18a9e805b01c4023402984f60a1c44040258052009403784830a5e11fc2d485a50c3a12040cc89e30499009605880a3004a14a415b83f90165009601681fb004a02c4051809d01c900b6037802901620034005852d005a010c0ca80a300c2017442a40618162028c2ba806d109e03b41e3806080db15d405880a3000e002c296852907720e6c1fb835b00c304c42304043808600b441480250162001c29480a3013a01b41ff83fb08020fd44268855109e0d6c2b1806100e63ce41df8f3280e70f0c1de8f4280c306640308dca80db02744148007033214a415b870b07ee213c019835b00c237346e383bb1b89018603081e31bd501860f185c51bf100b60dd806f008600940148443016214bc003800b0a5a0664294820f045e01d4106831706320bec05186a700da030404f83b913461d0c47b86890a9601cc2f0824f02c2018405a825f1b0235f40168d78816b06640f2832b1aa501f603e83690b2221b2056c4e701450256006852f006d0206212846880fb16641b4407b87e61bca038c093041d01be058802900de03b4038833c80eb0664117858503a101c6014806f016203b4159406f804a02c4297852d00de059418b862505f501be012806f00e21bdc019406f80de01c60058025000e029c02181991b86039441481e31bc101be2948007016200a4012803300ea0d6c00580a70a5a1bcc24180a307f60e6c0384043805202c4021806f00eb12041ff80a280e3224c072884e80df0cbc021806b0679010e01480430902120c2948007090a011c2a88481090614a4171854b06420a8a021c02900860c9429480b100de03b40cc82df0a9e08d40f8406f80860c9401280070016027c107803300de13846f1406f80860c94014852900de01c42a5406f8162010c05182df064a0dfc037802905c6146c038c15f061901be0cc832903e1010e19780b100160664051804307f208fc4f440438162028c014852902be01bc0218a0f008a0c340a3406f865e057c014800b033201c416e81f1046a01bc186851a80df14bc2968603025e1812021c0290902010a027c45d0145010e0588576806701f43ff879f00f6213a012c025006600a40218007016202b403740438066010c39680250162002c02780a307f6020403a812902fe248418b84dc810300cc040815f02fd020601280810a52001c01480b1009e028c1ff835b008612cc2314081816200a401283f5025901be051848500dd010e02180330859010e2968043016214bc306804f0102028a047c0450de50206012840107fe14a404080f9008a152a040c40107fe14a411d854e80df032c064823b02d1013e39a8028808700cc297852d02fe248417e860c806700a439a80250162028c1ff8401018603040214025806600a40588025090a028c0b18007001614a42a5810107e60d6c04084630142023a019c3c1004b00a4297852d03320094019804f049e0c7404a86048067058c0038047004a14a44f18a0c804b009401480b10a5e00cc170806f036202d404a818c816b009401982e10162189401480250066084c1708163016216740b0800b016a283c03940b58a52)))) (q (q (ReplayFast.packedGroup 6 0x4cc0388007008e03f408182bb043e229444e88a10ad61562018c103108e21cc3db8871110a1e5c43f83eb04fe0b9c15d856b181500ae01a82b5004a14bc00385290632011414580bf0522173c31b8113011e05bc025804700f634dc099802b10e61edc01887968057040c04987c10f121f1c3dc821d0055024e294852f0b9e024c018821d113a228c443802b857600aa049c0af0f4101ee003804710ba21843da8795006203f2025c03500960ad4022828b004a0c64294852f0b9e18dc0898329039e03340488079812a39b2025c04500f500d6025803502b60ad429480790aa201140a382690602027203cc03502b6008c2948078809700d4061815b0a52008c006804b02e601e60be81d904d1012e15a815b006a09bc2948025016214bc25b80ff042500d615a815b02e2024404a809307ea01e4003804b0a520d742a88193016604240a3803502f605e47364035903a1f0401a889c828f02c4297800d028d02ce04a8d0d1a1202cc14d4193816214bc29485d30bbe0292059cd090046044407e8d13102a211c43d87f7089e0a0c0ff8419016505c60ad800700960ad4294828d0aa2153c0b880951a1505c61f98023004a02c429781990a5205f431c80a30ba6178c07e803d09dd056e19a83f3000e14a415a835d07a905360a68a108267212c3d980310f25042627187b681fb115c69040e78e223802061c0bf0e6d00b60cc822f005a01140e840bf804a0c6419082ae815b001c00583f30419025e0128007001618e42e18724812b130c09287c080e328fc44380310f31017e34580a28077105443b40238076039401180ad004a02c4297800d097601c41098a530332042401180b1004a12ec0568071042600342978423086a00f40618a2b04a6001c0058095012e024410d815b00be22244438a3f0f32217c30c87d880bf02c40848023004a12ec0568071042628ac10d815b033200342978423086a00f412a838f10c61f5402f8794812b066408480230162009425d80ad00e2084c006852f084610d401e84890a521b8c31a825304de039c08982550bb639b2038c109001a14bc01180b1004a00ec0fd84bb084602b4296872b04a6001c005839b014202fc03883fb110e222c44780a3068a10d4125403b804a008c01d80b10976104c04a403b804a094c07e8849004602b4058852f001a00ec09987430976051e52d80a28267009412980fd015a002c296839b03320ebc0f9882f01f6271c75740fb83c6068a01dc02504a603f442485c3004a094c07e888f1092008c0568233016214bc00685290b9203ec74b803b0d9e3d4c09987430976028c2058a53005904ce77281991d6a223c003800b0a5a14a41cd835f11163c0c1a281b5110e070419b8d36805b001c2948551005a01d2084c0b1004614bc01284bb001a042207ec023004a02c4297800d097603f4084c413006d03f601180b1004a12ec056852f001a002c2968423017e0e6c19e80c3801614b41f88146817f00940038529004602c425d800d0a5e108c26b81f504f602b40cc838d00e2030c0c980bf04620e3c0f981e70989030e01280070a52008c006852f0846135c0fa8199086a00f412a89cc817f00940cc819304620e3c0f989c0804700941298023112209ec056852d00160e7411980b1026620ec1ca88d50bde042446b4023804a094c11980ad017e14b4005839d033205c401181fb0b8622642f68897072a20bc0618e7d03c63a42061c199093e00ec7568edd0d9e3d4c0d081b4804705c405680bf0466009412988490046127c76e82031e29008e0b8802504a6008c44780ad017e08cc07e80c31d1e112c7234171815a14b4005839d046602c413d85f30be204cc0b88109821208220b8c02511c20e544214133804a078c11841098046009429785290c6a03fe3b386e281fb14b4005839f004a02c4297800d000e14a4395835d01ca083c275885310921b8c2f9863510b5008e29680b1001602b41cf80ed15e2008a061c0ad017e08cc01282531d1607d477d849f112102fe297800d001614b41088426815b02fc01280b10a5e003406182b101da12f4212847f0159030e0128253097e08cc061827d112208dc29a82308187009425f82531d1a030c0998890818708cc1528e8c817f00940588199017e3aac25e8250817f02fc0b88233004a094c05880070a5209c425f827d046e224445b80c311920d7c0fa8345113e0dd41f340d5816203f2061c23304fa02c41218235018621ac06a87e5095a0c8c19082dd1f6220ec0ce881e81ab035408487c2818700941298891046602c406180fd867e0d0424085768187163401280b1000e14a421e8af90b42162c3e188d311aa03dc07f80fd0bde235c2e3887d01460b9406184610b5e175c373826684e308cc01280b10a5e00340cc8037087600f4138823704ee08d212ac27b04660a9413a825484f700941c540e7833200f400680070016217c4f9888f147e039c11fce010d7a392a0b8c233004a094c0588d151a5a12f41a740bf817e08fc138825104f608cc012825304fa0d3c45b827b0a523a3c0b88443157a3a2c1a2837d113d090e1198199007a090c435827d89361284747427b84660094058800d03321ac411a803d04ef09dc121886b0be2187c4374243846a08cc012825304860d3c74a427784660094129889110be128413ac2431d29) (q (ReplayFast.packedGroup 6 0x22e0a78106811319843614007800e2b2a040c00702a901fe00381a880fb001c52e407b800e25fa03cc0071ebd01d6003865280e3001c7ae400f800e003a031c0070a61017e10183bb0e320922025c01b1a95011638182250db50106224875c807739f429a8e90806b2b647be86d713a900ce29a8e9a80630634087402d888602da015c53d000a1a72014c0070ccd009607b80f080470dec06c400d8876272c19f83a106c21732005c589076e10ec2198555041227b2003c0070016003401183f707f6011c28c826280471b6c005c00d0a5200a451a8029006a003403a800b07fe00ea005c03110aa00ac0118111004a001c005802d0f2602840c286390fe600cc270863d10b500c6072800d001607ec01580070142030404b80ad006a00c201dc00d0a52100411d854b008a3ec201ac00d0a323ecc2ae81148063002c015852d001a0fec1cd852907fe06642a7854b037608ec02281d10182031410784e1065e054c0188df91b9a02d46f94031804a083c0a980b1033200c40a6824f057e187c2ce80df1dc2088c709403183323b3c1118ef2805b00340038319063619ac7d840298c12003600680b100bd00360068029001a02c40de80a2805302c424480a2801b00c4058852900f200a4181826906420a2c14486f501460034067802c801b14bc2d385291c5a033c01180b10a5e003406f812902c2109401d8071006900ee003868e806b00ac003852906be39ac7808f171a6a112c07b87c0805301e40188023016214bc29480290252028c01a85a700761a1401680df1c5900ee01a80b100f200a405180230252197c0188025085e00ec0f580df010100ee29785a70056001c294835f0226036c24380631cda00ec07488cd119e21a42c98f2a806b00c40cc803d032201fa014c03100460094058852f001a002c0cc8029007a16940518487006a0f8c09e403593c60b62014c0310a5e01e40588529006a028c020846b0a5e169c0158025016200340038529085e012c1af84270226036c60a806300f600a446688cf11a21f8c43488c90b2618c201ac0790a5e02c429480a3006a01062e7868501a900d601580250a5e00340038529085e012c1af8427022600d402083b480f700ac003852906be14bc2d3806304ba00ea03cc023004a02c4297800d001614a403e8137027e0c4c16982af05fe0be42e5807b0146012c03c407b8056001c00580a701ca01ea03ec07d03d60562040c52f0a52172c0cc85a5007a009470c80e71102220c438888510ba164c2f78e4480fb00c403e80890102023c294852f0b9e008c012800d00160e9409a8639062e0722040c0230a5e00340058529018609bc09a85c901020722044c03100fa008c294852f001a002c04480c304de07e409a85c902ae0c14075808b05161542044c0230a5214bc006800b012a173c0488135074a0222048c5290a5e0254018807d0046001c015835f004a06640ab808f01d618e418c824d0b4e39840158199047e2732047c5290a5e173c04a8089822639b203ec025016214bc00685a5084601f47c284b680fb008c297800d001614a403e80c304de04d42e489bd01030c14190826880fb00942978529012a173c04089bd062e01f2040c5290a5e173c0cc803d00460034005813501b60e94089407d9cda18dc089404b805614bc00680070a5211fc040403180960b6c0128031016214bc044861e806b00d4468403b8056001c294835f00763c0a03dc85b10ae16cc4234071890208b2025c0b1004a188a018c0310162179a018c0250162187a016c07d10ce01f41b48593118900ae058802d0a5209bc297802b01da13ac01286e2805b02c401580ed0a5e14a401684eb0b9d00b601580b101da00940168071091a18d4089402d806200b4058802b01da001c038840b00f60e04025407180560fc428e404b8332397c72881c11a2500c601583f10162028c058802b01da012c40a854900e2044c1da8885005a220424780310f6e04940c2809101361e5c423821d0a8e21fc2b583ed024501c61f88025016202940188636809700b401583f1016203b4012804b085e028c03883b5081602c4003807b82ce0102038c1130b6e1524413404b805a00ac1f880b101da009427580a3091e04941da81130b6a18dc411803183320c6418d8030805b00ac05880ed004a14bc294802d11a213ac2e7863480630e040e8402d816200ac0768627005a13ac089402d816200ac0768031103a00b429785290c4e174c1f8804b04d600d2025c8c900460094006800b033204f41f1834710d20b4416a8839119e06742f68ed6806300b4058802b01da189c018854902260cb401ac8c90a5e14a431385d3004a00d444785f31e5d00d646484f10a5e14a431385d310f60bc40118111004a049c04a83131006397c0bb885104060f82018c3f100460094058800d0016066409e8347017e0c8c0e88381014500b629780b1005603b429486270ba60fc427580a30226123c24387c1118200b43f180d71c5d00b629785290c4e174c011812900f100ae015802d052e042c51c802a805b08b41e0802b80560fd4058852901461d5c080402b805600d42948007056a009429780471f620c6c0fc802d0c72174a016c02b006a001c0238fb10636009419182af03f208f410b82e3005a0ad431b8031038601ea018c007008e0034005803101fa) (ReplayFast.packedGroup 6 0x268c19485e880a3026421d818d07a5012e29a8ede806f0f2c4d7402b8026345a00cc7051eb2012a000c0510056000402c8037099e006433087070e2e012c06c4037806e027200cc019003600546a88d0306fa04aa025c3bb12661d941a44037806e017c032844b009608e2032c037063d017e01b800100da188201bc02b006e014402f844b00ca006c00a80931c8201d4682406580561d841dd80d880bf017c00d8e0080bf1944736805f1cd101562ee836106ea1cc4221809680a3000403680651c4500de0008059006e0154028872101a602ec38384291f320cfc0db8361034a1a0202ac037000201b402a80658036031202ac2651c62080c056808e806f00dc2248e010097006c3ae4037800201b47304033806624c4082400f88961d72000c05900020154007803700360054681403780b2000402a800f0a6a19743628d310382183c06c40318776080c38640018002005400d8019009601640188589006e10ec03280791a05019629b8d5c8063005400d80191a5e01e46ab400180460164000803100ca275c06c40659e16080c1d58383018500c6000803100b20194057820300d202fc0e0877280d3080c10280710b722872032c03b0062016436d870300f20e84214843b00d2019403d81e101c619d47b0407b8a6e365a032c5371c65000603d804b004600ec02c807d0db601e41d086610cba000438b86d50ce63c1c04483891b3e078403281d680f7012c03d807d9e2a1974362860f038234ba03dc3731df5003e00e800e80971014011803b00b201f400c80150186025403d804b01aa342a03ec02300760244330871701ae01f406cc5351e39024601180590076035c24e808f125a3bfc1dc809081af023c78540d588961c8a061cd8500f234b203ac37d00b90166060807500b1030602b80b68167006406f40ad834e267a052c5350149016601180ad0686224c06d853500b23c72056c0db005602b41b98143038214d469840ad9dfa298477f40a58a6e3c7a050c5371e4900ae011802a811b0e844c1827281070eec044876514c5017e29c805e80fb0eec4a8407b9a56012c77d40318a76065c018843b086600d435783f9139d01d600d8dae80af069c0d2845480971b6c2df870280931c1c38b876e806714e412c402b8a6a3c22005c589095e155400484a300160e7a011c023005616242578555011a109c212847f031100ae011802b1d59008e01181310091008e02580570aaa01d4011802b006501d6257858909462bc410580a4809702cc015804b0d361be425a8075015a00ac02584b50d361be403a80c102d1012e011804b00fa350a025c02300fa012a005c00b075a0cfc076841e80eb03440a4402b80561554058405984061a4403d86610286194449281df05de1d340df8f9315ee05ac042402b81ca00ac03a869b077235a475882031d5e145436786c91c9500ae07280d501ca01d434d86f907de00ac0418d6a8057039401585551b8a372c29981831b9d00ae072807501ae080434d83b900b212d432e86d50a2a3af401580a080eb039403a8e7c814308043b1893d00f5020e0ee817e8097012c100865d0daa1c246b3407d8032078406186691b7d00ae37c869b023a0eb41f784b50aaa1bac015833f0a4e064405089ec80f7080433c4075880a01d2001c00300c101d62aa8111010601d40118ead01b2020c0118eaf1ad2008c03d85810a663aca03dc0230aaa01ec03e8d1680f7008c2aa8057002219840af807b1d6901f6046807c81b3020c01180d58aaa26ac75440838166020c01185551d5a35a403d8eb501aa198400b8e0a811b03d44e840838046035c041808c81af02ac1b980cd82ea35a2055cd6b002e3832041c0230aaa194432c8f931efe3aa40c183731b8635a47058eb11d66345c1008769081e02ac08c8082811b37246b782010cba1b5428a8ec88103377c32e82010daa1c2478940238092155408880750092014c2aa8111004501d602983af1592089c0ae8081011a1ab2011c3af1592089c0ae81510436008c1f4819f0199008e1d7805302a2008a024c0cf0092039403a805701b2006c06b8d8681b3355c06b80d9002a33b2072c075019e012402b855500f6039400d866102be363a072c0571abe356c0af82030cc607a40ea404980ea033c024801900ae027406bc6ff01ad012606780750032197436a81e11ef6155402b866102be01ec79340478092011c0e789f481bf006c6a840d7895e1624251800b04e5033e06b8d4501ae006406740db8a6a378206cc6db00161c0a06bc0c10a6a3622005c3a909be12bc06b80090015035e0e2870081ab1ca438380d393a6262405d40cf811e378a059c555016502d600a853519e501d605a80750aaa14ec13680b280eb02d403a8015003600641b98cec80eb02d4067826d011e378c2aa8075040214dc1c18da8819f14ec05a40c18032030a011c023127102d605a80c500320302062c08f015d030e0f08690818314d46c94065822e019205fc5371a7902de34881a1028502d629b85350d663cea059c939075e2b24069815c8163014c2bc40af8a6a3ce2056c5351be9029e0c381e4814b0cfc0dc841e814318ec18b82ff0cdd027629a8f12813708543b28f8a812f15fc031898d0bea06442d2409580420182049c2030776023c0d2825e8123008404c408f8ca219a47a981a10c1d))) (q (q (ReplayFast.packedGroup 6 0x9402980cd007200640188d32807305140e687150e060df44d3804c806300640298013055601540378f27008201d2012c031004a3c1401c80451df500e601280311e0a010c02980471bb6080401c82a8808f06b40e680aa8073034473080931d1500c60128d2b1e0a00c40448efa806334ac0298e6100260aa401c80d103e9009602186df00a201b432c8f9f00a600c4012804101123cbc0238e6e804b014c7328025008f011c03e807a80db004c018cd391a5e00c4685405180a6160c4e5843b00da0cfc2d2853f00a101d600c8f1480df1c5c38380530b060232026c5a10aa500760e6871506fa007414a82930aa61bdc026405980b20dac0b1406980d23e12029c0750086014c04883af023601bc0458513073202f405f8139010d02fe06a83d4817b010c03a8053075e024408d808b07320ee449c836106921c1c07480e480d310cc0348065075e084c1cc81fd017a086a048c091019a02e203ac0bf0122036436f80d301ba14cc69880751bc1037669a80751bc9036607380d5812a0352069ce290a6638b2058c7070695007600e806a81170e447f9806f80de0cf2043c0531f0a021c08680b1075e24e460a86870ed901de043807680eb004c03a4039938a1944526868d0ce200e2044c0130556022c38b80888137155c04d4043808603260e681450e2a0df438181ef03da16840e940bb839a00cc0a2406b839a051438a837d0db61c0c03586dc8123010c0a281ef0e29010e02180bb0cba024469940438176010c32e809101c9010e02180bb0cba024403a80951bc502a61b5805c81330efc06f40438176010c005865d01223c5405d865d01223bfc33087290e0e034c05d865d01223c9c02a8efe8087010c05d865d01223ca46c58f1d1dfe026474980a91e2a0374734404381b2010c21d82a913960cfc06880c907ee0edc51281e4808702ec0218d831b0e01046c740438ca23fb4021802501ba010473640259c4e3c640128e6481b3036421d89cb00da255206cc0d91b22360c6c38d850062358206cc0bb0cba024402180d91e29010e7828efb1dfa010c77c40558a72015402e400b8b0210ec15489cb067e002c1fb8aed076e186c0f285110b4a177423340ed82da06aa075c6c513c103a67cc86630e9d019e100806681cf0064072cf250a663c7206ac0d51df902fe05f8f0c8033006404840d981b2398c6c280dd1a59036606c80311cd202447ac80e481b339bc06c8f2881cb126c7a540e19e123c8c0188e6681bb0044007401d839a0df400e86768087004402140d58a663c02055c01d0155016629c805880cb10dc032401f803e3ac2022c49b0089029e24d822b139d01c62c1843b014e018c038806501f207c424689da8197034415440b18a4a02c2034c3af096201a40c781b1073102e6267819480a3160c02840ad88a61d444c980f2815702e43244099854a035203fc535003d016628c85df06f2040200fc01f006a00ba00fc01f06e600ba00fc059002a007c6e18d171d5a081c33086510caa1c5c7c986d11386076c03f86ef077e262c73e80df010a0e8404c8d6880ff3aac0118e9e80ef0dac01f81630912062a037cc150681016604a802e803f00ac00f80351d51011e4b6895500de188a00fc02b008e005400f404786e63aa200fc01f008e3ab475b89051b85011e017801f1d5a3adc016c02d00ed00be0158ea8803f00ac017805900fe011c00f80aa808f02b41d789cf008d02ae28f80aa80ff005438d8ea880b33ae470783730026346a023ce0d00263462017c02b01ba3aac754802f003f007c043836d00fe0cfc19e804700b2032c0b1823b0916125a017c02b1d52083c68b8e9f1b86080c0a181bb15b214ec1b586830aa2157401740dd9d5600ac75480210819023621d808d139503361d982b68137161c01440738e26037408f402b80563ac2018c44b0936026a015c0cd01c200ac0688e4b1d56318473e83bb00321b1436a874b1d3e01cc10180311e9a183c2d68f4f093215cc2b8825b04c20a7c3168ff1045100ae066802b1d56382c04180171ad201e46e1820712ce3aba070c0e101ca3ab2039c3bb18ca3a7c10185411e9a183c2d68f7b19c215cc14f82a104f208840c080728063114c1328030805700ac07040e581b2392a015ce0b077600ac06b40e38026003a070c0cd1d55037e008895681b3112c4d240d794c61d944b740d5957e1a82066ceb11d3e02bc7578e0b040628a46b480c592723e141ba8190815f3acc2998eae8153034425886b0813302a41234089893610a44f3405986da007c21e828507f602ba01ac197006900de0258e9e806b276401a8021011214ec01b8059013100e60ed8038806f008401b40c3947604ba05fc5331e1102ee05d8013002e33c205dcfd91a0500560158d03002a382a015c01b005502d66a780111a0102be0658329047627d424b40ad819a05d405a4097812e33ec00d8cf6812f00540098dac8127128409040918d8a1b543a740758d2225f40a140518aae018a01ac9d90a76065c1b5805100ea00d44e7835907f20162044c51108b2059a03ec4290482038203dc57f04ad01460d9805080eb14640ee40358a7600d2038c3a9068101b627281f680d312c410c4065875a0d0202fc587028100060cd800080a3065c29d805100be00d2028c20500a1017e1b58697139d016629d80350316) (ReplayFast.packedGroup 5 0x401b800500362864690401b800a0184010801b005a038c70c401b8046006c0118033013a3a8a019c0191db900be28f80c8805b39a47338e53003201fa00bc0b50026005c677401b9f72002e21d800b0bd600b401989cb0742006c00c82a902b203441298edb1c323a241528739094229bc0398b38803700cc01789cb0742002c065803b00023a7c00d8e188067272c01689db090205fa016c00b0bd610ec0f28341005a00ca00dc01b14dd00ce0f2800b0bd610ec2c1834109b2276c2ab80630a7e07c2017c0011db5002e0008ee7001610ec19f89cb07ee02e2016c39100e100860008ed8802b081c04c400b806a002a006c0a900b100262ee85390b9e0c1404f4007806a01da000c00706e6005400380010046003400440018002033c0044001800e008420680090166008c0048001000e023c785802d1e51008e0048007006a389c00d8081002b0254003400d801a000405b853506d624e46fd80a71be1003600c8057012d002600c801e800f001c00c8008800f006400380db003d0026060801e800f014400380190046005428f80b2800f001c02880010012388c7828ef9011201146954009800e0024028400780a2001c0068efa804714d40478f1c801b0274004c53500020382003c0070072034400c80330876272c19f83610012008c038806900a20e4407d80b303ca29343308443016207d2004c033139610ec06880190076002401e8001008e0032004c33f06c20e8400c804300121c0c00a4009800a002429a8f211cce00bc77e40438032382c75a8ea91d56392c7d4845304ca26cc1dc813b0cda345a01ec019007a35a201cc2a9006500be132865d01d602b2003c0530032008c032800700e2272c1c883a900be028a003c019004600bc003806900aa00e2017c069003200540268203005e0e0c0214055803200bc1c182030099014e04d800100a30064017400d9b1636140068d82809b0064050802e808f0064017892907060a941018f288087023c6c5403d9c163aac7578017018500e6129803d03e635a4063838f01f62b5a019c0a5015e00660298019018a010a012c0cd032100660128e25004a00cc00c80351c4e00fc04a84291c02019c6d74033804a014c71780a90033009471180191c5500960128053005300d401f836b139e10f4352846508be03ba012c0251df200940148f0f004a010c36f8e63136634b2014c0250052014c05d8d3b00261d0479a402980a6010c01981bb006215fc014805d06c2155c2ee85390afe18cc01c82450b9500ce01981aa807318cc04f4031839605b407681af038e0592012c043004a014c0668eff0072244469540258086)) (q (ReplayFast.packedGroup 4 0x1c0118019003a3744006800f0a663b8c0188009088626b2007c01f00d600646e8800b0042001c01180170091003600f80191ba2002c0108007004601ac00d400b8016003400e400380220254005801f0032003c6bd8011139e0e8400e8e57000600fc00a8d23019a001c0118dd10d3e013c07783b9070e1c3c38b8f930cc2009c2cd80848023002c00f8019002a004469140158016007c00c800f0dbe35ea008c00b003e006401080070046004400980d707763bba008c039003d003e005801f00323bbc02d80c91a4600440038023002a374404a80830041001e007801d0a7a00d4003400f803e00bc0074017803e006469282ab1c39003e0058021001e005c00f8f851272121c21483610032193c77685331dc610fc20b4017803e3e1400c8e590a660094771400f805a002c00f8019002e003c76e401d803e00740158029004100ae00c8ee30a66006476f401d8056007401b40398016006470d4037801600ac00c80370072348c0098e1a8073006401c8d291a4e052c4bc8023075e005a01cc0190022004c71080190296387c4bc8023075e353a01bc00b00323b740208ee4800b0014064403586d6177401a400b801600047dc4035825a0cf2019c0011dc1006e00d8048800b001403c40098afe0022011c0191db5006e00b8660800b) (ReplayFast.packedGroup 1 0x402580070006001400f40078016008400f8007004600646908e190026035c1dd80328007002c0108003003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27299 : (runProg 6 (evenMask 217) (s27299,get4 s27299 0) p27299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h25 h50 h66 h74 h75 h83 h85 h89 h98 h111 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27299 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4226,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1160 21),Z5060,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2076 112),(R Z6178 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3151,(R (R (R (R Z7177 u25 25) u74 74) u75 75) u89 89),Z3151,Z3151⟩⟩,⟨⟨Z320,Z4502,Z320,Z320⟩,⟨(R u32 Z1426 32),Z5231,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R (R Z6432 u83 83) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,Z7404,Z3394,Z3394⟩⟩,⟨⟨Z588,Z4769,Z588,Z588⟩,⟨(R u96 Z1603 96),Z5574,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3645,(R (R Z7702 u25 25) u89 89),Z3645,Z3645⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4949,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u116 Z1864 116),(R Z5966 u75 75),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2924 113),(R Z6969 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4298,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1212 32),Z5091,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2131 u97 97),(R Z6228 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3207,(R (R Z7225 u74 74) u83 83),Z3207,Z3207⟩⟩,⟨⟨Z349,Z4574,Z349,Z349⟩,⟨(R u21 Z1480 21),Z5267,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2315,(R (R Z6532 u25 25) u89 89),Z2315,Z2315⟩,⟨Z3439,(R Z7492 u83 83),Z3439,Z3439⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4822,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z5692,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z6807 u25 25) u83 83) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3699,(R (R (R Z7725 u25 25) u89 89) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R u50 Z896 50),Z4973,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨Z2988,Z7020,Z2988,Z2988⟩,Z4026⟩⟩,⟨⟨⟨Z184,Z4362,Z184,Z184⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨(R Z2185 u74 74),(R Z6290 u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7288 u74 74) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z386,Z4650,Z386,Z386⟩,⟨(R u32 Z1523 32),Z5368,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R Z6616 u119 119),Z2348,Z2348⟩,⟨Z3501,Z7536,Z3501,Z3501⟩⟩,⟨⟨Z671,Z4913,Z671,Z671⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5746,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 Z2664 116),Z6867,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3762,Z7794,Z3762,Z3762⟩⟩,⟨⟨Z992,Z4999,Z992,Z992⟩,⟨Z1994,(R Z6084 u118 118),Z1994,Z1994⟩,⟨Z3041,(R Z7082 u83 83),Z3041,Z3041⟩,Z4098⟩⟩,⟨⟨⟨Z263,Z4430,Z263,Z263⟩,⟨Z1377,Z5186,Z1377,Z1377⟩,⟨(R Z2236 u111 111),(R (R Z6357 u25 25) u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3327,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R Z483 u9 9),Z4730,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1561 96),Z5487,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R Z6692 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3566,(R (R (R (R Z7584 u25 25) u83 83) u89 89) u119 119),Z3566,Z3566⟩⟩,⟨⟨(R Z723 u74 74),Z4932,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1818,Z5862,Z1818,Z1818⟩,⟨Z2749,(R (R (R Z6921 u25 25) u75 75) u89 89),Z2749,Z2749⟩,Z3859⟩,⟨⟨(R u21 Z1101 21),Z5029,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2039 48),Z6138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z3087 116),(R (R (R Z7123 u25 25) u89 89) u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4242,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z5064,Z1167,Z1167⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R (R Z6190 u25 25) u74 74) u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3155,(R (R Z7197 u74 74) u118 118),Z3155,Z3155⟩⟩,⟨⟨Z331,Z4518,Z331,Z331⟩,⟨(R u96 Z1440 96),Z5242,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R Z6446 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3412,(R (R (R Z7412 u25 25) u83 83) u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4776,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1607 96),Z5585,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2463 48),(R (R Z6766 u75 75) u83 83),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3654,(R (R (R Z7707 u25 25) u89 89) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4956,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5980 u83 83),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2936 113),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3974⟩⟩,⟨⟨⟨Z153,Z4314,Z153,Z153⟩,⟨(R u32 Z1219 32),Z5101,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R (R Z6244 u75 75) u83 83),Z2136,Z2136⟩,⟨Z3222,(R (R (R (R Z7243 u25 25) u74 74) u89 89) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z353,Z4598,Z353,Z353⟩,⟨Z1502,Z5293,Z1502,Z1502⟩,⟨Z2327,Z6576,Z2327,Z2327⟩,⟨Z3449,(R (R Z7513 u25 25) u89 89),Z3449,Z3449⟩⟩,⟨⟨Z648,Z4870,Z648,Z648⟩,⟨(R u96 Z1652 96),Z5704,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2514 113),(R Z6816 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3706,(R (R (R Z7729 u25 25) u89 89) u119 119),Z3706,Z3706⟩⟩,⟨⟨Z920,Z4978,Z920,Z920⟩,⟨(R u98 Z1951 98),(R Z6034 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2996 u114 114),(R Z7031 u119 119),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4042⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4378,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1348,Z5145,Z1348,Z1348⟩,⟨Z2203,(R (R Z6308 u25 25) u89 89),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7307 u75 75) u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z401,Z4674,Z401,Z401⟩,⟨(R u32 Z1533 32),Z5380,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6624,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3510,(R Z7547 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z679,Z4920,Z679,Z679⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5788,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2674 116),(R Z6897 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3823,Z7830,Z3823,Z3823⟩⟩,⟨⟨Z1029,Z5004,Z1029,Z1029⟩,⟨Z2007,Z6094,Z2007,Z2007⟩,⟨Z3046,Z7088,Z3046,Z3046⟩,Z4114⟩⟩,⟨⟨⟨Z282,Z4446,Z282,Z282⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5198,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z6386 u119 119),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3335,(R (R (R (R Z7349 u25 25) u75 75) u89 89) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z522,Z4737,Z522,Z522⟩,⟨(R u32 Z1575 32),Z5524,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),Z6704,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3589,(R Z7598 u83 83),Z3589,Z3589⟩⟩,⟨⟨Z737,Z4936,Z737,Z737⟩,⟨(R u98 Z1846 98),Z5870,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2795,(R (R Z6948 u25 25) u89 89),Z2795,Z2795⟩,Z3863⟩,⟨⟨Z1121,Z5034,Z1121,Z1121⟩,⟨(R u48 Z2047 48),(R Z6152 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3101,Z7138,Z3101,Z3101⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4258,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5068,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6200 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3176,(R (R Z7210 u74 74) u118 118),Z3176,Z3176⟩⟩,⟨⟨Z335,Z4534,Z335,Z335⟩,⟨(R u96 Z1450 96),Z5259,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3425,(R (R (R Z7439 u25 25) u89 89) u118 118),Z3425,Z3425⟩⟩,⟨⟨Z618,Z4799,Z618,Z618⟩,⟨(R u32 Z1632 32),Z5603,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2477 112),(R (R Z6775 u75 75) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3665,(R (R Z7711 u25 25) u89 89),Z3665,Z3665⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4961,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1905,Z5998,Z1905,Z1905⟩,⟨Z2958,(R (R Z6991 u25 25) u89 89),Z2958,Z2958⟩,Z3990⟩⟩,⟨⟨⟨Z159,Z4330,Z159,Z159⟩,⟨(R u96 Z1235 96),Z5116,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2162 u34 34),(R Z6262 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3236,(R (R Z7261 u74 74) u119 119),Z3236,Z3236⟩⟩,⟨⟨Z374,Z4614,Z374,Z374⟩,⟨(R Z1515 u89 89),Z5305,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2339,(R Z6588 u119 119),Z2339,Z2339⟩,⟨Z3455,(R (R (R Z7518 u25 25) u89 89) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z657,Z4904,Z657,Z657⟩,⟨(R u96 Z1656 96),Z5723,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R (R Z6834 u25 25) u89 89) u118 118),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3733,Z7769,Z3733,Z3733⟩⟩,⟨⟨Z941,Z4985,Z941,Z941⟩,⟨Z1959,(R Z6050 u83 83),Z1959,Z1959⟩,⟨Z3005,(R Z7054 u75 75),Z3005,Z3005⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4398,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5157,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2208,(R Z6330 u118 118),Z2208,Z2208⟩,⟨Z3319,(R Z7318 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z450 65),Z4690,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1547 96),Z5423,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z6646,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3521,(R Z7558 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z694,Z4924,Z694,Z694⟩,⟨Z1797,Z5827,Z1797,Z1797⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3827⟩,⟨⟨(R Z1036 u83 83),Z5014,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z2025 u111 111),(R Z6106 u75 75),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3050,(R (R (R Z7096 u25 25) u83 83) u89 89),Z3050,Z3050⟩,Z4130⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4470,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5214,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 Z2248 48),(R (R (R Z6408 u25 25) u83 83) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,(R Z7363 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4746,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z5534,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R (R Z6720 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3614,(R Z7616 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z741,Z4941,Z741,Z741⟩,⟨(R u116 Z1852 116),(R Z5887 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6954 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3873⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5044,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),Z6162,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3115,(R Z7147 u118 118),Z3115,Z3115⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4274,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1203 32),Z5072,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2119,(R (R Z6220 u74 74) u119 119),Z2119,Z2119⟩,⟨Z3184,(R (R (R (R Z7216 u25 25) u74 74) u83 83) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z345,Z4550,Z345,Z345⟩,⟨(R u96 Z1457 96),Z5263,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2310,(R (R Z6525 u25 25) u89 89),Z2310,Z2310⟩,⟨Z3433,(R (R Z7443 u25 25) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z634,Z4814,Z634,Z634⟩,⟨(R u96 Z1644 96),Z5671,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),Z6797,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3672,(R (R Z7716 u25 25) u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4969,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1919 u97 97),(R Z6012 u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2965,Z7007,Z2965,Z2965⟩,Z4006⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4346,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1242 96),Z5133,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,(R (R Z6276 u75 75) u118 118),Z2168,Z2168⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R Z7267 u74 74) u118 118),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z380,Z4634,Z380,Z380⟩,⟨Z1519,Z5330,Z1519,Z1519⟩,⟨(R Z2343 u111 111),Z6602,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3463,Z7531,Z3463,Z3463⟩⟩,⟨⟨Z667,Z4909,Z667,Z667⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5733,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6838 u25 25) u89 89),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3758,(R (R Z7787 u118 118) u119 119),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4994,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨Z3031,(R Z7060 u75 75),Z3031,Z3031⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4414,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1360,Z5182,Z1360,Z1360⟩,⟨Z2217,Z6342,Z2217,Z2217⟩,⟨Z3323,(R (R (R Z7327 u75 75) u83 83) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z474,Z4714,Z474,Z474⟩,⟨(R u96 Z1557 96),Z5453,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R Z6680 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3528,(R (R (R Z7579 u25 25) u83 83) u89 89),Z3528,Z3528⟩⟩,⟨⟨Z706,Z4928,Z706,Z706⟩,⟨(R Z1812 u97 97),Z5849,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 Z2745 50),(R (R Z6912 u74 74) u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3831⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5018,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2030,(R Z6120 u83 83),Z2030,Z2030⟩,⟨(R Z3077 u52 52),(R (R Z7103 u83 83) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4146⟩⟩,⟨⟨⟨Z300,Z4486,Z300,Z300⟩,⟨(R u32 Z1418 32),Z5224,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2259 48),(R Z6420 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,(R (R Z7392 u75 75) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z568,Z4760,Z568,Z568⟩,⟨(R u96 Z1599 96),Z5541,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R Z6732 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3618,(R (R Z7697 u25 25) u89 89),Z3618,Z3618⟩⟩,⟨⟨Z748,Z4945,Z748,Z748⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5958,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R Z2865 u52 52),(R Z6963 u83 83),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3877⟩,⟨⟨(R Z1147 u118 118),Z5056,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2070 112),(R (R Z6172 u74 74) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3135,(R (R Z7163 u118 118) u119 119),Z3135,Z3135⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4230,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1161 21),Z5061,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2079,(R Z6180 u74 74),Z2079,Z2079⟩,⟨Z3152,(R (R Z7185 u74 74) u75 75),Z3152,Z3152⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4506,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z5235,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R (R Z6434 u83 83) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,(R Z7406 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z590,Z4772,Z590,Z590⟩,⟨(R u96 Z1604 96),Z5576,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3647,(R (R Z7703 u25 25) u89 89),Z3647,Z3647⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4950,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1871,(R Z5968 u75 75),Z1871,Z1871⟩,⟨(R u113 Z2927 113),(R (R Z6983 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4302,(R (R Z139 u75 75) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R u32 Z1215 32),Z5094,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2133 u97 97),(R Z6230 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3208 u118 118),(R (R (R Z7239 u25 25) u74 74) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z350,Z4578,Z350,Z350⟩,⟨(R u21 Z1481 21),Z5272,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2318,Z6570,Z2318,Z2318⟩,⟨Z3443,(R Z7494 u83 83),Z3443,Z3443⟩⟩,⟨⟨Z645,Z4848,Z645,Z645⟩,⟨(R u96 Z1649 96),Z5694,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z6811 u83 83),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3701,(R (R (R Z7726 u25 25) u89 89) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u50 Z898 50),Z4974,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1934,Z6024,Z1934,Z1934⟩,⟨Z2991,(R (R Z7027 u118 118) u119 119),Z2991,Z2991⟩,Z4030⟩⟩,⟨⟨⟨Z187,Z4366,Z187,Z187⟩,⟨Z1327,Z5142,Z1327,Z1327⟩,⟨Z2189,(R Z6298 u83 83),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7290 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z389,Z4654,Z389,Z389⟩,⟨(R u32 Z1530 32),Z5375,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),Z6618,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3503,Z7537,Z3503,Z3503⟩⟩,⟨⟨Z676,Z4915,Z676,Z676⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨(R u116 Z2671 116),Z6886,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3763,(R (R Z7808 u118 118) u119 119),Z3763,Z3763⟩⟩,⟨⟨(R Z1015 u52 52),Z5000,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1996,(R Z6086 u119 119),Z1996,Z1996⟩,⟨Z3042,(R (R Z7084 u25 25) u89 89),Z3042,Z3042⟩,Z4102⟩⟩,⟨⟨⟨Z267,Z4434,Z267,Z267⟩,⟨Z1379,Z5189,Z1379,Z1379⟩,⟨(R (R Z2237 u75 75) u111 111),(R (R Z6358 u25 25) u89 89),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3328,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z484 u9 9),Z4733,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1572,Z5501,Z1572,Z1572⟩,⟨(R u112 Z2387 112),(R Z6694 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3572,(R (R (R Z7585 u25 25) u83 83) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z724,Z4933,Z724,Z724⟩,⟨(R Z1843 u52 52),Z5864,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2750,(R Z6930 u75 75),Z2750,Z2750⟩,Z3860⟩,⟨⟨(R u21 Z1102 21),Z5030,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2041 48),Z6140,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z3092 116),(R (R (R Z7124 u25 25) u89 89) u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4246,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5065,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6191 u25 25) u74 74) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3156,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3156,Z3156⟩⟩,⟨⟨Z332,Z4522,Z332,Z332⟩,⟨(R u96 Z1444 96),Z5250,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R Z6448 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3415,(R (R Z7435 u25 25) u89 89),Z3415,Z3415⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4778,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1608 96),Z5586,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3656,(R (R (R Z7708 u25 25) u89 89) u119 119),Z3656,Z3656⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4957,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z5986 u25 25) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2942 u89 89),(R (R (R Z6988 u25 25) u89 89) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3978⟩⟩,⟨⟨⟨Z154,Z4318,Z154,Z154⟩,⟨(R u32 Z1221 32),Z5104,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,(R (R (R Z6250 u25 25) u75 75) u89 89),Z2146,Z2146⟩,⟨Z3228,(R (R (R (R Z7244 u25 25) u74 74) u89 89) u119 119),Z3228,Z3228⟩⟩,⟨⟨Z354,Z4602,Z354,Z354⟩,⟨Z1508,Z5298,Z1508,Z1508⟩,⟨Z2329,(R Z6582 u118 118),Z2329,Z2329⟩,⟨Z3451,(R (R Z7514 u25 25) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z651,Z4889,Z651,Z651⟩,⟨(R u96 Z1653 96),Z5706,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2515 113),(R (R Z6830 u25 25) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R (R Z7730 u25 25) u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4979,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1954,(R Z6036 u74 74),Z1954,Z1954⟩,⟨(R Z2997 u114 114),(R Z7032 u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4050⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4382,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1351,Z5146,Z1351,Z1351⟩,⟨Z2204,Z6314,Z2204,Z2204⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z403,Z4678,Z403,Z403⟩,⟨(R u32 Z1534 32),Z5414,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R Z6636 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3512,Z7550,Z3512,Z3512⟩⟩,⟨⟨Z680,Z4921,Z680,Z680⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5813,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6902 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3824⟩,⟨⟨(R u116 Z1030 116),Z5006,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2010,Z6100,Z2010,Z2010⟩,⟨Z3047,(R Z7090 u118 118),Z3047,Z3047⟩,Z4118⟩⟩,⟨⟨⟨Z289,Z4450,Z289,Z289⟩,⟨(R (R Z1408 u83 83) u89 89),Z5203,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2242,(R Z6388 u119 119),Z2242,Z2242⟩,⟨Z3337,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z531,Z4742,Z531,Z531⟩,⟨(R u32 Z1576 32),Z5526,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2399,Z6710,Z2399,Z2399⟩,⟨Z3591,(R Z7603 u83 83),Z3591,Z3591⟩⟩,⟨⟨Z738,Z4938,Z738,Z738⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5871,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2796,Z6950,Z2796,Z2796⟩,Z3864⟩,⟨⟨Z1133,Z5035,Z1133,Z1133⟩,⟨(R u48 Z2048 48),(R Z6154 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,(R Z7140 u118 118),Z3105,Z3105⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4262,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1199 u83 83) u119 119),Z5069,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2110,(R Z6202 u74 74),Z2110,Z2110⟩,⟨Z3179,(R (R Z7211 u74 74) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z336,Z4538,Z336,Z336⟩,⟨(R u96 Z1451 96),Z5260,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2292,(R (R (R Z6518 u25 25) u89 89) u119 119),Z2292,Z2292⟩,⟨Z3427,(R (R (R Z7440 u25 25) u89 89) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z621,Z4805,Z621,Z621⟩,⟨(R u32 Z1633 32),Z5649,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2478 112),(R Z6777 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3666,(R (R (R Z7713 u25 25) u89 89) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4966,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1911,Z6002,Z1911,Z1911⟩,⟨Z2959,(R Z7004 u118 118),Z2959,Z2959⟩,Z3994⟩⟩,⟨⟨⟨Z160,Z4334,Z160,Z160⟩,⟨(R u96 Z1236 96),Z5122,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2164 98),(R Z6264 u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3250,(R Z7262 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z377,Z4618,Z377,Z377⟩,⟨(R Z1516 u85 85),Z5306,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2340,Z6594,Z2340,Z2340⟩,⟨Z3456,(R (R Z7519 u25 25) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z660,Z4905,Z660,Z660⟩,⟨(R u96 Z1657 96),Z5728,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z6835 u25 25) u89 89) u119 119),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3735,(R Z7771 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4991,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u98 Z1963 98),(R Z6052 u83 83),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3006,(R (R Z7055 u75 75) u83 83),Z3006,Z3006⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4402,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5173,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2209,(R Z6334 u119 119),Z2209,Z2209⟩,⟨Z3320,(R (R (R (R Z7321 u25 25) u75 75) u83 83) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z470,Z4698,Z470,Z470⟩,⟨(R u96 Z1548 96),Z5427,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6648,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3522,(R Z7560 u118 118),Z3522,Z3522⟩⟩,⟨⟨Z695,Z4925,Z695,Z695⟩,⟨Z1798,Z5834,Z1798,Z1798⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6908 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3828⟩,⟨⟨(R u21 Z1044 21),Z5015,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6108 u75 75),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3051,(R Z7098 u83 83),Z3051,Z3051⟩,Z4134⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4474,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5216,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6414 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,(R Z7367 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4751,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z5537,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z6726 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3615,(R (R (R Z7623 u83 83) u118 118) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z742,Z4942,Z742,Z742⟩,⟨(R u116 Z1854 116),Z5951,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6955 u119 119),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3874⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5046,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),Z6166,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,(R Z7148 u119 119),Z3121,Z3121⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4282,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1206 32),Z5077,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2121,(R Z6222 u74 74),Z2121,Z2121⟩,⟨Z3190,(R (R Z7220 u74 74) u83 83),Z3190,Z3190⟩⟩,⟨⟨Z346,Z4558,Z346,Z346⟩,⟨(R u96 Z1458 96),Z5264,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R (R Z6526 u25 25) u89 89),Z2312,Z2312⟩,⟨Z3434,(R Z7469 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4816,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z5679,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),Z6798,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3675,(R (R Z7717 u25 25) u89 89),Z3675,Z3675⟩⟩,⟨⟨Z883,Z4970,Z883,Z883⟩,⟨(R Z1920 u97 97),(R Z6014 u119 119),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2978,(R Z7011 u118 118),Z2978,Z2978⟩,Z4010⟩⟩,⟨⟨⟨Z173,Z4350,Z173,Z173⟩,⟨(R u96 Z1244 96),Z5137,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2170 98),(R (R Z6280 u75 75) u119 119),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7270 u74 74),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z382,Z4638,Z382,Z382⟩,⟨(R u32 Z1520 32),Z5342,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2344 u111 111),Z6604,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3465,Z7532,Z3465,Z3465⟩⟩,⟨⟨Z668,Z4910,Z668,Z668⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5743,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6848,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3759,(R Z7788 u118 118),Z3759,Z3759⟩⟩,⟨⟨Z989,Z4995,Z989,Z989⟩,⟨Z1989,Z6074,Z1989,Z1989⟩,⟨Z3032,(R Z7061 u75 75),Z3032,Z3032⟩,Z4082⟩⟩,⟨⟨⟨Z247,Z4418,Z247,Z247⟩,⟨Z1368,Z5183,Z1368,Z1368⟩,⟨Z2218,Z6348,Z2218,Z2218⟩,⟨Z3324,(R (R (R Z7328 u75 75) u83 83) u119 119),Z3324,Z3324⟩⟩,⟨⟨Z475,Z4718,Z475,Z475⟩,⟨(R u96 Z1558 96),Z5459,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R Z6682 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3530,(R (R (R Z7580 u25 25) u83 83) u89 89),Z3530,Z3530⟩⟩,⟨⟨(R Z719 u74 74),Z4929,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1814 u97 97),Z5852,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 Z2746 50),(R (R Z6913 u74 74) u119 119),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3832⟩,⟨⟨Z1095,Z5019,Z1095,Z1095⟩,⟨(R u48 Z2032 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3078 u52 52),(R (R Z7119 u25 25) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4150⟩⟩,⟨⟨⟨Z308,Z4490,Z308,Z308⟩,⟨(R u32 Z1419 32),Z5225,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),(R Z6422 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3388,(R (R Z7393 u75 75) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z569,Z4762,Z569,Z569⟩,⟨(R u96 Z1600 96),Z5558,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6734,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3619,(R (R Z7698 u25 25) u89 89),Z3619,Z3619⟩⟩,⟨⟨Z749,Z4946,Z749,Z749⟩,⟨(R u98 Z1859 98),Z5960,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2866 u52 52),(R Z6964 u83 83),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3878⟩,⟨⟨Z1148,Z5057,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R Z6174 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3141,(R Z7166 u118 118),Z3141,Z3141⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1162 21),Z5062,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2083,(R (R Z6182 u74 74) u83 83),Z2083,Z2083⟩,⟨Z3153,(R Z7188 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4510,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z5236,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R (R Z6436 u83 83) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3397,(R Z7407 u119 119),Z3397,Z3397⟩⟩,⟨⟨Z591,Z4773,Z591,Z591⟩,⟨(R u96 Z1605 96),Z5582,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2458 48),(R (R Z6760 u74 74) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3649,(R (R Z7704 u25 25) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4951,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1873,Z5974,Z1873,Z1873⟩,⟨(R u113 Z2930 113),(R (R Z6984 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3885⟩⟩,⟨⟨⟨Z141,Z4306,Z141,Z141⟩,⟨(R u32 Z1216 32),Z5097,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2134 u97 97),(R Z6234 u75 75),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3210 u118 118),(R (R (R Z7240 u25 25) u74 74) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z351,Z4586,Z351,Z351⟩,⟨(R u21 Z1486 21),Z5277,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2319,Z6572,Z2319,Z2319⟩,⟨Z3445,(R (R Z7497 u83 83) u119 119),Z3445,Z3445⟩⟩,⟨⟨Z646,Z4854,Z646,Z646⟩,⟨(R u96 Z1650 96),Z5696,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2511 113),(R (R Z6813 u83 83) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3703,(R (R (R Z7727 u25 25) u89 89) u119 119),Z3703,Z3703⟩⟩,⟨⟨(R u50 Z899 50),Z4976,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1946 u34 34),Z6026,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2993 u114 114),(R Z7028 u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4034⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4370,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1328 u25 25),Z5143,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2191,(R (R Z6306 u25 25) u89 89),Z2191,Z2191⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7291 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z392,Z4662,Z392,Z392⟩,⟨(R u32 Z1531 32),Z5376,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),Z6620,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3505,Z7539,Z3505,Z3505⟩⟩,⟨⟨Z677,Z4916,Z677,Z677⟩,⟨Z1770,Z5749,Z1770,Z1770⟩,⟨(R u116 Z2672 116),(R (R Z6890 u25 25) u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3764,(R Z7813 u119 119),Z3764,Z3764⟩⟩,⟨⟨Z1027,Z5001,Z1027,Z1027⟩,⟨Z2002,(R Z6088 u119 119),Z2002,Z2002⟩,⟨Z3043,Z7086,Z3043,Z3043⟩,Z4106⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4438,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1380,Z5192,Z1380,Z1380⟩,⟨(R (R Z2238 u75 75) u111 111),(R (R Z6359 u25 25) u89 89),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3331,(R (R (R Z7346 u25 25) u75 75) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨(R u32 Z1573 32),Z5505,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R Z6700 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3575,(R (R (R Z7586 u25 25) u83 83) u89 89),Z3575,Z3575⟩⟩,⟨⟨Z735,Z4934,Z735,Z735⟩,⟨(R (R Z1844 u34 34) u52 52),Z5865,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u50 Z2753 50),(R (R Z6935 u25 25) u89 89),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3861⟩,⟨⟨(R u21 Z1105 21),Z5031,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2044 48),Z6142,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3093 116),(R (R Z7125 u25 25) u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4250,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5066,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6192 u25 25) u74 74) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3157,(R Z7206 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z333,Z4526,Z333,Z333⟩,⟨(R u96 Z1445 96),Z5253,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R (R Z7436 u25 25) u89 89),Z3417,Z3417⟩⟩,⟨⟨(R Z616 u75 75),Z4779,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1628 32),Z5592,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),(R Z6770 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3660,(R (R Z7709 u25 25) u89 89),Z3660,Z3660⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4958,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1899,Z5994,Z1899,Z1899⟩,⟨Z2946,(R (R Z6989 u25 25) u89 89),Z2946,Z2946⟩,Z3982⟩⟩,⟨⟨⟨Z155,Z4322,Z155,Z155⟩,⟨(R u96 Z1229 96),Z5106,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2158 u34 34),(R (R (R Z6252 u25 25) u75 75) u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3234,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z359,Z4606,Z359,Z359⟩,⟨(R (R Z1513 u85 85) u89 89),Z5303,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2330,(R Z6584 u118 118),Z2330,Z2330⟩,⟨Z3452,(R (R Z7515 u25 25) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z653,Z4900,Z653,Z653⟩,⟨(R u96 Z1654 96),Z5707,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2517 113),(R (R Z6831 u25 25) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3710,(R (R Z7731 u25 25) u89 89),Z3710,Z3710⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4981,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1955 98),Z6046,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2998 u114 114),(R Z7039 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4054⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4386,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5147,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2205,Z6318,Z2205,Z2205⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7311 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z404,Z4682,Z404,Z404⟩,⟨(R u32 Z1535 32),Z5417,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z6638 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3514,Z7551,Z3514,Z3514⟩⟩,⟨⟨Z692,Z4922,Z692,Z692⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5816,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6903 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3825⟩,⟨⟨(R u116 Z1031 116),Z5007,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2016,(R Z6102 u74 74),Z2016,Z2016⟩,⟨Z3048,(R Z7091 u119 119),Z3048,Z3048⟩,Z4122⟩⟩,⟨⟨⟨Z293,Z4458,Z293,Z293⟩,⟨(R (R Z1409 u75 75) u89 89),Z5211,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),Z6394,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4743,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5529,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),(R Z6714 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3595,(R (R Z7613 u83 83) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z739,Z4939,Z739,Z739⟩,⟨(R u98 Z1848 98),Z5872,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2797,Z6951,Z2797,Z2797⟩,Z3866⟩,⟨⟨Z1138,Z5036,Z1138,Z1138⟩,⟨(R u48 Z2050 48),(R Z6156 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,(R Z7141 u119 119),Z3108,Z3108⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5070,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2113,(R (R Z6214 u74 74) u118 118),Z2113,Z2113⟩,⟨Z3181,(R Z7212 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z343,Z4542,Z343,Z343⟩,⟨(R u96 Z1452 96),Z5261,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R (R (R Z6520 u25 25) u89 89) u119 119),Z2295,Z2295⟩,⟨Z3428,(R (R Z7441 u25 25) u89 89),Z3428,Z3428⟩⟩,⟨⟨Z622,Z4807,Z622,Z622⟩,⟨(R u32 Z1642 32),Z5652,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3668,(R (R (R Z7714 u25 25) u89 89) u119 119),Z3668,Z3668⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4967,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1912,Z6004,Z1912,Z1912⟩,⟨Z2962,(R Z7005 u119 119),Z2962,Z2962⟩,Z3998⟩⟩,⟨⟨⟨Z161,Z4338,Z161,Z161⟩,⟨(R u96 Z1238 96),Z5127,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,(R Z6268 u75 75),Z2165,Z2165⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7263 u74 74),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z378,Z4626,Z378,Z378⟩,⟨(R (R Z1517 u85 85) u89 89),Z5309,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2341,Z6596,Z2341,Z2341⟩,⟨Z3460,(R (R Z7520 u25 25) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z665,Z4906,Z665,Z665⟩,⟨(R u96 Z1658 96),Z5730,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z6836 u25 25) u89 89),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3741,(R Z7772 u119 119),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4992,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1968 98),(R (R Z6058 u25 25) u89 89),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3009,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3009,Z3009⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4406,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5178,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2210,(R Z6336 u119 119),Z2210,Z2210⟩,⟨Z3321,(R (R Z7323 u75 75) u83 83),Z3321,Z3321⟩⟩,⟨⟨Z471,Z4702,Z471,Z471⟩,⟨(R u96 Z1549 96),Z5430,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R (R Z6674 u118 118) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3524,(R Z7561 u119 119),Z3524,Z3524⟩⟩,⟨⟨Z697,Z4926,Z697,Z697⟩,⟨Z1800,Z5836,Z1800,Z1800⟩,⟨(R u113 Z2724 113),(R Z6909 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3829⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5016,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6110,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3052,(R Z7099 u83 83),Z3052,Z3052⟩,Z4138⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4478,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1413,Z5217,Z1413,Z1413⟩,⟨(R u48 Z2254 48),(R Z6416 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7381 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z565,Z4754,Z565,Z565⟩,⟨(R u32 Z1581 32),Z5538,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),Z6729,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3616,(R (R Z7624 u83 83) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z745,Z4943,Z745,Z745⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5954,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2840,Z6956,Z2840,Z2840⟩,Z3875⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5053,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2065 112),Z6168,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3133,(R Z7153 u118 118),Z3133,Z3133⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4290,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1209 32),Z5078,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2128,(R Z6224 u74 74),Z2128,Z2128⟩,⟨Z3191,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z347,Z4566,Z347,Z347⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨Z2313,(R (R Z6528 u25 25) u89 89),Z2313,Z2313⟩,⟨Z3436,(R Z7482 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4817,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),Z5681,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z6802 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3677,(R (R (R (R Z7723 u25 25) u89 89) u118 118) u119 119),Z3677,Z3677⟩⟩,⟨⟨Z894,Z4971,Z894,Z894⟩,⟨(R Z1922 u97 97),(R Z6016 u119 119),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2984,(R Z7017 u118 118),Z2984,Z2984⟩,Z4014⟩⟩,⟨⟨⟨Z174,Z4354,Z174,Z174⟩,⟨(R u96 Z1245 96),Z5138,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2176 98),(R Z6282 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3264,(R Z7276 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z383,Z4642,Z383,Z383⟩,⟨(R u32 Z1521 32),Z5353,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2345 u111 111),(R Z6612 u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3467,(R Z7534 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z669,Z4911,Z669,Z669⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5744,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2615 113),Z6853,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3760,(R Z7789 u118 118),Z3760,Z3760⟩⟩,⟨⟨Z990,Z4996,Z990,Z990⟩,⟨Z1990,Z6076,Z1990,Z1990⟩,⟨Z3035,(R (R Z7064 u75 75) u119 119),Z3035,Z3035⟩,Z4090⟩⟩,⟨⟨⟨Z261,Z4422,Z261,Z261⟩,⟨Z1369,Z5184,Z1369,Z1369⟩,⟨Z2223,(R Z6350 u83 83),Z2223,Z2223⟩,⟨Z3325,(R (R Z7329 u75 75) u83 83),Z3325,Z3325⟩⟩,⟨⟨Z477,Z4722,Z477,Z477⟩,⟨(R u96 Z1559 96),Z5473,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R Z6684 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3533,(R (R (R Z7581 u25 25) u83 83) u89 89),Z3533,Z3533⟩⟩,⟨⟨(R Z720 u74 74),Z4930,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1815 u97 97),Z5857,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 Z2747 50),(R Z6914 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3854⟩,⟨⟨(R u21 Z1096 21),Z5020,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2035 48),Z6134,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z3080 116),(R (R Z7120 u25 25) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4154⟩⟩,⟨⟨⟨Z309,Z4494,Z309,Z309⟩,⟨(R u32 Z1420 32),Z5227,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),(R Z6424 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3392,(R (R Z7400 u25 25) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z579,Z4763,Z579,Z579⟩,⟨(R u96 Z1601 96),Z5562,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R Z6735 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3620,(R (R (R Z7700 u25 25) u89 89) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z764,Z4947,Z764,Z764⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z5962 u74 74),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6966 u83 83) u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3879⟩,⟨⟨(R u21 Z1151 21),Z5058,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2073 112),(R Z6175 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3145,(R Z7168 u119 119),Z3145,Z3145⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1164 21),Z5063,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2084,(R (R Z6184 u74 74) u83 83),Z2084,Z2084⟩,⟨Z3154,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3154,Z3154⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4514,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z5241,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R Z6438 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3399,Z7410,Z3399,Z3399⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4775,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1606 96),Z5583,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z6765 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3651,(R (R Z7705 u25 25) u89 89),Z3651,Z3651⟩⟩,⟨⟨Z777,Z4952,Z777,Z777⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5978 u83 83),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2933 113),(R (R Z6985 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3886⟩⟩,⟨⟨⟨Z152,Z4310,Z152,Z152⟩,⟨(R u32 Z1218 32),Z5100,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u97 97),(R Z6240 u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3211,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z352,Z4590,Z352,Z352⟩,⟨(R Z1489 u25 25),Z5286,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2326,Z6574,Z2326,Z2326⟩,⟨Z3446,(R Z7498 u83 83),Z3446,Z3446⟩⟩,⟨⟨Z647,Z4868,Z647,Z647⟩,⟨(R u96 Z1651 96),Z5697,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2512 113),(R (R Z6814 u83 83) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3704,(R (R (R Z7728 u25 25) u89 89) u119 119),Z3704,Z3704⟩⟩,⟨⟨(R u50 Z902 50),Z4977,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R Z1950 u34 34),Z6030,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2994 u114 114),(R Z7029 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4038⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4374,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1333,Z5144,Z1333,Z1333⟩,⟨Z2198,(R (R Z6307 u25 25) u89 89),Z2198,Z2198⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7296 u25 25) u75 75) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z398,Z4666,Z398,Z398⟩,⟨(R u32 Z1532 32),Z5379,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z6622,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3506,Z7545,Z3506,Z3506⟩⟩,⟨⟨Z678,Z4919,Z678,Z678⟩,⟨(R (R Z1787 u3 3) u33 33),Z5785,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2673 116),(R Z6896 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3820,(R Z7828 u119 119),Z3820,Z3820⟩⟩,⟨⟨(R u116 Z1028 116),Z5002,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2004,Z6090,Z2004,Z2004⟩,⟨Z3044,Z7087,Z3044,Z3044⟩,Z4110⟩⟩,⟨⟨⟨Z281,Z4442,Z281,Z281⟩,⟨(R Z1383 u25 25),Z5197,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R (R Z2240 u75 75) u111 111),Z6366,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3333,(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨(R u32 Z1574 32),Z5508,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),Z6702,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3579,(R (R (R Z7587 u25 25) u83 83) u89 89),Z3579,Z3579⟩⟩,⟨⟨Z736,Z4935,Z736,Z736⟩,⟨(R u98 Z1845 98),Z5868,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2754,(R Z6941 u118 118),Z2754,Z2754⟩,Z3862⟩,⟨⟨Z1114,Z5033,Z1114,Z1114⟩,⟨(R u48 Z2045 48),(R Z6150 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3098 116),(R (R Z7126 u25 25) u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4254,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5067,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6198 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R Z7207 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z334,Z4530,Z334,Z334⟩,⟨(R u96 Z1446 96),Z5258,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),(R (R Z6506 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3424,(R (R Z7437 u25 25) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z617 u74 74),Z4785,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1629 32),Z5597,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R Z6771 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3663,(R (R Z7710 u25 25) u89 89),Z3663,Z3663⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4960,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1900,Z5996,Z1900,Z1900⟩,⟨(R u50 Z2957 50),(R (R Z6990 u25 25) u89 89),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3986⟩⟩,⟨⟨⟨Z158,Z4326,Z158,Z158⟩,⟨(R u96 Z1232 96),Z5107,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,(R Z6260 u75 75),Z2159,Z2159⟩,⟨Z3235,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z360,Z4610,Z360,Z360⟩,⟨(R (R Z1514 u85 85) u89 89),Z5304,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2338,(R Z6586 u119 119),Z2338,Z2338⟩,⟨Z3454,(R (R (R Z7517 u25 25) u89 89) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z654,Z4903,Z654,Z654⟩,⟨(R u96 Z1655 96),Z5712,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2519 113),(R (R Z6832 u25 25) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3716,(R (R Z7732 u25 25) u89 89),Z3716,Z3716⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4983,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1957 98),Z6048,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2999,(R (R (R Z7042 u25 25) u74 74) u89 89),Z2999,Z2999⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4390,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1355 u89 89),Z5152,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2206,Z6322,Z2206,Z2206⟩,⟨Z3317,(R (R Z7316 u75 75) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z405,Z4686,Z405,Z405⟩,⟨(R u96 Z1546 96),Z5422,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z6640 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3519,(R (R Z7557 u118 118) u119 119),Z3519,Z3519⟩⟩,⟨⟨Z693,Z4923,Z693,Z693⟩,⟨Z1796,Z5825,Z1796,Z1796⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z6904 u74 74) u83 83),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3826⟩,⟨⟨(R u116 Z1035 116),Z5013,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6104 u74 74),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3049,Z7092,Z3049,Z3049⟩,Z4126⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4462,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5213,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2247 48),(R (R (R Z6406 u25 25) u83 83) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3341,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3341,Z3341⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4745,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z5531,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R Z6718 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3613,(R (R Z7614 u83 83) u119 119),Z3613,Z3613⟩⟩,⟨⟨Z740,Z4940,Z740,Z740⟩,⟨(R u116 Z1850 116),Z5879,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2807,Z6952,Z2807,Z2807⟩,Z3868⟩,⟨⟨(R Z1142 u85 85),Z5042,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2058 112),Z6158,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,Z7143,Z3109,Z3109⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4270,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,Z5071,Z1201,Z1201⟩,⟨Z2116,(R (R Z6216 u74 74) u118 118),Z2116,Z2116⟩,⟨Z3182,(R Z7213 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z344,Z4546,Z344,Z344⟩,⟨(R u96 Z1456 96),Z5262,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,(R (R Z6524 u25 25) u89 89),Z2308,Z2308⟩,⟨Z3432,(R (R Z7442 u25 25) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z628,Z4812,Z628,Z628⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R (R Z6795 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3670,(R (R Z7715 u25 25) u89 89),Z3670,Z3670⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4968,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1918 u97 97),(R Z6010 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2964 50),Z7006,(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4002⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4342,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1241 96),Z5132,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2167 98),(R (R Z6274 u75 75) u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3260 u111 111),(R Z7265 u74 74),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z379,Z4630,Z379,Z379⟩,⟨(R (R Z1518 u85 85) u89 89),Z5312,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2342 u111 111),Z6598,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3462,(R (R Z7521 u25 25) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z666,Z4907,Z666,Z666⟩,⟨(R u98 Z1749 98),Z5731,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6837 u25 25) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3756,(R Z7777 u118 118),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4993,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1974 u118 118),Z6066,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3018,(R Z7059 u75 75),Z3018,Z3018⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4410,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1359 u74 74),Z5181,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2212,Z6338,Z2212,Z2212⟩,⟨Z3322,(R (R Z7325 u75 75) u83 83),Z3322,Z3322⟩⟩,⟨⟨Z472,Z4706,Z472,Z472⟩,⟨(R u96 Z1556 96),Z5432,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R (R Z6676 u118 118) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3525,Z7566,Z3525,Z3525⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨Z1809,Z5837,Z1809,Z1809⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z6910 u74 74),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩,Z3830⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5017,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6118 u83 83),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3075,(R Z7100 u83 83),Z3075,Z3075⟩,Z4142⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4482,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1414 32),Z5223,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2255 48),(R Z6418 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3384,(R (R Z7390 u75 75) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨(R u32 Z1582 32),Z5540,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R Z6731 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3617,(R (R Z7628 u83 83) u119 119),Z3617,Z3617⟩⟩,⟨⟨Z747,Z4944,Z747,Z747⟩,⟨(R u98 Z1857 98),Z5956,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2864,Z6957,Z2864,Z2864⟩,Z3876⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5055,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2067 112),(R (R Z6170 u74 74) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3134,(R Z7154 u119 119),Z3134,Z3134⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4294,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1210 32),Z5083,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2130 u97 97),(R Z6226 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3205 u118 118),(R (R (R Z7223 u74 74) u83 83) u119 119),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z348,Z4570,Z348,Z348⟩,⟨(R u21 Z1474 21),Z5266,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2314,(R (R Z6529 u25 25) u89 89),Z2314,Z2314⟩,⟨Z3437,(R (R (R Z7490 u25 25) u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4818,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z5684,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),Z6804,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3680,(R (R (R Z7724 u25 25) u89 89) u118 118),Z3680,Z3680⟩⟩,⟨⟨Z895,Z4972,Z895,Z895⟩,⟨(R Z1923 u97 97),Z6020,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2985,(R Z7018 u119 119),Z2985,Z2985⟩,Z4018⟩⟩,⟨⟨⟨Z177,Z4358,Z177,Z177⟩,⟨(R u96 Z1247 96),Z5139,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2179 98),(R Z6288 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7286 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z385,Z4646,Z385,Z385⟩,⟨(R u32 Z1522 32),Z5362,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2347 u111 111),(R Z6614 u119 119),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3500,(R Z7535 u119 119),Z3500,Z3500⟩⟩,⟨⟨Z670,Z4912,Z670,Z670⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5745,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 Z2662 116),Z6854,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3761,(R Z7792 u119 119),Z3761,Z3761⟩⟩,⟨⟨Z991,Z4997,Z991,Z991⟩,⟨Z1993,(R Z6082 u118 118),Z1993,Z1993⟩,⟨Z3037,(R Z7078 u119 119),Z3037,Z3037⟩,Z4094⟩⟩,⟨⟨⟨Z262,Z4426,Z262,Z262⟩,⟨Z1370,Z5185,Z1370,Z1370⟩,⟨Z2229,(R Z6352 u83 83),Z2229,Z2229⟩,⟨Z3326,(R (R Z7330 u75 75) u83 83),Z3326,Z3326⟩⟩,⟨⟨Z478,Z4726,Z478,Z478⟩,⟨(R u96 Z1560 96),Z5484,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R Z6686 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3564,(R (R (R (R Z7583 u25 25) u83 83) u89 89) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z721,Z4931,Z721,Z721⟩,⟨(R Z1817 u97 97),Z5859,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2748,(R Z6915 u74 74),Z2748,Z2748⟩,Z3858⟩,⟨⟨(R u21 Z1100 21),Z5021,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2038 48),Z6136,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z3086 116),(R (R Z7121 u25 25) u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4158⟩⟩,⟨⟨⟨Z310,Z4498,Z310,Z310⟩,⟨(R u32 Z1425 32),Z5230,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R (R Z6430 u83 83) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3393,Z7403,Z3393,Z3393⟩⟩,⟨⟨Z580,Z4767,Z580,Z580⟩,⟨(R u96 Z1602 96),Z5564,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R Z6750 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3644,(R (R (R Z7701 u25 25) u89 89) u119 119),Z3644,Z3644⟩⟩,⟨⟨(R Z771 u75 75),Z4948,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u116 Z1863 116),(R Z5964 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2921 113),(R (R Z6967 u83 83) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩,⟨⟨(R u21 Z1159 21),Z5059,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2074 112),(R Z6176 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3147,(R (R Z7174 u74 74) u75 75),Z3147,Z3147⟩,Z4222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27299 ok27299)
