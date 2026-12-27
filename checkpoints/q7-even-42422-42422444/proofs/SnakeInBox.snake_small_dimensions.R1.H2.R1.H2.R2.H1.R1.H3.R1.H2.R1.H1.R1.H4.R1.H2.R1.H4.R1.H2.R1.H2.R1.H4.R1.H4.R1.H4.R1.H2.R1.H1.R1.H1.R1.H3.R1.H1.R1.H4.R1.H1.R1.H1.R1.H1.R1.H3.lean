import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24137 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 6125012664882062114830) (lf 1335443) (lf 1335443)) (node (lf 8120639513) (lf 9002893898167406329882) (lf 8120639513) (lf 8120639513)) (lf 136904835899561) (lf 3441023)) (node (node (lf 99516339658901) (lf 8781596013080202592270) (lf 99516339658901) (lf 99516339658901)) (node (lf 1630403) (lf 107763280150566) (lf 1630403) (lf 1630403)) (lf 1675407238955171892) (lf 963864889196724268)) (node (node (lf 270365) (lf 1098959680723894292) (lf 270365) (lf 270365)) (node (lf 61028197556239) (lf 135253487173706) (lf 61028197556239) (lf 61028197556239)) (lf 140204578889919) (lf 1135024764781297750)) (node (node (lf 131404458745999) (lf 1071964470836232214) (lf 131404458745999) (lf 131404458745999)) (lf 5973401625) (lf 3342661) (lf 9224038646573628030988))) (node (node (node (lf 13423149208) (lf 8781388847497343172622) (lf 13423149208) (lf 13423149208)) (node (lf 138001528610971) (lf 9224470999834437779482) (lf 138001528610971) (lf 138001528610971)) (lf 8255266891) (lf 918823944382414872)) (node (node (lf 10256777044239291973655) (lf 1071938082556788756) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1630279) (lf 9002893904764476096550) (lf 1630279) (lf 1630279)) (lf 1684415537855774774) (lf 900818892459933748)) (node (node (lf 1368103) (lf 891797393312530454) (lf 1368103) (lf 1368103)) (node (lf 185823237144659) (lf 909834881834975282) (lf 185823237144659) (lf 185823237144659)) (lf 3547567) (lf 8855274911780210950174)) (node (node (lf 16174686383) (lf 1108013059601661974) (lf 16174686383) (lf 16174686383)) (lf 16846119115) (lf 3473749) (lf 108861046964236))) (node (node (node (lf 43433863553039) (lf 107761669537806) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058221) (lf 130852890460196) (lf 12685058221) (lf 12685058221)) (lf 1639378441197944876) (lf 927831143905607708)) (node (node (lf 102815008792731) (lf 7453223277486374420500) (lf 102815008792731) (lf 102815008792731)) (node (lf 15638012103) (lf 9076743931454231822374) (lf 15638012103) (lf 15638012103)) (lf 136905708437736) (lf 918836589504331834)) (node (node (lf 11342766245) (lf 1098968476816801814) (lf 11342766245) (lf 11342766245)) (node (lf 64327403610133) (lf 1098993765584617522) (lf 64327403610133) (lf 64327403610133)) (lf 3293467) (lf 9150539922645040398388)) (node (node (lf 64324987297813) (lf 91269800181786) (lf 64324987297813) (lf 64324987297813)) (lf 1679517) (lf 3178861) (lf 9002920912068589207564))) (node (node (node (lf 11879456909) (lf 7305793436785970806798) (lf 11879456909) (lf 11879456909)) (node (lf 17114325179) (lf 8781541981979301953572) (lf 17114325179) (lf 17114325179)) (lf 1080995317913600174) (lf 810740302842593320)) (node (node (lf 10537361557) (lf 9224119715764967358484) (lf 10537361557) (lf 10537361557)) (node (lf 1053962173398212802) (lf 115461874925636) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1144052860663447738) (lf 963882481382768716)) (node (node (lf 103915460010125) (lf 14093533206) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 9224317901636362715206) (lf 1761367) (lf 1761367)) (lf 3162419) (lf 13153894433)) (node (node (lf 65424633258023) (lf 130852219371546) (lf 65424633258023) (lf 65424633258023)) (lf 16443580645) (lf 3408249) (lf 9224038647673139658766)))) (node (node (node (node (lf 319503) (lf 7748326143371455447054) (lf 319503) (lf 319503)) (node (lf 16711622839) (lf 8560181047596826542106) (lf 16711622839) (lf 16711622839)) (lf 136904835670185) (lf 837759150552727568)) (node (node (lf 810733705035423890) (lf 9076842997451894620174) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 46734412161093) (lf 127554489745446) (lf 46734412161093) (lf 46734412161093)) (lf 139104664330421) (lf 1135001675037114412)) (node (node (lf 1368227) (lf 7748542319452104507412) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 134154512400466) (lf 131405532717199) (lf 131405532717199)) (lf 140204511707326) (lf 1144034163059310682)) (node (node (lf 1071961176731410574) (lf 1126008766681628694) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5973286937) (lf 3162443) (lf 7453178237092054122508))) (node (node (node (lf 42334217805837) (lf 91268994875406) (lf 42334217805837) (lf 42334217805837)) (node (lf 137451705688218) (lf 7748380198661611896868) (lf 137451705688218) (lf 137451705688218)) (lf 137454927306954) (lf 981874339165716504)) (node (node (lf 10330573028833030774806) (lf 6051225691885624573972) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1468220762757857351) (lf 8781541983078813581350) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 140204310192311) (lf 963869287243235380)) (node (node (lf 819750800968704162) (lf 1071941381091704854) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 118211795902611) (lf 1126007667169984562) (lf 118211795902611) (lf 118211795902611)) (lf 3457297) (lf 8043618180232095678508)) (node (node (lf 11879653521) (lf 1126034055449444374) (lf 11879653521) (lf 11879653521)) (lf 120410684874907) (lf 3375457) (lf 130851279847436))) (node (node (node (lf 113810124972175) (lf 127552879132686) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091053) (lf 882795691481907236) (lf 16980091053) (lf 16980091053)) (lf 13503584177088541573198) (lf 1080953531236483100)) (node (node (lf 837756402579759250) (lf 9002749779680795328532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 50033081294923) (lf 9224416963235979001894) (lf 50033081294923) (lf 50033081294923)) (lf 2056315) (lf 981891933633462330)) (node (node (lf 12416524455) (lf 882796790993436694) (lf 12416524455) (lf 12416524455)) (node (lf 12544308436063486509076) (lf 9002902928456405270596) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3473693) (lf 9371783759039157452854)) (node (node (lf 103915996881045) (lf 7748380193164053757978) (lf 103915996881045) (lf 103915996881045)) (lf 8523604059) (lf 3211631) (lf 6051198666989325418510))) (node (node (node (lf 14161240211) (lf 9076680867865308987406) (lf 14161240211) (lf 14161240211)) (node (lf 12819226783) (lf 8781559996377811468324) (lf 12819226783) (lf 12819226783)) (lf 7584211049) (lf 954870334661230632)) (node (node (lf 1302559) (lf 111060607123476) (lf 1302559) (lf 1302559)) (node (lf 5167996941) (lf 137452107808836) (lf 5167996941) (lf 5167996941)) (lf 8389615733) (lf 1117004868713644108)) (node (node (lf 103365905588364) (lf 16509747222) (lf 103365905588364) (lf 103365905588364)) (node (lf 47834326425623) (lf 9003083075740035301450) (lf 47834326425623) (lf 47834326425623)) (lf 3309875) (lf 15570108449)) (node (node (lf 135802505322663) (lf 882790193923768346) (lf 135802505322663) (lf 135802505322663)) (lf 16443547813) (lf 3219847) (lf 9529638926)))) (node (node (node (node (lf 581671) (lf 6125057700878335901710) (lf 581671) (lf 581671)) (node (lf 12416524441) (lf 7748542322750639390746) (lf 12416524441) (lf 12416524441)) (lf 1117020815994978472) (lf 981874338628845584)) (node (node (lf 954862087519273109) (lf 693635708220522516) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 178126521466949) (lf 137450094542886) (lf 178126521466949) (lf 178126521466949)) (lf 1117027413064843444) (lf 954870335063883822)) (node (node (lf 160532187643941) (lf 8781695095570539806740) (lf 160532187643941) (lf 160532187643941)) (node (lf 130855776895118) (lf 135255500439656) (lf 130855776895118) (lf 130855776895118)) (lf 1056889) (lf 7822230218754297856024)) (node (node (lf 3288719401) (lf 1098989367538040854) (lf 3288719401) (lf 3288719401)) (lf 67626072694859) (lf 3342667) (lf 738667308058443788))) (node (node (node (lf 112711552868493) (lf 7453232281387094294542) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107771) (lf 9076545771971115532324) (lf 8389107771) (lf 8389107771)) (lf 7181279277) (lf 774708756574732316)) (node (node (lf 1269787) (lf 7305604288900155785236) (lf 1269787) (lf 1269787)) (node (lf 117661570228418) (lf 7748542329347709157414) (lf 117661570228418) (lf 117661570228418)) (lf 139654554370230) (lf 1135006073083625524)) (node (node (lf 1384489) (lf 747687700647411734) (lf 1384489) (lf 1384489)) (node (lf 981901281160872082) (lf 1098987168514752562) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326229) (lf 7822239241346715402292)) (node (node (lf 168229171789875) (lf 7231862351899992031258) (lf 168229171789875) (lf 168229171789875)) (lf 1794261) (lf 3162467) (lf 882782497342373900))) (node (node (node (lf 113260302041231) (lf 137448483930126) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341807) (lf 1125990074983792676) (lf 4228341807) (lf 4228341807)) (lf 132507192090831) (lf 774708756708950046)) (node (node (lf 981886983952621714) (lf 747678905359712276) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1486246157188956235) (lf 14093533234) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 69827243499579) (lf 1144016570873266234)) (node (node (lf 12416524453) (lf 1071947978161569814) (lf 12416524453) (lf 12416524453)) (node (lf 134704470319301) (lf 9224317900536851087428) (lf 134704470319301) (lf 134704470319301)) (lf 3227941) (lf 891789700690919436)) (node (node (lf 846777897163456660) (lf 9076545766473557393434) (lf 846777897163456660) (lf 846777897163456660)) (lf 12987084340326780502048) (lf 3178869) (lf 7231790287708884205582))) (node (node (node (lf 46732801187861) (lf 9002902898769591320590) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 8781596025174830497828) (lf 1564861) (lf 1564861)) (lf 16175136944) (lf 783720904101576748)) (node (node (lf 86441664369572614550765582) (lf 134150351650836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112713566560397) (lf 130855172161606) (lf 112713566560397) (lf 112713566560397)) (lf 16980549821) (lf 963883583041880142)) (node (node (lf 11142328850567662002190) (lf 115454224252950) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 135804116164807) (lf 3440961) (lf 909835985037639750)) (node (node (lf 135252279746726) (lf 1098962979258777626) (lf 135252279746726) (lf 135252279746726)) (lf 66528037642281) (lf 3342715) (lf 909805195020648462)))) (node (node (node (node (lf 13490266265) (lf 7305649321597894688782) (lf 13490266265) (lf 13490266265)) (node (lf 67624193450035) (lf 8560235090792355086362) (lf 67624193450035) (lf 67624193450035)) (lf 1007723) (lf 774708756306296856)) (node (node (lf 3691192343) (lf 81367216078868) (lf 3691192343) (lf 3691192343)) (node (lf 954875284611965122) (lf 945847186716246054) (lf 954875284611965122) (lf 954875284611965122)) (lf 66528440148023) (lf 1080971124630487086)) (node (node (lf 810742502202319010) (lf 747682203089190934) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7583965201) (lf 137454926381166) (lf 7583965201) (lf 7583965201)) (lf 3318163) (lf 6862999530218191224862)) (node (node (lf 7583703057) (lf 1071972167417741334) (lf 7583703057) (lf 7583703057)) (lf 12765696389844702937114) (lf 3277139) (lf 91268860657676))) (node (node (node (lf 112161730035853) (lf 9002758783581515202574) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107381) (lf 108862657576996) (lf 12685107381) (lf 12685107381)) (lf 8389238829) (lf 819744752848519196)) (node (node (lf 50031738740763) (lf 6125057704176870785044) (lf 50031738740763) (lf 50031738740763)) (node (lf 12101532535098123534404) (lf 9224281855247157641254) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 113643749955258445145505848) (lf 963877534855512118)) (node (node (lf 10920724719606218145828) (lf 891802890870751254) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 64327135158341) (lf 1071967769371164722) (lf 64327135158341) (lf 64327135158341)) (lf 3424537) (lf 9297996781644673400884)) (node (node (lf 33538661834789) (lf 8560027925209495666714) (lf 33538661834789) (lf 33538661834789)) (lf 1745101) (lf 3309923) (lf 7748515293456293724172))) (node (node (node (lf 82209907429036952849072140) (lf 945833992576712718) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341855) (lf 8781532974780047196196) (lf 8523341855) (lf 8523341855)) (lf 140203773485263) (lf 963877533244899358)) (node (node (lf 10478020867438799962124) (lf 8560036929110215540756) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8634058124478226456770) (lf 16509747250) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140204713140411) (lf 963880284506996808)) (node (node (lf 1417261) (lf 409622) (lf 1417261) (lf 1417261)) (node (lf 14295802005) (lf 9224480030123436720196) (lf 14295802005) (lf 14295802005)) (lf 3424553) (lf 10335035418)) (node (node (lf 1098981675319459988) (lf 108861986488346) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1876131) (lf 3211639) (lf 8559955861018387841038))) (node (node (node (lf 1243039680132513813) (lf 8560199055398266290190) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1548465) (lf 9076870031144286797860) (lf 1548465) (lf 1548465)) (lf 66528305913909) (lf 900814494413422636)) (node (node (lf 12751986842) (lf 891794094777843732) (lf 12751986842) (lf 12751986842)) (node (lf 1695823) (lf 115462277578826) (lf 1695823) (lf 1695823)) (lf 115457138711704186634616894) (lf 981901277938794580)) (node (node (lf 131403519221903) (lf 137447141163030) (lf 131403519221903) (lf 131403519221903)) (lf 16510542022) (lf 3195205) (lf 6051198665889813790732)) (node (node (lf 3825655833) (lf 7453367395972985421850) (lf 3825655833) (lf 3825655833)) (lf 1621361844068098088) (lf 3441021) (lf 1098956382188781582))))) (node (node (node (node (node (lf 1597587) (lf 84671925010446) (lf 1597587) (lf 1597587)) (node (lf 12416639157) (lf 9224254827052323602458) (lf 12416639157) (lf 12416639157)) (lf 128108474212521) (lf 734172510832263184)) (node (node (lf 117108525703317) (lf 9002956941965119864846) (lf 117108525703317) (lf 117108525703317)) (node (lf 1663171) (lf 108862791794726) (lf 1663171) (lf 1663171)) (lf 139104933028053) (lf 981879287706239020)) (node (node (lf 270361) (lf 8560181044298291658772) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 137452510462026) (lf 61028197523471) (lf 61028197523471)) (lf 140204310388927) (lf 1080983768276009050)) (node (node (lf 855780697969049742) (lf 1126007667169984534) (lf 855780697969049742) (lf 855780697969049742)) (lf 5973385289) (lf 3293511) (lf 9395421196))) (node (node (node (lf 1155085) (lf 9002749776382260445198) (lf 1155085) (lf 1155085)) (node (lf 104466222637210) (lf 91270471270436) (lf 104466222637210) (lf 104466222637210)) (lf 16846282987) (lf 927848735823216664)) (node (node (lf 1253401) (lf 1098959680723664916) (lf 1253401) (lf 1253401)) (node (lf 5302198343) (lf 9076680881059448520742) (lf 5302198343) (lf 5302198343)) (lf 140204444672215) (lf 918833290969448500)) (node (node (lf 30239724216359) (lf 909811792090447894) (lf 30239724216359) (lf 30239724216359)) (node (lf 185823505580115) (lf 945863679390810162) (lf 185823505580115) (lf 185823505580115)) (lf 3293453) (lf 9150422816960100646942)) (node (node (lf 11879686313) (lf 1099009158747635734) (lf 11879686313) (lf 11879686313)) (lf 14698504347) (lf 3359063) (lf 111060070252556))) (node (node (node (lf 5301854223) (lf 108861181181966) (lf 5301854223) (lf 5301854223)) (node (lf 12685058205) (lf 134151425392676) (lf 12685058205) (lf 12685058205)) (lf 1957999) (lf 954852741669879836)) (node (node (lf 120407060603027) (lf 7748371182666264117268) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638012101) (lf 9224317884044176670758) (lf 15638012101) (lf 15638012101)) (lf 136905708437688) (lf 954865386523361338)) (node (node (lf 128104447402149) (lf 1125990074983677974) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135043605) (lf 1126015363751493682) (lf 64327135043605) (lf 64327135043605)) (lf 3375389) (lf 9371900851529957670964)) (node (node (lf 101716973625493) (lf 7231871359099246788634) (lf 101716973625493) (lf 101716973625493)) (lf 2072733) (lf 3195245) (lf 9224470992137856385036))) (node (node (node (lf 96766755192972) (lf 7748515294555805351950) (lf 96766755192972) (lf 96766755192972)) (node (lf 12819292335) (lf 9224263839749136498724) (lf 12819292335) (lf 12819292335)) (lf 1144046262788145326) (lf 837761900606865448)) (node (node (lf 103914386186381) (lf 9932521492) (lf 103914386186381) (lf 103914386186381)) (node (lf 1679437) (lf 127556503011396) (lf 1679437) (lf 1679437)) (lf 1135045110511911098) (lf 963882483530252364)) (node (node (lf 846773498580074636) (lf 15570108438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106587207) (lf 9224471024023693590598) (lf 48934106587207) (lf 48934106587207)) (lf 3195187) (lf 13288128545)) (node (node (lf 65424633258007) (lf 134150754304026) (lf 65424633258007) (lf 65424633258007)) (lf 15638241477) (lf 3424633) (lf 693632409685639182)))) (node (node (node (node (lf 581647) (lf 8559982882616152113166) (lf 581647) (lf 581647)) (node (lf 12416622761) (lf 9002902905366661087258) (lf 12416622761) (lf 12416622761)) (lf 1117024664621449416) (lf 918823943845543952)) (node (node (lf 954848893111279762) (lf 9003083042754686468110) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1459212463857270853) (lf 130853024677926) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1135043461982748884) (lf 1144008874291871788)) (node (node (lf 1351717) (lf 8560199058696801173524) (lf 1351717) (lf 1351717)) (node (lf 131405532684431) (lf 135254024044626) (lf 131405532684431) (lf 131405532684431)) (lf 140204243271870) (lf 1135039058432458864)) (node (node (lf 1071961176664227982) (lf 945866977925742614) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8120901657) (lf 3244363) (lf 7748326142271943819276))) (node (node (node (lf 1207006484530167821) (lf 747675606824828942) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1548349) (lf 8560036937906308562980) (lf 1548349) (lf 1548349)) (lf 8389533803) (lf 1134996726496591896)) (node (node (lf 10330573028833030774804) (lf 6125012668180596998164) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 118211393167559) (lf 9002902911963730853926) (lf 118211393167559) (lf 118211393167559)) (lf 139654621749462) (lf 981883685752750132)) (node (node (lf 95668787273890) (lf 1098962979258581014) (lf 95668787273890) (lf 95668787273890)) (node (lf 120410953375891) (lf 909835981346619442) (lf 120410953375891) (lf 120410953375891)) (lf 3178773) (lf 7822320301741961707564)) (node (node (lf 16174686377) (lf 6125057707475405668378) (lf 16174686377) (lf 16174686377)) (lf 138003407855771) (lf 3408225) (lf 134149814779916))) (node (node (node (lf 113811198713999) (lf 130851414065166) (lf 113811198713999) (lf 113811198713999)) (node (lf 9298010295745849426076) (lf 909817289648783396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13503584177088541573166) (lf 1116982328255512604)) (node (node (lf 981871590655615122) (lf 9076536755975767752724) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 58829979623499) (lf 13153894450) (lf 58829979623499) (lf 58829979623499)) (lf 69827377979483) (lf 1080966176089964602)) (node (node (lf 128105521160359) (lf 891803990382395414) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295916741) (lf 7748542345840383574084) (lf 14295916741) (lf 14295916741)) (lf 3490077) (lf 8855392028460266979400)) (node (node (lf 134702859460773) (lf 8560036932408750424090) (lf 134702859460773) (lf 134702859460773)) (lf 6376087583) (lf 3244399) (lf 6124985643284297842702))) (node (node (node (lf 115459056894099) (lf 9224254820455253835790) (lf 115459056894099) (lf 115459056894099)) (node (lf 17114325167) (lf 9002920925262728740900) (lf 17114325167) (lf 17114325167)) (lf 16175186152) (lf 981877088682983464)) (node (node (lf 17044242358287) (lf 115458653700116) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436448837) (lf 111063962566726) (lf 5436448837) (lf 5436448837)) (lf 14020102025499227619388) (lf 1135019267223158860)) (node (node (lf 103365704188044) (lf 16778215446) (lf 103365704188044) (lf 103365704188044)) (node (lf 65426781003799) (lf 9076870068527682142312) (lf 65426781003799) (lf 65426781003799)) (lf 3326259) (lf 15972810785)) (node (node (lf 104465954168998) (lf 891797393312727066) (lf 104465954168998) (lf 104465954168998)) (lf 15369543845) (lf 3244411) (lf 78068681195534)))) (node (node (node (node (lf 11342651537) (lf 90169483231246) (lf 11342651537) (lf 11342651537)) (node (lf 16711622825) (lf 8560199061995336056858) (lf 16711622825) (lf 16711622825)) (lf 1117024664621220008) (lf 1134996725959720976)) (node (node (lf 2080579607) (lf 738671705165316116) (lf 2080579607) (lf 2080579607)) (node (lf 117111747322053) (lf 882796790993535014) (lf 117111747322053) (lf 117111747322053)) (lf 1135041811574325428) (lf 963877534318641198)) (node (node (lf 160532187676709) (lf 9003083046053221351444) (lf 160532187676709) (lf 160532187676709)) (node (lf 130855776862350) (lf 137454523727976) (lf 130855776862350) (lf 130855776862350)) (lf 1056881) (lf 6641539521041959993372)) (node (node (lf 3288719377) (lf 1107996566926999574) (lf 3288719377) (lf 3288719377)) (lf 50033349713947) (lf 3162451) (lf 7231862344203410636812))) (node (node (node (lf 94568470151309) (lf 7748380186566983991310) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094009373) (lf 9224119724561060380708) (lf 4094009373) (lf 4094009373)) (lf 8389533773) (lf 783715955829489692)) (node (node (lf 32437673631771) (lf 7453178241490100633620) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 8560199068592405823526) (lf 1646665) (lf 1646665)) (lf 2039929) (lf 837769597188259894)) (node (node (lf 31338833174565) (lf 11006148630) (lf 31338833174565) (lf 31338833174565)) (node (lf 981902380672499858) (lf 1126008766681628722) (lf 981902380672499858) (lf 981902380672499858)) (lf 3211543) (lf 7896026217641687826484)) (node (node (lf 168229171806259) (lf 7305649328194964455450) (lf 168229171806259) (lf 168229171806259)) (lf 1794253) (lf 3195235) (lf 909804095509250060))) (node (node (node (lf 113261375783055) (lf 882783596854001678) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228341791) (lf 7305793448880598712356) (lf 4228341791) (lf 4228341791)) (lf 140203907735759) (lf 837759151492251678)) (node (node (lf 1286173) (lf 7231871355800711905300) (lf 1286173) (lf 1286173)) (node (lf 1486246157188972619) (lf 15570108466) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 13946306041455445885018) (lf 918844286085726280)) (node (node (lf 15637749925) (lf 1098969576328445974) (lf 15637749925) (lf 15637749925)) (node (lf 117112149942421) (lf 8781695121958818873412) (lf 117112149942421) (lf 117112149942421)) (lf 3260709) (lf 9529729038)) (node (node (lf 1098981675520925860) (lf 9224119719063502241818) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2900074) (lf 3277173) (lf 7305577264003856629774))) (node (node (node (lf 1243022086335823893) (lf 9076689875064563744782) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1564857) (lf 9002956954059747770404) (lf 1564857) (lf 1564857)) (lf 2007157) (lf 810742501865848876)) (node (node (lf 105014032031887) (lf 135249863294996) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758980237) (lf 134153707094086) (lf 13758980237) (lf 13758980237)) (lf 139105000128700) (lf 981897979403911246)) (node (node (lf 91277957943850287122137102) (lf 127550328553494) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 135254360342726) (lf 3506497) (lf 6124958620587021942796)) (node (node (lf 135252682399910) (lf 1107970178647736346) (lf 135252682399910) (lf 135252682399910)) (lf 62129453998121) (lf 3375485) (lf 945833992576483342)))) (node (node (node (node (lf 11275534480) (lf 7453223274187839537166) (lf 11275534480) (lf 11275534480)) (node (lf 67623924949019) (lf 9002956948562189631514) (lf 67623924949019) (lf 67623924949019)) (lf 876619) (lf 810737553325326360)) (node (node (lf 47832447000599) (lf 909808493555531796) (lf 47832447000599) (lf 47832447000599)) (node (lf 1026932878649893058) (lf 7305793449980110340134) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1684415537923154006) (lf 1135002774548742190)) (node (node (lf 1026915284316102818) (lf 10334978070) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1728595) (lf 135256305746036) (lf 1728595) (lf 1728595)) (lf 3350935) (lf 7822230222052832739358)) (node (node (lf 11879702701) (lf 1098993765584617494) (lf 11879702701) (lf 11879702701)) (lf 14698569931) (lf 3293523) (lf 7453232280287582666764))) (node (node (node (lf 1171471) (lf 9076545759876487626766) (lf 1171471) (lf 1171471)) (node (lf 12685107373) (lf 111061680865316) (lf 12685107373) (lf 12685107373)) (lf 1639378441600843852) (lf 837759151358033948)) (node (node (lf 1270064574955225115) (lf 90169885884436) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12101532535098593321030) (lf 8560235097389424853030) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 113643749955257345633878072) (lf 981884785264377910)) (node (node (lf 10920940896786848227366) (lf 909817289648668694) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 46734814781461) (lf 1098989367538040882) (lf 46734814781461) (lf 46734814781461)) (lf 3490073) (lf 7822338320538517733428)) (node (node (lf 29140480991253) (lf 8781388854094412939290) (lf 29140480991253) (lf 29140480991253)) (lf 2072789) (lf 3342691) (lf 9002893890470824935436))) (node (node (node (lf 10035389090458612408332) (lf 1044913185855258638) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12819325111) (lf 9002893903664964468772) (lf 12819325111) (lf 12819325111)) (lf 140203773255855) (lf 981874339568369694)) (node (node (lf 10478020867438799912972) (lf 8781397857995132813332) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 981897982156300482) (lf 16778215474) (lf 981897982156300482) (lf 981897982156300482)) (lf 140204578791611) (lf 981894680869027912)) (node (node (lf 3288703013) (lf 13153894422) (lf 3288703013) (lf 3288703013)) (node (lf 16443416725) (lf 7748542346939895201862) (lf 16443416725) (lf 16443416725)) (lf 3506473) (lf 11006148641)) (node (node (lf 1499191) (lf 111061009776666) (lf 1499191) (lf 1499191)) (lf 1925315) (lf 3252619) (lf 8781316789903305113614))) (node (node (node (lf 10182981059645553180693) (lf 9002920913168100835342) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1515697) (lf 9224443983734231646244) (lf 1515697) (lf 1515697)) (lf 68727329169461) (lf 918828892922937388)) (node (node (lf 104464276209806) (lf 909808493555761172) (lf 104464276209806) (lf 104464276209806)) (node (lf 61028331806795) (lf 127556905664586) (lf 61028331806795) (lf 61028331806795)) (lf 115457138711704186097745982) (lf 1117009268907638868)) (node (node (lf 105015105872015) (lf 891820483057057814) (lf 105015105872015) (lf 105015105872015)) (lf 135254360342726) (lf 3227973) (lf 81373255860236)) (node (node (lf 8120639543) (lf 7748515301152875118618) (lf 8120639543) (lf 8120639543)) (lf 1621357445551554600) (lf 3506557) (lf 1107963581577740302))))) (node (node (node (node (node (lf 13020446866) (lf 693632411296284686) (lf 13020446866) (lf 13020446866)) (node (lf 12416639145) (lf 7453376403172240179226) (lf 12416639145) (lf 12416639145)) (lf 136905372803273) (lf 774708755769425936)) (node (node (lf 117110136316053) (lf 9076743918260092289038) (lf 117110136316053) (lf 117110136316053)) (node (lf 1728707) (lf 111061815083046) (lf 1728707) (lf 1728707)) (lf 139104933028021) (lf 1080958479508570156)) (node (node (lf 270353) (lf 9002902902068126203924) (lf 270353) (lf 270353)) (node (lf 131405532717255) (lf 127557442535506) (lf 131405532717255) (lf 131405532717255)) (lf 140204511772910) (lf 1117012565295038554)) (node (node (lf 1071961176731410598) (lf 909835981346619414) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 8120901717) (lf 3457353) (lf 6051225687487578062860))) (node (node (node (lf 24740957921293) (lf 9076536752677232869390) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451705696443) (lf 7231871364596804927524) (lf 137451705696443) (lf 137451705696443)) (lf 16040943819) (lf 954870333587488792)) (node (node (lf 48929945346069) (lf 1107966880112623636) (lf 48929945346069) (lf 48929945346069)) (node (lf 5839069255) (lf 7453376409769309945894) (lf 5839069255) (lf 5839069255)) (lf 140204444672183) (lf 927848737702264884)) (node (node (lf 3154452519) (lf 945840589646282774) (lf 3154452519) (lf 3154452519)) (node (lf 185823505596499) (lf 1071964470836232242) (lf 185823505596499) (lf 185823505596499)) (lf 3375377) (lf 9371783745845017919518)) (node (node (lf 11879686289) (lf 1126030756914511894) (lf 11879686289) (lf 11879686289)) (lf 16846119067) (lf 3391835) (lf 115458116829196))) (node (node (node (lf 43433863667727) (lf 111060204470286) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091061) (lf 135250937036836) (lf 16980091061) (lf 16980091061)) (lf 69826572574767) (lf 963859940924637212)) (node (node (lf 120407194820755) (lf 8560027921910960783380) (lf 120407194820755) (lf 120407194820755)) (node (lf 127556839325892) (lf 9003056034351061729318) (lf 127556839325892) (lf 127556839325892)) (lf 136905708339384) (lf 963872585778118714)) (node (node (lf 11879653543) (lf 11140382742) (lf 11879653543) (lf 11879653543)) (node (lf 12544182333624451366932) (lf 7748524331441874059332) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3391773) (lf 9150666023434607001652)) (node (node (lf 134702591025317) (lf 7305658335394219212826) (lf 134702591025317) (lf 134702591025317)) (lf 1135026967093543068) (lf 3244397) (lf 666610811652964366))) (node (node (node (lf 10403094675) (lf 8560172033800502018062) (lf 10403094675) (lf 10403094675)) (node (lf 12819292319) (lf 7748542328248197529636) (lf 12819292319) (lf 12819292319)) (lf 1144045712696787118) (lf 918826693899681832)) (node (node (lf 10537361549) (lf 107762072190996) (lf 10537361549) (lf 10537361549)) (node (lf 5167996997) (lf 130855037943876) (lf 5167996997) (lf 5167996997)) (lf 1144052309766652090) (lf 981896879892283468)) (node (node (lf 103365905588388) (lf 15972810774) (lf 103365905588388) (lf 103365905588388)) (node (lf 48934106587159) (lf 8781596046065551425610) (lf 48934106587159) (lf 48934106587159)) (lf 3227955) (lf 13557047370)) (node (node (lf 65424633159703) (lf 135250265948186) (lf 65424633159703) (lf 65424633159703)) (lf 15638241445) (lf 3449251) (lf 738668406630432782)))) (node (node (node (node (lf 319511) (lf 8781343811501069385742) (lf 319511) (lf 319511)) (node (lf 12416622745) (lf 9076689881661633511450) (lf 12416622745) (lf 12416622745)) (lf 1117024664621449384) (lf 927848735286345744)) (node (node (lf 954862087250813074) (lf 9076897040647423164430) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 178125984563269) (lf 134151559610406) (lf 178125984563269) (lf 178125984563269)) (lf 1135043461982748852) (lf 918829992434565166)) (node (node (lf 29140078370853) (lf 9002920916466635718676) (lf 29140078370853) (lf 29140078370853)) (node (lf 130855776895174) (lf 137453047332946) (lf 130855776895174) (lf 130855776895174)) (lf 1056895) (lf 1135043456478969976)) (node (node (lf 1450033) (lf 1044946171204288534) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3260747) (lf 9224065668171392303116))) (node (node (node (lf 95118293082253) (lf 7231871352502177021966) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124077) (lf 8781397866791225835556) (lf 4094124077) (lf 4094124077)) (lf 8389484621) (lf 734173611149213724)) (node (node (lf 12416393365) (lf 84672327663636) (lf 12416393365) (lf 12416393365)) (node (lf 113263121064130) (lf 9076689888258703278118) (lf 113263121064130) (lf 113263121064130)) (lf 139654621749430) (lf 1080962877555081268)) (node (node (lf 100066833784994) (lf 1107970178647539734) (lf 100066833784994) (lf 100066833784994)) (node (lf 981902380739748034) (lf 945864778902454322) (lf 981902380739748034) (lf 981902380739748034)) (lf 3277077) (lf 8855392013067104190508)) (node (node (lf 16174686353) (lf 90170288537626) (lf 16174686353) (lf 16174686353)) (lf 138003407790235) (lf 3440993) (lf 135249326424076))) (node (node (node (lf 113811198828687) (lf 134149948997646) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564735) (lf 1044925280483164196) (lf 1564735) (lf 1564735)) (lf 13503521126143666798638) (lf 1134996726765027356)) (node (node (lf 981886983952629915) (lf 9224110708565712601108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12175328519692063703115) (lf 13288128562) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 69827377979451) (lf 1116994973108994106)) (node (node (lf 15637749927) (lf 909818389160312854) (lf 15637749927) (lf 15637749927)) (node (lf 16443416787) (lf 9224281871739832057924) (lf 16443416787) (lf 16443416787)) (lf 3359007) (lf 9298113886230101524552)) (node (node (lf 134702859460757) (lf 8781397861293667696666) (lf 134702859460757) (lf 134702859460757)) (lf 6376054815) (lf 3285391) (lf 81373390077966))) (node (node (node (lf 1220629) (lf 7453376396575170412558) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 9224281854147646013476) (lf 17114325151) (lf 17114325151)) (lf 16175186096) (lf 1080956280485314600)) (node (node (lf 86441664369572614550798358) (lf 127553281785876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5167947789) (lf 115462009143366) (lf 5167947789) (lf 5167947789)) (lf 16980599029) (lf 1144026466477916236)) (node (node (lf 1433647) (lf 107756703334422) (lf 1433647) (lf 1433647)) (lf 65426780905495) (lf 3359035) (lf 16375513121)) (node (node (lf 1107989974287311014) (lf 909811792090644506) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1099005867796758692) (lf 3277179) (lf 882783596853772302)))) (node (node (node (node (lf 13490135185) (lf 738668407570071566) (lf 13490135185) (lf 13490135185)) (node (lf 16711622809) (lf 8781559990880253329434) (lf 16711622809) (lf 16711622809)) (lf 1925227) (lf 734172511369134104)) (node (node (lf 30238650343447) (lf 747678904554274836) (lf 30238650343447) (lf 30238650343447)) (node (lf 125907840344261) (lf 891803990382493734) (lf 125907840344261) (lf 125907840344261)) (lf 2023543) (lf 981880387217866798)) (node (node (lf 99517413531813) (lf 9224443974938138624020) (lf 99517413531813) (lf 99517413531813)) (node (lf 1071970524325265550) (lf 134156391448686) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3187075) (lf 6862999529118679597084)) (node (node (lf 3288703017) (lf 1126010965704917014) (lf 3288703017) (lf 3288703017)) (lf 67626072694811) (lf 3195219) (lf 7453223273088327909388))) (node (node (node (lf 112160656195725) (lf 8560036925811680657422) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107757) (lf 11006263332) (lf 8389107757) (lf 8389107757)) (lf 8389533741) (lf 878297595318222876)) (node (node (lf 50029859676187) (lf 8559982885914686996500) (lf 50029859676187) (lf 50029859676187)) (node (lf 57729259987013) (lf 8781559997477323096102) (lf 57729259987013) (lf 57729259987013)) (lf 66528440393833) (lf 918834390481076278)) (node (node (lf 57727112241189) (lf 90163309215766) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 945866977925742642) (lf 1744981) (lf 1744981)) (lf 3375385) (lf 9150404814656219037748)) (node (node (lf 1482805) (lf 7453223280784909303834) (lf 1482805) (lf 1482805)) (lf 2072795) (lf 3228003) (lf 7305793435686459179020))) (node (node (node (lf 113261375897743) (lf 891790796242960398) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341883) (lf 7453367401470543560740) (lf 8523341883) (lf 8523341883)) (lf 140203907735727) (lf 878304192522305566)) (node (node (lf 15944730714125) (lf 7453232284685629177876) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 15972810802) (lf 120410416455883) (lf 120410416455883)) (lf 13946297033705294348346) (lf 927851487487967304)) (node (node (lf 15637881001) (lf 1107976775717404694) (lf 15637881001) (lf 15637881001)) (node (lf 134704470319253) (lf 9003083072441500418116) (lf 134704470319253) (lf 134704470319253)) (lf 3309861) (lf 9932382228)) (node (node (lf 1098981675520925844) (lf 10335174682) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1925349) (lf 3309941) (lf 7453151216593801478158))) (node (node (node (lf 1243039678521868309) (lf 9224263827654508593166) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1564849) (lf 9224317882944665042980) (lf 1564849) (lf 1564849)) (lf 68727597867093) (lf 819749701120606252)) (node (node (lf 104464276209806) (lf 137448886583316) (lf 104464276209806) (lf 104464276209806)) (node (lf 13758931085) (lf 135253218738246) (lf 13758931085) (lf 13758931085)) (lf 2089087) (lf 1135020366734786638)) (node (node (lf 97318524477583) (lf 134148203626518) (lf 97318524477583) (lf 97318524477583)) (lf 14430126278) (lf 3547567) (lf 78074720927756)) (node (node (lf 1515577) (lf 1125984577425653786) (lf 1515577) (lf 1515577)) (lf 66527500509225) (lf 3391869) (lf 1044913185855029262)))) (node (node (node (node (lf 13423018128) (lf 7748371179367729233934) (lf 13423018128) (lf 13423018128)) (node (lf 11585104751533025091610) (lf 9003056027753991962650) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8255299691) (lf 837759151089598488)) (node (node (lf 47832447049751) (lf 945837291111366676) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026937276696404162) (lf 7453367402570055188518) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1684415537923153974) (lf 1135014320159031342)) (node (node (lf 1026919682362613922) (lf 84665750994966) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 50033618231379) (lf 137455329034356) (lf 50033618231379) (lf 50033618231379)) (lf 3449251) (lf 8043591150937750011934)) (node (node (lf 11879702697) (lf 1108000964973576214) (lf 11879702697) (lf 11879702697)) (lf 16846119123) (lf 3342675) (lf 9395650572))) (node (node (node (lf 25840603766799) (lf 9224119712466432475150) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107357) (lf 115459727441956) (lf 12685107357) (lf 12685107357)) (lf 1639378441600843820) (lf 900809546141335580)) (node (node (lf 1270064576834289691) (lf 738671706104954900) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 128106595147973) (lf 8781596026274342125606) (lf 128106595147973) (lf 128106595147973)) (lf 136905775554793) (lf 1116992774085738550)) (node (node (lf 97318121824421) (lf 945846087204503574) (lf 97318121824421) (lf 97318121824421)) (node (lf 64327135158293) (lf 1126010965704917042) (lf 64327135158293) (lf 64327135158293)) (lf 3522841) (lf 8043735278220454035508)) (node (node (lf 64324987412517) (lf 9002749782979330211866) (lf 64324987412517) (lf 64324987412517)) (lf 1745053) (lf 3178857) (lf 9224254819355742208012))) (node (node (node (lf 9731956877) (lf 1071934784022134798) (lf 9731956877) (lf 9731956877)) (node (lf 12819325103) (lf 7453376408669798318116) (lf 12819325103) (lf 12819325103)) (lf 1144046262788374734) (lf 1134996726899245086)) (node (node (lf 86322065875085) (lf 9002758786880050085908) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053955576194228418) (lf 108864805060676) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 140204578660539) (lf 927853686511222860)) (node (node (lf 3020201997) (lf 13288128534) (lf 3020201997) (lf 3020201997)) (node (lf 134704470204565) (lf 9002920943954426413126) (lf 134704470204565) (lf 134704470204565)) (lf 3522857) (lf 11140382753)) (node (node (lf 31339772796967) (lf 115459056353306) (lf 31339772796967) (lf 31339772796967)) (lf 1925283) (lf 3277175) (lf 9002677718788222386190))) (node (node (node (lf 86321931657363) (lf 9224281842053018107918) (lf 86321931657363) (lf 86321931657363)) (node (lf 104466222612656) (lf 9224471005331995918372) (lf 104466222612656) (lf 104466222612656)) (lf 1675407239156768820) (lf 927836092177694764)) (node (node (lf 12751986830) (lf 1044916484390141972) (lf 12751986830) (lf 12751986830)) (node (lf 61028197556295) (lf 130855440597066) (lf 61028197556295) (lf 61028197556295)) (lf 115457138711701987074490430) (lf 1135023665269669972)) (node (node (lf 131404458746023) (lf 909834881834975254) (lf 131404458746023) (lf 131404458746023)) (lf 5973401685) (lf 3260741) (lf 7231790286609372577804)) (node (node (lf 3825639449) (lf 8560172040397571784730) (lf 3825639449) (lf 3825639449)) (lf 1621361843598065704) (lf 3359103) (lf 1125977980355657742))))) (node (node (node (node (node (lf 188431) (lf 7305604285601620901902) (lf 188431) (lf 188431)) (node (lf 12416639129) (lf 7748524308352129875994) (lf 12416639129) (lf 12416639129)) (lf 136905372803241) (lf 878297594512916496)) (node (node (lf 117110136348821) (lf 9003056021156922195982) (lf 117110136348821) (lf 117110136348821)) (node (lf 1613893) (lf 115459861659686) (lf 1613893) (lf 1613893)) (lf 136905641074869) (lf 1116987276527599660)) (node (node (lf 1351843) (lf 9224263830953043476500) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 130855977467986) (lf 113813078204559) (lf 113813078204559)) (lf 140204511772862) (lf 1135026963804553306)) (node (node (lf 1071953480082833550) (lf 1098987168514752534) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 5973385241) (lf 3539273) (lf 84671790792716))) (node (node (node (lf 42333143965709) (lf 9224110705267177717774) (lf 42333143965709) (lf 42333143965709)) (node (lf 137451571470490) (lf 7453232293481722200100) (lf 137451571470490) (lf 137451571470490)) (lf 16846250187) (lf 963877532842246168)) (node (node (lf 84628054252200188107210772) (lf 1125981278890541076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5839118407) (lf 7748524314949199642662) (lf 5839118407) (lf 5839118407)) (lf 136905775308983) (lf 954862087988478004)) (node (node (lf 100617059377319) (lf 1044919782924828694) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 1098986069003108402) (lf 120410953392339) (lf 120410953392339)) (lf 3440913) (lf 7527109346167288709164)) (node (node (lf 16174686381) (lf 1108019656671526934) (lf 16174686381) (lf 16174686381)) (lf 138003407855819) (lf 3318163) (lf 127552744914956))) (node (node (node (lf 96217938927759) (lf 115458251046926) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992669) (lf 137449960325156) (lf 12684992669) (lf 12684992669)) (lf 62129856700463) (lf 981874339434151964)) (node (node (lf 120409073901723) (lf 8781388850795878055956) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663051) (lf 9076843010646034153510) (lf 1663051) (lf 1663051)) (lf 136905574121656) (lf 981886984287633466)) (node (node (lf 128104984289447) (lf 91262820859926) (lf 128104984289447) (lf 128104984289447)) (node (lf 12544308436063486623764) (lf 8781541999571487998020) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3440925) (lf 8043618185729653817398)) (node (node (lf 134702591025301) (lf 7453232287984164061210) (lf 134702591025301) (lf 134702591025301)) (lf 6376087639) (lf 3309933) (lf 5682263785514463297550))) (node (node (node (lf 14161191059) (lf 9002893891570336563214) (lf 14161191059) (lf 14161191059)) (node (lf 17114325175) (lf 8560199067492894195748) (lf 17114325175) (lf 17114325175)) (lf 1974385) (lf 927848736896958504)) (node (node (lf 10537312397) (lf 108861583835156) (lf 10537312397) (lf 10537312397)) (node (lf 42336231399437) (lf 134153572876356) (lf 42336231399437) (lf 42336231399437)) (lf 2072701) (lf 1080976071694614604)) (node (node (lf 96768634421388) (lf 16375513110) (lf 96768634421388) (lf 96768634421388)) (node (lf 65426781003847) (lf 8781695125257353756746) (lf 65426781003847) (lf 65426781003847)) (lf 3277107) (lf 14093533217)) (node (node (lf 135802102669479) (lf 137449289236506) (lf 135802102669479) (lf 135802102669479)) (lf 16443547845) (lf 3187075) (lf 747675606019391502)))) (node (node (node (node (lf 581655) (lf 9002704740385986658318) (lf 581655) (lf 581655)) (node (lf 16711622837) (lf 9224263834251578359834) (lf 16711622837) (lf 16711622837)) (lf 1080992018976014504) (lf 963877532305375248)) (node (node (lf 954862087519248530) (lf 9224470993237368012814) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 178126521434181) (lf 135251071254566) (lf 178126521434181) (lf 178126521434181)) (lf 1135043461982617780) (lf 927848737299611694)) (node (node (lf 160531650773029) (lf 8560235087493820203028) (lf 160531650773029) (lf 160531650773029)) (node (lf 113813011087502) (lf 130857453863016) (lf 113813011087502) (lf 113813011087502)) (lf 1056893) (lf 1144052854756982908)) (node (node (lf 3288719405) (lf 1071967769371164694) (lf 3288719405) (lf 3288719405)) (lf 67626341195859) (lf 3293515) (lf 90169349013516))) (node (node (node (lf 112710479126669) (lf 7305658328797149446158) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124061) (lf 9002758795676143108132) (lf 4094124061) (lf 4094124061)) (lf 8389484589) (lf 756694358065217564)) (node (node (lf 12349284500) (lf 7231817312605183361044) (lf 12349284500) (lf 12349284500)) (node (lf 117661167575234) (lf 9224263840848648126502) (lf 117661167575234) (lf 117661167575234)) (lf 136356019486902) (lf 1116991674574110772)) (node (node (lf 100067236438178) (lf 1125984577425457174) (lf 100067236438178) (lf 100067236438178)) (node (lf 963886882651390098) (lf 1044943972181000242) (lf 963886882651390098) (lf 963886882651390098)) (lf 3293461) (lf 7379517383576880857140)) (node (node (lf 168228903354419) (lf 738675004639838234) (lf 168228903354419) (lf 168228903354419)) (lf 1126020317460381850) (lf 3514795) (lf 137448349712396))) (node (node (node (lf 95668115996815) (lf 135249460641806) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228341815) (lf 1071946878650040356) (lf 4228341815) (lf 4228341815)) (lf 13503584176538449985582) (lf 1144003926019784732)) (node (node (lf 981886983818403986) (lf 91269397528596) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1486246156383649867) (lf 13556596786) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 68727731871803) (lf 1135009371618508858)) (node (node (lf 11879653541) (lf 945847186716147734) (lf 11879653541) (lf 11879653541)) (node (lf 14295916693) (lf 9002956971651933814852) (lf 14295916693) (lf 14295916693)) (lf 3178789) (lf 9396297740)) (node (node (lf 134702322458773) (lf 9002758790178584969242) (lf 134702322458773) (lf 134702322458773)) (lf 8523603999) (lf 3482023) (lf 666610813532012558))) (node (node (node (lf 46731190542357) (lf 7748524301755060109326) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788214909369626001440) (lf 8560235096289913225252) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132507124957360) (lf 1134999476013858856)) (node (node (lf 86441664369572614550798350) (lf 130851816718356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13758980293) (lf 127556637229126) (lf 13758980293) (lf 13758980293)) (lf 16980598973) (lf 954876383787122766)) (node (node (lf 61026049777679) (lf 111055640870934) (lf 61026049777679) (lf 61026049777679)) (lf 103367511432038939215151126) (lf 3350935) (lf 16778272890)) (node (node (lf 135252682408119) (lf 1044919782925025306) (lf 135252682408119) (lf 135252682408119)) (lf 1908841) (lf 3309947) (lf 891790796242731022)))) (node (node (node (node (lf 13490266257) (lf 7231862345302922264590) (lf 13490266257) (lf 13490266257)) (node (lf 1531963) (lf 9002920919765170602010) (lf 1531963) (lf 1531963)) (lf 909419) (lf 734173610880778264)) (node (node (lf 47830836387863) (lf 9932292116) (lf 47830836387863) (lf 47830836387863)) (node (lf 125908377215173) (lf 909818389160411174) (lf 125908377215173) (lf 125908377215173)) (lf 69827109511255) (lf 1080959579020197934)) (node (node (lf 125906229502117) (lf 738675003700232214) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448841) (lf 135255903092846) (lf 5436448841) (lf 5436448841)) (lf 3252619) (lf 8043591149838238384156)) (node (node (lf 7583703085) (lf 1044950569250865174) (lf 7583703085) (lf 7583703085)) (lf 67626072629275) (lf 3227987) (lf 9002749775282748817420))) (node (node (node (lf 112161729937549) (lf 8781397854696597929998) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107741) (lf 107763145932836) (lf 8389107741) (lf 8389107741)) (lf 7583932461) (lf 810737553593761820)) (node (node (lf 50031738724379) (lf 8781343814799604269076) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745221) (lf 9002920926362240368678) (lf 57730333745221) (lf 57730333745221)) (lf 113643749955258445950812216) (lf 927848737836482614)) (node (node (lf 57728185999397) (lf 882795691481792534) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327403610195) (lf 1044946171204288562) (lf 64327403610195) (lf 64327403610195)) (lf 3408153) (lf 8043618184630142189620)) (node (node (lf 31339638579237) (lf 7748371185964799000602) (lf 31339638579237) (lf 31339638579237)) (lf 1794205) (lf 3260771) (lf 7453367388276404027404))) (node (node (node (lf 10035244966473436872716) (lf 909805195020877838) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4228309039) (lf 7748515306650433257508) (lf 4228309039) (lf 4228309039)) (lf 132507191861423) (lf 918823944785068062)) (node (node (lf 10478020867438799962132) (lf 7748380189865518874644) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129207314800843) (lf 16375513138) (lf 129207314800843) (lf 129207314800843)) (lf 13946306040904549089338) (lf 963880282359513160)) (node (node (lf 8560118009301034123428) (lf 1125991174495322134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16443416773) (lf 9076870048736472842308) (lf 16443416773) (lf 16443416773)) (lf 3326245) (lf 270358)) (node (node (lf 1098979476296204436) (lf 107762474844186) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1876163) (lf 3342709) (lf 7748299121773691174926))) (node (node (node (lf 1243039680132481045) (lf 7748542316153569624078) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1548473) (lf 9003083054849314373668) (lf 1548473) (lf 1548473)) (lf 68727597867061) (lf 837764099630121004)) (node (node (lf 10671571086) (lf 882786895388885012) (lf 10671571086) (lf 10671571086)) (node (lf 112713499443340) (lf 137452242026566) (lf 112713499443340) (lf 112713499443340)) (lf 69827243729007) (lf 963886881576763476)) (node (node (lf 131403519221927) (lf 135247849472022) (lf 131403519221927) (lf 131403519221927)) (lf 16510542034) (lf 3178821) (lf 5682263784414951669772)) (node (node (lf 3825655849) (lf 7305793443383040573466) (lf 3825655849) (lf 3825655849)) (lf 1621361844068098120) (lf 3416479) (lf 1071934784021905422)))) (node (node (node (node (lf 13423149200) (lf 8560027918612425900046) (lf 13423149200) (lf 13423149200)) (node (lf 138001394393243) (lf 9076843004048964386842) (lf 138001394393243) (lf 138001394393243)) (lf 7449960523) (lf 878304192119652376)) (node (node (lf 5838921751) (lf 1044916484389912596) (lf 5838921751) (lf 5838921751)) (node (lf 1026937276964839618) (lf 7748515307749944885286) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1684412239320891446) (lf 837768497676632116)) (node (node (lf 1026919682631049378) (lf 882790193923571734) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1522266157846528083) (lf 137455463252086) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3482023) (lf 8043618172535514284062)) (node (node (lf 11879702673) (lf 1099005860212703254) (lf 11879702673) (lf 11879702673)) (lf 14698569883) (lf 3424597) (lf 107761535320076))) (node (node (node (lf 43432789811215) (lf 9529868302) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091067) (lf 127554355527716) (lf 16980091067) (lf 16980091067)) (lf 1639371844128178220) (lf 918823944650850332)) (node (node (lf 87421711769747) (lf 7231862348601457147924) (lf 87421711769747) (lf 87421711769747)) (node (lf 13490512069) (lf 9002956955159259398182) (lf 13490512069) (lf 13490512069)) (lf 136905641238713) (lf 1135007172595253302)) (node (node (lf 101716168335525) (lf 1071946878649925654) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933972254741) (lf 1044950569250865202) (lf 48933972254741) (lf 48933972254741)) (lf 3244315) (lf 8855392017465150701620)) (node (node (lf 64324987412501) (lf 9224110711864247484442) (lf 64324987412501) (lf 64324987412501)) (lf 2072781) (lf 3211625) (lf 7748542315054057996300))) (node (node (node (lf 97316511015053) (lf 1098956382189010958) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325087) (lf 7748524313849688014884) (lf 12819325087) (lf 12819325087)) (lf 1144046262788374702) (lf 774711505823563816)) (node (node (lf 103914386186389) (lf 9076545763175022510100) (lf 103914386186389) (lf 103914386186389)) (node (lf 1053962173263995074) (lf 111063828348996) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1144052860663447770) (lf 954875282128011340)) (node (node (lf 97318390243469) (lf 13556596758) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098995421161226388) (lf 9224281872839343685702) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3359023) (lf 409633)) (node (node (lf 30239992635415) (lf 127553684439066) (lf 30239992635415) (lf 30239992635415)) (lf 128658162860194) (lf 3375481) (lf 9076464695083194810382))) (node (node (node (lf 117108257235091) (lf 8560235084195285319694) (lf 117108257235091) (lf 117108257235091)) (node (lf 1614019) (lf 11140481062) (lf 1614019) (lf 1614019)) (lf 1675405039931916340) (lf 954857689941966892)) (node (node (lf 270367) (lf 1071938082557018132) (lf 270367) (lf 270367)) (node (lf 43435743043599) (lf 134153975529546) (lf 43435743043599) (lf 43435743043599)) (lf 140204578889967) (lf 981902377450422358)) (node (node (lf 131403384938639) (lf 945863679390810134) (lf 131403384938639) (lf 131403384938639)) (lf 5973401673) (lf 3293509) (lf 7453151215494289850380)) (node (node (lf 8120639529) (lf 8781532969282489057306) (lf 8120639529) (lf 8120639529)) (lf 136904835899593) (lf 3383707) (lf 6051225688587089690638))))))
set_option maxRecDepth 524288 in
private def p24137 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72c095812d04c609f2639c141025931c60a0812a98df04bc09580f318db08140f74c6b8282046a634c2e518cf0e4c5be4221843e088209fc1c5027e2fea2fac1bf035d0886110827c8bc317842fa84ea827b05dc09e812a98cb0bd414f4c63836a12422edc5db055931860d5847098bf0b9419d829098bb076c0974c5b87120b4c2f3c3610bcd31661c982ad055e0be41b082d30b2e0e2262bc2bf053131565d6855498a705fc0954c51855a313e159828c989b0c2c1564c4b837630ea624c33d037e2e9a623c16d025d311615982f90559310e27684e298830b8c19a8298987f0cec2e64c3d837a30ee5cd81ae96eb2dd41674c13826205b40954c0984fe304a5e8c4b5176b16cc2ec849e8b47108c14085a28bef0acc156446789ce119c21d45e989360fdc27a846708b9179e17c8be68bcb0b9414845db85f20b3a2e9cbad064117462cb82d08b9b2ed419045a3820e168a2e2c1b30ad616422d4c2e50519169e1c982d287130e4c19240ab871202aa27cc1010b51095612a84f8812f040c04b456f82023022286c20b17a112ee28884ba8973144425c40d98202036206bc10101ad036e08080da89f7143427d4057820a015a25bc511096d02a608180a889d7143c275456b8ade15aa298c56f0a6115062d385408a5f169c29745238b4e148a2cfc5e50b3d16962fb85a48b7f17342e9452d8b9a14b22dec5db0b8916e62f485be8b5b179c2e845ab8bce16f21e9c5b907a50f462d683d08ae716ac1e8426f8ae609ba61cc27f000903b607f80ec81df03fc07740f181fe03c202cc10500b1301e1428c0697af09fc5eb41158416045214dc27f05350b7614182dc853309fc14c429f84fe0a7a197c285065d0cb6142832c855f0a0415742ad85020ab2198c28506610cce142833285b30a0c16c42e185060b82095c10902550b6e14182da85bf0a0c16f412d821204b2097c109025d04a608481288237041c08d411d820e047208cc1070231047e083811e8ae304ec13785710ab317942ac4c3789ce138a61ac05d006d0ac6140830b056130ce1b38391171f0b4c5b7c5970649172e1e98b6f0b95062e0b78a82830f061c13a818a8bff0b945c7444f883a113a2afc5ff0abd2fbe10d8419170d17762e685dc8bdb17342f64b83883e2e0a5cccb990361153e1e98bef0a9d30c62ed85ca985f107427b85ea985b0e5c5bd4c2b88420e5c16945eb89ae145e28b85ea9853085c5c34c27872a16da612c4170a792f1e26b8bc70649308e1b385b78b6e0c92610c1df170d113e27b844e8b9317a42e445bb85f20b4a29ec5bb07a50aee15a828c833310845be40ab81560aec0cc853c87e3112c1f8849c983f02b40464c1d840e02ba053c101045e02dc06b40978702025c0534c1b837a070447c4c19850a019c1aa83308aeb0bc401a41998aea161a02cc199063201625e2c3e91789305e14082bf053516be2fd854b8b5e152a60ac2bf0041304e1f383de98230a041ef4545870a0404100806f0a8a035a14ec3eb053930160818c04981f09bc05485710a73179429c4c0d820202d41e58bdb97b6036229dc5af0a75302e0328004981308dc06d4c0780ce0cba294c05d061d147e28f85288a9b17fc2a64c05815614dc06d4c03894230062b185d98bd217625ffc14117f52e9e1908ba7035d2ff6152828e97e72fcc1474bfb820e0fa408e4bf985222e365f981108b9f15dc14845b18b620f4a2c2c3d3171a0b3a2a2c0ab0a6f15142fb85368abb173c2c245218a42157202dc1050632016a2fac5f70be92fde1e98bbb0b612fd62c0851b02252fce2aa857f8b4e15fa5e4cbc90bc12fc6146857787a615dc5f7c5e70b612fb6034800497d7070408945a9878e16a25f4c26f097214742b84be785020ac22d4cbdb01b513e628684d107a213e42fe85a897cb0a141ba4be3833605a25f0c27f07620ecc14f42d585aa0c3a5efc46908992f7613f829c8bc70a04002451d8a3a178a5edc3d10a8a17dc2d545fd8bfe17f2299c5e90a6529d653a839314d914fe2ed853e97b3086c5654bd787c60a725eac409098d045608a8bd38482074a5e8c241034609f25e7c25b0445165e2c58596979b13fc258456d8bfe15b25e5c42307bd13f628684fc979317dc2a24bc78b2e176c2f545a387d20f7a2cdc5ff0b4514662cd84810a3217522e0c5e70b81145628a85c108752f160e7811e8b6716cc1e945838b4e160a2c5c5db0b152f0e2bb85e70ac12f060de81128aaf0ce45d5451b8a36155a5dfc2e305212ef614182f1053d2eee28a854f02252ee619c8bb786462ed61488bb396e6164a295c5e70a552ec61b08324975f06c45d38322975b169c2cd45b78b6e0f4a5d5c3d3064616de2db85998b9a16625bfc5b716fd2ea619281b3174f166c2d38568974b07845c3c3d3170e06ca06ac0d500f12e8e0338004974307840d94b9f8b6e0f4a5cecb911737044c5ccc561172f179c2a74b9597222e4e5c383d2972306f40d84b8f88362df25c6cb6f0b152e2e0df8b8987a606c45c3c5b70acf17342b34b8585c62df25bdcb7b05a52e0e1e982fd0b72163c1694b7596ea0a322c7c5a70b1d2e0617282d096ff105c1e94b7d85a22dee28b858a96f30b945bbc2d105222dd62c48b738bce15da5b8c05d00a500ae0ae82e901aa00aa28bc5170b6b16d41e94b6f8bb616d25b6c2ab0589) (q (ReplayFast.packedGroup 6 0xfac6cf4dcb820e372a167c41b059d33161ec8cc49bcb0e2c6f24dfd87ce0d745ee445d884611726b6c4271ad937ee13280f89bf309b428340fd84da03f26fbc215098d37d610a80ae978b041c5e24df3800a00740328df1842202ba6f7c29105c60b7c2f2881a9bdb0a0469d4deb801e002c1f587e49bd304440de81bb0fb9379e0cd81829bcb080425c4c0f87160804607471781661c5a28cc1bd0a320c82698c41d1a61378e1b883329b7b0c246de4de186120b82250c4f70941102e1f084bd081510361f084bd0819377e2e4844a96df2dbc1684be984020e2c5f44d5f879e357a2f0c5e10975377603f80ae9bb7019c6ecc14d025a30740104dd7884e0e9c6b683b90659296e1d98c4291930ab45f382b306c2369245fc8bf11920cec52d48bf86720cf445f407b820604041478d9900f537565f581c107a6374e21784809ba309040e84dcf80f202dc0d84dcd836a0cd40474dcb82ce19ea6e4c57d0b32370a6e3c33918ed37161ea848b041e124a6e1c33b064537061b88be69b7f105c2d84dbd884a0b8214ec27f053936ee0ae810e88bb13fc22e4db9842e06c26dbc417196d2f1e20e8bc69b6b0c1c0284b9b973606c26d9c1bb036136c606b80ed0a9a150a077c3cf04b203ba6d7c23709d536b61058203025905ae1ca832482cf059c13c816a9a13107c6844dab85020a0c229830c9b530a04141830e82bf057c0b0827c9b4f0ce46d2c32117660a3a6d1c17b009e09940974da1860e0b726cfc28105560a6c1dc829c88c72f9c2308463084635a26cec42506120b726cdc36906413666298858099d705041f28ceb023a31ac0968263040633e26cbc3eb0239365613680fa9b27081c0964d9188ca363e0d084709b1b0b9c1464d8b87220c8a6c4c53100f1361e0a8811a9b0b054408e4d83828235fa6c0c17f025d35fe08d8241023935f611c811e9af7131c2564d79874e0cca6bbc30105a535d613280fc9ae7097c07e446f834211ba6b8c4ff095535be22f8c61025535b61d382de859f0b941674d6b894e331a5eac21317a935a613384a90a0d359e1d983b9066108a621282f305b9089e0a581e70259076611382710451075e0ec827703ad359620c8b889ac7145c26a4c7d8ad606c25c6cb8d051d0fee1fd8c7d087d358619e8baa9abf096427d4d5d837e2e4a6adc5b30b7232826acc05d00391cee39d84330e7d355e02e80349aab036402c851f0a91340e1c88bb08af715ec17c8d029a670b946994bb18b6a162c5cf859917620b326a9c0d30a5601e26a8cbad05a62ec617c8bb117cd2f7e0ef81ae8b97172c5ef4d4f8262153e2a781109a9b0e4c1914d3783fe12ea68ccd191a6d1cb62b381ae822f1cfc08b872c9a97037401c4d4985ca0a342bf841b07a5351e19185930b322dcc5cf843105210fce1f9810e9a8b06d46a1c0dd00ca023a5e3c4f7178d350620d85849a7f0d9c2e94d3d88360b3a69dc10907bd2ed60f18bb49a7306f45c94bdb820208cc0148bda9a6f13dc24d4d3583820442699c577051534c62e5844e9a5f10741e94bf597ea0a32696c2b317e134ae0f7812c9a530b8c1464d23975a15fc6914d2799aa0a3a692c41d0a79348e19c828f063f335418f4d2185ce161268fc3351a3b15dc1474d1b87220c9224ec4b509ee127468cc5dd173d2e4e5c981ae9a2f0ad45f84d15829604b2689c1a108d934460c38189033a04b265bc469196e10fa687c3ab00d20cc2686c4b3093d342e0b68c5c9a130bf41674d07828633ac096811d0406341613181ee9a07162c1674d0185660aba24bc46907ee125c2244cc185ca3302677c1db0259054e1f2815319b233bc08d4c7d82b231f267fc00b153533f611c822299f7078c0d94bed850a2fb267cc241033609f267bc46d08190ff625a83fc891312242714cf586721202679c4b508f91ec617482e50f6133c619c88dc99df069c2364ced85fe0b3a5c0c393170133ae0a1812a99d30e4c2da83d30b162eb462d4ce78bce0e22672c36117cd070e0e1811c838b07145fd4ce38b1233865b985e499b70c2c66d4cdf91b601944e64cdd91ba01944e74cdb88e2118266cc3e502a60b042074cd7864233561598cd386c20aba668c2e3053d113616784370899297e52f800f1279333e553800f129d33361618bd6995f0b946574bc3978606c2665c39d066133260a68020998f08242614cc3998600d24bfc00f12fd331600081f3853e0ecc19841f183e609cc0f84cc3848e0592660c2d1071a0cc419a8290997f078c5c34cbd86a22f72659c2e5196532ee033834f066132d61f38cb48bd312d42f445db8566176a65cc21102ad32de2e085b0996b0d4414f4cb387a632c62bf8caf991a314617c8c5080bf017c0194cad96e60a32655c2fd0b0932a62cb8322994f05fc652c14d025530262118c089947139c21e4ca188d20fea0bbc177028e04aa64fc0e50195327619e83209937159c0d84c9983c6322264bc29f066a0c8a5bacbe7055e0be41598b74992b0af415642a985fa0aa2649c2c10559180628e860099230b041574c8f85c60cd414f4c8d85ca1612645c27f07c60f7a644c1bd035d321e1b08c85857e0aba641c01114113206273843a98ff017400f45a985ca0b3c17c82ad056616a263ec131023531ee0ed8131025931e60a0811898ef12d423f45d38ba60f4a63acbff0282) (ReplayFast.packedGroup 6 0x397c2168e0089fb12546b584a90e821d0c6f282590c0213f23edc7db1029104e033834f1c3d068615581a10825348e1ff8c91025a331c095826303de09ec2098c9288b739dc3ee81bb10bd104e155841308ae11b2201c1111bd239dc42f43ff86e20abc5f383ff080612bc255812b03d2116c2848e13062121ee088872d8e5a154a413c12d025e1004256826b0a1106860d084128fc313d425647db90461f240df87db103617942c0857d0ad616fc0d7848108fe076c27484b31cb6209a3edc7c9104606fc1ea8e13104e13a424085d50bae15fc2b58def03620ea410d87fe85a708a4738884705a60f54720887b1c3a1f8470742d385a60a1c3ed8d2307d9375628d856b1c4d348e1eb83d91816348c73c8e369a4739d42c98e0f11922dcc1828d23037a105c42e47db85a60a1c1f68e5d07aa39ec2c0857d0afe146c2df83d31baa38743ed4e7b87aa0a4469182e303820b7418287db1c1d39a62f282e50b0239a45fc4e798b0215f42b5859906460c841b082af080604b40ed8c8910ae0e4c4024e3785220a3c71b82b3055e0d847114e77837a07043e74e7586420d846484d2387aa0a4414782e305660b7c16e838d060a348c2aa85d5022211fc09884b30256344c2094e73801e1fca738c8431cdb003c3f44e6b9cca21c2734c56b19dd399600787f890db21b400787ee9cc3390442b43f58b262e5c5b985ad02220a3c1fa847e9cb713fc2564e4f87260b42723c217172138c62aa85691c4f33bc0884bbb88722eea711c1bd064214642c98b9716e6044c21c829099df04c467781ae85a70f641eb881d05a6206c7118c0b0ffe33861c9832319c2164a711c2d3103620743e48577883615dc62f42d3903a0b4c70787c587aa3874723473399220b040a6812b025a344c6b5841285a7383440c422984521ccc1698e4f1cca0d0c19a8e2685a71f1419a8e6b1c4620e4441887b1c16107c5cf83d31a8616642c7880f07260e24169801106c20be45f388709c470ce472d88329117208c19c881c8f8b39a47188e611c462e8c3e287db06861f8620b888a8fb7105c3ed47c58f8a39c43ee47c5866a0d0c3ed8b9f0ace1774736836106e21f7c3e281e50942384c3f04ba387b20f5c5d14e239c4638c2738c85f0ff239be0dd8e389cdb301c1978e5f17be1f3a711c0111c4539867308e309cd7222c19c88809c630f641eb883906720d0c71888329cd30f641eb882306720d0c40e8ba30f911cce3998e5c9c0b39ac41b486d9c8221b2399c7330452381420b884a9c0b0f541e9857f05220b8c439c39b05bd1cce1148e051cd221cc399800d1cd6392c20f87f09ca339441574e6b801a1fda399c0110e6539a61148e690fe61fdc20b8e0e9cd308a40068e049ccf391c7074bbf871a2efa723c4171041381670288331c8e383a726c3b107720b7a723c417106d08a61148e471c9a08a47238e611ccb0cd41a1800d1cbe387c3e24e6385ca0b32730ce4d1cb70ce47104e47866a20e419c83431066389e3e580671c3f039c04742298452391a702ce41106121ce72088768fdf39043f847339c4620ba114ce2707aa08a470e83d907ae21c419c834310de2e8c3e942299c4e39147028e6104520d84711830517cd08a673083d51c3e08a43998871060a0b8416e83a705c6223c20c85ce8e670c6c1ea88730e660c14170800d0832396a399c7ef07aa079473187331cca359c16f473380ce0ca40f88c1b0e65398e73183311ccb0e9c71a4e6380ce07c460d873090e70f542e782e305ba0c14711422990e60c141144e1f87aa387c1ea800d0642164c5b9829105c60b7418287ee9cc30f5470e882e9cbf019c3e2488587b20f5c446888506862e8c3ef4e5d9c82211272dc7f3074e1ff2725c3d30afe39447254e579cae206472cc3d51c39395e720881a9cab359c6b647eb801a1faa729c00d0fd139461b085d298d3106c6344e45902200343f24e059c4e38147238e511c9e0cd41a18e451c4600343f98371180e1f12722c82f106639143e54e518672393e41c8e4d801a1fe2723ce411c8d392e680828e97bf06f45ef4e49801a24ba723c831001a1fc2722c371180d32a665482d09c8706f40884e41883638fe17285ce9c73077c5c94dd39c7a10b4218c2910b0215f428d85bf1ba6044a216c431085a044c71c84809c7b2e7c29e85cf0b7e146c2408439022538ee218842d022633d471cc5bf0aa538de172885690fb106420d887c96f30e442108b789c130e442108baa9c0b381471388431c12211a71ac41910e938ce1b081db096612ba718cba30f95381671388291c0a38be19c884c977f2efc16f4e278022389a716c2f305bd38ae0d984d71c53076c27a84b09753086c1ca8ba89c4b06f47124e27801e1f9a712c21b072a2eba711c00d0fdd388600687f29c3f21bc70ec3051c370b7470cc3b305c1385e3eb8343110538561ec83d70009384e1798d6c9c0b003470287ee9c2310644284e0f87aa381a706c00f0fc92ede16e82e105c60e345db4e0b86720cec3ee4e09860a3702703cbab0b9e380e1c68e029c0b0c144644e0385c60b7a700c34303822e7c29e85cf0a5a146c1718beb80f22fac0698dff82b200e2226c41b0899172e20b85ca9a33107468c4c0f8206303a5f4c10317d1356e12d81ee991b105c6ad43c988363232055c103015509561e482549b3f))) (q (ReplayFast.packedGroup 6 0xb7c1df82c50e9a10bc215872b0e96069c238481f903e0fac4324a3f947e0fac5714bc198ba3122087c86f021e002c00787e90f0600444a28bc112ce06f40ae8c3d17ee076c20b8d8112c92f063c1857f07c20f9c72e8e5712b5043e4378555021e003c3c1896702ba2f02087c3d30aaa21bc1f0800f0f06258c0ae84170016043c4b287e90262314c72fc1351289397600789629caf0bb415d48f1837a06ec4784e3d8aaa38c40898e3b82ba1e623f1c00b0fc538de007891a9c6b0ce447840bd817a15042b44e2f983a006a6f0c00f12e121f615a806707aa38bc6f08343037e0a3c2c08b730ad6004400781af128a1fa4716887c9bc31f3420c841711ea37844774e2f856a16c45b9828f001e0d0c44b4de1874e3782716c1db1b010eb61d684e29c4f146c7114cd78686335a711c1bb0221385e00789589c27003c4b54e118832279a5acc4b309c612bc5ac4d6b871a30de61b84809acb06ec7184d2387d634aa601c05d00352fae02e8032979f05046294913882e244a437c2a1001621ba53dc0a300ed21be179886e90fb348c2d84875882e2b52114c339037a08a2439c339176d21c620b841914f521be73883d51ad5201e19c8e228aeb0f4c2da85b10afe16f45cb83f30519100e0a4812a85a7078c60140c38436359203fc3d51c260f5c1ec80c318160f5403f881910e2201c42a82d310c20bc416f83a110ea38d42ba407f80fe0bc443e407f818621f403f84028aeb086c5ca407f80fa01fc2ba80150531100e06183d505be21f41db83590aea00e404880611119030e1ea88730806017417980c28fa706ec5c940c385be030c01a440390e601a41ea8bcf080621c43e9886f17d60b4c1788860880721cc03483d508060bc4431c3a305bd100e43182d3179e214c43387d10fda0cf41b48d9b18922eb40ef8403105921ce1ea8e171c22206443887d305a62184178887317d621ba70bc3d51c270bcc6b54e1187aa21f4035887385e221ca431c09310c521f6169887c9c1b086c20c8b949c0315ac2f84d6b80ba35ac16f4df1883614f2677c2e319dd37a602e8de89973017465c8def809e03e413882751bd7059440e4cb980ba0c34162817f02f2356465c801e9bd335646f8801e9bcb07041a180771b3336641484d91815e006a6bac00f12c135ae1db80349a9f105c57843f387e610fa22ec3d509fe364422e4c8187aa0b7c26f82e3190134ae007895a9a47105c4b24cef85660a625f5c33d05be0e3419185930a562e5c0e08bea99af07046e94cab80ba2dc4028826901f132a619d8bb787aa2eda636c00f12652f3e16988171bd62062445c1a502c921f600787ec903b00cc1e080368e2f311416741a199260534095812d1ad606821ffc57f175a05de66b828e81270b4c049871707fe397440e828707da32441b083ff036a05dc2c9832110f92076150881d1116395c7334ba385820082446c24102c90b4e1698092910b074c121808a9107083c26342d38e2e0b4a413cdad04f90b4e169882690fb374c441486d872632a2413ce6b036a209c40c822910dd209e70681b51ba51fbe106808a8fcb13a426a473781ce022a38ec38d0bfd1c6608984410aa316f42a847179c2a10c603381d6845338f471d843082ef06d41ea8b9716e6044c148815905c60b7c1db8038812708a40bb80928827039c01c440388b615542b48cef080505de0bb841307fd0b4e1698e65067239ca1ffce2f108d0b4e438833910dd096642c833910bd05de14383ed05a61c640bb83ff0e2e116c12c414784ea09ec0a38d2a82ef1c6438b828707da116c0bb82598e6e22341a187de82ef1c7422d82d3066a05dc198839d04b105de705845b02ee221439bc71d0e6e1f6e20d884482ef0b4c38e845b066a0c3c12c81770e7b0e74196417780d20cac0bb87c50e7a353c096425990fa09623e7c1db17251f161ea84a909ca137c11f8bce82ef089c1ea8177085a13fc13e84ef09bd1c6638b828707da385438e845b05a6382c19a8719110a1f6c39b4741825e31b409547379726078c3f4471987aa1c6419683a71c2209665c981db04b2209a38ec85f06861f3a38cc32b1c591c5e41183430f910b4e7058e1681270b4c5d180928bbf096c2ef4715896a2ed2389c7150e2e1c4c05b871c8e2f02e438b47158e2a1cdc05a87188127397404982d304520a1c1f683ff0f8a1d043edce131c211f1641187c9102a1f943e28825037e1d0e0f18b928e8314f428d84030262348a049c2d31746024a39ec845083e212a38dc41705ca32aa049c22901260b4a388cbcf0446177e12e812e89fb06bc256c09b00ed10b61ea817d025e099c232431389fe137a078c1490259024e049886d07aa39341cd832c81270de404980f1062510060a6812c86270f546b3831305ba21b2078c28707da0fbc22187db08b603c412cc12d0262100408884ad172e13fc70885b081e3116c1ea81db1aea307425480f1064e0eec72684df1cc221f45c940f189521c6c3888743079e13f2049c28707da0fbc034832b0652089c07b80af085a37a422d873d0e361c4404988270e62384c04a87ee81270f2c24a8d6b09521d043a18de504b2177c2a6809301e137a61ea8def104215fc300c41707a510b614383ed044e02bc03480f706520cac1f784430fb6116c39e871b0e220f2c27e812d0e6204c404a8bf90ff2) (q (ReplayFast.packedGroup 6 0x43c7578d4f05ba0ce45788bbf87aa2efa757c2dd0672043c5db830918f3001c42142dd85ba0fa457f8eaf07d20f546d08eb298e731cc63c8eb583b606d45c94eb3800e2132758c06513c53abe1f48e8f821e2bca486c00710710b7608782dd06763a3c4868a5d1ca223245348ead86163aaa0bbc59d0b0205da486c2dd1d1e043c4868aeb1d4e15546b28e23026a2a12753c33b07fd1dc6625877117b53a3e6548e8f1d4e0c141838e51000e2082753ce8f091d2efe6df8bab16e62efa728c41714270cec7288a129d1f0cec08783d50376380c2b48d65035e077c5418e1d0c022a2a701c57f175a1f961488e0306450b763f28e8f05ba3a9c51d4eab800e206a753c28707de0fb47538ea9801a2a12753c0b1021e0f545758007108a3a9457e841708d236fc2da85c118623a9c098812b025a05b40ed844b17de2e1c5c984f51606085c0868ca309c13a9e20b8c8d087639461598e509d4b05fc6c0830b1bf60152751c00710610b763f282dd1d46123a750c3d51d413a8e1ea80071d4336844094e9f82623232247c10f14710b761438e8f07de0fb41ea848f1c3a0b74003800d1b4220a274ec3d51d350b761ea80071d36105c16e4e9b9b42212a247c10f091e3a660068a82891f02c408783d5000e210c2168af11a9e0b76707843b026204ac096816d03b6172c5c982f9021a0b741718db688770cd46df85c10b562e5c2348c8d07f2044414484b3036a123c21d442d82fe0c2421680f900a93a5e10d8af6891f139c2474e95882e0bb40ae8cb69d1f3a3c4864879800e21e2749c73307d93a3e74783d5000e3a441f08da110993a466d088489d1f043c405caf307c22bba3f2c7e5101638d2746c9b500ca23023eac0070fa9320664089ac9d170acc17c83f7089212cc27a84aa9903019445d480b90163a24745841708d236fc5bf85b50b561664618800d19020e34192836106d60abc5f382b305f232341fb85cb089204c4259816d09ea12ac09589d09903105c2da8c311b7e170423483d505c20b7c17c82e30b96112421d816d138213d40978c8103b6279c2668b869d1739644f04e89821e2762405c3a31015382e25782670a11202e405806507aa0b84489c307000e1f32407c10f11cd202e087806511cd1f9608783d50fca202c1f089131416001c6d0880e92270f8408783d500ca241470e89131c1e001c6d08e0a9017043c1ea8e891412001c6d0880a9d13043c1ea80651206001c6d087d89c330f547264da19b420c1c70c4e8788360b942e842098412131a59fc9ef00d22cfa087c00f021e25624b8c97100ce2262742c8fd07c2240273fc9f107c227ba73ecad307c22b5a485cb3500d227b2087c10f1cfa0fac636442b927a01a448b410f801e242c08783e312b5043e0078e7f085630dc0de810f12be3a1c63dc41b18bb14f45c9851b18f530de62e8960979b253c0338894885730dc73f81bd001e043c4af841b072610ac1e98b9316f62eb40ed82fd07120d841b3896b12ca2f344b44c379cfa0f8c007810f1d0a257c61b8e87883625144b181351c4f389c29e4c37821e003c73f81bd1d0a257c20d833d1aca2eb4191838d07220f544b58b8b173e085c2df8c369d0b003c741c89700ca246a740c89500ca246273fc00f1cfa0f9c4b34e7d801e242c4ad4b6590720f9c4164a1596ca01a450a4e7b9cf6019c03289c89cf7235c03488aa91db23b403289de9cf3105c57e4e77882e2ad271ac8e900ca276a2d0c05d1b2115762ae85a09a3b24ec1f2898c9433286449583e9122d28660348e3494270cec68e41738abe05ca487ca1900d2019448747e5942601943f24cb9997232aa71ec99700d2249a491c98b00d2248a039c101020601ca44ece3d00ce2272508c89b00ce262a459c8b300ce019450848b3921201a44594e7587260f4c5bd8bad054f0a9c1c44e73913601944914e679126019c49e48c5918a019c5374e5d918a01944dc4e3d912202c4034889c868f167c1a34d4d91da019c582490b92160f9473382e50836345c72e490b9cce0b9420d8d4d1a2e0044007890b126625141a181bf1cd1353671e8e6705ca106c0078c5d16fa0e4c6ba45d18726174419c8d4c9b330bb406acd9901a9148e291855498f731ec7114e719182019c53248d5801a235250cc8b500ce2862735c3391c81399e0878e65801e257a730c41b05ca345a71ece3d1c6d284e50b83e11425395e0ef8a849c7b0194034810f001e35d44af8577112d243657d83e115fd242e007887d92ce0f844b147e5921a0f8448542bb87d20f9c4d8410f8576003c08787e48577385c71e800b001e0fa41f282bb12c621f44b34e3d821e31b271ac93d07d2266a5a7ce3514e60fac5a74e3587d20f9c52b4d23947a0f94582410f801e043c4ac4c5d80ce225a44ec89d00ca249215dc00f0576258261ec1af03be2a1a5efc1bd0ad22f7c71e4a0180ce21be03289dc8fcb256c3a6c3eb1265139627f84e48e9726f41f58a0085770aec70b45cf8a561582217c2ed0b9d0aee15d83e307c20f94087886f0f1e290c51b82ed10e60ce4148800b0afe204c1e98309082e2902215c3950436106428b87e485770aec691810f18d90aee087842f1cba003c49983e907aa259c19c8e4d056a0a1c15083d505da0aec2be857f0b320f4c21583228e570cec71a442f801e21bc3c1442b871a) (ReplayFast.packedGroup 6 0x2a1c48487d704b200ac51e841b05ca348c5688007108e04f419f8b06827b0f941ea813d02fe336a19fccb702b231ca06ac1bf02821f3c096407f988a3282015c00d000e0fcc033833f016201fc0158733100a07041a180d508e6042c143883f14fe1e74093812d029a0fb206ac2e701a920161f9806700fe238a3b9ccb111a11cce003873300fe00ac2398287159e042c1ea8b2f1c3a3a4a399c07f1d5d0b3e67182ce87e7003412c807f021e2cb4015847302160a1c1f681a11531026620f853c80ff003403f4093868623aa03fc02b100a01a403388b3000e01fc085828708e60fb40de809905ca106c6588e3117be1dcc049409988e601fc003873302160a1c1f681bd150a23a471883430a5e02641f9473382160a1c1f683d5187e387439988289167001c03f8473037a3664085828707da22cc38b8cb89b3338c44e04cb98342271a459c3ed07aa30fc70e87331001201612c802b037a32e403f88050e2e22ca65cce31150d22ce12c8af8900b00ac00388b300fd1dce1608de8812706f4239810b0f960d0c6cc80930ee501fe0068007037a11cc0858259021e20145768a8300ce38c4473857f068617946cc8aeb00fe1e82402c10f100a276204cc5530ace0262093c05d1b4627b40938e2e93db0174598402b801a39dc4f6800700560cfc0588cb905ca106c65885c7107e29fc7528ad508d210fc0ac815d1bae1e7265cccb900562b3a73bc02b1cf932e64f68007005630fc41f49ed80563aba3e6c7cd187e23a2015c00d067e27b4015800700ce32e446781bb105230fc54282e5083632c42aa811302b205743cc8dd780ba207265cc0b11972375c73b8ea511023a1620d8e789cff0e741a6832c9cef32e46eb88591089375e1ea8e1d10123a7265cccb900ce3af44744cb980ce30fc3e64c7b883639da62ec2e51961202e1f081a08a470dc46eb402b93da019c19f8c5d000e0b1c058810b050e043c40583ef101e210c0dd8cb90f42057401585230225317603380070162043c407884315d62a0c2168d4f110128060068a9893db1f5c484890b883632ca484c7d704b2001c57c88b384b230fc42347d784b239fa19fc00d0fad0ade15b833f051d1f5e3eb89c104b221de0348a868faf1f5c43b88b300ce22b442c89d491670964500806a910306ec62e48778fae01a4032825911d62b4442cc1bb18f51c5e172857f0b1e1c5c146480584b23a123ebc7d7021e201403489c5138e203661f80071001201612c810f15622a9c61f800710651f5e3eb8e89000e2012404c1bb1211201640489ed187e2012404c2591012276c0dd83d5187e3874484880c901322cc61f880900ce1f1a3ebc06904b20f540038e850fae21dc4858da110b121de1ea81bb10ee368475d8e7918b921de0dd83d510ee38744408909882e31723ebc06500d2242461f87d69d0b01a473fc10f15d9383e4d58065117137ce4ea806511c53566414830b1515339e4f180650e5527ae1c9841f13d502f605e81b2976f3a9c6b24b3b9be6007a598c0f9009d27ae4688bad19ce2dea468c41f07a50c7e1ca8baa85bb06fc04cc077013206ba12cc25906760c7c16e841b11a2232475c8e7885bb09642bb82dc9207003453f43f3838234d403b813101462e8a16ec2dd063e09640878a1316550c7e12c833b063e105c5db800707e60c1474e43f3821e210c1848d4e863f096419d8e0e84b30b7412c831f08362b3a18fc9eb07e60b741f4825916622344032831f12062b3a598c3f305ba0fa419c8ad693e30abc7458be6863f2cec18f89f084b3234416e82591cb221d212cc8d1187e0fcc1f482dd06360f540038259166216c218fc2e50726393c2c4858d16e61664145c31f0515319e20d88e8987f0f546d04b318ba62eac5b98361071a0abc16f82b305c60a2a481c3390ba30b942bd43f385ba0fcc48182e5083622f40328c67135d0fce481841b05ca0b742e8800713d601945988e4f0b122dcc1f9828d02b20574159879d107e356402e807d00652cc616e89d493d70b7447143f396e60a342e08b9707e5241648289ea902b001c40a490391a2240c16e8ace965f0f546d0882a92070b741ea8da11d81234616e8eae9163105c21d8e0e90e7105c477485f801a23422e8c2dd10be106c172887300ca22c448185d11cf9240e61f8e7e9163043c59789eb0ba22cc2439c85f05ca106c16e8873187e3a12439c10f120a240c2e888b090bf0b7475782dd050e3afc1f6885f001a2a5c0d0c1a11921217e16e885f10e60c1c760c007107d217e1ea80071b42217a75fc3d507c22cdc0038da110b5244e48988e89d5f043c5664c51801a2a5a597c10f07c22cba482c06511f10b7616e857705ba0b9420d8eaf120a3abc16e8ebf00ca0b940038803001a270475d8c5113c13afe16e8eaf1d7b0b9400387cd001a233c75d88ef18a336fc1e48b7318a13aee185817f18a6014c00b82ac9d5f0b74634810f195b239c03289d8920b0e4c5d84903920a0f844814c3f867215ee2f2857b11912efe7278c590b120acc65644fd987e0a442c085310ad613f216ecbbf1d7639e45df82dd06723aec7578afd1a4f36fc2e98b731a4d3aee5df82dd06723abc4648eb986163ade00388449d5f043c5754bbf9d5e39641ea8bbf082e3ada5dfceaf07aa396416e8339177e3ade0038e9a9d6712d41b58bb49d5f)))) (q (q (ReplayFast.packedGroup 6 0xc0158189023226545ba842512ca2ddc5ba84250bb62c5a5bbc001000600ac1b883df055e2f9c15982d71a3e0cb20c4c02b000600040c48995882a0f7a0c4c1891966265253ccd2d055d265603489da831304640158003000226540c483df082a20962d88b7313e2257a0c4cb75082a06240f185b117de2dcc4f88b0308462bf20c4c189001a29e45188ebb000e20925bac02b000600041ef49cf8832106c581499985ca2dd24cac1190056000c000837107be2f9c20a89091332263c2118459132a12c40ed8bee93330004015800307be10544848371133200344e780010056000c1ef8415165f050454bc11d1d6a04b24e7cab505623a8a4ccc00d14d2289c75d8eaa92130b9448448b384362e92225c4e713310fe60068a8e823304641fc843d92b2105c2348dbf0b5616d4618886f0002000c015892315b2001c0068469082e2b6c53f883f09ee0c1c22582ad02da0acc74f812a87f304646df8b73027e36fc5b9802b13e2049e4b7800710ae003454b8c6b1b06049c5f18c70827f27c45254119882e11a46df85ab0b6a30c443780690056000c00088b31246286409f8b2f123611a46df802b027e2cbc20b853d0ad617042d5844300d2078c2fa8b93036a047c08e8159026210f4646800d07f2139c15984b3055a12341838119139d2cbe00080030056248c20b85b5186214f42b585db082e25ac10d8bef09ee2e840ed844b188e25122edc0010056000c1ef89230b66176429e856b19f6078c10d85f51726176c58e81b506c20ca46868490827f105c2348dbf0b5616d4618886f00d2279400080031246105c2348dbf0b5616d4618886f07de25a458f80070436030c4278c21171606d41838a8f16362f9c09f8329098a124250cc53d0ad601a452289ad134a33ec49949a58436291a491c42707bd22ce6df8b73134a22cc20b853d0ad636fc2e085ab16e611a401589f112be078c2fa8b9315fe06d408f811d02b204c449148b388d236fc20b85b5186216ac43788b293e30b941468c45079122ce03489e503132c040c488b2934b105c4474999836a124a49fc21b185d223e6578a3a90df0dc44f845db884e2f9c18382d7065a0d3444780071351171e43788ea8b8711a40e78bc5023a0564098843f0b86171c2dc858f0bb63282491c3f9087a12cc273848c916700ac4b48b1b001a2a3c09f88b2921301b4058811716e922ce6358c71033631d208bc37100d500ae08b802b1163043c4ae4117822e00ac4ac487d8836284a3b9ce5112c914de20d83ad85ca1dca100c92b00ca228a08bc02b022e080474142599126019448b4201840206ec12c81770a36388c19d853100ee028c01583ad02622e8c4b143ad840209640bb851b1c462edc0158e5e84b3045c015891b00d22582100c5370676174412c8537037e3a9c2ea8cf509d205dc2b585f50362085c19d84e703b6232418d806d022e00ac1ea806b040234741828e51075908060df8cf509d20cec23f84b309ce0f541008dc7075a0c144ca8e5b13250eb64c783ad1349096629b833b10fa00ac12c85d18836174243ece510a6d09661ea825907d2264472c89a284b3096449d4537822e00ac21583e51c7a28641a18201056e39647208922856f24a40348998840306fc1a184171b7e2e2c2958b730b5a01e403b82b7052211fc117820105da02a429b80d88ff7106c291c2e5177d123e1b882ae831306fc1a1841b05ca06242f28b770b0202dc6c441179216045a16ec0091289045e459811705ba0fa472c802b12ca259c19c852285bb2424114802b07aa38744b2890905ba251443e841707aa0a1c1f7852307da10ec098812b02da172c17c8e1a85bb30fc015848f026a22c43fd4117822e00ac61b411791660b7465481771d4e386418285310ad61754597893f07d20f942358bb3067606fc67a81b100f202dc6e1859316e60a4421c8433022d2ece7288b14965f05dc2b5851b0a620cec0dd8113036201e405b8d46927f32a41828e5114810b7645982dd127e39641f283e9005625944a2896712c6105c39981bf05f22e4c68585ca927f00ac1ea8e1d1212259420b888112890b76459802b127e0fa472c8c3f12ca259c20b81bf1aba030c16e493f916630fc01583d51c3a24240dd8965082e030c5c982dd8012078416e8846921300ac49948b38056257a2bac2ed02ba15d2407c32517660a32247c80f07c2123a407c0090fe91fee015848e8a47105c6934177867605da247c0090ff10b7661f87fb0a461ff212cce1d127d00ae0878259101e123c1f4802b15da2bcc03388e705ba2b32247c80f091d00ae006802a901f0034485802a8faf05bc2e547cd97ce0be41e4442d855e2f54257412780d2019c0a0812702590b761a185e50b0214c416e4189868606fc5e185e48233019c0a08c71025a098c0c4827904f6066c0ea8118805700ac003813d067f2a1461f8828827b043c541402b867e019c216802b000e1f343eb813d107e30fc567413d901e211409e8e7901a9203e1f283d51c3a1ccc74d8e9105f2105c2e58d0b1ab91f5e1f48aff187e2132015c42d0056001c7508a3a885b043c566833f0fae123c21683e91d1e0d0c40284171b7e14f429582dd8ad60b72402c10f15e110b6034810f15d610b463c47d7867e019c407448f8056123a3e7c1a107d91cce1ea8e1a87e72344583433f84b2) (q (ReplayFast.packedGroup 6 0x2dcc2e0859905160cd420d886f151914de66f857b067233742d1853700ca340c47045379a06274a291c02b185e2a1212cc87d1196394447e8ab506163a8a09fc119027e096408c833b0ba224ec09fc13f0fe2148c29b8e0f056e3aec00388fe8a6f04643fd8a3a8a4704fc08c833b0ba229a475688fc827f148c09f85371d1923fe3ff80650f91235662f83911b91148e20b81190a4628ea3f8c1190fe2003446a802b10bf000c000885f12c923f619d88c891ab235446dc0090fd1235620b8307055a2f9c1598361173e16c42cc8b73064a0e34463cd2905b523161c682e305b51fc600688c502321fc474148a19142019449447f18aee0cec72888c9131e0c2c00487f0918b003408c88bd8ff6257a437c1cf178a056422084e709251fce1ad849284b324ec20d8258856f231c03289ba84b30b945d8839304b104fe7288119856e04fc08c87f310de00ac228486f805622f23f9c2b7027e04640158a6f1452324c160814d087a04ac22b840e887b0b040a6812b1a26103a15bc2b710dd10ae1cb82d0856f00ac08c813f087a0adc46a8e3d085623fc4a742b7918a10f409f811911aa0adc71e8009102a1fca46ac13f1399231621e813f023224f42218153132d10f609f8119087a231400688d5005623fc55e8007102a20ca46ac02b001a22f2462c119027e10f4221802b001a054c45ecc2f157521e617983a305b510f609f811914de01b40068a290582376209fc13f186e00ac09f806900ce046421e88a9121e23fc657443d805621e441288c5027e054c00080030056248c03388bd119a226c21e88b8918b04fc08c88c500ce00ac0068c2f11b121e6015813f00ce046443c8e67113e1146228815290f321e409f806700d2046446a88db11fa00ac228c0030002114247ec007001a1f2475288b891b7054c46348d59222001c00687d91d4a236243cc443027e019c08c8879117a054c47e4879827e019c6338cb310f200ac09f80671ce223fc46a4879805604fc0338c67023223140068b2f11b104fe09f85db882a2dd209fc02b027e176c412c0030002217a2edc1190bb62c3c0a98a408e8f0c1c224c007109504fe2248069123600ac2ed8449000600043a3813f08a2112403489ac827f00ac03489bb11fe04fa3a3c02b0232112403489b9001a30bc4e544498e8e176c08c802b00060004412887908a2112243cc153149d20966598b368e8f2094015800300021d1c224815308a30f7c649845119b120561858c928e8f176c03481190056000c0008815089221e40f188db03b2003461781f115662b244cc839704360cac3a348db87be108c587487980d22dac003800d11123a94563481586e224245f38b67061621e22edc8db0bb6110c034811912e2110c08c8815132a054c21549958002000c015892300d22ddc50c800d132a078c5c981b5023a050c4e0499591fe274240ac06913bd176e46d81190bb6110c40a815315a520565268815111f0c1c6494815902a24d22edc001000600ac46d892302322ddc4ca8a190bb6223c4b5821b11fe2e944a2488f888623fc44745db8bb600ac0068a8f02862a5a4cac9630bb62c424b8c9af02a62cfa48ac2e506e229e246dc119089232cc46d48ff82862f8a46fcdad19f1236e221815315f5226e0ef8bee911f223c0a989a0911f00340a98ac6889316c45b9888e887b0b046ed4119887a105c08c8c6b0232311c21e4119887a105c20c81190056000c000806718ce248c0938914887b046421e84491136232e0158c2e91372a1c437c00d186d1f565008970889328f421ec11900561f5444d8449024e10f403388ee887b10f40158b2e889332c4033802b0006000422488db10bf10941ef44498056019c000800312462efc2da8c310b6216ac234886f08922f3444c88b3114911262d885ab0b6a30c4234886f0056019c000800312462efc42f8131191a0acc15682f9089213dc00688de90bf00ac08e81b50186217a44dc06900ce000c0008e67117a22a409388c708d236fc49185b50b562334618821b10de32fc46547d5823226545d08069195223fc75280671966226c0338cb30fa923fe033802b165e23fa654c5b5186216c42d5802b08d221bc0a0811d025a04ac6d68d049743019c015800300022e841728ca919632274657c00d1cf532a62c28b7d05f20e5c5df8bcb0b6217042d588db08d231d62fb83fa98e7098428548db9142003446d4bbf91c200344534ba191aa226a4cac11900ce22ea08cc119132a2efc5d04c6b824e2c1a5d0cba1023200ac6178a3c976736b41318cf89743265409385b10b562dcc4ca8ba1023200ac5d98abd129e001c4198307055a0acc146828f05c60cd41a182db18d62afa5d9cbb30b6216ac5b9802b060e0ab4159828d051e0b8c19a834305b6003415b899b18d711a41fb84b3076a122a623c41b15f1118e185817f08c636020e5c1cb023d30be0a08be3823a046c6bf812d025636b40cd816904c6057a5efc4930916083c2624bbf824e105c5834bb3801238824f8c00d1451262e006898a932b00ac0018001132a04642d88b7313e22be25d0c119139b02c4036806a83130034545413f801a2732093c4251c3904660c48119024e2dd42128ad4824f00ac0018001132a062401585b116e627c4093813e831304640c48ba10002000c015806907be10944f04ba18002) (ReplayFast.packedGroup 6 0xf7c159828f051a0cd41a182e305da0b941968a170f120edc1da8039092637146e8428b85162b44182c119002e0a2c1678127060a2c1c20b874712c10c1608c801703763754167812705163094583428b859e0a2c00b88fd060a17c2145c01702ee15ac28d853111fa0c1419d811903760a2c0d7811300f205640ae80d307e613f40ef82e300721e621f9c773002d0b3e16783f315a1171e1dd848c87e70b3c1f98017023206ec2e3879b142a105c2fb8e39156117de20b85f68f370b3c3cd83f28e5b1cb4711479b8836005c08c879b0e8f1d1c29e479b883617de08c8881002d171e1678af9059e0fcc00382e5002e04642fb85c70e8f06ec2b58c3c8bef0b9408c8017037637542e3c581108e0a3418585f6859f0fcc00b88fd05f2171c167830b0e8e15dc00b47479ca22ce22f8c87514250b3e19d82cf000e215a2e3c017067604640dd828b09fa0b8c17682e502ee06ec298851b0ad601e408981af01a605640ef80390f350fce1f989608a2f375429e43f3802e15dc4af428b82322edc00bc0170516019c471432b85660cac463428b802e0fcc3ea8b750a2e0a2c63483f3002e31440038427082a2b6c41f830719ca309a28bc01712b1128620a83d287e70fcc0158dec87e7005c568828b002e31a4567842715b625641ca80b11d820c1c4078cab05da1e72145cdf3002f00ac0018001002e0f7a086ccd50941005e20a828b021a145c00b81e308a20fcc0338cb311d2109c5f788f487e70a2c28b801703c604342288415150e0fcc57c842717de2c3228bc00d0515005e20a828b002e019c479837117ce26644894017821a1144058841505162a1c1f98af9084e2c345f7800703b6005c42343f3821a1144058828b18ba001c4238ea507e511462e3806700d222b2166c30717cd0a2e0868c3682a7267403388a4821b2dd40a9810d0516078c1b58ba90232201c166842708a22c72166c11902a6043414581e3059a0dac403845115fd0a2e015800300020f7c08681530a2e0a2c2f8842712d517c645e81528a2f054c3fd802b000600041ef8965084a257a228c36b005610542288b93176a0cd43904153800200ac00183df021a105428b8425084e3a0c43e815304b1145e28b8e34887b001c41d410d821a2dd21fdc83d000e255a086c3fb021a10ec1668b01084e2c7c44d8968821b0fec08c843b0e8e10942138a8f163e17c44b481bd163604344648307000e213a086cb17023200ac086843d16211d1e1fd843b059a2c0221dc9e500ca23ca1fdc3fb0876114620a8e4a8877046420a8747059a00ac19a8339114e109c42f843b115611444b3889b16391146213842508a110ee006843b12cd22ae589889b12c510ee09a843a90bf109c212885f11362c62453c00d12bd1d1e0068e828b8724bc03288a68a2f105465943fb87f6145c1668a85128a1d1c46483070b851d1e1668a85084a109c0588415023200ac19a8339151a114454480070aea20a43cc83071955145e28b82cd1192231446c8afd0e8e25922f8c21b072a105408c8dd5036216742c085f10ac205ac26a8b9706c2044c1578439189d145e28b844306720cd41668415005622ac21488e108a2259c29e8b1d043602c42b5800711fe06ca470c51708860b3419c88ab085202c44708967163a2fbc00388ff83b6005c42648e1859a0ce44558335082a0464015810d11c22c4a455c335023200ac2138aff021a22ac57d48e1872a086c06181b50926139c6b1451786720cd416684150056236457e842716320e5410d8517162a13542738493036a030a28bc4150a2d236605884250fe33a942c4ceb712bd0b361c982cc87f716241fd8e35084a09643f888c5882a349a3f8c42504b2109c08c802b066a0ce4673810d11da11463f884bd09160ed4228410d866a105401584691b7e10ec29e85c11baa06d40868ca3092516261fd8e4106720b341c885890232339c46282e5082a32dc04c843b021a3752462c339066a00ac673887d11da22ae25e84ed091516262c4825984b223ba2c4c42310f90b361728415101e0be416685890b1a2dcc2cc828d19aa0c92407c2ad17ce0acc1b0880e90fb23d403289e68fe31fc425e82ab1c1612aa3f8c4bd081610440d5846c8e4312cc63145d183c62fba145c395127d054e1b581e3027f2e7c2ee84a0802f04bc096830702f60ab407c80171b69046609f84170232284c145413f827e054c0938a408517054c14585239026001c499428b8232054c09f828b060e368420a842717ce0d846138a46851732040a9c02b02321fc409f852311962094058828b02a6174453f8829151211a44a280eb08d603dc43781d91522086c390486f8056000c00089228ba300ac3f8813f1196209454545c3800e20a2145c02b1196209418382ad1b4210541608a8b151236fc23485ab0b822e7c2cc828a8a47148c47e8305060e232c72885a3906e14de00389508a47232c1fd4451877e0b6a1fdc8cf00ca2702145c2ad17ce0acc1b083fb118a0c9212cc06513c104fe09f88cb02321fc409f828b04b211442bb8e8088a304643f8813f0ff60a2e0158c2f129a096601582590a4630bc015828b08a20b9420d853705ca106c015857b067233742d1806511b211a46df83c90b56170417c8c748b47106c45585c313950a2e172841b063600ac05883931d0e2e0403585890b1a))) (q (ReplayFast.packedGroup 6 0x2a0a061c109151a29fc0838a2307b20abc1b080c3150e0fd43f2ca810d7b2f741dc829a81870fbc0848a8d14fe0dc40f880c3151e12d426086bc87eb06f419c83f506411dbe1728a848ea304245468001073a2a441da839b1ace13a454282e50dd505be572816f15011a5e34b8671086a1a6a049c33901251d2e0ae8112839f073c5fd45db8506248a15dc2bb0e95170e1f0893c8aaf106c660428b841a074a09bc00f0516155c09b4585876a1382231c46318c2314a2abc557050215c603d856d821200122abc7fb1d5104de14581368a6b0fa4617428b85163a64006807b000e20a46d083dd0bc51046160841089fb108454844ad9476073c47444a1867206f423f83211c6606ba24fc0070897003441444258212178a1c7c10906c70a0c002428b82120a0c03d8004843b0d9c0fcc41f05fa0f4c2e9858305520a242c2407b8056000c000807b17960f7c0fc8363043a0a2c1c7833b082a244a1c7ce730e362282094c16d02510d8e0fc828b00f62dd4213895f082a39d2152c41f1ce90a2e00b895d03f3003c00b81f9043a0a2c595857712090a2e2ed82a5043a0a2c006801706c615dc4658a5c86c715dc552428b854a0cec0dd828a854b005c0fc8cac843b21bc03d41f9801e01ec5ba8427002e04de6348aea8137300424f407b81360e3c015807b1286112c617895680f7112c212809b071e25e42e181bb002e262419d84a106c60a9403d828f171a160409b85310a3615ac03b8079022606c40d780a90466093c29a856d043901ee0dd82a5051e01ec5c685810a62146c2b5807700f2044c0d881af03f208cc0ca824f0ede15c2250c42501360e3c2e1897906760c842c9852b172e2dcc14782b30fc9112e04d838f002e23621c7c09b071e005c0078b32871f003c04d8017071e298c00688cb155d0e3e00b809b084a283c0328907067606ec1458415002e026c2128a0f00ca241c19d81bb0516003455789111c063592145c5b10ba62e4c29584ac80eb040403a409b81360a2c20a84a10676244a03ac10300e9026e04d8365802e2572145c28b0136128419d8e0912bd0a2e25084190515026e250833b01360da41c783648137112c1b284a101360cec1b4838f882a174a04dc09b0aad02960f4817b025d026e2508425001a0cec0dd84fd05c6005c17582ed150635942978bad00ee01e46e18321014a026c069838f18962f6c0ac80390ea10d96007836508951f960dd8e2300ee04c43b8c0a300410d9600784a1084a00341b28557801a005c0158a83185e005c51c43658676005c0dd84fd0fca37546b2859d0b02155c2978dc306420a3c03c807707220e3c1b2831701361dc23f2c017150512862128e83001e005c6568425884a25ac00784a08aaf16042ce87e48943109400b8af6884b109449c8958884b1064212802b094113561b38bc68943086c1ca84d4884b0e542ab84a1084924e60078424894312844b3492f801e25122dbc00f00222512250c39506d216da212c4250897005c5664425927e005c497893909420e5400b802b000600041ef8419084a112c57544a18942005c015886d985e28e2225cb8105ca1634225886c9273005c4978419002e24e249fc017159a005c4848017125e24fc1ca801700562bcc26ac4d51755112e19a844a927f0e542ab44a18942005c579493992722a0a49ec4bd091524e6610895c89ab0cd45cf844b8ace17b40d8844b09a9206640c8007127124be10d8acc92530e4c58149138b62174c5b98bfc92232bdc2108aea92132bdc20e8af091ff003c50648fd872a2d7a470c421173d2366008898891930e4c2ce859118b5231e20f8ad4918b10844b544d79c02135a45ec4210a7922ae20f8b068a1709b428548a7883e2592452c0071079226e726849290eb001c409413f883a04fa42fc0071091215e0dd8dd4904b375404c4177837606bc2b581768ab3156409d480f8a6205da2e7c5cf035d1fc62e780768fab2be42108b0c8f372c0c20e8afc8bef163c6a845a9837a145a250c3391c4911261c98ab887e7259420f895e86570694446428b8676381a00bc02b07e60a2c412801710ea0f4c2bf8959000e20fc18382ad06562f9a167c44912c90a2e167828a87e7005c4858ace860b20fc08cc00712b1030e4a281e3151d005e08c828b002e06ec015800300020c14093892307e612842b380c316fe2c621f9c001000600ac18289230232049c145801703763754061853d082e2c62182c02b060a1d1c742853d00560c143a38e8507e6046400b81bb0ad606bc6598e5712bd0c161f981190516005c0dd84a10ad60c14754895e894306c40d7821b12d6077c54843f38232005c0dd8dd50faa046414580170376375418280b10fe10c1620d85810b2216a2167c9cd002d0a2e145806913aa00ac16783050002000c491806907e6005c08c84a11c2214f2250c4a112350fce08c801703760b3c015800300020c146ea8069124620944f38d2513c10b3e167806913aa1e6c08c8017059e01a401585f707e6128440787470fa9203e0dd89e513b6279c0f18421172512860dd856b035e077c4e043f3802e0b3c015800300020fcc1ef857f09411e6e00b8119037637543cd87d59d0a14f23cdc5f7059e01a47528773800e200a3a3c00300022f2a2fbc2cf0be301a448d43f380d201b408c810b0056000c0008371055e) (q (ReplayFast.packedGroup 6 0x352c3cc4083843e030c0848a7f07b20b2c1598083053e2a0404b81b5090a120c37286eb051a04545e144838212087c1ec8083053e2a041ee876e836f039c1e240978212020c10f83d9053e2a041ee82df150a030c24982e5021200040418331150e087c1ec829f15020f7416f8a850dbe1b9419d8393119e1b5c4e0408382120f7410f82df150a030c2398a7f020e288c19a8483090e126437286eb0d4604540dd81b703721b04467835d06aa2a0454385cd07220e4c27589c10bf217ec29c854b01ae18fc04180c10c42025c32b44998186121c241810907ba087c16f8a850932233c28cc35d09370b945404499821229fc0838a2303761aac358811503622eec2b042cb82120f7410f82df150a0f6414d8a8105962a1c172849885970b2c1b08109043e0f6414d8a8109660f7416f8a85018629fc28c8a8f0d520e441c98a9113821b4c19083350676233c24d82e50dad126e24984df09c606d427a8217093630040d846d7818604240838a23090a350c3cc815d1b951b4e08483dd043e0b7c54285990af91aa6084821f07b20a6c540857587ba0b7c54282e50dc9146608482cb06c2087c1ec829b15020f7416f8a85018612f45448519064a1b6c5d682b511a22a0c156828b1ab1146608480c3097a2a2416584a3020e288c10f83d905362a041ee82df150a0e441c98a911382137c2418485083615dc2ba88cf1a861e62165c109043e0f6414d8a8107ba0b7c54280c300020ccc1578a871506146454784bd15120ad436d86d70da60c7416589128a330d9c37f86d70dc20a2416585d289a70e4421084d2843f0424000821f06662a1c061847307b20f041dc83bf0ff6124c54085190d521be43238707067608dc46781cd05ee008c06d854b0bf613ac26487710d8e1f960ec822504be032a3b8c10914fe000410b821b0ea3033c4e046a982121464542821f07720f6406183bf092606d453f800106662a1c1ee83911522310c10b85978362159c2bec41b173d14661dc81090002087c1998a87020e288c17987e4843f0b8c061810914fe041c511800107b20f041dc8d67077e124c0da821f150a0bcc3cc816702ba044c34186890aa6045464d421f87b2030c2458493036a042453f8a8706c20f7410f8217036215a45d6832507222a4426f84a189460dda10fc109018600041ee8c43019e2a444e08421043d1266061810914fe041c51180010662306419a8351119e2a040dd829117f2160409885310ee201da193c8290517001c4a2421f8712165c72740c3821229fc0838a2300020f641ee8a8d09320d841938a8109422a1c061829f0766146419e88cf0afa2e442b48bad064a0bbc542839107122a444e083bf09c6087c1e0808b0516023a2bec519021212641938a8107b2030c14f83b314fe041c5118a8d037a0f7410b857d0d560efc38384e308ea2a4438284cd041e1c2425184c28afb04241938a8107b2030c14f83bf02120c9c54083d901860a7c1d9821709422a1c1ee84e315220e441778a84822b085c08483dd09ce045228cc10909320c9c54083d901860a7c1d98a7f09422a1c1b08a8d020e288c1ee83210a321be42ce84e70ad62e4410b8115899e138c54840c3821212845438327150212641b080c3066a0a4c19081150b2512860848327150200041ec834b03e50c9e061849906c20acc0848a8d14fe00046d38a87064e0cd4198839d15220ed41cf89c103b2086c27486ce864f04240838a2314fe2a3406182b309320d846d38a87037a0a3c2c0857d0a3615ac2df811309021aa45c88499064e139c0848a7f020e288c54681bd07ba085c2718a91099e1aac25081d68d53000419883b308721b7a250c217021229fc00083dd010e0c9c06784e311b1126606182b30212041c5118a8d14fe06f43a88a8109422a1c19c8da5051e16042be856b0b3216fc24c847e8943041c25081d700020d3c19744a18212041c51187511502030c1598a8d14fe06f400086a9120a0cd414785810afa15ac2cc85bf08fe232c24cc109020e288c53f81bd094206bc24c8a8e920b042453f8107144606f4000832f0d4e0ce454347518ea21fea46cc9c104362a423fdc10900020cbc54383d9020e288c5f08c650fcb1e640b3815d0d0619fc18e86808ea3030c0848a7f020e288c54681bd00020f641ee829317c20d641de834b1c9a075c5438a850d560e4c08a89c10ac2391c0674115866a04240838a23151a29fc0de8b970b5a044c240815908720574351879903ae021c01c40c382120f643f280c30212041c5118a8d14fe06f400081150d4e1d443fd88cb950e22861d883328ff704243a882af1506030c53f810714462a340de87fb0d5121be098887a8ea3042453f810714462a341b08751100e2a1a3a8c10914fe041c5118a8d037a030c08a86a707ba0c9c3a8802102622fe4171876f85be1dba3a8c10914fe041c5118a8d037a1a9c00083dd01460d3c4678077077a359c7268de50a5a2a142a982e7022637fc3cc4115821229fc0838a23151a06f406186a100020ce41448a871ace1a8a061c109020e2a3400083d903ae1af454080c3010a1d440848a7f020e288c0de8dd28187041c0eb810901862a2453f8a23151a06f40008021026204540aa81d30486022c19a8bf905c600e417687988ea30ce4543875106611fee1b489448187042406183f5925e) (ReplayFast.packedGroup 6 0xf7408384610dea014c7428041088e1c644104105878204cc324864d0a1e0214321810704820f64245820f03a2000402c838d066201b42398167111a319401882750336068c30182c90c5e041418c83470c8a121c31e84a7081a0dda253c6330c0604241ee84c516da129c251864100a618e426f8041024620f2243c2b3003d04ce08381a71119016602c813307820ecc3234133820e090404283d90916083c0e883d101ce04ca02cc107048202141ec848b041e0744036847301a6016438383b302660f46083816680b3034c1c082410002041c2b785490a96059c446851f0bf604cc13a81a50336069c6d783b30c221a5438184c900b2089401d803d019e03ec32d4381820e008c0b34347878e0c741be834707a10cae07c80a0810b0ef41dc8107010a0bae09981668593132426782250c7504ce0838035065600e2042c3bd02660eec34483b90cf60f7401c83b11c9a041c2198685010a075c2fa84870b9a0d3423685f90f461a2421986850d060f7417282c90f7219f41c8845309be1ef2042c3bd026618c41dd8689046e143c1d88683077219ec01c83dd1c9a041c036835b06b20d3c04286190bf20e04175879487030b943cf42eb8f821edc3df87b3100e0bac1c084f88bf30bb41748ade82670ef41dc803907760f747268335036a041c2fc81d700da0d641a780850b9e04cc014815d010628f451d8a370af7106c008857b147104ce083878f0466020c3d187a50f3e1e743d582e517f2201c3108133070230122fcc35b0bea121c2e6847307760ee41de8039020e173c11985f90dd61c3401484370e1611c41f786170472074413981f5041a088c31580b1071603645e484ba8c2f0ec41dd870707721bac1a683bd07ba39340008c43019e1b3c18980b705ca1e222fcc3b907760ef42e7823306b617d41a6848708e60f7401c83b11c9a00040838439086a1b9437486e708e20fbc2fc82391886033c36082cb099e02dc0ae878c8bf3041c0e8827303ea0834310838b0bc2132426782250d8117d6083827904f607422e7c64d087218fa2e6c3d906ae0a7c1df848a8b4f029c06b86770162097c67e41d584f209ec0ea41f380ce0d4c0f945a58002043c1ef4595819608f4112457588d2377c2d94145828a052413e44e588461392197c8a1065d15ce1c88b7a8ae3109c6d04565880233241038ddc8ac709fc1f38d3a8aab0bf4615454186e2321229fc1bd10f514e619d8da48a67107c2d3452f83761cb228cc361174d13ae15e8bd68937022c0da833517f1126600b800488af04b40ce812e82eb05140ba812a845f08cc117872687330e6450288fd16b50e661cc8b61072e281a1ccc3930722283a199c5730b4a0e6214ec61d0c3e0012081c3eb023502863298655000901ce3ab80730ece040c0ed80a10eaa0a743b684570ebd0a760078763050200343ae80ff0ae21d8207fc2bf07ce1af2050c0730ece076c199807b0ebe1d840078763057e37f43b68cd3020603fc05085330ac616540d78321037a0cd414e875a86670ccc08485e30177003c3b140738ebe02ec039875709321d5403382850ada0ccc3ab4499837e06ec3b6875b17fe0cce006875c80e7076c3af80730eaa019c3ab81af0ad215042b185330206040407f849901421d641b0833281771d7c0ed81b501761d54039c5cf00e502ee05d8757093300340418bec8177019c0da875f020203fc0ed875909320214198838d017614fc2b281ae866702ec1c683328933019c1428dfb020603fc30b80048913001c3a94483869a0cc2209c2f30825115e19e81bf0fe217d2224c085015d0c4e189844907260e545a6444996a20e5c5a54313940627ec1c889f885970b2c4df89b7072226d2165ca75072e0e54532421f843e2b0c4e483971561087e10f83950722271a10fc44913a5045622b8d128187030c54f8aa1067a234a061c0c319e2235a061c34306762afa04fc1ad00c5025e21183128107020c1d88083071a042404f836101862a1c1928593172e025a061c08307360424542810907b200040f981151501025e04b80830212041c51183b70766120a04fc09701060e340848a7f020e288c000832f150e0edc1d982cb1876044c2aa8bad064a027c4a2409781860f640da809709260ed404141158e3a020a04bc3b10107030c08483dd043e0b7c5428083066a025c467835d1c822a0204bc109022a2a440838a2314fe06ec04183dd043e0b7c54280c3012e085c24486a305ca0d5c5404097812e14bc2b48109020e288c6d98a7e812f04240838a2314fe06ec041833500f2025c5cc8109020e288c53f81bb01a6087c241c113059704240838a2302b200e471d409781a6025c0008109042e02dc3a841158212041c5118a7f0376020c19a81150a5a159c03c82cb0361045608483dd043e0b7c4708a84812f020c19a80c3021229fc0838a23012e233c0dd81151522120c5408351150e0c8c5d785931aa61dc2241c109043e15d2165c0d30ee1045606180830212041c5118a7f012e233c0dd86ab043e1b9419a83dd05be2a142448217175e2a1c1a8849a812f087c372808302120f7416f8a850a32030a041c10907ba087c16f8a8507b20a7c54082e50212041c511821f07b20a7c5408083018612440da848b09ce00041988a8707ba0b7c54286df0dca0cec1c988cf1382106c38c815902ba))))) (q (q (q (ReplayFast.packedGroup 6 0x58c34486830c3219fc33b86870cbe087c16584cf070e08c423a81350bc1058e1ee84e300020cc41ec829f0432029c012812387ba0b7c083870702ba0b2a053c3dd05be1ebc05386eb0e0e0c4c05cc2e50f45029e21c84cf0dc900961ee82df020e057421c82cb0dc9006608381d700da01640208085000204241ee808b041a074c1388279045608e405c81010032138c27083b30072009434486eb0d9e00a406d84370a961c2c236845509fe1a6c0f6818f04a21afc041874f0f3a0774137402580820f74083808503ae0004045820d03a608e402c801909c60ecc1d280b9045609c403680250bf6152c2b780d7014e00a409186c0814f19dc05980f90ca100961ee804100b2041c04281d70002022c10681d30472006427183b309c2132405c82791b5e029c33d867f086611d43428687004a11b2053c439086a1b7c373847508da1ba4012c4ff0985006605c80a7020e02140eb8001011608340e98239045609c402c804107b200645f08c650e0e033c34186c70a1e080c3088025036e1eba00cc0b9014e041c04281d70002022c10681d3047209c402c801907661c1c06786c701f2196c0598162840704040368109002607ac07c866b0d76196c0ca824f03ee02cc137854b01ad006605c8107010a075c000808b041a074c11c805900820f1401c80190432080c014815d0dd6290c2748a468407080c3d742198d9e10e43604203836e1bac0ffc79f0f3a0b9410d87a307461e1a0fdc2190f3906de27487aa8033010402c80390172041c04281d70002022c10681d3045609e4036867b0d1219fc219868508e211b41f7819701b6151c28e81b7051219e400c84050cbe1a1c1c284751a6d06de3dd84e90f79065e33d802705da0ba430280631b3a2b7a091c0b301f2195a05cc0a700b2010431886470766173a053c001020e02140eb808b041a074c11c838d019e0f7402c84e3078a09c405380b902461bf43618133816e04ca091c20d09860f7408381d3047201641c684e3010a000419881230d9e02dc4ee89e7063a134438084a30e1d048e106888307ba041c0e9823900b20e342718085000209c40918163016a0caa0b1c9e709d2278a091c001071a0cc408480b702c6133c4ee89d30672280c27582ef00220e6205cc001071a033c1ee84e30c9a18ec267820313cd029e0008107010a075c045820d03a608e41c680cf00da016405c80a70c96193423a8642814f021402c823902460f741c684e300020cc4115827904e2010408080b7014e151c2a5851d02661a2438686fd0a220e144f384d10e1e141c24a89dd063a1c046b486bf03f6093c13784b9032e0fbc238870a8267133c4f341238d9e1b3423a86c281730004083808503ae022c10681d304720e3406783dd00b2138c1e2822b04f209c402080b905e604cc0b186770d9e1b34361850f070a06dc36884cb024506de1ee838d05c21424184845300c603ec36586090ca60c640128c0c82c702dc4f1413387ba0e3427181070c62193431d84cf024729f40ae87c2817300041c680cf07ba138c19880b90246193431d84cf1639048e00080b5016e0caa05cca1714360e445104059810a00040838245078601640eb87ef03a501661da83dd077e0b7c042800106620f0c1228041036a041c239848509da01640e8806d011604cc0db80b90196097c06740b9939e00e41ec829f0212041c0ec82cb043e0c4c0ff81e502c618ec11680b90c7a18b400c826504d218bc31c81230c65058e11980b70d821b343618029070a058c06d41ff83fe18c2116c643051218fa0dbc08500020ed419883bf09da010412283c308e6121402c810703a201b4045813307ba0b7c11280cf0212087c165827d139e00e40da81b70c6218ec0f28203817203e431641b7836e07fe33f86870cee0e14053816382c6151a0dbc1b7016e07960ae878682c714740b1854e836f08cc36086cd0d8600a41c280db0a8e14740b18663035610dc365416383fe04d425d41338d061c1437c86e50c8e08cc1c280290202036c2a3854b0a3a167c1a482890db6058c11281330d8d058e288824d003219ac0ca81ff04dd04ce13e818d026607fc33581ab086e1c0a099c511021209bc25b824f092a07b435d405980720f7416f83d9053e000419882730416083410181c7044a033c02c86830c521be4372864700de00a43bf82e50ef9016601c8109020e0b2c10f80590c62192c31786150c7218ec2888195026a093c1168be903ca303a02cc3d9053e0c4c02c813305da1ba4310822f0d8202dc2a241338cfe00a436f405980b204cc36180b70f121e2c5bc878c82670004037833b053a02dc3c541058dbe01bc310405b804a009c33d40598efe1e041cb87768083041c02c8041077e0f0c175405984820214000810703ae2f4c13d820d0e6e058a020c241010a0f64083848b041e074402c838d008206dc1e84041820e22340828085020e09041ec848b041e074402c806d08e60e0413a81a50346016c020801e80b7184c2b7854b0bf636bc26484cf044a1822020c0850702041c12083d90916083c0e8806d00b204cc08281a50336068c1e882f3031a09d408082e308e60564020856f0a92152c28f85fb1b5e1324267822500b61b2a020c3d9010a3194000838d066211cc0da86fd0e16144c18c83470e0201045b682ab081a0dca020c69b0e16) (q (ReplayFast.packedGroup 6 0x9c1d983dd0032014c52d823900b2137c1308223019602141ec848b042e06d401e879d036215845cb8111026a1e9c66684bd01fa0bdc6de850a807b020c042802500b20f6400c848b041e009c1ee805314b608e41d984df04c209f401e8041006606b40cf81a90d2e049433784350cd90206031802707ba00640298a5b042e06d4083878f146a0bcc2cb8a3a80c700f40ae8107010600344994053807a041c0298063013a020410d815d1469020601383b3004a014c0008081019e00f40118107016902760128027076600f40408053013a027c05980230002033c083863b014202d60f289ac81431b1c00080b50142036613680f881670004067864f0e1204cc368409f813a009401383b30102018c26684cb0d8d018e01e8053020e018a04ec001004a009c1d98081019e016432686cf0e0e02dc04e870f09a2279a04ec059010a1bf401383b30e0e00040128081019e359c367864d016e277418e870107b20064250848a80a700040128027076602040678d6700b202141ec80190916014c32686fd0d9e1c1c05b89dd013a0c74268870109421c3a029c025004e0ecc0408085013e014c36186f9016e133c04e409f8002009401383b30102359c31d8647099e02743d782f312522c3204ec001004a009c1d98081019e279a029c03d046a009c1d98059010a0f6400c848b041e041c06d8053013e074413880fb099e133432d870904a602cc28380d9094612942a186ff0d7615341e6809d01d903ee0838059010a0f6400c848b041e036c029809f03a209c401e8235004a009c1d980810d8e194c26583cb016a1b4406c85070a86125425184a50b361b14359831d013a0df41b7409f8002009401383b30102033c01e8d6700b202141ec80190916083c02081cd086a03ec3638653016a027c20989db0722277207dc4cf099a1c0c32d87090166027c01981ad04fa11b413584530d2a015437980451005014e06d8001004a009c1d98081019e00f402c808507b20064245820f01f6073421a8101099e133438180530e1104060008025004e0ecc04080cf00b202141ec80190916083c36386cb09961b44029cd951bf209b42e1827d0a12363c0d6845300a503ee0008025004e0ecc04080cf00b202141ec80190916083c08381d104e203e206dc03d046a00040128027076602040678059010a0f6400c848b041e11cc02081071b5e17ec2a580d901b601b403781d104e2040436380b30cb603ec5f587ae8203000405b8df5053900f601383b3004a01640208689020200f2082c5af1b5d020600080808203010402c8689004a18c411b802707661a0c04283d90032122c107847300020f7408384c914b6137c6d7823904c217ec0e882230a9601b42d380ca807b000401e8677010308e43f2403d8d0618c40008109042e02dc26780cf1c92274a013c02500b2010404283d9053e00e4040867b0d1218c401e80270c0a10cc34281ad032e11b201ec04100b2020434480250c6208dc01e8677010a19fc33d83d900720f1414f8019091611cc08084c91b5e17ec2a580db00da01bc6fa8618810300f41ec804100b2009401c8085078a0a7c040864d0dd61b3c01480b9074204060ff87ae817302e43cf40ef8f260b943ca409f820e07943c2408181de00f421c86c1004a18fc04280590032010401c83d9010208d4287848b0002041c21a86e70202016c0ae860b146a291c0d6809f043611c44d684bd019203cc28341018d821ebc0fd863f0202000408380830f1e1e740ad821b03ca0364064854b1bf209bc25281dd0d6903be01e84390d82009431f808500b20064239804100720f641e28081046a0a7c24584c9073a0e841d28daf0be617ec2af854b086a1b9c05380d901b602cc03681050cae17d460e8d9508e211b435a803b080e110c22a824f0cca1a340ca8170814f041c0ae8a3d146e26b46348a3a81030f742708439020e1b0437684cd0f5e018e0ae8a46807b016401280a70b9e029c11c8081044a0974130827500b2021401283c503b2031c058810707b20064245820f03a201b402080390466035c2a1854d024610e4387865d0d3603bc01d803d00c6184a091c6ed0cae1a34077803b007a018c30540a784720204112825b04c209d41268059010a00941e281d9018e0e7c058810707b20064245820f03a201b4020867b0d1218c433a868b0ca208dc1e784331b621a1404e84710d0212f41bb40818472010402c8085004a0f1400c8473099213741d2822304ea097c12e80810d1218c434586510ce236bc2f985fd1abe110c222846d0d09020611c8059010a00941e283a507420e7408383d90032122c10781d100da0a7c040810702ba28f42568a3718d226b2040c23900b2021401283c5074a088c12f8275049a1374264810707b20064245820f03a201b423985cf0466036c2a1854b0bfa17ec0408daf0dd5020621b84390e161c3c32e846d079e110c27d402580b202141ec80190916083c02081b507ba041c12183c1076e074407080e7004a088c0ec826109bd00961ee84e3004a086433b402580020cc41ec829f004a1a2409180a6804b0f741ec82df139e0004198829f01020094053408187ba0b7c0008331020e1a0c5fb82ca803301640208085000204241ee810703ae006412183c1076e0384073808103a60cc416f827303ea083c105822309c6) (ReplayFast.packedGroup 6 0x35da091c371065d041e1f18ccd0772305a082c2bd091d040e1f58c2e820309fc1618ccd0aca15b207dc27104f2060a077c2ad1b3e0aba076c2c50041036e442808c81af032c6b980ce817313a467940b785fe350205acb730b1e155a059c3a70661029e27f842308bd02761a5829f06960cb414c82ab07aa0f8c198810f05be0de4186830f013a0286541809f801a257204ecd8102fe12a46b74093847e09f2040c355180d01c651c815d0f4101be577846915e1016e095812d1b2e2ecc081405985a633ea029c991127606f44b7403d929625541b3894e805300344b4402797e6044a00cc3dd020e014c01383b907760ef4726806f007a00e402c80190dd61a24014807101dd016601383bb077201bc01e83bd0b9e18c200cc3dd004e0ee4037803d077a00e4726805900a6006400081070102016c0498a351476290c1748477037e13a46e5860b0dd222ec523843501120d641a786e7042a029c0d682208127009c083808106ae0d341ee8e4d066a014c0418a3b147a28dc174857a8103009c1dc806f007a0ef401c8053020e1e3a038c02707720ef4037803d0072014c083835706b20272037c02707760ec402983dd020e138c03780710102024c1cb8a35134a1b1a049c001004e0ec4241834f07ba393402c8053020e292c46081bf14d502060008027076201bc241834f07ba0eec271805900a6041c52888cd037e29f2038c001004e0ec40378483069e0ef4067805900a6041c4d789bd037e22a201ec027077a0ee401e406f87ba009c72683bd07760ec40298001020e033c271806f0d8e020451a821b1359009e029801900020f640838071077e0ed41e1829f0662023c0138093013e19fc0508166813f01c41df810700a60f6414f801900020f0c04783b50662009c04986df0c86056401480390139009e0008071076a0cc41ee83bf05be0f6414f83c300a6041c27684f10142009c0b380cf0596191c3728683005202e204ec79700b2014c0838779037e1e42038c01907b2124c02c805300020f740838a35148606fc45d808f01c20f041db89ad053e0b7c1988a3714763a1c51e405980a600641ec83dd020e01641e083b7077a1a8c14f82df146e0b9451d4059813a0064029800107b2041c02c84930d4e023c52188bb067a027c51e8cc5146d016604e8019076201c402c409f813a014c00c83d9020e0cd41a1849314850276029801900020f641ee8107077e0ed41dd83c3053e0b7c35583310d4e023c04984ed09e20b2c01380ce812722fc52b8a730686230a040c10714a226944df407180321ac400c83bd07721a8c01e84390ce501be00083dd020e033c27182ca80a7014c040801907b20f7408383bf076a0eec05086a305be0a7c0b3867302ba02e2029c083010201bc00c800107b2041c35880530d460ecc6b383c10772016424986a7011e085c038847500c61abc17a8bdd17aa059c3308673026a057466687a680e32c2439581b115ce158417a8b970e961eaa029c01901021ac41ec8107086610e43568673034e11c40b38165048e08ec02c83b117c2124c353807101261cac14486a1080a1abc23a80531611024e57384e900c60e74574408180de00641ec81bd013e02cc04e80b50126124c03880810f55024e05a80b3013a027c03781bb037206f419a83bd06b20d6c1a78ae701262c2205ac0b3013a027c03781bb037206f400c83d911e2124c1ab834d066a0ef447288eb01270b945bc8ce10dd6024c31f40b3813e01bc0dd801900020efc1dd83c30142023c040877a813f01bc0dd801900020f7404f83bf076a0eec1e182df011e23a204fc06f037606f400c800107b20f7404e809f1c9a0b7c24983b7011e23c204fc01907b223a43f98afe813b01bc00c800107b20f041dc808f092623c2049c10501ad01c600c80011c3d01be1ee807100de02741df809280df02d403883dd00de024e1da82df159d01be00c86a300e200041ec81070d6210cc21c86ad0ce6069c0b38165048e08ec31b8035013e0ec45f084930d4e023c03788fb11ee2404049839b09d20ce45a1406f820e00643398167021201bc30d805d002a1a841448a930012214a038c01900e202d435180b305d219cc3ce843901421ac205ac01900020f646b383bf07820ee456884930d4e023c56b833d11c502ce0838167003200041ec86a301420b9435884330d5a069c0b282470476027c1d88be109261a9c04788f7164e0cf42748b23073a2ca204fc69f0c6e1ac400083dd0d56033c27180b7099e27d2038c09f00e21e74040c15d05d2372a038c09f07ba041c050808100e2070419a83b1077a00e401a81a502ca08ec2718ad7069a2b6c7048ad08143041c1e18039006a09244454071813e0f6414f80190002020424981c1164e0b9436f833b00e22d0431f83b70661027e00c83d9077e0ee4040849303822b5a04ec081038200641ec83dd15ae226c5674081803200041ec83dd0102124c471808f01ce0f041db829f05be02743d88b2105da1eca04ec6eb0dbe11ec56b409387ba0bcc042c3a105bd02061ee8e4d066a238c5678359083638fc565406381262b8419e88e480b31aac31b86b100020f7434f84e3019e04ca029cad700320e741cf81d9163a278c10d869e80831cac573403d820e08ec1e8888b0069009e00087e4804b08ec06740198106020403180250002))) (q (ReplayFast.packedGroup 6 0x276c27483910bee15a42ea85ef191211f426981db09661f8204bc12100ee03d4048c04106b201941f183d5027611743888239047a08fc048809702660ecc6b882ab053103d6090807700ca01041f183d502fa03d4093806700da07641d78195186e211c57c8b0d01d60e5c10d871e832b273c0de8195045a001c4af422d837a37544644195908a2144464821b18f90336087819480ef01dc02083e711e2033404c88730a2d033640480cc832b210c08bc00712b903360dd809900820f9c08b80cd015e2da2066c04107d60f9c0eb81bb1baa16742eb8099022e20141f180cd08de06542c882bf190a0ab4116829906522c1a116c2f905c634f457e4195867a32742408361055e0a5414b873a822f0264167810f187e2bc2066c1bb025e04ac0ed886e813303340938ebb013206ec6ea81171be2257a08bc1bb1baa001c3ed853c81ab21340038966819b01041f583e703ae02640dd810f1baa175c06683e312ba0354098852f03b6078c57a84ff1cb6084c6bd40d5821e25746298c78819b043c02083e715e606ec57b84e909020cf4576806913b2076410d822d0e721e841e184f3077e092401c4099821e239c0208ebb07ce02643ee8007114502660de8099015f106c28b40a38476033204cc12711d101de467804107d60f9c0eb809901aa01dc02083e3151101de0dd813d00820f8c235807701463864057873f082e0cf408b40a3827a31ec0518c7b0082045e0ca8a8f0a822a1a03bc04108d202bc55a8c7b00ee0cf455e854104a902be61f85a2813304f40208099015e0a7443b811719090a7606a825588362a3c0cacd5d03c62512057c0af01ab01041f38a8c815f026420d80a3867a01de29e81bb008214c428d80771c46028c0988c148133049c542407383762e64711404180820b2401581708083043c174832b00563aec572807305720194057804100d20cac16f802b083e02645a780d514ad0266020802b01320fa451b409980e60194057802b008206541ea82df05722b9c20f8b9f0b7e02642b581bf1aba0cf46b081b118ee076c2e98e09090211fc1c6821706c2139c5ac40738656202c1958ea500562b9416182d3015e0ae403382df08360cac752804100560bd4638814102da04b40ed807306260b2c48f82bb053a23440e98575170e3acc17d85f7066e0952189cce915c10bd652b82e113610b4e020802b05a628dc01583e915cd0b4e16f841b065611cc3e78141065604b40ed8d5d0571010615c802b021e2b7418982f505be00ac195895b00820fbc1698ae513d602644eb806510ae02ba195c2f500562a0218ccd8118a6076c098852e86270bd416f802b021e2b840348067015e06ec56e8a811d4a375404c8ae485ef00344ad42f5801a00ac4ad42ed801a247a16fc02b05be30fc56f42eb801a25f2174c02b15b90b4e2318a808597019403389fa859300ac42041d3882e36fc2e985ab06c20abc5f382b305f2074c65042b980562b2a12dcdd51849065616183e5005624dc0208a4882b705b4652413b87aa0b22057c02b11c90106161802b021e010403382cb015e04ec0ed81df08022a6a09dc02b021e0f845a48c1b187605640ae87b51bae056a057c2c305820104157832906e20b0c16583e507c210c4033831b005606840f8813b05d600ac08781bd0e621cbc0578383068a157415c413b83be096a057c1bd0056043c2978c4b0e621cbc098819506822e8c15c80af0b0e07d4290800d0275010602081df03b60b0c015840115010106161804107c200ac0878b450342003454f404185a60b0c015810f05d2019402042eb87c200ac0878b4903420034550404187c223c456e80410a323242174c2d305860f8401582df05d6068417442eb87c232441b0802b15ce32242b48567175a2dfc1c48ae5024e2b7a174c00d13850b8620d8ce885bf00ac0878adc85a70b0c165c02b07c20f940878a530342003451242c989fe161427242c380562b8a14ec02b13fe172c4fe416f82de2102117c2e50bca0a3419a82b3045d067e0cd819f103909e615f86bc838f071c60f41fb80d207ea137c41b1cc509b61f28d0684cf108461941b780ca06da130c0030b4901d603a87668347059c0d18cc284b7078c551425386ea12c2128c17f00a9093e0038946849b00344b2424791fe24b2122c1eb095d07760ee8898807b00f41228aad06d22b02122c36b06da2a9a11ac9d906ce2772119c00d125908c640087e7026e20b2117c5c308ce102a116c1bd02ba2e720f4c1e903ce09f2115c4d719f5088e1598c8c843f105c6df84690a290866106844882130424101c281093107fe06e803283f70ea419883bd01ad07b64a08935037e224a0f2c2810506012418741dd837607044ba4063842a1312020c06300822c220e9cc130b95074620b8496837308e42ef8457104d06de06e8088835b0d2c19840d38376373a03cc07901a636e406740bb87ce32f203ac75700ea02ea041c4210ae501d603a8761057e01d43b081070ed201cc3ab80830eba0ab409782f902da172c3b58ebb0911020e006875680eb1d5c05d800d01061d54407833b00e9020e04181370eb2302c14080ba82fb05f46b78267025d02de17280b6834f0a145e541978602172a0c7c00f0fc505c6003895a82c72bac57689d915e63a1c56e415b800e2182099c1090ac6322c6fb4125883e) (q (ReplayFast.packedGroup 6 0xbee48589da827f003448b40b5816a0f4a095c12b025a05b40ed8d310bce04fa17ac131025604b40b681db07e10aae15583b319690ba61b8829786a20a5a16fc4b509d206f423e424b82ce092a101c01904050b660958d1308190b4e0078916859f0e7424142c980320d8a161c2fd1a41068e2ca80d0806f068c01b42bd8022276215dc00d12490826255820909610ae609e8c16856f086c0d8429d86a6315a0fdc3a903f60b6a0d3c019034d0a4e149829d07360272149c3d506960a7a120cde3065a000414986bc845713dc11541d5959a3a5c4ec416983aa09040b442ab86a20cb214ec39b05b10106020836283f70c1c0fd429787ce2f7c1df8cb481770af405d4295824e0dc4639425b81fa094a12ac21b11e9093e003898284932ba45ec89d6847f17642dc85e8847b237c6f3421f8eea0574409420185ca11020e9c41b0f3507060008e14832b0004197413d80020f641b1413b9bee131c10980ec82670004091412186ce309a087c019179503561ec83d71815026e20d8d3281270974049409985022f9203bc2750241012e0a2812a808300041788c16805700047268bbc8003000403b874d00810006000807700820fac51a400180ee01041f5810f14720104000802b057e3132015c07700820fac43a400180820f9c1f580771486035401580010132010403b83eb0096026c0338a3c813701dc02083eb1175012e0df813c8057010403b83e3005628fa000c0d5013201dc02083e307d60f540998195013626e400082ef10c5000602083eb00ee0f8c04c80d50266065404d8e5d1372000c00082bf190a2cec15683610622012c5e0409b81320354099819500ee0c6c20b804107c60fac058806b013604ec5334195808204f42348dbf03a611e423d85ab066a0fdc677821e810b04b4097813102da0212099c07700820f9c1f58a4281ab01041f580771481026602083e308d601dc1f383eb01aa026451682b714ee26ec0ef806914e2321c6244099882e02640998c3f032a3864004807700820f9c1f183eb145e26ac515806500d211a40eb88b9145206fc19e873e8133105c03b804107ce0fac0068a2f135601940348b7f117228a42cc85bf037e2e2c19e8d8b042e0264519419580ee01041f383eb10461ffc408806503be35743e4413380ee01041f383eb144e29ac4da81df00ca357446040d580820f8c03b83eb07ce001c0068a2f145a28ac4088417187e3214513836101aa1c541b88a3081ab01dc02083eb05c227c203bc0d500ee3aba07ac0f51909035606a807700820f9c56b8df313aa01a46428ad101eb0d8407a412183522cc206ac12100ee01041f383e307d62b4c56b883f187e2b3c15f8c85189a11ac56a89eb08d22b44033843106e2238c56c84c103820352090c07702310446127882a81eb0cf40e08c9d01ea164c098852b14f6305207acd3518aa327206ac4b50e8903363f5882a812f08446c9409181222d0c1cb8b3481230e4c1ca8b3c810b172c6228c8c80ef01041f380f5024201dc0428eb1010a01041f3810f15e6021407a812100ee019c02083e70122025c61f80d4813701041ac82ef18ad025e5848aff13d62c52048c0f500823aec04283e701a9021602083e3021e021457780970222033404d808501ea01041f181271d7602445888c990ad22eb457d836b0711025e088808501ea048403b806500820f8c08780971411044604280f5024201dc036804107c623b404d808500820f8c0878aef161e105c0888c3f19d22bea088c08500820f8c42f80cd810a04ca04dc08501ea048403b806d00820f8c6a64085810a03d4090807700ce258406681bd027a2c1c0938ebb01222be4585841b0e85021608880cd01ea010404281271d7602440ca895f01362c02042c0f5037a033409e811100820f547068b1904023a141778084840316a407a413d882e01fe6df8b930b56076c097812d02da04c403f85ca822303340de80f5024201dc036809704b6096204dc4b506d6078c04d8c98812f03d475d8091012d033645881bd01ea048403b806700ca01041f383e3021e0f540668aed022204f45788d4f1d662e4c57a81db025e03c40b68d7b09ea15d209ec17f02fa314c4f681311b761e82088c553172e159c6df8c891c5a2bc207ac0f5027a003445840f5827a03d410081bd026a00340048111172e36fc2d8841b12be049c61f87f6827b08fc09e807700ca01b4740880d047908fe11f813d00ee019c4a28a871516001c4f5833e847f04f403b80670082049c11e8a87032a2a1211ec04100ee01940368e7b057e0ab417c89c7190a0d8420d8041045b174c6208d40840301041f18a89001a04ce02083e312c503d602083e707c603d4562800d133d03d602083e7021e03d403b8aab00da019c66e8abf02662adc0cac41b02770afc62c413380820f9c07a8953021e2aac61f890c81eb01041f3810f026a04cc09d800d1c4e03d44c3413b80820f9c0068200826704d40208133001a065415f813a832b01041f3810f130d04ee02083e7055e04ec4d381e10a5e30da09dc371133504ce006804107ce043c4c380f519d226440938c3f0e66268c3fc82f90fad03d620b841b1346049c4c8409987aa35ac1914097824e0264032806d00820f8c48d845113be276c21d841b1d6502460de8127024201dc032806d0122273c04b887d08a2) (ReplayFast.packedGroup 6 0xecc14c42df8b6a30c425a84f71a320bd41b08d0107f9099e13381030517242c420426790a2213c16388bd0ad61fa467d821b01730dcc02040af81020c9c00380af051602e4081890b12d907762108ada8173001c4bb8979126a10842d885ad121625b4174826712ea077405c428b864e25ca057c081064e242c05780070206256a057c0070516260c4a182e9015e26a2145c00705160ba44ad428b884204464b385a91265020608880811216027441641118102001c4858949013b0fac13c408181020444145809d0246005c416428b82220dc43e682de8223242c145882d01760204485828b105a0c9c41a883b107212d44158811107206f441d81f10fce0a540f181d710f61cd40988df518290206040837102220d54642882c86ab0444040837105bf001c642894882230cf4040c35708360204498894712ae25541e98b9f0b7e1c5c4a480bb05be254a040c41b070a10f41c0838308e602041aa83610222078c5da8007172612cc5b28c62870b10f420d838107061c7460c43838222078c0038b93102206ec3e54381822222940f188bd0ad6001c4088c89107101de0ce807685970b2c260429580ce0a521bfc42108550d46034835086f3086c2e28c2a86d71084115c39704550d5e193884906a7001c4b14327822a0c9a1a8c39f03590cae00389308597130c6638d14857b01a41cf848283430c4464a4135801a24ea04fc00d013e068414281350009068600682bc826b00340d08c37059604d4711851b0002000c29e841506b10af64b081a1801a0682078c00101e1068604f813512b2068419582bd0002000c7418e27021e229a15ec39300f600044ad80f1083e0af21a4c39301e303c45d5434780021d1a0d0c01103420cac006898500f625f41a2c00104f1027e04f8962868307fc6c8433f87ce2bfa199c3930081027e008832b0666027c006801712b50cde00b8ae08667041c04f40dd81ba355a195c01106550cc626f8c7309c50cae1b1809e865331a456e4321826e257a189c011013d0bee43f81f30fb10b4e2bf8bad05220a3c1908323078e0dfc18b8332859700344ac42bd8002000c15e42c190aa09e442942bd821e2592157c2fd0a650a761b0832e852b0d4c665424785c6325a046c089077a023211ac42706f203fe00080fe845f00041bb41af80ca0d8a0d0c011013e15c40d040ff816635e41d3842701fd06860048e5281ff0eec271829509bd03c619a82ae816b078c3e9404193b6010405a80ff135a03c41a889e70682275414e89dd05f6048a078c0ff016a01040d089db12360cdc08089df083609e415f8c8507ce0ab41b082f9171e0e343e2808501e235ec27f89e0834302d407f89dd1236027419b40ff93ca03fc4ed80b503420d044d689e713aa246c1c8836b03c6346c2ce856b057a06bc1f381bb115a0d7414f82e316dd068607f89db016a27744ea891b066e078c4d68341017634e44f1418f910222b205dc0bb05d103fe05a804113b6068407f89e5135a27540c788591159063e20d89ad031e0c6c1be8dfd13c20acc11a89d90552160c30040ff93b626b44ea8041016a03fc4f180af837a02ba0d0ce3713b227744ed8041016a26b408382e9083627540c7c5a913c5056e1a58cca827f091c4f240b593ae056c05a804113b6063c09f800f1cc2249a09fcca7083604fc4f0415b8082276c4ec891b0ee63aec20d83ad13c104fe17e81f912260c745bd4115829a32940d082c119260f8408a840e816b277409f804113b608bc05a8a03084227a4165812302b50b2e4d882cb110222ba05ac13f045e01044ed82d306260d0405a8347067e145a05ac34101690c4e19e89d885f72204228422f808204fc4ed822f123e27a414282fb13620004165810f115e27fc0dd882485f7048c189422f845e276c02082d3067a106c1958328845f0b4c4ed841b0b6217041e9857f045e02d44f18cd708a10b4e19e82d2827f275c4ed813f05f60cc2194c32905d90cfe0dd8348865327bc440890e857b246c4ea8c9913c50aee1ce8cba848f277c5e889e2827f0ca409f815b93ee003c48f413f865204fc020824713b60d044f389d907a60b942d9858f0b9233b40ad8803194e27820adc2fd02b6113a120c14d082104fe1a88041027e0682116c57f0b1e0d1209fc9dd13ae005c167404180822702041c2fd0105010615e8041027e276c64282bf06c20ab417c841b045904fe15e82bb0082150409f409d86e22f9c1ce824101390cde00789d885a70b4c4d94313801e27da176c2850009010617689db00820bec6418e61067d010609f835713b60bec189833680330064020437d803230221bcc01918210dde00c85da86e700645f6436f8032302a1b1c0190bc50d6e00c8c38800b0064002435980320f7a189c41b0b6a0c4c1e9435785760af44ed813f0266006414283df082a2454176433d86e2005c19743138b7a15fc11742af970a0a7a09fc13f13810a765cf8599057e0aba133c29d00ce0ecc0d6423385fa099a09fc233027e0cf44ed831307ce09e415e43519c6e2762174c2e905550abe15783611a350d3e00b80b48693003c44e4347801e24721a2c0170aad0d0621089e6867f0034490433d86520af44e2800f12310cde0088e6b14150cc64ef832b9cc22762189c9d513c60784189857c816b02d42d8432985f6275a189c5671911)))) (q (q (ReplayFast.packedGroup 6 0x2a0202dc16d00b601fc165880b048101fe02d804307c209046528401097e021202dc05b0086118c03f83071b420b3420a83d506c20e6c16d8d6707720efc5ef801716ae26045928b530e2a2d5203fc05b00fd02160bd81ee80ff010c2318afd12162b9202dc16d00fe021405c805b12b102e6447804280b701fc02d808501ae07ec48d82bd017103460f780f301a102e64b4896b12ce14f4095851b0262050c7218932810b01fc02d80d7123625a44b58963083a2e7c2d985dd0b720b7c15e896680ff0dcc06b805b082e045403f89f513e627bc0958b9f010a04c42ee81db021a323203fc05b082e035c4f28281197e092400b800480b7035c22182bf01fe016c05c829505d23a141a8892b123a249c03f88908173016c06b80b908860afc7428d0f066a0f4c2bf895f0bca256a05cc2bf13b6242c48f405b8886035c07f82bf01720a547428351008204fc02d80ef13de04c4111413f85d2110c020805b01de04c41598195027e323450f413f83c632346ae8a1c81ff0afc0a3826d008201a41d58d0f059e0b2c1de83bb019e0cc411083d5029633da05cc443057e035c05c8acf13aa2b2c4638d0f066a38fa05cc0d701720dcc4f240b98172110c15f8e848173078c15f80d7170e2e4c10b81b5017209b40f18bff01fe01a41d58d0f077a033a07fc9d7027e005c14e40d781ae06b407f81c183f6257c4ac896912d6086c27b83970bd506b606b80ff088606b4083829505d23a144ac8963112e259c03fc1bf00fd06b606b80ff0542257a06bc043060e3684057841507aa0e6c65d82db185e035c6b340ff81fe05b60e0827881ff05b407f804306c6019c0fd81ad148a2b64115c88111e506b60fd80b1035a08ac5678adb072e2df45bd82e705f232ac3ce422b83f609544d28a47045628ea12accbf110209520fdc443083e1e6a0d6c0b104922ba4565836b15bd03fe07f816d86c604160008c2e81ff0aec1b180011bda105406bc017019b28dc47280b391022b2a040c2b3051e0cd46654053883a2a24547849d1519010e02187e900a6010c225405989ee0162029c11100a5010e1608007008602cc48d4043800e256404080cd000e0a6409380b103b225a44b2804312d503360d6805281670a6403481fb07520f0406b408185320ddc07f829880a702cc057805301022112029c0b3015e033405980af00a60204059810502d9014e0598053015f0bbc149405380a60d14059405380a60d440594053816601040298107092a0a5c26481d9092a02045678afb15fe257c10d84b501d603dc260872280a702040298b0301660204083832f05d2056c1b08e8516d22ce45b38715131d014e0408b0301020aac0598443010202bc742800712de014c28b416d800e264a059c0810166049c422800701660204093895e819b001c040893a816702cc0b682dd019902ce0b680b300133914004832a816705b40598e05001214da059c16d01660bd403382fb060a005c188432783760ada188c41d105a1fb473787d0860b20f400687fc85f70bd40b680b305f6002420e806900ce001c44a89190376086c5c442fb80120fea16ec16d0583001c16e416d860a05b416082f5002e24da17ac2c9053105b6160896505820a6405982c902da107418d8881186d05b600b89828087107427b821b170e076c097816d1a2234c4134826b00861c92160c299000e0b0440b82d7802e0b22160c0071096001c14c80b305920004033806901ee0b041b88dc11bda0b5c0ec832d069a0ef4218845b0e26200a160c0b30532001c16480670582107403482f511021f7a17ac41d03c622045c3821b0f8d0b0600b886a81670a641178299074e109c0598de307760cc215fc42701fe37b2155c2bf000e0aaa15fc831013e206a155c93b013e253214cc0810b11093e0df8a2e834322e40de88dc820b0dc414081050556048c0008be706b20a6410441978b1e0dfa0cac8b5191a22da088c1c1185d02f610d83970179043e20f8421163102be0d082e8810302bc46d8080815f0034040c0af01020a04099810f058e0dc41274081810202bc1938111032e065442d890b10a6016c077815b02620acc646885c832b14d40cb841b058e0afc0ca890b0582016c07781310566323442542c1849e0d8443487ed0e2a219a0cac197057e069c0ca8361109e106c42687150fd10afe0cb841b02160c6c44487f5110e078c5c98d5d0b622dcc1458865103e0bea145c41b002e0cbc1b08bb508f217920cbc28b02060d4c003890b130231c40b681968517056c15f4111810202bc19382c102220ba414542c182220ba415f4267868e0b3a088c111107e0464088c111083621342d4881282b7069c000815a8223099c00388a702210afe00382a19216256a133c1a70002056c1f6424f86222f9a057c081064e0b1c14080af06e2048c6e0813300d20be41ac8415035a010414c84b10956079c26382e9049e0a84133833d10a50a861b882c71b820a040998359053212ac25881e7098e0ba419e886a849f0dc41638dc1050204cc1ac8299095612c40f384c705d2093c003833d12d9093e1b882c71b820a040998359053212ac25881e7098e0ba40918069035a010420a82f904ce0cf4127429988b20c42133c3971856086c2c685670bda38aa0d6c133185d02be04080af04ce242c42982a105820afc000834b035a) (q (ReplayFast.packedGroup 6 0x7fc44680d18772350a04ec7d5013a1e9457c8aed05ce0b0c68b8176813b25fc5a2404786c6011c047ce171599012e0ee8ace808f023c1c6810f013a02940028283008e026c068817f194a012c06f89cf0175023e04e80a5021e00140ba8283008e023c0bf8d810096076c06f80cf042e273c5c3408f8a12094c0ed81e901be033c10b82390366023c2b48335175a2bc46cd8964813b011c04e8af1000a0a0c0b440d195e2018e0078964808f043c0238175014a0b240fd809b00c60e34068809704fa037c05dc3d3175602ec5d6833503b60c940478361039a04ec25740d180c60e34087804702ea029416481fb044e100413e81db01be02ee5c98dcd1755018e087804702ea029416481fb0886142412981db03d2037c61480ce808f043c164804703f604ac1d880630175025e04b814901d9024e1d9803480c706d428b4047859207ec0958443021e03540ba81ad01a205ec0d18047025e09dc06f81ef019e085c0dc8093172a023c044833500c612340b48bab16ba0e445b1412f828a04ca068c12f0806356c06841ad88020534652817b034607bc0238097003506866f08b2c821f0d8c08740b38a7202ca087c10f15da043c1c78aeb11ce2bdc46a819986b62b720cac58f175a0a9c615418f96060a9458c4177960e329c582410f98da043c6c08c5303b604c40c7410f871e31b40bb810f001e04f44ac418f801e06264ac852f112d05de3cd88e911022b3a0b4c00f12be25a44b5823312c9056e0078978813b05fc2018d8103de356c132809c829f2e7c2b3821b036638a42f5414b831e27520a3c8f511022b6a0a1c419163104fe0a682d8827b220444b40098886002209ac22f1ca900260958009010a109c6d085228267006c04b827c80130024091cc6d005228e2086c13d04f100266368009058e021451c409d813a0342004cc6d021a048c004887118da04cc51c88bb147a284c51b4133850631b440c83450ad90436086813514ca230452a833b18da29740998a6c826b04ac1838be7055a0d8415988bb147a14e451b413387fe34ba095cc6d1471048e0428a5c821b31b41ad800104f228e202cc21b00b1041e19c842e81ff0e440cc8c8f175503d61ca821b09a9035e0a682270b4101661b68058819b053463f40b999a20b4204fc4e7040102761db80c8813701941ad4081858e0202042c085068a0d6c042c08506c601ec5658043013a020404d8363002e0baa04dc0810086042c1b18001002e02e2021c0811476027c040809b008623a413c80f5067d010e0408043035e276a04fc0cd013e020409a409f8102010c4ed80cd013e035c0d780ff03be257a07fc17711d1035e04082eb019b0214021808113b60a0456f8a8514762edc1b788e8810b026c040c16d04060bdc066808101ae06bc0428577119d035e040804301ad03365408081921602040218c2f0082033420a8dec819b30bc0d780cc81c30e9427240bb81c2023a040c2810101010e0b6804281732a746178a548087010c05c832115bd02e6021809a813f00a44c5409b80522be2042c029150d010e0b6804281030004002407f87660edc6ab404385c2242c570802980520dc464880290502010c099835906e20b341588429005201fc021828102660d64091806706e60dc439e8e7f077a0ee41048d570a02136c06c8081010a05a44418d87048902166c2811d03d610b2040c04300520dcc09183710e7a0ef473f839d00ce0b3402081d70e26020404f800d03d902061b88e7f0246019c0408a7e80ff010c140813306b2048c0338371059a0ac40528175185e01fc214873d1cfe13bc1de83b903ae08246ab84db049501fe0f481450259016e13d818480a7078c5c98721176900a603f8029008620540298029017225944af841f0172257c083834f12b5014e006805b151e016c0298944810306840dd824e80a7078c014805b03e22a2c0298a9109ee14141b98a911382076410d874880a72a2c0f18235020e2a147428a81002e36fc5c982cf16e60a2c5464029805225640298029808600a41588361024e016c04080850136043400680fe8137010c62682b3024e02ec04d800d12be35244ad409b950a3524540408580860ac41b08c4d0566049c687815b066a0af4042800d12be026c4ad40ff92be259c4b48963118a07845e8408180b600a404080fe821b2a14546894515122a3c27e871481ff049c4e780ff001a246c4b488b312d503fe548894513821744547408180860ac41b08c4d05660c2c0d3842302b600041338085001a256c4b3896912c608fc2bc8080810b049c5428a8d128a2a24547841b0e2900a6014807f92b2014e02d890280530dcc029824d00fe02bc0298029001a070448d402980a601fc05d8029013e010c2b881e1001a257c4b38933083e0fac6ae81f3112d014e02d8a8b00b6251403f805b00862a3c0f180bb151a014c2b88a85083e357414a88ce80ff01fc4ac800d00b629fc03fc07f12ca01fc4b4805b128a02140f0896312ce03fc4b58417093903fe18d8281046a257c20f8d5d186e0012042c08512b6257c11688d080ff016c0c4805b07f201fc02d80ff03c60034029c053152103fe1fc800d046a2a3454281e3083e3574467806706c503be0a7811a81af242c4e1407f80fe021602183071b420f541cd834d05b60efc5ef407f80b63aa402d800d1216) (ReplayFast.packedGroup 6 0x87c6db82e30571012e021816d05ae05c2023c0471c2d01260f385a0808f00ac02c8261082a019c0628c6c801300ac0148049159a0124023805900a600ac00081a70052019c004841b00e9012670b8053008e01640158001034e31b4024800f12b61c6c4b24049820200ac00081a7058e01a402082c71d0a2e7c1e985b10b66003c29685670b06163c2d585c912ca019c000831b05fa2e0c68482e3053e0a6c19a82b301a60aa40a981d1113d011e015804700522b3402982c7005601640348041008e012c024817f1b021d04132825105f230b40ad404982b60e5c0244047808e014c163802b00520c6c02c806700d20104031891100eb2bd447380b512b9018e031817f1b02314c3a081db0262099412882f906f214bc47a40639c26018c2b48075064e23ca031c58f0aaa018a004c00914c1014e015802900a6023c02c80830056014c047834700ce00ac014809116023a1447480b512bd02466368a5c811f04d40154053805600a418d80531b02314c0ed813100aa023c567852f00b228440078aea811f014c51d805580aa0e3a041cb2b001e25ba03ac327043633ec61b4053808e00ac0148059011e014c20b814280b30bb4015405380ce08ac034806700520c6c0a58881028e30dc473805911dd011e091802b808e00ac2b88084808f014c0d0804700560d1c029804714be2bb40158b0700ea2be44558af905fa18046df85b50b1e2e5c618800f186e06ec7118b93022604c40ed8129089901d6213826080a7011c0158347011e011c095808300a62bc4575841f00f62b7400083490256011c041805315e22bac20f807b15ba010403a812e80a701ec695800f01220fcc2da83d30b162eb402940918122003c1f9405380a6257a048c00f11023a0a041c0470056000400184271a75014e0008e4f0726091a023c04715a2014c023838f15da2be40bf808315c239846528b04810728f462981311b02076c015837d0a7e2c22029c047071e2bb4742835b160e2be457085b105ca0b0c5b98e61051a1e9458282b3019901265c18ad4808f011c5668e17008f011c1c7804900822bac1ad83288093011c015805302fe314c2018049014e06ac11080e08093314c0988d8103b605fc20184230092013c0d482210192020c51c852f11cd020e629817f0092013c0d4840301be09f40a6817c80a7011c0298a3915e608a40cc4053871e3a140238aeb14722bc40298aef00eb37c444088e701362b747208e951baa0cd46a287a080a716c42e08df107c22204473809b15ba39046ea8335036a350c2498071013d011e015805302fe108c02384ff194a35ba023c17f08463294023405398da0e3c015807500a6020c0208e6507262e0c2ff835b15c9020e0528e8506b605d4041806307a6163c00782fd12b609bc0fc831d1c81020e0588e8509922bf43b28adf0c0208a4169888115fe0cd4474813f038e08840414053871e3a1402980411cca0e4c6118b83162d014e1c78e8518da0d6c0298063001e34ac10e896880a70d6c5808adf06ce34fc114833b066a2bfc47480d500a6257a041c09704fa037c067838d017501260bf8c6e808f05f43a0402b8056011c04183370091020e023800104f20126041802b808e01ec0158ebb0092024404e804103a604ea04ec047012200ac16683611b421054024807b013a309c4eb409d80f62ba2048c02b010a011c032804900563aec03d8da1060e0b3420a82ad06c20acc04880b311c902460048a58809300ac1a280468057011c03d802b15ba0124023402b8056011c095809d1b02314c0ed8131012224445758acd15ee0e440518e97017a06cc074856904a2163c2dd40a38a5e32b2048c09d025600ac02380a30172012c04880f1159d02e602380a31b02076c0008e13072a2ea410d8369036615a42c78bad06460cd414f82e306fe257a051c041001e019462981311b02076c0c4409d825600ac023800103a602740518aeb159a0e4407a821b017206ec0de88e715e60d7414f810f05c6065a07acacd110232b205cc00103622ebc2b483350b1e02e2051c09d0056011c73281d3000203fa015c04700f600ac56e804980f634aa015c0f50256011c000802b177a012420a8335013a028c18f89d881471054051831f13a9028e20a800f175622041ca8e82809300045de82f1077a00e401a83a3034a21e40b28049014503d6023807b0266023c0238055025602740a2813d02421e1c3d487a101ea05243d64121808e02740b3813d03b2000409089d900e207541ca8be10e510486095804700aa02740a2813d0242018c0238055025602740a28149801e2dfc44085991d0605ac1ca8361029d051620e8142824305144f08121162d05160ae800f0a7a146c08981bb1d0603d44b4413d8256011c0328055013a02c40478047027a239c4848880827b04f40a1888104b104f620e80c5801e04f202ac17f1b0236f41848055018a37ea023c425008e020e6ba8aec808f1094023838f075e07640a2838f008e020c0208d8103b6384c0078959043606cc2b4819512bd020e023838f075e0764041814587320754364800481070e3c02381d9075e05140208395000a1b2410d8ad5001e020c4af4145871e011c0c78040827733a456f41339a562b72097c10115dd043e4688af0813b384c57b404786c6043c0ba82c9008e026c04e805d01ba))) (q (ReplayFast.packedGroup 6 0x844a2800304fe0f5c32c80eb00461bc4022803f0d26183c00e82630d720254313801500261b6408e811b043200b401886f701921b8c14489c2804736a400fc2810042008c0c08039003d008e02e802101c200ec140828501a6023c003803d06f6008c5b88693006a110c02d40078042001c02e8025009e03cc031402580ee00861eb801b011e0a14069800304fe0a0404e815f01220084012811f0392090c05b81eb04b60324059402580360f5c0af809101ce047a00fc05d07ae006c5b88051003e09a402c80908043006c1eb815f1afa024200ec3d700360a1406980fb012d006e00d808f01bd006e047828501a620a400d801d16e2060402e805100420a14069828101c607ac129805f01b10086047828501a60a044a2837b03e200f435c800f152a078c556401d8042007401280631b51009614180210082007400d8443011e0a14069828100460dec0f8803d0d26009401d805d006900961408285007a0dec4a2882901d603dc32c402185020a0c2948021003a006c221808f050a034c14080231b5200ec02780f3004e00cc0f5803504a613fc0124035850a0a041bd803d0c1e1ae40c9805704ae05cc2924033850a034c1eb80e90126038c01985c7016d009e6d480dd05c607fc0ac801d009e03cc047828501a609fc04f81b50a1a31fc15980d48043000c0108027019d00ce14280d301d2024c0718054804f01fc6d4402185020a0c294801d0036009c07280030042032a013c0b105020f6c141802303ca097c06380c10c0e00cc01a863504760894187803b004e117c34c84d91aaa08dc34e402787b636ac1df84de80430a0401a804f05a90076001801d000e02ec047828501a62a1c13f828501a6029a003c08f000d00761408283009a0c3a00dc2810506007418a801b050a034c051401d811e0a14069801b05020a0c00f801d1051007e14280d300ba2dc4028826900fa061200dc08f050a034c010805d004e006c17c805104d206140cd81ff01f1006e02d808f00360a140698021004e017401d80ad004601443068269030a07ac0c6819d003e1adc02b866707de07dc2ac852680b70a0401cc283061900de0078aa6804f0a04141809880430a041418829062a00760c3802f0d1e002c0c58aa88037023c14280d305020a0c02d801b00c20174414801d004204c40ab83ef004e00be0178aa506022aa2017c30305fe2ad2013c523004e0a041418315105201b436a8623005e0b8c18b82890dde00dc35281fd001602aa01bc087111a00e2017c0030dba00bc24d8088804f061c1408283062a20a413f8a9d02de01d4347401d8502006c02e808f050a034c4148523000609fc1598027003a00bc1dc808a804f05640168089011606d419a8026803b006c02e808f1a960a14069828104fe01aa00dc01b006e016c1dc801b003a000c13f828107ae036c162840909160efc01b405b850a034c02d80a5011a020a052c27300ba03a402781b701f10236001820f0119020e291808f050a034c13f8281050603b4010820b036e020c05240ed84fe0a040768155058903b613d827f05020f5c67b80ec804f009c67f40b7850a09fc14080b680ab0a1413f828107ae124402a405b84e6016a00fc27f05020184162801e81c70a14140809301de0dd4257409384260854601402580ba000c049802500ba024c0018225019f0394067409381ca024a031c28505020174031405f850a034c140805f050a034c0c380e30306379c030819d0681038e142828104c6140c129405f80be000c0bc818100fe09f4012c0e3004a2faa003c28501a6001a077c207040a300a074c20d0416300a073c24317d503861318265009d001e4148281000d037e140828501a6001a06aca8117ea02d2069c3d701a330bc01540cd80962fc2062c04b0b6102fe0a0811c817b2a1c03d8a8081730834108811c816f0d7c02ac37b018600f437b404b811e02dc02581110031012e02580b700aa10546d08d4f0222010a025c0b7010a012c0218e85010a012c5e7800b0fb502de05b80b9024e0fd205dc07f193d02e620d8a84816f105c54540b58056288a059ca87014f27044a281371501020e74283d30b1e020c41b882f10620abc40040838216020c1998a84814b2ac45538a9f016e20ca041ce8507a6163c5428083024a2aa2035cccf0462001e005800680bf01ac02f80a3813201f4051405f8132028c0cd80e700bd028e02e818504d20c340284099861a2dc2031c04f13da0364031407784c609ac04c84b080d701dc16480a300ba01ac052804f017e0bcc6ab40a580ee01f40c2827102ca0bcc61a407d84f606742d0407785060dbc03b89ed04e209d403e407785920a0c1b78077030a09c403ec165082501de0cd807700be01f460140a380ba0dcc6f7819f030a09c46f54081805202045584007800e252a04fc9ed01a2037204ec09b07d2057c0e58090813705440e24079837e01ec1a18291177216041c685310ad601e204bc25d012309f40af80ee811f0c4c042810d0626021400680290592014e029895a81070bfc5bd407585fe0c045a3406384ca094a02cc1c902c2047a029c07b12c1012e20d8aea808f06d415b4043808e0062004c009003100ae0158019808639b400c40438016006600c8843022e00660218019107d010e08c80198096010c16b81271096045442080191092) (q (ReplayFast.packedGroup 5 0x2e00880b480130024003800080130014085802b0b6d000e00383f480030014000802b014100060018add04fe0002001c00500122bac14382e50016058c00280b115e60a1c5768acd00f2000a005c00500122bac0478a8315da15dc4738141039d000e005800313b1002e0028aed15ba1e8400f8af28007000c4734005850a0006000800480130004164400786c6000600d8009000e0c6c05e816d003a0004005886d0036005a005c01b003a001c18d810b00562a0a004c001000e0c6c0684007800e003400980070012003c0148a830052000443640098026019c01480010216008c0218021004a00b44738aeb15ee002c01381bb00122bcc1a18e68801300040d3810b001204fc014810b00862bac1728009003201bc00a802f00e100560898551002900be033802901ae0b146f4402d80520ddc57b402580460084009810b008600a403388e70216010c034802909920754004801900ce06ec0398b9b026201c4024812c8043004c085804300ce00a401088f88047004c0148017800e003c54140138046006c00980170102043454f40138046006c01b80068017004c01080250016009e00e80291506042c00c8319015e06ec0148af1104a2baa012c0290216002c56e8043150100860098029159a007600780068027004c085802b1532006e00680068027002c085802b150d002e0dd800703be006a003c025003a023c00381051291001e0138025000e002c0098ceb00422632009c027011e001c0108a848017023c4a28027018a2dcc0128001056a01ec003895f186e002c6c6806d0fd2004c3c14027805a2572012c027003a001c012802706c90096042897a803b023c00e89450206009200ec08f128a0074019402d800e0212013cc6d0022009a003c02d015e001a016c08f005a00c40174033820600ba018c9450206001a017c02b126100b6047802782160074012c029128a010c4ae401d821600ac4a24007800e17c40294007800e023c4a24007800e000400e897b0052034200ec00702122572009c0bf0282004a003c011128a25640218ceb12c6256c0218001003a001c171856b00a635b405f804712d5008e082802a80430b941e482a30199000e0328002803f012c083401d8096345a00dc04b17250056025843e802703a42d04007809614f2001c00507ae09fc14280d30036042c047800304e607d40a880b90386361c04d8d8518060d7c061820f047a1a4431286690df606441c581390ab614ec24f80a88007023c14280d305020a0c010800706f600f400f8829000603f4134830f05020f6c14186f108ca00ba001c01b011e0a14069801f10520a04003803d06f6) (ReplayFast.packedGroup 0 0x1400380010012002c04781110005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24137 : (runProg 6 (evenMask 217) (s24137,get4 s24137 0) p24137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h69 h75 h85 h89 h110 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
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
  have good : Claims4 f s24137 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z7069,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1432 32),Z7450,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2669,Z3883⟩,⟨⟨Z497,Z7154,Z497,Z497⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7568 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2971 u50 50) u57 57),Z4346⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7245 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1993,(R (R Z7665 u21 21) u85 85),Z1993,Z1993⟩,Z3250,Z4686⟩,⟨⟨Z1194,(R Z7358 u75 75),Z1194,Z1194⟩,(R u48 Z2249 48),Z3641,Z6916⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z7091,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1508,Z7487,Z1508,Z1508⟩,(R u49 Z2698 49),Z4086⟩,⟨⟨(R Z535 u9 9),(R Z7184 u75 75),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1765,Z7594,Z1765,Z1765⟩,(R (R Z3025 u51 51) u57 57),Z4430⟩,⟨⟨Z936,(R Z7298 u75 75),Z936,Z936⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7689 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3339,Z5264⟩,⟨⟨(R u96 Z1236 96),(R Z7386 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u110 Z2329 110),Z3712,(R (R Z6973 u21 21) u85 85)⟩⟩,⟨⟨⟨Z310,(R (R Z7108 u21 21) u85 85),Z310,Z310⟩,⟨(R u96 Z1556 96),(R (R Z7508 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u54 (R Z2759 u50 50) 54),Z4158⟩,⟨⟨Z647,Z7207,Z647,Z647⟩,⟨(R u68 Z1854 68),Z7616,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z3099 u108 108) u128 128),Z4518⟩,⟨⟨(R u68 Z1018 68),(R Z7317 u75 75),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2152,(R Z7715 u89 89),Z2152,Z2152⟩,Z3447,Z5635⟩,⟨⟨Z1327,(R (R Z7411 u21 21) u85 85),Z1327,Z1327⟩,(R u112 (R u110 Z2389 110) 112),Z3810,Z7013⟩⟩,⟨⟨⟨(R u68 Z391 68),Z7128,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1602 96),Z7535,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2836 u115 115),Z4262⟩,⟨⟨(R u110 Z704 110),Z7226,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1923 u69 69),(R (R Z7645 u21 21) u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z3153 u121 121),Z4598⟩,⟨⟨Z1138,(R (R (R Z7336 u21 21) u75 75) u85 85),Z1138,Z1138⟩,⟨Z2189,Z7781,Z2189,Z2189⟩,Z3553,(R (R Z6453 u21 21) u85 85)⟩,⟨⟨Z1375,(R (R Z7430 u21 21) u85 85),Z1375,Z1375⟩,(R u113 Z2550 113),Z3859,Z7052⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z7075,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1446 96),Z7455,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2674,Z4006⟩,⟨⟨(R Z506 u66 66),Z7161,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1723,(R (R Z7572 u21 21) u85 85),Z1723,Z1723⟩,Z2991,Z4362⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7265,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2019,(R (R Z7670 u21 21) u85 85),Z2019,Z2019⟩,(R (R Z3261 u111 111) u128 128),Z4706⟩,⟨⟨(R Z1198 u85 85),(R Z7369 u75 75),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2260 48),Z3661,Z6938⟩⟩,⟨⟨⟨Z267,(R (R Z7095 u21 21) u85 85),Z267,Z267⟩,⟨(R (R Z1518 u85 85) u89 89),Z7494,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2731 u85 85) u118 118),Z4102⟩,⟨⟨(R Z590 u4 4),Z7188,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7601,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3044,Z4446⟩,⟨⟨(R Z984 u115 115),(R Z7303 u75 75),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z2113,(R Z7696 u89 89),Z2113,Z2113⟩,Z3395,Z5459⟩,⟨⟨(R u96 Z1244 96),(R Z7396 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2339,Z3758,(R (R Z6978 u21 21) u85 85)⟩⟩,⟨⟨⟨Z335,(R (R Z7112 u21 21) u85 85),Z335,Z335⟩,⟨(R u96 Z1560 96),(R Z7512 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2808 u51 51),Z4174⟩,⟨⟨(R Z665 u69 69),Z7212,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1873,Z7622,Z1873,Z1873⟩,Z3105,Z4536⟩,⟨⟨(R u68 Z1023 68),(R Z7322 u75 75),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z2162 u46 46),Z7738,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3455,Z5662⟩,⟨⟨Z1350,Z7416,Z1350,Z1350⟩,(R u48 Z2404 48),Z3820,Z7039⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7135,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1606 96),Z7542,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u54 Z2841 54),Z4288⟩,⟨⟨Z724,(R (R Z7230 u21 21) u85 85),Z724,Z724⟩,⟨(R u54 Z1934 54),(R (R Z7651 u21 21) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u54 Z3163 54),Z4610⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z7341 u21 21) u75 75) u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2204,Z7812,Z2204,Z2204⟩,Z3560,(R (R Z6469 u21 21) u85 85)⟩,⟨⟨Z1404,(R Z7434 u89 89),Z1404,Z1404⟩,(R u113 Z2557 113),Z3868,(R (R (R Z7056 u21 21) u75 75) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z7082,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1456 96),Z7461,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2678 u115 115),Z4030⟩,⟨⟨(R Z511 u66 66),(R Z7173 u75 75),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7577 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2996 u121 121),Z4396⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7279,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7676 u21 21) u85 85),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u48 (R u32 Z3283 32) 48),Z4984⟩,⟨⟨(R u32 Z1206 32),(R Z7374 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2312,Z3670,(R Z6948 u89 89)⟩⟩,⟨⟨⟨Z289,Z7099,Z289,Z289⟩,⟨(R u32 Z1523 32),Z7499,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u54 Z2744 54),Z4130⟩,⟨⟨Z618,Z7193,Z618,Z618⟩,⟨(R (R Z1817 u67 67) u115 115),Z7605,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z3051 u115 115) u121 121),Z4462⟩,⟨⟨Z989,(R Z7307 u75 75),Z989,Z989⟩,⟨(R Z2134 u121 121),(R Z7702 u89 89),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3420,Z5591⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7401,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2375 110) 112),Z3765,(R Z6982 u89 89)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7117 u21 21) u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),(R Z7521 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2816,Z4194⟩,⟨⟨(R Z670 u69 69),(R Z7216 u89 89),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3121,Z4550⟩,⟨⟨(R u68 Z1029 68),(R Z7328 u75 75),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2170,Z7753,Z2170,Z2170⟩,Z3491,Z6067⟩,⟨⟨(R Z1354 u89 89),Z7421,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 (R Z2471 u46 46) 48),Z3842,Z7043⟩⟩,⟨⟨⟨Z478,Z7142,Z478,Z478⟩,⟨(R u96 Z1643 96),Z7548,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4314⟩,⟨⟨Z749,(R (R Z7235 u21 21) u85 85),Z749,Z749⟩,⟨Z1957,(R (R Z7656 u21 21) u85 85),Z1957,Z1957⟩,(R u110 Z3203 110),Z4628⟩,⟨⟨(R Z1172 u21 21),(R (R Z7346 u75 75) u89 89),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2229,Z3616,Z6571⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R Z7441 u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,Z2646,Z3872,(R Z7060 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z7086,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1479,Z7468,Z1479,Z1479⟩,(R u54 (R u49 Z2686 49) 54),Z4062⟩,⟨⟨(R u3 Z520 3),(R (R Z7177 u75 75) u89 89),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R Z1760 u66 66),(R Z7581 u89 89),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z3009,Z4408⟩,⟨⟨(R Z930 u66 66),(R Z7294 u75 75),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u48 Z2050 48),(R (R Z7684 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3326,Z5236⟩,⟨⟨(R u32 Z1221 32),(R Z7379 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2319 u46 46),Z3703,(R (R Z6959 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7104,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u54 Z2754 54),Z4142⟩,⟨⟨Z634,Z7202,Z634,Z634⟩,⟨(R Z1842 u4 4),Z7611,(R Z1842 u4 4),(R Z1842 u4 4)⟩,Z3077,Z4492⟩,⟨⟨(R Z1010 u4 4),(R Z7311 u75 75),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z2144,(R Z7708 u89 89),Z2144,Z2144⟩,Z3434,Z5606⟩,⟨⟨Z1312,Z7405,Z1312,Z1312⟩,(R u112 (R u110 Z2385 110) 112),Z3773,Z6994⟩⟩,⟨⟨⟨Z377,(R Z7121 u89 89),Z377,Z377⟩,⟨(R u32 Z1582 32),Z7527,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2827,Z4232⟩,⟨⟨(R Z695 u46 46),Z7221,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1918,(R (R (R Z7641 u21 21) u85 85) u89 89),Z1918,Z1918⟩,Z3135,Z4568⟩,⟨⟨Z1095,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z1095,Z1095⟩,⟨(R u110 Z2180 110),Z7768,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3510,(R (R Z6301 u21 21) u85 85)⟩,⟨⟨(R Z1358 u89 89),(R (R Z7425 u21 21) u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u113 Z2510 113),Z3852,Z7047⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z7146,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1649 96),Z7562,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2962,Z4330⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R Z7239 u89 89),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨Z1977,(R (R Z7660 u21 21) u85 85),Z1977,Z1977⟩,Z3234,Z4654⟩,⟨⟨Z1184,(R (R Z7352 u75 75) u89 89),Z1184,Z1184⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z3633,Z6903⟩,⟨⟨(R u32 Z1419 32),Z7445,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2650 u50 50) u51 51),Z3876,(R Z7065 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7070 u21 21) u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1440 96),Z7452,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2670,Z3978⟩,⟨⟨Z498,Z7155,Z498,Z498⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7569 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2984,Z4350⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7259,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,(R (R Z7666 u21 21) u85 85),Z1996,Z1996⟩,Z3255,Z4694⟩,⟨⟨(R Z1195 u85 85),(R Z7361 u75 75),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2253 48),Z3649,(R (R (R Z6920 u21 21) u75 75) u85 85)⟩⟩,⟨⟨⟨Z247,Z7092,Z247,Z247⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7489 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u113 Z2718 113),Z4092⟩,⟨⟨Z565,(R Z7185 u75 75),Z565,Z565⟩,⟨(R u3 Z1772 3),Z7595,(R u3 Z1772 3),(R u3 Z1772 3)⟩,Z3031,Z4434⟩,⟨⟨Z941,(R Z7299 u75 75),Z941,Z941⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7690 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3378,Z5265⟩,⟨⟨(R u96 Z1238 96),(R Z7392 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u110 Z2330 110),Z3716,(R (R Z6974 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u3 Z318 3),(R (R Z7109 u21 21) u85 85),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1557 96),(R (R Z7509 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2787,Z4162⟩,⟨⟨Z651,Z7208,Z651,Z651⟩,⟨(R u68 Z1860 68),Z7617,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z3101 u108 108) u128 128),Z4526⟩,⟨⟨Z1019,(R Z7319 u75 75),Z1019,Z1019⟩,⟨Z2156,(R Z7717 u89 89),Z2156,Z2156⟩,Z3451,Z5637⟩,⟨⟨Z1347,Z7413,Z1347,Z1347⟩,(R u112 (R u110 Z2390 110) 112),Z3811,Z7035⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z7130,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1603 96),Z7538,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2838 u115 115),Z4270⟩,⟨⟨Z705,(R (R (R Z7227 u21 21) u85 85) u89 89),Z705,Z705⟩,⟨Z1924,(R (R Z7646 u21 21) u85 85),Z1924,Z1924⟩,(R Z3156 u121 121),Z4600⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7337 u21 21) u75 75) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2191,Z7795,Z2191,Z2191⟩,Z3555,(R (R Z6457 u21 21) u85 85)⟩,⟨⟨Z1376,(R (R Z7431 u21 21) u85 85),Z1376,Z1376⟩,(R u113 Z2551 113),Z3860,(R Z7053 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z7076,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1450 96),Z7458,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2675 u115 115),Z4014⟩,⟨⟨(R Z507 u66 66),Z7167,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7574 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R Z2993 u121 121),Z4366⟩,⟨⟨Z883,Z7266,Z883,Z883⟩,⟨Z2022,(R (R Z7671 u21 21) u85 85),Z2022,Z2022⟩,(R (R Z3262 u111 111) u128 128),Z4714⟩,⟨⟨(R Z1200 u85 85),(R Z7370 u75 75),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2261 48),Z3665,Z6939⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7096 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1519,Z7495,Z1519,Z1519⟩,(R u54 Z2736 54),Z4114⟩,⟨⟨(R Z591 u4 4),Z7189,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1796,Z7602,Z1796,Z1796⟩,(R (R Z3046 u115 115) u121 121),Z4450⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7304 u75 75),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z2122,(R Z7697 u89 89),Z2122,Z2122⟩,Z3412,Z5466⟩,⟨⟨(R u96 Z1245 96),Z7398,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2340,Z3759,(R (R Z6979 u21 21) u85 85)⟩⟩,⟨⟨⟨Z336,(R (R Z7114 u21 21) u85 85),Z336,Z336⟩,⟨Z1570,(R Z7514 u89 89),Z1570,Z1570⟩,(R Z2809 u51 51),Z4178⟩,⟨⟨(R Z666 u69 69),Z7213,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1879,(R (R (R Z7633 u21 21) u85 85) u89 89),Z1879,Z1879⟩,Z3108,Z4538⟩,⟨⟨Z1024,(R Z7323 u75 75),Z1024,Z1024⟩,⟨(R u110 Z2167 110),Z7741,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3456,Z5770⟩,⟨⟨Z1351,Z7417,Z1351,Z1351⟩,(R u48 Z2405 48),Z3821,Z7040⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u89 89),Z7136,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u96 Z1607 96),Z7543,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2887 u104 104) u118 118) u128 128),Z4294⟩,⟨⟨Z735,(R (R Z7231 u21 21) u85 85),Z735,Z735⟩,⟨(R u54 Z1936 54),(R (R Z7652 u21 21) u85 85),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R Z3181 u46 46),Z4614⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R (R Z7342 u21 21) u75 75) u85 85),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2205,Z7838,Z2205,Z2205⟩,Z3561,(R (R Z6477 u21 21) u85 85)⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z7435 u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u113 Z2558 113),Z3869,(R (R Z7057 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R (R Z7083 u21 21) u85 85),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1457 96),Z7462,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2679 u115 115),Z4042⟩,⟨⟨(R u3 Z517 3),(R Z7174 u75 75),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1749,(R Z7578 u89 89),Z1749,Z1749⟩,(R Z2997 u121 121),Z4400⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7287,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7677 u21 21) u85 85),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u48 (R u32 Z3284 32) 48),Z5060⟩,⟨⟨(R u32 Z1209 32),(R Z7375 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2313,Z3697,Z6949⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7100,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1533 32),Z7500,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u54 Z2748 54),Z4134⟩,⟨⟨Z621,Z7194,Z621,Z621⟩,⟨Z1818,Z7606,Z1818,Z1818⟩,Z3052,Z4470⟩,⟨⟨Z991,(R (R (R Z7308 u21 21) u75 75) u85 85),Z991,Z991⟩,⟨(R Z2135 u121 121),(R Z7704 u89 89),(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3424,Z5592⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7402,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2376 110) 112),Z3767,(R Z6984 u89 89)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7118 u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1575 32),Z7522,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2821,Z4210⟩,⟨⟨Z671,Z7217,Z671,Z671⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7637 u21 21) u85 85) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z3126 u57 57),Z4554⟩,⟨⟨(R u68 Z1031 68),(R Z7329 u75 75),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2171,Z7755,Z2171,Z2171⟩,Z3493,(R (R Z6121 u21 21) u85 85)⟩,⟨⟨(R Z1355 u89 89),Z7422,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3847,Z7044⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z7143,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1644 96),Z7549,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2946,Z4318⟩,⟨⟨Z764,(R (R Z7236 u21 21) u85 85),Z764,Z764⟩,⟨(R u110 Z1959 110),(R (R Z7657 u21 21) u85 85),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R (R Z3206 u118 118) u128 128),Z4630⟩,⟨⟨Z1173,(R (R Z7347 u75 75) u89 89),Z1173,Z1173⟩,(R (R Z2236 u108 108) u111 111),Z3618,Z6888⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R Z7442 u89 89),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,Z2647,Z3873,(R Z7061 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z7087,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1485,Z7471,Z1485,Z1485⟩,(R u54 (R u49 Z2687 49) 54),Z4070⟩,⟨⟨Z522,(R Z7180 u75 75),Z522,Z522⟩,⟨(R Z1761 u66 66),Z7588,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R Z3020 u51 51) u57 57),Z4414⟩,⟨⟨(R Z932 u66 66),(R (R (R Z7295 u21 21) u75 75) u85 85),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z2083,(R (R Z7685 u21 21) u85 85),Z2083,Z2083⟩,Z3328,Z5240⟩,⟨⟨(R u96 Z1229 96),(R Z7380 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u110 Z2326 110),Z3704,Z6963⟩⟩,⟨⟨⟨Z300,Z7105,Z300,Z300⟩,⟨(R u96 Z1547 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u54 (R Z2755 u50 50) 54),Z4146⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7203 u21 21) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1843 u4 4),Z7612,(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z3078,Z4494⟩,⟨⟨(R Z1014 u4 4),(R Z7312 u75 75),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2145,(R Z7709 u89 89),Z2145,Z2145⟩,Z3437,Z5618⟩,⟨⟨Z1315,Z7407,Z1315,Z1315⟩,(R u112 (R u110 Z2386 110) 112),Z3774,Z6998⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z7122 u89 89),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1599 96),Z7528,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2833,Z4234⟩,⟨⟨(R Z697 u46 46),Z7223,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1919 u69 69),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3146,Z4570⟩,⟨⟨(R u54 Z1108 54),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u110 Z2181 110),Z7769,(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3514,(R (R Z6353 u21 21) u85 85)⟩,⟨⟨Z1360,(R (R Z7426 u21 21) u85 85),Z1360,Z1360⟩,(R u113 Z2516 113),Z3854,Z7049⟩⟩,⟨⟨⟨(R Z485 u2 2),Z7149,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u96 Z1652 96),Z7563,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2965,Z4334⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7240 u89 89),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1980,(R (R Z7661 u21 21) u85 85),Z1980,Z1980⟩,Z3235,Z4664⟩,⟨⟨Z1191,(R Z7353 u75 75),Z1191,Z1191⟩,(R (R Z2241 u75 75) u111 111),Z3635,(R (R Z6905 u21 21) u85 85)⟩,⟨⟨(R u32 Z1420 32),Z7446,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2651 u50 50) u51 51),Z3878,(R Z7066 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z7071 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u96 Z1444 96),Z7453,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2671,Z3990⟩,⟨⟨Z501,Z7156,Z501,Z501⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7570 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2985,Z4354⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7262,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2015,(R (R Z7667 u21 21) u85 85),Z2015,Z2015⟩,(R (R Z3258 u111 111) u128 128),Z4698⟩,⟨⟨(R Z1196 u85 85),(R Z7362 u75 75),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2254 48),Z3656,Z6932⟩⟩,⟨⟨⟨Z261,Z7093,Z261,Z261⟩,⟨(R (R Z1514 u85 85) u89 89),Z7491,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2719 113),Z4096⟩,⟨⟨Z569,(R Z7186 u75 75),Z569,Z569⟩,⟨(R u3 Z1774 3),Z7597,(R u3 Z1774 3),(R u3 Z1774 3)⟩,Z3032,Z4440⟩,⟨⟨(R u3 Z942 3),(R Z7300 u75 75),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7693 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3392,Z5267⟩,⟨⟨(R u96 Z1241 96),(R Z7394 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u110 Z2331 110),Z3735,(R (R Z6975 u21 21) u85 85)⟩⟩,⟨⟨⟨Z320,(R (R Z7110 u21 21) u85 85),Z320,Z320⟩,⟨(R u96 Z1558 96),(R (R Z7510 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2796,Z4166⟩,⟨⟨Z657,Z7209,Z657,Z657⟩,⟨(R (R Z1865 u104 104) u108 108),Z7620,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R (R Z3103 u108 108) u128 128),Z4530⟩,⟨⟨(R u68 Z1021 68),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z2158 u46 46),Z7734,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3452,Z5647⟩,⟨⟨Z1348,Z7414,Z1348,Z1348⟩,(R u110 Z2399 110),Z3813,(R Z7037 u75 75)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7131,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1604 96),Z7539,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2839 u115 115),Z4278⟩,⟨⟨(R u110 Z706 110),(R (R Z7228 u21 21) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u54 Z1930 54),(R (R Z7648 u21 21) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R Z3157 u121 121),Z4602⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R (R Z7339 u21 21) u75 75) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2193,Z7799,Z2193,Z2193⟩,Z3557,(R (R Z6463 u21 21) u85 85)⟩,⟨⟨Z1380,(R (R Z7432 u21 21) u85 85),Z1380,Z1380⟩,(R u113 Z2552 113),Z3861,(R Z7054 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z7078,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1451 96),Z7459,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2676 u115 115),Z4020⟩,⟨⟨(R Z509 u66 66),Z7170,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7575 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2994 u121 121),Z4386⟩,⟨⟨Z894,Z7269,Z894,Z894⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7672 u21 21) u85 85),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u48 (R u32 Z3274 32) 48),Z4722⟩,⟨⟨Z1201,(R Z7371 u75 75),Z1201,Z1201⟩,Z2295,Z3666,Z6945⟩⟩,⟨⟨⟨Z287,Z7097,Z287,Z287⟩,⟨(R u32 Z1521 32),Z7497,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u54 Z2742 54),Z4122⟩,⟨⟨(R u68 Z605 68),(R (R Z7190 u21 21) u85 85),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7603,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z3047 u115 115) u121 121),Z4454⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7305 u75 75),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z2130 u121 121),(R Z7698 u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3417,Z5490⟩,⟨⟨(R u96 Z1247 96),(R (R Z7399 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2341,Z3760,(R (R Z6980 u21 21) u85 85)⟩⟩,⟨⟨⟨Z346,(R (R Z7115 u21 21) u85 85),Z346,Z346⟩,⟨Z1572,(R Z7516 u89 89),Z1572,Z1572⟩,(R Z2810 u51 51),Z4182⟩,⟨⟨(R Z668 u69 69),Z7214,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1892 u33 33),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z3109,Z4542⟩,⟨⟨(R u68 Z1025 68),(R Z7324 u75 75),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u110 Z2168 110),Z7747,(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3460,Z5772⟩,⟨⟨Z1352,Z7419,Z1352,Z1352⟩,(R u48 Z2408 48),Z3823,(R (R Z7041 u21 21) u85 85)⟩⟩,⟨⟨⟨Z459,Z7137,Z459,Z459⟩,⟨(R u96 Z1608 96),Z7545,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4298⟩,⟨⟨Z747,(R (R Z7232 u21 21) u85 85),Z747,Z747⟩,⟨(R u54 Z1943 54),(R (R Z7653 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u110 Z3190 110),Z4618⟩,⟨⟨Z1148,(R (R Z7343 u75 75) u89 89),Z1148,Z1148⟩,Z2209,Z3589,(R (R Z6481 u21 21) u85 85)⟩,⟨⟨(R Z1408 u89 89),(R Z7436 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R Z2574 u118 118),Z3870,(R Z7058 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z7084 u89 89),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1458 96),Z7464,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2681,Z4050⟩,⟨⟨Z518,(R Z7175 u75 75),Z518,Z518⟩,⟨Z1750,(R Z7579 u89 89),Z1750,Z1750⟩,Z2999,Z4402⟩,⟨⟨Z920,Z7289,Z920,Z920⟩,⟨(R Z2029 u111 111),(R (R Z7682 u21 21) u85 85),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3318,Z5116⟩,⟨⟨(R u32 Z1212 32),(R Z7376 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2314,Z3699,Z6951⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z7101,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u54 Z2749 54),Z4136⟩,⟨⟨Z622,Z7196,Z622,Z622⟩,⟨Z1821,Z7608,Z1821,Z1821⟩,Z3054,Z4478⟩,⟨⟨Z993,(R (R Z7309 u75 75) u89 89),Z993,Z993⟩,⟨Z2136,(R Z7705 u89 89),Z2136,Z2136⟩,Z3432,Z5595⟩,⟨⟨Z1307,Z7403,Z1307,Z1307⟩,(R u112 (R u110 Z2377 110) 112),Z3769,Z6992⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7119 u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),Z7523,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2822,Z4212⟩,⟨⟨Z676,Z7219,Z676,Z676⟩,⟨Z1899,(R (R (R Z7639 u21 21) u85 85) u89 89),Z1899,Z1899⟩,(R Z3130 u57 57),Z4560⟩,⟨⟨(R u68 Z1035 68),(R Z7330 u75 75),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2172,Z7763,Z2172,Z2172⟩,Z3495,(R (R Z6185 u21 21) u85 85)⟩,⟨⟨(R Z1356 u89 89),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u113 Z2507 113),Z3848,Z7045⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z7144,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1645 96),Z7551,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2958,Z4322⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R (R Z7237 u21 21) u85 85),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R u110 Z1968 110),(R (R Z7658 u21 21) u85 85),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3211,Z4642⟩,⟨⟨Z1180,(R (R Z7350 u75 75) u89 89),Z1180,Z1180⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3620,(R (R Z6889 u21 21) u85 85)⟩,⟨⟨Z1413,(R Z7443 u89 89),Z1413,Z1413⟩,Z2648,Z3874,(R Z7062 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z7088,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1490 u21 21),Z7476,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u49 Z2692 49),Z4078⟩,⟨⟨Z531,(R Z7181 u75 75),Z531,Z531⟩,⟨(R Z1762 u66 66),Z7589,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R (R Z3021 u51 51) u57 57),Z4416⟩,⟨⟨(R Z933 u66 66),(R (R Z7296 u75 75) u89 89),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z2084,(R (R Z7686 u21 21) u85 85),Z2084,Z2084⟩,Z3333,Z5242⟩,⟨⟨(R u96 Z1232 96),(R Z7381 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u110 Z2327 110),Z3706,(R (R (R Z6971 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z308,Z7106,Z308,Z308⟩,⟨(R u96 Z1548 96),(R (R Z7505 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u54 (R Z2756 u50 50) 54),Z4150⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7204 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1847,Z7614,Z1847,Z1847⟩,Z3080,Z4502⟩,⟨⟨Z1016,(R Z7313 u75 75),Z1016,Z1016⟩,⟨Z2146,(R Z7711 u89 89),Z2146,Z2146⟩,Z3439,Z5633⟩,⟨⟨Z1316,Z7408,Z1316,Z1316⟩,(R u112 (R u110 Z2387 110) 112),Z3793,Z7000⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7124 u89 89),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1600 96),Z7531,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2834 u115 115),Z4246⟩,⟨⟨Z702,Z7224,Z702,Z702⟩,⟨(R Z1920 u69 69),(R (R Z7643 u21 21) u85 85),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3147,Z4592⟩,⟨⟨(R u54 Z1114 54),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2182,Z7773,Z2182,Z2182⟩,Z3515,(R (R Z6401 u21 21) u85 85)⟩,⟨⟨Z1362,(R (R Z7427 u21 21) u85 85),Z1362,Z1362⟩,(R u113 Z2517 113),Z3855,Z7050⟩⟩,⟨⟨⟨Z486,Z7151,Z486,Z486⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7565,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R Z2968 u50 50) u57 57),Z4338⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R Z7242 u89 89),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1989,(R (R Z7663 u21 21) u85 85),Z1989,Z1989⟩,Z3236,Z4666⟩,⟨⟨Z1192,(R Z7354 u75 75),Z1192,Z1192⟩,(R u48 Z2243 48),Z3637,Z6907⟩,⟨⟨(R u32 Z1425 32),Z7447,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2652 u50 50) u51 51),Z3880,(R Z7067 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z7073,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1445 96),Z7454,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2672,Z3996⟩,⟨⟨Z504,Z7160,Z504,Z504⟩,⟨Z1712,(R (R Z7571 u21 21) u85 85),Z1712,Z1712⟩,Z2988,Z4358⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7264,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2016,(R (R Z7669 u21 21) u85 85),Z2016,Z2016⟩,(R (R Z3260 u111 111) u128 128),Z4702⟩,⟨⟨(R Z1197 u85 85),(R Z7367 u75 75),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2255 48),Z3660,(R (R Z6934 u21 21) u85 85)⟩⟩,⟨⟨⟨Z262,Z7094,Z262,Z262⟩,⟨(R (R Z1517 u85 85) u89 89),Z7493,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u113 Z2724 113),Z4100⟩,⟨⟨Z588,(R Z7187 u75 75),Z588,Z588⟩,⟨(R u3 Z1783 3),Z7598,(R u3 Z1783 3),(R u3 Z1783 3)⟩,Z3035,Z4442⟩,⟨⟨Z967,(R Z7301 u75 75),Z967,Z967⟩,⟨Z2110,(R Z7694 u89 89),Z2110,Z2110⟩,Z3394,Z5455⟩,⟨⟨(R u96 Z1242 96),(R Z7395 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2338,Z3756,(R (R Z6976 u21 21) u85 85)⟩⟩,⟨⟨⟨Z334,(R (R Z7111 u21 21) u85 85),Z334,Z334⟩,⟨(R u96 Z1559 96),(R (R Z7511 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2797,Z4170⟩,⟨⟨Z660,Z7211,Z660,Z660⟩,⟨Z1871,Z7621,Z1871,Z1871⟩,(R (R Z3104 u108 108) u128 128),Z4534⟩,⟨⟨Z1022,(R (R Z7321 u75 75) u89 89),Z1022,Z1022⟩,⟨(R Z2159 u46 46),Z7737,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3454,Z5658⟩,⟨⟨Z1349,Z7415,Z1349,Z1349⟩,(R u48 Z2402 48),Z3816,Z7038⟩⟩,⟨⟨⟨(R u65 Z441 65),Z7134,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1605 96),Z7540,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2840,Z4284⟩,⟨⟨(R u110 Z715 110),(R (R Z7229 u21 21) u85 85),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1931,(R (R Z7649 u21 21) u85 85),Z1931,Z1931⟩,Z3158,Z4606⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R (R Z7340 u21 21) u75 75) u85 85),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2203,Z7804,Z2203,Z2203⟩,Z3559,(R (R Z6465 u21 21) u85 85)⟩,⟨⟨Z1395,(R (R Z7433 u21 21) u85 85),Z1395,Z1395⟩,(R u113 Z2556 113),Z3866,(R Z7055 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z7079,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1452 96),Z7460,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2677 u115 115),Z4028⟩,⟨⟨(R Z510 u66 66),Z7171,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7576 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2995 u121 121),Z4392⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7272,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7674 u21 21) u85 85),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u48 (R u32 Z3280 32) 48),Z4730⟩,⟨⟨(R u32 Z1203 32),(R Z7373 u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2307,Z3668,(R (R Z6947 u21 21) u85 85)⟩⟩,⟨⟨⟨Z288,Z7098,Z288,Z288⟩,⟨(R u32 Z1522 32),Z7498,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u54 Z2743 54),Z4126⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z7192,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7604,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z3049 u115 115) u121 121),Z4458⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7306 u75 75),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z2133 u121 121),(R Z7699 u89 89),(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3418,Z5588⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7400 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R Z2347 u111 111),Z3763,(R (R Z6981 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7116 u21 21) u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1573 32),(R Z7518 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2813 u51 51),Z4186⟩,⟨⟨(R Z669 u69 69),(R (R Z7215 u21 21) u85 85),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3115,Z4546⟩,⟨⟨(R u68 Z1027 68),(R Z7325 u75 75),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u110 Z2169 110),Z7751,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3488,(R (R Z6055 u21 21) u85 85)⟩,⟨⟨Z1353,Z7420,Z1353,Z1353⟩,(R u48 Z2411 48),Z3830,(R Z7042 u89 89)⟩⟩,⟨⟨⟨Z472,Z7138,Z472,Z472⟩,⟨(R u32 Z1642 32),Z7546,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2891 u104 104) u128 128),Z4306⟩,⟨⟨Z748,(R (R Z7234 u21 21) u85 85),Z748,Z748⟩,⟨(R u110 Z1955 110),(R (R Z7654 u21 21) u85 85),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u110 Z3194 110),Z4624⟩,⟨⟨Z1167,(R (R Z7345 u75 75) u89 89),Z1167,Z1167⟩,Z2212,Z3613,(R (R Z6491 u21 21) u85 85)⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z7438 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2628,Z3871,(R Z7059 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z7085,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1466,Z7465,Z1466,Z1466⟩,(R u54 (R u49 Z2682 49) 54),Z4054⟩,⟨⟨Z519,(R (R (R Z7176 u21 21) u75 75) u85 85),Z519,Z519⟩,⟨Z1752,(R Z7580 u89 89),Z1752,Z1752⟩,Z3005,Z4406⟩,⟨⟨Z927,(R Z7293 u75 75),Z927,Z927⟩,⟨(R u48 Z2041 48),(R (R Z7683 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3322,Z5122⟩,⟨⟨(R u32 Z1216 32),(R Z7377 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2315,Z3701,Z6956⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7103,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),(R (R Z7502 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u54 Z2750 54),Z4138⟩,⟨⟨Z628,Z7198,Z628,Z628⟩,⟨Z1832,Z7609,Z1832,Z1832⟩,Z3075,Z4484⟩,⟨⟨Z1004,(R Z7310 u75 75),Z1004,Z1004⟩,⟨Z2139,(R Z7706 u89 89),Z2139,Z2139⟩,Z3433,Z5603⟩,⟨⟨Z1309,Z7404,Z1309,Z1309⟩,(R u112 (R u110 Z2378 110) 112),Z3771,Z6993⟩⟩,⟨⟨⟨(R Z374 u4 4),(R Z7120 u89 89),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1577 32),Z7524,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2823,Z4218⟩,⟨⟨(R Z694 u46 46),Z7220,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1911,(R (R (R Z7640 u21 21) u85 85) u89 89),Z1911,Z1911⟩,(R Z3131 u57 57),Z4566⟩,⟨⟨Z1037,(R Z7331 u75 75),Z1037,Z1037⟩,⟨(R u110 Z2179 110),Z7764,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3496,(R (R (R Z6245 u21 21) u75 75) u85 85)⟩,⟨⟨(R Z1357 u89 89),(R (R Z7424 u21 21) u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u113 Z2509 113),Z3849,Z7046⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z7145,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1648 96),Z7561,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2959,Z4326⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R Z7238 u89 89),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7659 u21 21) u85 85),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3222,Z4652⟩,⟨⟨Z1181,(R (R Z7351 u75 75) u89 89),Z1181,Z1181⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3632,Z6902⟩,⟨⟨(R u32 Z1418 32),Z7444,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R (R Z2649 u50 50) u51 51),Z3875,(R Z7064 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z7089,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1502,Z7477,Z1502,Z1502⟩,(R u49 Z2693 49),Z4080⟩,⟨⟨(R u3 Z532 3),(R Z7182 u75 75),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R Z1763 u66 66),Z7590,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R (R Z3023 u51 51) u57 57),Z4426⟩,⟨⟨(R Z934 u66 66),(R Z7297 u75 75),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7687 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3335,Z5263⟩,⟨⟨(R u96 Z1235 96),(R Z7385 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u110 Z2328 110),Z3710,(R (R Z6972 u21 21) u85 85)⟩⟩,⟨⟨⟨Z309,(R (R (R Z7107 u21 21) u85 85) u89 89),Z309,Z309⟩,⟨(R u96 Z1549 96),(R (R Z7506 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u54 (R Z2757 u50 50) 54),Z4154⟩,⟨⟨Z645,Z7205,Z645,Z645⟩,⟨(R u68 Z1848 68),Z7615,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3093,Z4506⟩,⟨⟨Z1017,(R Z7316 u75 75),Z1017,Z1017⟩,⟨Z2151,(R Z7712 u89 89),Z2151,Z2151⟩,Z3445,Z5634⟩,⟨⟨Z1317,Z7410,Z1317,Z1317⟩,(R u112 (R u110 Z2388 110) 112),Z3794,Z7009⟩⟩,⟨⟨⟨Z382,(R Z7125 u89 89),Z382,Z382⟩,⟨(R u96 Z1601 96),Z7532,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2835 u115 115),Z4254⟩,⟨⟨Z703,Z7225,Z703,Z703⟩,⟨(R Z1922 u69 69),(R (R Z7644 u21 21) u85 85),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z3152 u121 121),Z4594⟩,⟨⟨Z1133,(R (R (R Z7335 u21 21) u75 75) u85 85),Z1133,Z1133⟩,⟨(R Z2186 u108 108),Z7775,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3536,(R (R (R Z6449 u21 21) u85 85) u89 89)⟩,⟨⟨Z1374,(R (R Z7428 u21 21) u85 85),Z1374,Z1374⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z3858,Z7051⟩⟩,⟨⟨⟨Z489,Z7152,Z489,Z489⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2970 u50 50) u57 57),Z4342⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7244 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1990,(R (R Z7664 u21 21) u85 85),Z1990,Z1990⟩,Z3248,Z4674⟩,⟨⟨Z1193,(R Z7355 u75 75),Z1193,Z1193⟩,(R u48 Z2247 48),Z3639,Z6909⟩,⟨⟨(R u32 Z1431 32),Z7449,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2668,Z3881,Z7068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24137 ok24137)
