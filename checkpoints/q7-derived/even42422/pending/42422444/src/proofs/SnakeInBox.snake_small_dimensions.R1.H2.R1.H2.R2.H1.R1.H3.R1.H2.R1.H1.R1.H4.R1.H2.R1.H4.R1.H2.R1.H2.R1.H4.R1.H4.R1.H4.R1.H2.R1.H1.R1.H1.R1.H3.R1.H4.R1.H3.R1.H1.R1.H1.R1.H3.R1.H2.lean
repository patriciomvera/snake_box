import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39182 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 3424597) (lf 7748371185964799000602) (lf 1335429)) (node (lf 103915460010125) (lf 837769597188259894) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 9297978754052024352796) (lf 13758931085) (lf 13758931085)) (node (lf 139654017433774) (lf 1125984577896005658) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 113811198828687) (lf 3506559) (lf 1125990074983727140) (lf 113811198828687)) (node (lf 12416622757) (lf 963883580894396494) (lf 12416622757) (lf 12416622757)) (node (lf 14295916693) (lf 8043735266125826129950) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 945863682545041476) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269787) (lf 783715955829489692) (lf 1044942872669356074) (lf 1269787)) (node (lf 138001394393243) (lf 6862900443329807499280) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126021967399051474) (lf 7822257256844736544822) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105593) (lf 1044912086343794700) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 963862690173468712) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 7600896311467144855576) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 9372081028500401651824) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 945833992576876558) (lf 3391789) (lf 3391789)))) (node (node (node (lf 144040721170446) (lf 3514795) (lf 945840589646413850) (lf 144040721170446)) (node (lf 91277957943849737030778894) (lf 1144014371850010678) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978771065200782) (lf 9298077833243826683932) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1990867) (lf 1157555957124677668) (lf 1990867) (lf 1990867))) (node (node (lf 114910844559503) (lf 918823943845543952) (lf 1125990074983956516) (lf 114910844559503)) (node (lf 11437512784544570728486) (lf 1135023665269669972) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12618104422856315822162) (lf 9150422822457658785832) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139105067032763) (lf 1157562558757945448) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1286173) (lf 981874339434151964) (lf 107756837699634) (lf 1286173)) (node (lf 8389107757) (lf 6346382606463792283672) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 9298077849736501100602) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 6125012664882062114830) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 927848737165393964) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9298113859841822457880) (lf 1728707) (lf 1728707)) (node (lf 16241934498) (lf 1157552656979132428) (lf 16241934498) (lf 16241934498)) (node (lf 3506485) (lf 7231817312605183361044) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155085) (lf 3441009) (lf 9224254827052323602458) (lf 1155085)) (node (lf 3288719377) (lf 1135014320964337722) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 7379454321087469649950) (lf 16174948559) (lf 16174948559)) (node (lf 138555109834932) (lf 3355787297) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117108525703317) (lf 878287699444989976) (lf 882796790993535014) (lf 117108525703317)) (node (lf 8120639541) (lf 1135026963804553306) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 7822257252446690033710) (lf 5973385241) (lf 5973385241)) (node (lf 139105067049149) (lf 6125012663782550487052) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572181645) (lf 810737553727979550) (lf 1126035154961088562) (lf 121506572181645)) (node (lf 8523341883) (lf 6420178589958019465240) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 9150512912042392404040) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 8560027918612425900046) (lf 3244315) (lf 3244315))) (node (node (lf 57728185999397) (lf 927837191689322542) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839118407) (lf 7379409283991684235292) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664621220008) (lf 1157552657113350158) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522881) (lf 81367216242708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 918820095555379332) (lf 3219847) (lf 747687700915863588) (lf 918820095555379332)) (node (lf 16174686377) (lf 1135017070347386952) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739748034) (lf 7600869293167915466782) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144050661371822262) (lf 137449758998570) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 117659959279768) (lf 927831143637172248) (lf 8560235097389424853030) (lf 117659959279768)) (node (lf 33539064487979) (lf 6198790635077291409424) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255152219) (lf 9371846808334429126708) (lf 8255152219) (lf 8255152219)) (node (lf 140204578693311) (lf 8560036924712169029644) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10671579279) (lf 1134996726899245086) (lf 1071984262045827142) (lf 10671579279)) (node (lf 17114325151) (lf 6862972505321892069400) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 9372081008709192351820) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 1044913185855193102) (lf 3178789) (lf 3178789))) (node (node (lf 8560118009301034123428) (lf 900827139937992756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553869) (lf 7600842270470639566876) (lf 6107553869) (lf 6107553869)) (node (lf 1957999) (lf 88521021145114) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 945837291111759892) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1220741) (lf 3424599) (lf 747682203357724698) (lf 1220741)) (node (lf 846773498580074636) (lf 918841538581725238) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 8043618171436002656284) (lf 5436465223) (lf 5436465223)) (node (lf 111225898279995991730552880) (lf 90162772344865) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113261375897743) (lf 734172510832263184) (lf 1071946878650040356) (lf 113261375897743)) (node (lf 12685058197) (lf 1080977171206242382) (lf 12685058197) (lf 12685058197)) (node (lf 14832803989) (lf 9150566932148176764958) (lf 14832803989) (lf 14832803989)) (node (lf 69827377979483) (lf 115459526115398) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738740763) (lf 837759151358033948) (lf 115454224416810) (lf 50031738740763)) (node (lf 1126004373065261210) (lf 7822131135164449013776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1126020867820241050) (lf 9298113876334496874550) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 8781596011980690964492) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 1116985077504344104) (lf 1351843) (lf 1351843)) (node (lf 1548473) (lf 7822320290746845429784) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 693631310643806220) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 1125977980356050958) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11342651525) (lf 3228003) (lf 1125984577425588250) (lf 11342651525)) (node (lf 105015105872015) (lf 918836589504331834) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 8043735265026314502172) (lf 5436465229) (lf 5436465229)) (node (lf 16980582643) (lf 91268122492966) (lf 16980582643) (lf 16980582643))) (node (node (lf 7674638256168252850316) (lf 954852740864573456) (lf 9224317882944665042980) (lf 7674638256168252850316)) (node (lf 12819292327) (lf 981902377450422358) (lf 12819292327) (lf 12819292327)) (node (lf 16577667287) (lf 7896107275837910876200) (lf 16577667287) (lf 16577667287)) (node (lf 1144052860663316666) (lf 6051171644292049518604) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 33537051025421) (lf 1116982328255512604) (lf 1107993268392067122) (lf 33537051025421)) (node (lf 12685107357) (lf 6862891440528599253016) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 8043735281518988918842) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 693632412638461966) (lf 3490065) (lf 3490065))) (node (node (lf 3691372583) (lf 981879287706239020) (lf 3691372583) (lf 3691372583)) (node (lf 178126521434181) (lf 9371909843336049639448) (lf 178126521434181) (lf 178126521434181)) (node (lf 62129453998121) (lf 693632416597884942) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506487) (lf 9076491719979493965844) (lf 3506487) (lf 3506487)))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 1107970178647900186) (lf 42334217805837)) (node (lf 7583703085) (lf 927851485340483656) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 6862963501421172195358) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 141300398063658) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 810733705035423876) (lf 774708756306296856) (lf 1071947978161668134) (lf 810733705035423876)) (node (lf 12416639157) (lf 1117024659922944112) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 9150485876150976970798) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 8559982881516640485388) (lf 2089087) (lf 2089087))) (node (node (lf 8117288054694580748428) (lf 900827138461597726) (lf 1107993268392083524) (lf 8117288054694580748428)) (node (lf 4228243487) (lf 7526983234382605828120) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 8855401035659521736776) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 747675606824828942) (lf 3375389) (lf 3375389))) (node (node (lf 11342766245) (lf 963865988708352046) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964805) (lf 8043492070646436053020) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007723) (lf 81366679298068) (lf 1007723) (lf 1007723)) (node (lf 3260741) (lf 1044916484390076436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171471) (lf 3375485) (lf 7748380198661611896868) (lf 1171471)) (node (lf 168228903354419) (lf 927853686511222860) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 6863008537417445982238) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417176) (lf 4698030113) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1261056276323049492) (lf 963877532842246168) (lf 9076843010646034153510) (lf 1261056276323049492)) (node (lf 34638576115755) (lf 6862873421732043227152) (lf 34638576115755) (lf 34638576115755)) (node (lf 8255135827) (lf 9298077846437966217268) (lf 8255135827) (lf 8255135827)) (node (lf 9445881521099734106334) (lf 76969169731596) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218076303) (lf 783718705078321192) (lf 9076870056433054236754) (lf 122606218076303)) (node (lf 516145) (lf 6862999526919656341528) (lf 516145) (lf 516145)) (node (lf 778273) (lf 9150666037728258162766) (lf 778273) (lf 778273)) (node (lf 3309861) (lf 882783596854001678) (lf 3309861) (lf 3309861))) (node (node (lf 1342130966965370923) (lf 927848737702264884) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 181426532761676) (lf 7379508363183486566428) (lf 181426532761676) (lf 181426532761676)) (node (lf 69826572574767) (lf 141297579343898) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391821) (lf 1125981278890934292) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11074117765) (lf 3359067) (lf 7748380193164053757978) (lf 11074117765)) (node (lf 61026184060971) (lf 954870335600754742) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449731087) (lf 9371783744745506291740) (lf 7449731087) (lf 7449731087)) (node (lf 16175194289) (lf 90168610930724) (lf 16175194289) (lf 16175194289))) (node (node (lf 82209907429036952849072140) (lf 774708755769425936) (lf 7748515306650433257508) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 1135020368882270286) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 9372080983420424912926) (lf 48934106587207) (lf 48934106587207)) (node (lf 67627146502203) (lf 141303753916486) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 120407194837147) (lf 918823944650850332) (lf 137447141326890) (lf 120407194837147)) (node (lf 4094124085) (lf 7600842263873569800208) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 9372080996614564446262) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 6124985643284297842702) (lf 3514795) (lf 3514795))) (node (node (lf 160531650773029) (lf 810742501865848876) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 9371846792941266337816) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 88520081621004) (lf 1777825) (lf 1777825)) (node (lf 3162419) (lf 8781695092272004923406) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13490135185) (lf 3178857) (lf 1044919782925025306) (lf 13490135185)) (node (lf 855780697969049742) (lf 954870335869190202) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448841) (lf 8855419025868775440412) (lf 5436448841) (lf 5436448841)) (node (lf 16980582613) (lf 91268122558502) (lf 16980582613) (lf 16980582613))) (node (node (lf 46732801155093) (lf 981891930814890000) (lf 91262820892710) (lf 46732801155093)) (node (lf 1107989974287311014) (lf 1117010366271782998) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101266) (lf 8855401018067335692328) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1711438235534573660) (lf 8559928838321111941132) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 85837127663781805736280076) (lf 1144003926019784732) (lf 130849266253874) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 7822122132363240767512) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8855419042361449857082) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9076491716680959082510) (lf 3277077) (lf 3277077))) (node (node (lf 95668787273890) (lf 1144008874291871788) (lf 95668787273890) (lf 95668787273890)) (node (lf 954875284611965122) (lf 9372062965723380514840) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136905372803273) (lf 1157516373229092878) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 738671707447132180) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1207006484530167821) (lf 3375481) (lf 9076743924857162055706) (lf 1207006484530167821)) (node (lf 11879702701) (lf 963880282359513160) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 7822194193255813709854) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684412239320891446) (lf 115454224187425) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 954862087519248516) (lf 810737553325326360) (lf 7748515307749944885286) (lf 954862087519248516)) (node (lf 12416622761) (lf 1144046259834699888) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 9371765743541136310324) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 738667309400621068) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 927848736225869854) (lf 9224317900536851087428) (lf 1302559)) (node (lf 12819325103) (lf 8043492068447412797464) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 9298140907827865796680) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 8560036925811680657422) (lf 3490077) (lf 3490077))) (node (node (lf 12416524455) (lf 1116988376039227438) (lf 12416524455) (lf 12416524455)) (node (lf 12101532535098593321028) (lf 9371657643955939688476) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16980517037) (lf 81372518072340) (lf 16980517037) (lf 16980517037)) (node (lf 3293511) (lf 882786895388885012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 43432789811215) (lf 3473789) (lf 9224119724561060380708) (lf 43432789811215)) (node (lf 31339638579237) (lf 981896882039767116) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 8043618172535514284062) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872528070709319761976) (lf 130849266090017) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1253525) (lf 1116982327987077144) (lf 4698030122) (lf 1253525)) (node (lf 67624193450027) (lf 9297843639466133225488) (lf 67624193450027) (lf 67624193450027)) (node (lf 104576584825608357357961242) (lf 9298113875234985246772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881518900173848766) (lf 76970511974412) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14966841503) (lf 878304193193394216) (lf 9224480053213180903534) (lf 14966841503)) (node (lf 499761) (lf 7896017195049270280216) (lf 499761) (lf 499761)) (node (lf 729169) (lf 9150666042126304673878) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 1071934784022134798) (lf 3424553) (lf 3424553))) (node (node (lf 33538124898341) (lf 981883685752750132) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448837) (lf 8043591149838238384156) (lf 5436448837) (lf 5436448837)) (node (lf 13503584176538449985582) (lf 84671052955674) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457359) (lf 9076870022348193775636) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 13221798021) (lf 3408225) (lf 9224119719063502241818) (lf 13221798021)) (node (lf 61026049810471) (lf 1080963977066709046) (lf 61026049810471) (lf 61026049810471)) (node (lf 131406606491791) (lf 9371846795140289593372) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175145137) (lf 90168611094564) (lf 16175145137) (lf 16175145137))) (node (node (lf 97316511015053) (lf 837759150552727568) (lf 9224254832549881741348) (lf 97316511015053)) (node (lf 65424633258023) (lf 981901277938794580) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 9371765736944066543656) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306040904549089338) (lf 1157562557281550418) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 119857371906203) (lf 954852741669879836) (lf 1108013059601661994) (lf 119857371906203)) (node (lf 4094074925) (lf 9372026932528314974224) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9298059835337991585850) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 7748299121773691174926) (lf 3178765) (lf 3178765))) (node (node (lf 6641602578041397330052) (lf 900814494413422636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2105521) (lf 9371864807339775852568) (lf 2105521) (lf 2105521)) (node (lf 2900074) (lf 76970511835148) (lf 2900074) (lf 2900074)) (node (lf 3309875) (lf 9224480000436622770190) (lf 3309875) (lf 3309875)))) (node (node (node (lf 109961364504708) (lf 3285391) (lf 882790194058133530) (lf 109961364504708)) (node (lf 1071961176664227982) (lf 1080966176089964602) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436416017) (lf 9372026939125384740892) (lf 5436416017) (lf 5436416017)) (node (lf 138555110080724) (lf 141298384814118) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 10182981059645553180693) (lf 1135014318145765392) (lf 1044926379994726438) (lf 10182981059645553180693)) (node (lf 3825655833) (lf 1080983768276009050) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 9372026945722454507560) (lf 8120901719) (lf 8120901719)) (node (lf 2072827) (lf 6124985642184786214924) (lf 2072827) (lf 2072827))) (node (node (lf 103914386186381) (lf 774708756708950046) (lf 1126015363751493682) (lf 103914386186381)) (node (lf 1564735) (lf 9297861658262689251352) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9298239979323086733370) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 738668407570071566) (lf 3408153) (lf 3408153))) (node (node (lf 26940786663461) (lf 900815593925050414) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284410613892) (lf 6420178592157042720796) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880520) (lf 882794047180668942) (lf 136355549880520) (lf 136355549880520)) (node (lf 3408193) (lf 7231871355800711905300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293049477) (lf 3473785) (lf 9224416956638909235226) (lf 95118293049477)) (node (lf 11879686313) (lf 1080973872671359048) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 8043564129339985739806) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672183) (lf 141303216980010) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429905055) (lf 900809545872900120) (lf 945847186716409894) (lf 14429905055)) (node (lf 16711622825) (lf 1144052854756982908) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 7822320306140008218676) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889951) (lf 747674507313201164) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10551960966121102983182) (lf 981874339568369694) (lf 1044950569250865222) (lf 10551960966121102983182)) (node (lf 12819292319) (lf 7527046284777389129752) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 9371873843126332932172) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 78068681359374) (lf 3440927) (lf 3440927))) (node (node (lf 12416524453) (lf 819754099167117364) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 7527046286976412385308) (lf 15638012101) (lf 15638012101)) (node (lf 16913399980) (lf 1125988427461771284) (lf 16913399980) (lf 16913399980)) (node (lf 3490121) (lf 1107966880112853012) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43433863667727) (lf 3383707) (lf 945846087204552740) (lf 43433863667727)) (node (lf 31339638464533) (lf 1135019269370642508) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368595) (lf 9371783745845017919518) (lf 14564368595) (lf 14564368595)) (node (lf 136905775456473) (lf 141304022384690) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139161) (lf 734173611149213724) (lf 135247849472042) (lf 14564139161)) (node (lf 67623924949019) (lf 6198817656675055681552) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356819) (lf 9371909858729212428340) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 1125976880844259340) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 918841537642201128) (lf 270367) (lf 270367)) (node (lf 1056825) (lf 7822239225953552613400) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 9298276025712291807322) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 7748515294555805351950) (lf 3244331) (lf 3244331))) (node (node (lf 11068316686594672459788) (lf 1135006073083625524) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493409292) (lf 7379517370382741323804) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140203773255855) (lf 1157540563290570778) (lf 140203773255855) (lf 140203773255855)) (node (lf 3277139) (lf 738675004102967322) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1597573) (lf 3539285) (lf 8781388854094412939290) (lf 1597573)) (node (lf 12684992677) (lf 900819991971561526) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 9371765730346996776988) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 1157562553523453978) (lf 1974385) (lf 1974385))) (node (node (lf 95668115996815) (lf 3539327) (lf 882795691481907236) (lf 95668115996815)) (node (lf 12416622741) (lf 963883583041880142) (lf 12416622741) (lf 12416622741)) (node (lf 14564368581) (lf 9298113863140357341214) (lf 14564368581) (lf 14564368581)) (node (lf 16711884985) (lf 1157555959272161348) (lf 16711884985) (lf 16711884985))) (node (node (lf 32437673631771) (lf 810737553593761820) (lf 1071964470836232234) (lf 32437673631771)) (node (lf 138001528610971) (lf 7379409277394614468624) (lf 138001528610971) (lf 138001528610971)) (node (lf 999920078253867162) (lf 8043618185729653817398) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105585) (lf 1071933684510670860) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 981877088682983464) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 7822257240352062128152) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 9372081032898448162936) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 1044913185855422478) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10268844165) (lf 3539297) (lf 1044919782924959770) (lf 10268844165)) (node (lf 97318524477583) (lf 1144021519950659638) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065200782) (lf 9371864809538799108124) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16846348531) (lf 1125990074983677985) (lf 16846348531) (lf 16846348531))) (node (node (lf 11879456909) (lf 918841536031588368) (lf 8560235096289913225252) (lf 11879456909)) (node (lf 12416639143) (lf 1135023667417153620) (lf 12416639143) (lf 12416639143)) (node (lf 12618104422856315822150) (lf 9297996775047603634216) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204578660539) (lf 1157560360137310318) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 15944730714125) (lf 981891931620196380) (lf 945863679390810162) (lf 15944730714125)) (node (lf 8389107741) (lf 6420169582758764707864) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 7822347331036307374138) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 693632410759413774) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 954857689941966892) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9371900836136794882072) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1157555955514064908) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 693635711173345300) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 945840589646643226) (lf 24740957921293)) (node (lf 7583703087) (lf 1144016570873266234) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 7600815249972386922526) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 10804936746) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 734173610880778264) (lf 91264163135526) (lf 117110136316053)) (node (lf 3825541145) (lf 1135026965952036954) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 8043618181331607306286) (lf 8120901705) (lf 8120901705)) (node (lf 2072797) (lf 693631311247785996) (lf 2072797) (lf 2072797))) (node (node (lf 121508719730837) (lf 837759151492251678) (lf 945863679390826564) (lf 121508719730837)) (node (lf 4228309039) (lf 6641539518842936737816) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 9371873840927309676616) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 8781388847497343172622) (lf 3277083) (lf 3277083))) (node (node (lf 10920724719606218145828) (lf 927848737299611694) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1468220762757857351) (lf 7526983236581629083676) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255299691) (lf 1071934785297694734) (lf 8255299691) (lf 8255299691)) (node (lf 3547567) (lf 882786895388819476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918828891648401540) (lf 3244411) (lf 747687701452734500) (lf 918828891648401540)) (node (lf 16174686353) (lf 1144024267454660680) (lf 16174686353) (lf 16174686353)) (node (lf 1089988771796639938) (lf 7822230222052832739358) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1117028513516011702) (lf 137447611514922) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14362787998) (lf 927848735823216664) (lf 8781596026274342125606) (lf 14362787998)) (node (lf 33539064487963) (lf 6346364587667236257808) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869851) (lf 7822338320538517733428) (lf 6241869851) (lf 6241869851)) (node (lf 140204310388959) (lf 8781397853597086302220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095707) (lf 1135014319085289502) (lf 1108013059601662022) (lf 12819095707)) (node (lf 9371806279240076607646) (lf 7379481339386699038744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371950412022486253726) (lf 8043744299713359953998) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195173) (lf 1071934784022069262) (lf 3195173) (lf 3195173))) (node (node (lf 32438747504683) (lf 918833290969448500) (lf 32438747504683) (lf 32438747504683)) (node (lf 7181295693) (lf 8043564128240474112028) (lf 7181295693) (lf 7181295693)) (node (lf 62129856929871) (lf 141297579278362) (lf 62129856929871) (lf 62129856929871)) (node (lf 3260747) (lf 1044916484390305812) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1351813) (lf 3473751) (lf 747682203894595610) (lf 1351813)) (node (lf 1433647) (lf 927841589735833654) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8855274910680699322396) (lf 7449731143) (lf 7449731143)) (node (lf 13577380161131920359472) (lf 90170758348836) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 734173610343907344) (lf 1107975676205875236) (lf 1187857)) (node (lf 12148056213) (lf 1117005968225271886) (lf 12148056213) (lf 12148056213)) (node (lf 14295802005) (lf 9298140884738121613342) (lf 14295802005) (lf 14295802005)) (node (lf 69827377979451) (lf 141302814277702) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1270064576834273307) (lf 878304192388087836) (lf 127550328717354) (lf 1270064576834273307)) (node (lf 137451571470490) (lf 7895918111459421437968) (lf 137451571470490) (lf 137451571470490)) (node (lf 1126021967331868826) (lf 9371900852629469298742) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3416479) (lf 9076743917160580661260) (lf 3416479) (lf 3416479))) (node (node (lf 1368227) (lf 1134999476013858856) (lf 1368227) (lf 1368227)) (node (lf 1548465) (lf 7896107267041817853976) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 725164211797442572) (lf 1810593) (lf 1810593)) (node (lf 3457327) (lf 8560235084195285319694) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490135173) (lf 3260771) (lf 882790193923768346) (lf 13490135173)) (node (lf 131404458746023) (lf 918841538850160698) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 9298113862040845713436) (lf 5436465225) (lf 5436465225)) (node (lf 16712098005) (lf 141298384584742) (lf 16712098005) (lf 16712098005))) (node (node (lf 1220629) (lf 963859940119330832) (lf 9224416962136467374116) (lf 1220629)) (node (lf 135802505322663) (lf 981902379597906006) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038163) (lf 9371846801737359360040) (lf 14967038163) (lf 14967038163)) (node (lf 1135045111048782010) (lf 639588116256112652) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 51129237069837) (lf 1116999920441557020) (lf 1126007667169984562) (lf 51129237069837)) (node (lf 16980091067) (lf 7379400274593406222360) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 9298113878533520130106) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 7748326143371455447054) (lf 3522833) (lf 3522833))) (node (node (lf 1324087980348211239) (lf 981891932693938220) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521466949) (lf 9298140881439586730008) (lf 178126521466949) (lf 178126521466949)) (node (lf 66527500509225) (lf 738678859104550926) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 9224065672569438814228) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1206988891270283277) (lf 3211639) (lf 1125984577425817626) (lf 1206988891270283277)) (node (lf 3288670225) (lf 927851487487967304) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 7379472335485979164702) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 4697964577) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954848893111279748) (lf 878296495538143256) (lf 1107976775717503014) (lf 954848893111279748)) (node (lf 12416639145) (lf 1135039058432458864) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 9371846805035894243374) (lf 14564384969) (lf 14564384969)) (node (lf 69827243729007) (lf 9224065668171392303116) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8117414157133615939732) (lf 918823944785068062) (lf 1126007667170000964) (lf 8117414157133615939732)) (node (lf 8523341871) (lf 7600770210677578252312) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 9150548940839411433544) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 7231871352502177021966) (lf 3391773) (lf 3391773))) (node (node (lf 128104447402149) (lf 981880387217866798) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 8855148809891132719132) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 88520618557460) (lf 8255266859) (lf 8255266859)) (node (lf 3293509) (lf 1071938082556952596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2080514063) (lf 3391869) (lf 8560036937906308562980) (lf 2080514063)) (node (lf 168229171789875) (lf 954875284275494988) (lf 168229171789875) (lf 168229171789875)) (node (lf 48933972369477) (lf 8043600158137004769310) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070710259417144) (lf 10805100594) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330573028833030774804) (lf 981874339165716504) (lf 9076870032243798425638) (lf 10330573028833030774804)) (node (lf 34638576115739) (lf 7822104113566684741648) (lf 34638576115739) (lf 34638576115739)) (node (lf 6107586587) (lf 9371864822732938641460) (lf 6107586587) (lf 6107586587)) (node (lf 9445881521099734106302) (lf 76970511908876) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365592731) (lf 810740302842593320) (lf 9224444009022999085138) (lf 122608365592731)) (node (lf 516129) (lf 7379508360984463310872) (lf 516129) (lf 516129)) (node (lf 761945) (lf 9298122900026426048596) (lf 761945) (lf 761945)) (node (lf 3326245) (lf 78070023602190) (lf 3326245) (lf 3326245))) (node (node (lf 1417261) (lf 954862087988478004) (lf 1417261) (lf 1417261)) (node (lf 181426532859980) (lf 7527082315773431414812) (lf 181426532859980) (lf 181426532859980)) (node (lf 62129856700463) (lf 882794047985975322) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440973) (lf 8781596016378737475604) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 13221601413) (lf 3440987) (lf 8560036932408750424090) (lf 13221601413)) (node (lf 26941189316623) (lf 963870386754863158) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271330831) (lf 7822320292945868685340) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192074449) (lf 882795691481792545) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389090458612408334) (lf 783715955024183312) (lf 8560172045895129923620) (lf 10035389090458612408334)) (node (lf 65424767508531) (lf 1144027565989544014) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 7379481348182792060968) (lf 65426915254343) (lf 65426915254343)) (node (lf 13946306041455445885018) (lf 1157552661676752978) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120409073885339) (lf 918841536836894748) (lf 1071972167417741354) (lf 120409073885339)) (node (lf 4094124077) (lf 6862999522521609830416) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 7822320309438543102010) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 666610812995141646) (lf 3547567) (lf 3547567))) (node (node (lf 160532187643941) (lf 819749701120606252) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515681) (lf 7822338305145354944536) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 141296639754252) (lf 2105553) (lf 2105553)) (node (lf 3195187) (lf 9076842997451894620174) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13490266257) (lf 3211625) (lf 1071941381091901466) (lf 13490266257)) (node (lf 1071961176731410598) (lf 963872585778118714) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965261) (lf 9150566931048665137180) (lf 7583965261) (lf 7583965261)) (node (lf 16980582581) (lf 882796797234806822) (lf 16980582581) (lf 16980582581))) (node (node (lf 46732801187861) (lf 1080953530431176720) (lf 882796790993469478) (lf 46732801187861)) (node (lf 1515577) (lf 1135024764781297750) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9150548923247225389096) (lf 1777753) (lf 1777753)) (node (lf 1711438235534573628) (lf 8781289767206029213708) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 85837127663781805736230924) (lf 1144021518205829148) (lf 135247849635890) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 7895909108658213191704) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 9150566947541339553850) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 9224065669270903930894) (lf 3293461) (lf 3293461))) (node (node (lf 100066833784994) (lf 810743601377476654) (lf 100066833784994) (lf 100066833784994)) (node (lf 7822338331541218279556) (lf 9372080980121890029592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803241) (lf 78068144414734) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 7748371182666264117268) (lf 3522875) (lf 3522875)))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 9224317877447106904090) (lf 95118293082253)) (node (lf 11879702697) (lf 963880284506996808) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 7895981169550786134046) (lf 1728595) (lf 1728595)) (node (lf 1684415537855774774) (lf 141301337702442) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12282224793) (lf 819744752580083736) (lf 8781532975879558823974) (lf 12282224793)) (node (lf 12416622745) (lf 1135043456478969976) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 7527109350565335220276) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 7748371178268217606156) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882915343) (lf 954852741804097566) (lf 9224416979728653418564) (lf 52228882915343)) (node (lf 12819325087) (lf 8855148807692109463576) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 9371927884122838220872) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 8781397854696597929998) (lf 3522845) (lf 3522845))) (node (node (lf 128105521160359) (lf 1135002774548742190) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 8043537106642709839900) (lf 128107132035269) (lf 128107132035269)) (node (lf 16174915757) (lf 141297176854548) (lf 16174915757) (lf 16174915757)) (node (lf 3375433) (lf 81368558485524) (lf 3375433) (lf 3375433)))) (node (node (node (lf 43433863553039) (lf 3506557) (lf 90163309264932) (lf 43433863553039)) (node (lf 33538661834789) (lf 1080976071694614604) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544200349672429731860) (lf 8855274911780210950174) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130793) (lf 130850541649970) (lf 16712130793) (lf 16712130793))) (node (node (lf 14563877013) (lf 1134996726496591896) (lf 115454224252970) (lf 14563877013)) (node (lf 67624193450011) (lf 5829873768000938803216) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003542139091) (lf 9371900851529957670964) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 945832893065084940) (lf 2105473) (lf 2105473))) (node (node (lf 122608365592719) (lf 900812295390167080) (lf 122608365592719) (lf 122608365592719)) (node (lf 499745) (lf 8043591147639215128600) (lf 499745) (lf 499745)) (node (lf 729121) (lf 9372026971011221946454) (lf 729121) (lf 729121)) (node (lf 3522857) (lf 1107963581577969678) (lf 3522857) (lf 3522857))) (node (node (lf 24741897609229) (lf 981891933230809140) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241755205) (lf 9297969746852769595420) (lf 6241755205) (lf 6241755205)) (node (lf 140203907735759) (lf 945840589646340122) (lf 140203907735759) (lf 140203907735759)) (node (lf 3162451) (lf 9224443974938138624020) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 319503) (lf 3440993) (lf 84665751126042) (lf 319503)) (node (lf 61026049810447) (lf 1116992774085738550) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783577295) (lf 7822338307344378200092) (lf 130856783577295) (lf 130856783577295)) (node (lf 9445818464106941382832) (lf 141298250596388) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114908697059469) (lf 878304191582781456) (lf 945846087204782116) (lf 114908697059469)) (node (lf 65425170161703) (lf 981901280086278228) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907527) (lf 7379535391378320605224) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140467) (lf 1157555961688080488) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 981886983952629915) (lf 954870333855924252) (lf 1108016358136594474) (lf 981886983952629915)) (node (lf 4094074909) (lf 9372080975723843518480) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 9371846811632964010042) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 8781316789903305113614) (lf 3244301) (lf 3244301))) (node (node (lf 774711505958748292) (lf 900827139401121836) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 2105505) (lf 7896134288639582126104) (lf 2105505) (lf 2105505)) (node (lf 1990851) (lf 88520081850380) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 6125012668180596998164) (lf 3326259) (lf 3326259)))) (node (node (node (lf 109962438246532) (lf 3309935) (lf 7748515301152875118618) (lf 109962438246532)) (node (lf 1450033) (lf 1080971125435793466) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 9372080982320913285148) (lf 7583965201) (lf 7583965201)) (node (lf 138555110080692) (lf 945847192018108454) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 1243039680132481045) (lf 1144003925214478352) (lf 1071947978161602598) (lf 1243039680132481045)) (node (lf 8120639543) (lf 1080983770423492698) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 9372080988917983051816) (lf 5973401625) (lf 5973401625)) (node (lf 16980599005) (lf 666609713483513868) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506572230797) (lf 878296495940796446) (lf 1071984262045827122) (lf 121506572230797)) (node (lf 4228341815) (lf 9371648634557661675544) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 9298276008120105762874) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 7231862345302922264590) (lf 3424537) (lf 3424537))) (node (node (lf 31338833174565) (lf 900827139535339566) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 6641539521041959993372) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549880488) (lf 1157532865903755278) (lf 136355549880488) (lf 136355549880488)) (node (lf 3440961) (lf 747678906701889556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 9076870025646728658970) (lf 112711552835717)) (node (lf 11879686289) (lf 1080973874818842696) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596499) (lf 6862999530218191224862) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775308983) (lf 135247849406497) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12215107736) (lf 900827138058944536) (lf 1071947978161831974) (lf 12215107736)) (node (lf 16711622809) (lf 1144052856904466556) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 7896107282434980642868) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889919) (lf 7231871351402665394188) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960982613844549658) (lf 981891931754414110) (lf 1071972167417741382) (lf 10551960982613844549658)) (node (lf 17114325175) (lf 7600833261072361553944) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 9298113888429124780108) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 882783596853936142) (lf 3473695) (lf 3473695))) (node (node (lf 15637749925) (lf 837768497676632116) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 7822194192156302082076) (lf 15638077641) (lf 15638077641)) (node (lf 16107798700) (lf 738675003700289562) (lf 16107798700) (lf 16107798700)) (node (lf 3539273) (lf 882786895523250196) (lf 3539273) (lf 3539273)))) (node (node (node (lf 96217938927759) (lf 3408255) (lf 1044925280483098660) (lf 96217938927759)) (node (lf 11363464596172608782372) (lf 1144026466477916236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14832804051) (lf 8043681222930297585694) (lf 14832804051) (lf 14832804051)) (node (lf 136905775456441) (lf 107762944622660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393365) (lf 878288799225069596) (lf 137447141163050) (lf 12416393365)) (node (lf 67623924883483) (lf 6346391609265000529936) (lf 67623924883483) (lf 67623924883483)) (node (lf 122610245066907) (lf 9371927873127721943092) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 882782497476739084) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 927833893154439208) (lf 270365) (lf 270365)) (node (lf 401441) (lf 9371765728147973521432) (lf 401441) (lf 401441)) (node (lf 1827037) (lf 9372063002007264231514) (lf 1827037) (lf 1827037)) (node (lf 3260715) (lf 8781532962685419290638) (lf 3260715) (lf 3260715))) (node (node (lf 97318390243469) (lf 1135014320561684532) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 7527091322972686172188) (lf 14027432133) (lf 14027432133)) (node (lf 139654084813006) (lf 1107974029354909722) (lf 139654084813006) (lf 139654084813006)) (node (lf 3293523) (lf 738675004639838234) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 13020446852) (lf 3359063) (lf 9076536759274302636058) (lf 13020446852)) (node (lf 11611185293) (lf 900827140072210486) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989720716) (lf 7527109337371195686940) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577380161132323209264) (lf 747687708901818404) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 113260302041231) (lf 734170311808974864) (lf 90164651507748) (lf 113260302041231)) (node (lf 103915996881045) (lf 981897979403911246) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368533) (lf 8043744273325080887326) (lf 14564368533) (lf 14564368533)) (node (lf 9445854497302006923448) (lf 1107993268392067105) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50029859676187) (lf 878300893853155356) (lf 1107993268392067114) (lf 50029859676187)) (node (lf 104466222637210) (lf 7526983229984559317008) (lf 104466222637210) (lf 104466222637210)) (node (lf 9224371956933029675162) (lf 9371846809433940754486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 1125976880844423180) (lf 3187075) (lf 3187075))) (node (node (lf 1319065) (lf 981891932425502760) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 7896044216647034552344) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 88520082333708) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 1071934784022298638) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11342585989) (lf 3162467) (lf 1071941381091835930) (lf 11342585989)) (node (lf 131403519221927) (lf 900822190994817082) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783569038) (lf 8043708243428550230044) (lf 130856783569038) (lf 130856783569038)) (node (lf 16577880275) (lf 91262283989025) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940557) (lf 927831143100301328) (lf 8781596025174830497828) (lf 14026940557)) (node (lf 135802102669479) (lf 1144030864524427348) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 9371783751342576058408) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663513306) (lf 1157562559160598638) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 33537051025429) (lf 1080953531236483100) (lf 1044942872669356082) (lf 33537051025429)) (node (lf 12685107381) (lf 6641530511643681980440) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 8043708259921224646714) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 693632411296284686) (lf 3440913) (lf 3440913))) (node (node (lf 3154452519) (lf 954870334929666092) (lf 3154452519) (lf 3154452519)) (node (lf 46734412161093) (lf 8043744270026546003992) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 725160913396727822) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408183) (lf 7748326146669990330388) (lf 3408183) (lf 3408183)))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 1044919782925189146) (lf 42333143965709)) (node (lf 3288703017) (lf 918844286085726280) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 7895963155152276619294) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 17247387690) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117108525670533) (lf 878288798956634136) (lf 945847186716246054) (lf 117108525670533)) (node (lf 8120639529) (lf 1144034163059310682) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 7600959373956556062766) (lf 5973286937) (lf 5973286937)) (node (lf 2072765) (lf 693631311784656908) (lf 2072765) (lf 2072765))) (node (node (lf 121508719730829) (lf 878304192522305566) (lf 1044942872669372484) (lf 121508719730829)) (node (lf 4228309023) (lf 6862900447727854010392) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9298113886230101524552) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 9224110705267177717774) (lf 3293467) (lf 3293467))) (node (node (lf 10920940896786848227366) (lf 954858789453594670) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1646665) (lf 7600770212876601507868) (lf 1646665) (lf 1646665)) (node (lf 909419) (lf 725164212334313492) (lf 909419) (lf 909419)) (node (lf 3178821) (lf 81368558419988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 918828892453732493) (lf 3277179) (lf 7231871364596804927524) (lf 918828892453732493)) (node (lf 8855234388183685070992) (lf 1144024269602144328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1089990970819895490) (lf 7896017198347805163550) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1144050111280234678) (lf 141304022384682) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1253401) (lf 954852741401444376) (lf 9224317884044176670758) (lf 1253401)) (node (lf 67624059232307) (lf 6420151563962208682000) (lf 67624059232307) (lf 67624059232307)) (node (lf 6376087635) (lf 7896125296833490157620) (lf 6376087635) (lf 6376087635)) (node (lf 140204310388927) (lf 9076545758776975998988) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966579355) (lf 1144003926154002462) (lf 1108016358136594502) (lf 14966579355)) (node (lf 516157) (lf 7527055291976643887128) (lf 516157) (lf 516157)) (node (lf 778333) (lf 9298122896727891165262) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 1107963581577904142) (lf 3227941) (lf 3227941))) (node (node (lf 1342130966160048171) (lf 918841538447507508) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 7181393997) (lf 6715425576528734748700) (lf 7181393997) (lf 7181393997)) (node (lf 62129856929839) (lf 88521021210650) (lf 62129856929839) (lf 62129856929839)) (node (lf 3293515) (lf 1071938082557181972) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1613957) (lf 3490135) (lf 7231871359099246788634) (lf 1613957)) (node (lf 26941189349415) (lf 927848737836482614) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181903) (lf 9150422815860589019164) (lf 5302181903) (lf 5302181903)) (node (lf 16175194345) (lf 90163309215777) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035244966473436872716) (lf 878288798419763216) (lf 1125990074983792676) (lf 10035244966473436872716)) (node (lf 846777897163456660) (lf 1117005970372755534) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8117540287063797563540) (lf 9371927861033094037534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727731871803) (lf 141303216980038) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1270064576834289691) (lf 900809546141335580) (lf 130849266253866) (lf 1270064576834289691)) (node (lf 137451705688218) (lf 8043492064049366286352) (lf 137451705688218) (lf 137451705688218)) (node (lf 1810525) (lf 9372026953419035902006) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 9224317869750525509644) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1144006675268616232) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 8043681219631762702360) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 747686058225090572) (lf 1777873) (lf 1777873)) (node (lf 3506479) (lf 8781596013080202592270) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13490266245) (lf 3309923) (lf 84667093368858) (lf 13490266245)) (node (lf 131403384938639) (lf 927843788759089210) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 9371900838335818137628) (lf 7583965263) (lf 7583965263)) (node (lf 16980533461) (lf 91262820859937) (lf 16980533461) (lf 16980533461))) (node (node (lf 29139004497941) (lf 963877532305375248) (lf 9224443983734231646244) (lf 29139004497941)) (node (lf 16577454263) (lf 1080981569252753494) (lf 16577454263) (lf 16577454263)) (node (lf 16577650899) (lf 8855364989270316662824) (lf 16577650899) (lf 16577650899)) (node (lf 1144052310303523002) (lf 639588117598289932) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 85835946946058649289785356) (lf 1134996726765027356) (lf 115454224416818) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 7526974227183351070744) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 9371900854828492554298) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 8559982882616152113166) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 1080958479508570156) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 9371927857734559154200) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361844068098120) (lf 738668412871671822) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1207006483456327693) (lf 3252619) (lf 8560235090792355086362) (lf 1207006483456327693)) (node (lf 7583703081) (lf 954873083104755784) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 7527046288075924013086) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923154006) (lf 10805100586) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 954862087519273109) (lf 783715955561054232) (lf 1125991174495420454) (lf 954862087519273109)) (node (lf 12416639129) (lf 1135039060579942512) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 9150666020136072118318) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 6125057699778824273932) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8117414157133615939724) (lf 918841536971112478) (lf 8781596042767016542276) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 7822131139562495524888) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 9298122893429356281928) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 747675608167006222) (lf 3440925) (lf 3440925))) (node (node (lf 11879653543) (lf 981891932828155950) (lf 11879653543) (lf 11879653543)) (node (lf 57730333745223) (lf 9150296715071022415900) (lf 57730333745223) (lf 57730333745223)) (node (lf 876587) (lf 882786899482673172) (lf 876587) (lf 876587)) (node (lf 3342661) (lf 1107966880112787476) (lf 3342661) (lf 3342661)))) (node (node (node (lf 3154255887) (lf 3416479) (lf 8781397866791225835556) (lf 3154255887)) (node (lf 168229171806259) (lf 963882481382768716) (lf 168229171806259) (lf 168229171806259)) (node (lf 46734814781461) (lf 7379535385880762466334) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259286072) (lf 8657616946) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1261056277933719577) (lf 981891931351760920) (lf 9224443984833743274022) (lf 1261056277933719577)) (node (lf 67624193450035) (lf 7895891089861657165840) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626072694811) (lf 7822347327737772490804) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099733975230) (lf 945832893065019404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819095695) (lf 819747502097350696) (lf 9224480037820018114642) (lf 12819095695)) (node (lf 1056831) (lf 7527082313574408159256) (lf 1056831) (lf 1056831)) (node (lf 761937) (lf 9372081013107238862932) (lf 761937) (lf 761937)) (node (lf 3211559) (lf 945833992576712718) (lf 3211559) (lf 3211559))) (node (node (lf 26941055131685) (lf 954870335466537012) (lf 26941055131685) (lf 26941055131685)) (node (lf 181426532859982) (lf 7822230220953321111580) (lf 181426532859982) (lf 181426532859982)) (node (lf 69826438094895) (lf 84667093229594) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457357) (lf 9076743921558627172372) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 11074183301) (lf 3318163) (lf 8781397861293667696666) (lf 11074183301)) (node (lf 34637770743847) (lf 981884785264377910) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 7896107269240841109532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074417) (lf 90164651393057) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035389090458612408332) (lf 810737552788455440) (lf 8781532974780047196196) (lf 10035389090458612408332)) (node (lf 34638307680295) (lf 1144027568137027662) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 8855220874082240544808) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306041455445884986) (lf 1126015363751493665) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 120409073901723) (lf 927831143905607708) (lf 1126015363751493674) (lf 120409073901723)) (node (lf 4094124061) (lf 8043618164838932889616) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 8855337977568157040698) (lf 6241869853) (lf 6241869853)) (node (lf 3358983) (lf 666610813532012558) (lf 3358983) (lf 3358983))) (node (node (lf 160532187676709) (lf 837764099630121004) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105529) (lf 8043699234030272217112) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 88520081686540) (lf 1712289) (lf 1712289)) (node (lf 3227955) (lf 9076870019049658892302) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13490266265) (lf 3211631) (lf 1107970178647736346) (lf 13490266265)) (node (lf 1071953480082833550) (lf 981886984287633466) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448785) (lf 9298140883638609985564) (lf 5436448785) (lf 5436448785)) (node (lf 16711852213) (lf 1157532867514368038) (lf 16711852213) (lf 16711852213))) (node (node (lf 1243022086335823893) (lf 1116982327450206224) (lf 91264163069990) (lf 1243022086335823893)) (node (lf 3825655861) (lf 1135024766928781398) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 9298140890235679752232) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227422780) (lf 9076437672385918910476) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86322065875085) (lf 756694358199435294) (lf 137447141326898) (lf 86322065875085)) (node (lf 16980091053) (lf 8043483061248158040088) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9298140900131284402234) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 6125057700878335901710) (lf 3326229) (lf 3326229))) (node (node (lf 100067236438178) (lf 819750800632234030) (lf 100067236438178) (lf 100067236438178)) (node (lf 918844288368394372) (lf 6198817663272125448220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789159081) (lf 88520215838734) (lf 132506789159081) (lf 132506789159081)) (node (lf 3350935) (lf 747678904822841364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 8781695098869074690074) (lf 112710479126669)) (node (lf 11879702673) (lf 981894680869027912) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 8043555122140730982430) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538359) (lf 127550328487969) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14429708441) (lf 837759151089598488) (lf 9076680881059448520742) (lf 14429708441)) (node (lf 16711622837) (lf 1135043458626453624) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 7896044232040197341236) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 9224110704167666089996) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52231030431771) (lf 954870333990141982) (lf 9224444001326417690692) (lf 52231030431771)) (node (lf 17114325179) (lf 9371657641756916432920) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 9372026963314640552008) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 9076545759876487626766) (lf 3359007) (lf 3359007))) (node (node (lf 15637749927) (lf 1135014320159031342) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 6641602571436743295004) (lf 14027399365) (lf 14027399365)) (node (lf 16980222125) (lf 1157540562887917588) (lf 16980222125) (lf 16980222125)) (node (lf 3424585) (lf 945837291111596052) (lf 3424585) (lf 3424585)))) (node (node (node (lf 3154370575) (lf 3539325) (lf 882795691481841700) (lf 3154370575)) (node (lf 33538661834773) (lf 1117004868713644108) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544200348022960848916) (lf 9150422816960100646942) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130777) (lf 137447141163041) (lf 16712130777) (lf 16712130777))) (node (node (lf 1515673) (lf 1135014318682636312) (lf 127550328553514) (lf 1515673)) (node (lf 32439015923739) (lf 6862891436130552741904) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 8043744285419708792884) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 1071933684510507020) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843104910) (lf 900827139132686376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 9297969744653746339864) (lf 466993) (lf 466993)) (node (lf 1056849) (lf 9372081014206750490710) (lf 1056849) (lf 1056849)) (node (lf 3162411) (lf 1125977980355887118) (lf 3162411) (lf 3162411))) (node (node (lf 26941055082509) (lf 1080962877555081268) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 9371756723147742019612) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735727) (lf 945844442769276954) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195219) (lf 9224480003735157653524) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 581647) (lf 3473761) (lf 882790193923702810) (lf 581647)) (node (lf 61026049777679) (lf 1135007172595253302) (lf 61026049777679) (lf 61026049777679)) (node (lf 122059751022734) (lf 7896125283639350624284) (lf 122059751022734) (lf 122059751022734)) (node (lf 2023667) (lf 945846087204503585) (lf 2023667) (lf 2023667))) (node (node (lf 11879456911) (lf 900809545336029200) (lf 1071946878650204196) (lf 11879456911)) (node (lf 11437260579666835947558) (lf 1080980469741125716) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 103367511432038939215151174) (lf 8043618178033072422952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204713140443) (lf 1108013059601661985) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119859250954395) (lf 963859940924637212) (lf 1126030756914511914) (lf 119859250954395)) (node (lf 8389107765) (lf 5829873772398985314328) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 7822338323837052616762) (lf 8389369933) (lf 8389369933)) (node (lf 3260685) (lf 9076464695083194810382) (lf 3260685) (lf 3260685))) (node (node (lf 810740302977712260) (lf 918841537910636588) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 9445588753034933305504) (lf 7896161310237346398232) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990819) (lf 76974471561228) (lf 1990819) (lf 1990819)) (node (lf 3391797) (lf 693635709294297108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 109962438312068) (lf 3375473) (lf 8781532969282489057306) (lf 109962438312068)) (node (lf 3288719405) (lf 1116994973108994106) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 6420223629252828135454) (lf 14027448525) (lf 14027448525)) (node (lf 136355683926196) (lf 1157552658723962918) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 1243039680132513813) (lf 1144021517400522768) (lf 1107976775717437478) (lf 1243039680132513813)) (node (lf 3825639465) (lf 1117012565295038554) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 7527109346167288709164) (lf 5973385289) (lf 5973385289)) (node (lf 16980598973) (lf 666609715362562060) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730843) (lf 783715955963707422) (lf 1108013059601662002) (lf 121508719730843)) (node (lf 4228341807) (lf 6198817661073102192664) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 9372062984415078187066) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 738668408912248846) (lf 3490073) (lf 3490073))) (node (node (lf 57727112241189) (lf 918829992434565166) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 6715326497336932417564) (lf 5302198343) (lf 5302198343)) (node (lf 131957033337000) (lf 88520216068110) (lf 131957033337000) (lf 131957033337000)) (node (lf 3473729) (lf 7748380189865518874644) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 9224443978236673507354) (lf 112711552966797)) (node (lf 16174686381) (lf 1117002669690388552) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 7379508364282998194206) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 141303753916458) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14362591384) (lf 918823944382414872) (lf 1107976775717666854) (lf 14362591384)) (node (lf 9150418326558640242840) (lf 5756068777307456864272) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150562459341049888920) (lf 8043681235024925491252) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578824415) (lf 747674508655378444) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 86441664369572614550798350) (lf 1080953531370700830) (lf 1108000964973576262) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 7895981166252251250712) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 9298122895628379537484) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 78070023536654) (lf 3490079) (lf 3490079))) (node (node (lf 15637815465) (lf 878304193998700596) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 8043555121041219354652) (lf 15638143177) (lf 15638143177)) (node (lf 138554572898476) (lf 738678859909857306) (lf 138554572898476) (lf 138554572898476)) (node (lf 3162443) (lf 7748515297854340235284) (lf 3162443) (lf 3162443)))) (node (node (node (lf 113810124972175) (lf 3441023) (lf 1071946878649974820) (lf 113810124972175)) (node (lf 11363464596172608782356) (lf 1144026468625399884) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14295916741) (lf 8043699237328807100446) (lf 14295916741) (lf 14295916741)) (node (lf 136905775325369) (lf 141300398080068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877013) (lf 756694358065217564) (lf 107756837699626) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 6420178585559972954128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003676356763) (lf 9372080995515052818484) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 7748515293456293724172) (lf 2105599) (lf 2105599))) (node (node (lf 270361) (lf 954855490918711336) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 7379535382582227583000) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 9372081016405773746266) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 9076680867865308987406) (lf 3309867) (lf 3309867))) (node (node (lf 11879686309) (lf 1144013272338382900) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 7822239228152575868956) (lf 14027432077) (lf 14027432077)) (node (lf 139654084812974) (lf 1125984577425514522) (lf 139654084812974) (lf 139654084812974)) (node (lf 3342675) (lf 7231862351899992031258) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 1155205) (lf 3408215) (lf 9224110711864247484442) (lf 1155205)) (node (lf 12684992653) (lf 918834390481076278) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 7822257242551085383708) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323012656) (lf 1157516374705487908) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113261375783055) (lf 878285499884830736) (lf 945846087204618276) (lf 113261375783055)) (node (lf 12685058213) (lf 981897981551394894) (lf 12685058213) (lf 12685058213)) (node (lf 14832804037) (lf 8855419026968287068190) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 1126007667169984545) (lf 2056315) (lf 2056315))) (node (node (lf 50031738724379) (lf 819744752848519196) (lf 1126007667169984554) (lf 50031738724379)) (node (lf 137451705696443) (lf 7600770206279531741200) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051418) (lf 9298077847537477845046) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3252619) (lf 8560235083095773691916) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 1080956280485314600) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 8043618169236979400728) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 137449759055994) (lf 1810641) (lf 1810641)) (node (lf 3522861) (lf 1107963581578133518) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13490069637) (lf 3195235) (lf 1107970178647670810) (lf 13490069637)) (node (lf 131403519221903) (lf 900827140340645946) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 7896161312436369653788) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 91270269976614) (lf 16846315731) (lf 16846315731))) (node (node (lf 14027202705) (lf 927848735286345744) (lf 9076743930354720194596) (lf 14027202705)) (node (lf 16577405111) (lf 1144030866671910996) (lf 16577405111) (lf 16577405111)) (node (lf 14564384979) (lf 7600959370658021179432) (lf 14564384979) (lf 14564384979)) (node (lf 1144052860663513274) (lf 1126035157578367094) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 51129237069845) (lf 1080971123422527516) (lf 1071964470836232242) (lf 51129237069845)) (node (lf 12685107373) (lf 6715317487938654404632) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 7896161328929044070458) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 7231817309306648477710) (lf 3457297) (lf 3457297))) (node (node (lf 3691323431) (lf 963864889196724268) (lf 3691323431) (lf 3691323431)) (node (lf 178125984563269) (lf 9298122867041077215256) (lf 178125984563269) (lf 178125984563269)) (node (lf 66528037642281) (lf 725164211931660302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 8559982885914686996500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42334217707533) (lf 3506545) (lf 1071941381092065306) (lf 42334217707533)) (node (lf 3288702993) (lf 918844288233209928) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 8043537107742221467678) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 107756703268897) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117110136348821) (lf 756694357796782104) (lf 1044926379994791974) (lf 117110136348821)) (node (lf 8120639513) (lf 1144034165206794330) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 8855337970971087274030) (lf 8120901657) (lf 8120901657)) (node (lf 16980353213) (lf 693631313126834188) (lf 16980353213) (lf 16980353213))) (node (node (lf 6936696433977169445004) (lf 900809546275553310) (lf 1071964470836248644) (lf 6936696433977169445004)) (node (lf 8523341879) (lf 7379409281792660979736) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 8043744296414825070664) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 747675606287958030) (lf 3326235) (lf 3326235))) (node (node (lf 10920940896786848227364) (lf 954870335063883822) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 44535120453701) (lf 7822131141761518780444) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 738671705165406228) (lf 7449960491) (lf 7449960491)) (node (lf 3195205) (lf 945837291111530516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 918828892453707908) (lf 3309947) (lf 747687702794911780) (lf 918828892453707908)) (node (lf 32439284441139) (lf 927853684363739212) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 8043591150937750011934) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 107762944606258) (lf 2039929) (lf 2039929))) (node (node (lf 1261038684137005076) (lf 963859940656201752) (lf 8781695105466144456742) (lf 1261038684137005076)) (node (lf 67624059232283) (lf 6641512492847125954576) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626341195859) (lf 8043699249423435006004) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204310257855) (lf 9224119711366920847372) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 105014032031887) (lf 774711505823563816) (lf 1126035154961088582) (lf 105014032031887)) (node (lf 516153) (lf 7822203197156533583896) (lf 516153) (lf 516153)) (node (lf 778321) (lf 9371909873022863589454) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 1125977980355821582) (lf 3260709) (lf 3260709))) (node (node (lf 1342130966965354539) (lf 927840490224205876) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246157188972620) (lf 6862999529118679597084) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 69826572574799) (lf 84671052791834) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342667) (lf 1107966880113016852) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 10000375941) (lf 3539287) (lf 747682205236772890) (lf 10000375941)) (node (lf 26941189349391) (lf 954863187500105782) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989263) (lf 9297996768450533867548) (lf 6375989263) (lf 6375989263)) (node (lf 16175194321) (lf 90170758414372) (lf 16175194321) (lf 16175194321))) (node (node (lf 10035389081661512728588) (lf 756694357259911184) (lf 882795691616272420) (lf 10035389081661512728588)) (node (lf 1499191) (lf 1135020366734786638) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9372026940224896368670) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 135248588226630) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008792731) (lf 900827138327379996) (lf 135247849635882) (lf 102815008792731)) (node (lf 1548349) (lf 9297870661063897497616) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 9372062982216054931510) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 9224443970540092112908) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 783720904101576748) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 9298059816646293913624) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 76968632786956) (lf 2105561) (lf 2105561)) (node (lf 3522863) (lf 9224317870850037137422) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11342651537) (lf 3342691) (lf 945840589646479386) (lf 11342651537)) (node (lf 131404458745999) (lf 954865386523361338) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465169) (lf 9298122869240100470812) (lf 5436465169) (lf 5436465169)) (node (lf 16980533429) (lf 91270270042150) (lf 16980533429) (lf 16980533429))) (node (node (lf 46731190542357) (lf 981874338628845584) (lf 9224480012531250675748) (lf 46731190542357)) (node (lf 16577388711) (lf 1080981571400237142) (lf 16577388711) (lf 16577388711)) (node (lf 16577716439) (lf 9150512894450206359592) (lf 16577716439) (lf 16577716439)) (node (lf 2072701) (lf 7748272099076415275020) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 1135014318951071772) (lf 127550328717362) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 7600761203478323494936) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 9298122885732774887482) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 8781343811501069385742) (lf 3227925) (lf 3227925))) (node (node (lf 819750800968704162) (lf 1135001675037114412) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 117111747289221) (lf 9372026936926361485336) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361843598065704) (lf 747686058359308302) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391803) (lf 738671705568083988) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1207006484530069517) (lf 3277175) (lf 8781596019677272358938) (lf 1207006484530069517)) (node (lf 7583703057) (lf 954873085252239432) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 7600833264370896437278) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923153974) (lf 17247551530) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 954862087250813060) (lf 878297595049787416) (lf 882796791127900198) (lf 954862087250813060)) (node (lf 16711622839) (lf 1144046257687216240) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 7822239241346715402292) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747966) (lf 738667307521572876) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8117414157133615890572) (lf 927831144039825438) (lf 9076743947946906239044) (lf 8117414157133615890572)) (node (lf 12819325111) (lf 7895918115857467949080) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 9371909869724328706120) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 7748380186566983991310) (lf 3473693) (lf 3473693))) (node (node (lf 128104984289447) (lf 1080959579020197934) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532535098593321030) (lf 9297870667660967264284) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16980517069) (lf 81368558346260) (lf 16980517069) (lf 16980517069)) (node (lf 3211591) (lf 1125981278890704916) (lf 3211591) (lf 3211591)))) (node (node (node (lf 25840603766799) (lf 3441021) (lf 9076545771971115532324) (lf 25840603766799)) (node (lf 1482805) (lf 981896879892283468) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 7822257243650597011486) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 113643749955258445145505848) (lf 115459526115378) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774804) (lf 1080953530968047640) (lf 107756703334442) (lf 10330573028833030774804)) (node (lf 34638576050203) (lf 8043465042451602014224) (lf 34638576050203) (lf 34638576050203)) (node (lf 8255135771) (lf 7896161325630509187124) (lf 8255135771) (lf 8255135771)) (node (lf 9445881521099197104318) (lf 1125976880844193804) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966579343) (lf 837761900606865448) (lf 9076870068527682142312) (lf 14966579343)) (node (lf 499769) (lf 7822230218754297856024) (lf 499769) (lf 499769)) (node (lf 761889) (lf 9298140915524447191126) (lf 761889) (lf 761889)) (node (lf 3408169) (lf 1044913185855258638) (lf 3408169) (lf 3408169))) (node (node (lf 26941055131661) (lf 963869287243235380) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 7896017197248293535772) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 88521021374490) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3490125) (lf 9224317874148572020756) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221666949) (lf 3375457) (lf 9076545766473557393434) (lf 13221666949)) (node (lf 25841409253391) (lf 981891933365026870) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 9298059818845317169180) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175145169) (lf 90170758578212) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731956877) (lf 819744752043212816) (lf 9076680879959936892964) (lf 9731956877)) (node (lf 65425170161715) (lf 963886879429279828) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907539) (lf 9150368779262130241576) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946297033705294348346) (lf 1126015366369067090) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 102265185861787) (lf 927848736091652124) (lf 1071984262045827114) (lf 102265185861787)) (node (lf 8389107771) (lf 9298113855443775946768) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 9150485882748046737466) (lf 6241820749) (lf 6241820749)) (node (lf 3424519) (lf 666610814874189838) (lf 3424519) (lf 3424519))) (node (node (lf 99517413531813) (lf 878304193461829676) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 9298077831044803428376) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 882782497342234636) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277107) (lf 9224443971639603740686) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92369178460292) (lf 3244399) (lf 1125984577425653786) (lf 92369178460292)) (node (lf 1071961176731410574) (lf 981891933633462330) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 9371927859933582409756) (lf 7583965257) (lf 7583965257)) (node (lf 16980287669) (lf 91270270205990) (lf 16980287669) (lf 16980287669))) (node (node (lf 1243039678521868309) (lf 1134996725959720976) (lf 945847186716180518) (lf 1243039678521868309)) (node (lf 3825655849) (lf 1144031964036055126) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 9371927866530652176424) (lf 5973401673) (lf 5973401673)) (node (lf 1711438235534327868) (lf 9224011624975863758860) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 103914386186389) (lf 878294296917508126) (lf 1071972167417741362) (lf 103914386186389)) (node (lf 16980091037) (lf 8855139800492854706200) (lf 16980091037) (lf 16980091037)) (node (lf 9298154428528259072156) (lf 9371927876426256826426) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375385) (lf 738668407033200654) (lf 3375385) (lf 3375385))) (node (node (lf 1384489) (lf 837765199141748782) (lf 1384489) (lf 1384489)) (node (lf 954873085387358340) (lf 6346391615862070296604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835670185) (lf 88520215904270) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375425) (lf 747678905359712276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 9076843004048964386842) (lf 112711552868493)) (node (lf 16174686383) (lf 981894683016511560) (lf 16174686383) (lf 16174686383)) (node (lf 185823237144659) (lf 6641611579735509680158) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672215) (lf 141302814277674) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429905049) (lf 878304192119652376) (lf 9224254833649393369126) (lf 14429905049)) (node (lf 12416524441) (lf 1144050655733727352) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 8043618184630142189620) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889967) (lf 747674506776330252) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10551816850933027127310) (lf 963859941058854942) (lf 9224480030123436720196) (lf 10551816850933027127310)) (node (lf 12819292335) (lf 6862945483724127797272) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 9372081006510169096264) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 9224119712466432475150) (lf 3408159) (lf 3408159))) (node (node (lf 11879653541) (lf 1144009973803499566) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 6862963500321660567580) (lf 14564270277) (lf 14564270277)) (node (lf 16913400012) (lf 1157552657516003348) (lf 16913400012) (lf 16913400012)) (node (lf 3457353) (lf 1071938082557018132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5301854223) (lf 3359103) (lf 90164651442212) (lf 5301854223)) (node (lf 29140480991253) (lf 1135019267223158860) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200349672429617172) (lf 9297996769550045495326) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130745) (lf 137449758998578) (lf 16712130745) (lf 16712130745))) (node (node (lf 1777817) (lf 1144003925751349272) (lf 130849266090026) (lf 1777817)) (node (lf 67623924949035) (lf 8043483056850111528976) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139035) (lf 9298122882434240004148) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 1107962482066341900) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 918826693899681832) (lf 1318945) (lf 1318945)) (node (lf 466977) (lf 9371756720948718764056) (lf 466977) (lf 466977)) (node (lf 663585) (lf 9298239996915272777818) (lf 663585) (lf 663585)) (node (lf 3195179) (lf 882783596988366862) (lf 3195179) (lf 3195179))) (node (node (lf 11068316686594672508940) (lf 1116991674574110772) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 44535388872717) (lf 6863008536317934354460) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191861423) (lf 945840592800858138) (lf 132507191861423) (lf 132507191861423)) (node (lf 3227987) (lf 6125057707475405668378) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 581671) (lf 3490145) (lf 84667093303322) (lf 581671)) (node (lf 91277957943850287122137102) (lf 1135014320695902262) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130855844044942) (lf 8043699236229295472668) (lf 130855844044942) (lf 130855844044942)) (node (lf 2056435) (lf 1071946882073083940) (lf 2056435) (lf 2056435))) (node (node (lf 14026940559) (lf 900827137522073616) (lf 1107975676206039076) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 1117009266760155220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617996333166656897094) (lf 8855274917277769089064) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204713140411) (lf 1157560359734657128) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119859250970779) (lf 963877533110681628) (lf 1126035154961088554) (lf 119859250970779)) (node (lf 4094009373) (lf 6198808653873847435288) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 8043699252721969889338) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 9224038647673139658766) (lf 3326221) (lf 3326221))) (node (node (lf 810742502000967812) (lf 927836092177694764) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 8043735262827291246616) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 1044912086343491596) (lf 1597603) (lf 1597603)) (node (lf 3424565) (lf 693635709831168020) (lf 3424565) (lf 3424565)))) (node (node (node (lf 109962438312080) (lf 3408241) (lf 9076680874462378754074) (lf 109962438312080)) (node (lf 3288719401) (lf 1135009371618508858) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 6862945487022662680606) (lf 14027448521) (lf 14027448521)) (node (lf 138554707181748) (lf 1157555957258895398) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 99516339658901) (lf 734172511369134104) (lf 1125991174495354918) (lf 99516339658901)) (node (lf 3825639449) (lf 1117012567442522202) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 8043618180232095678508) (lf 8120901717) (lf 8120901717)) (node (lf 16980598973) (lf 7748299120674179547148) (lf 16980598973) (lf 16980598973))) (node (node (lf 103914386137229) (lf 878297595452440606) (lf 1126030756914511922) (lf 103914386137229)) (node (lf 4228341791) (lf 6346391613663047041048) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 8855365006862502707272) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 7748371179367729233934) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128485) (lf 918841538044854318) (lf 57727649128485) (lf 57727649128485)) (node (lf 5839069255) (lf 6862900449926877265948) (lf 5839069255) (lf 5839069255)) (node (lf 136355079848104) (lf 141296774201358) (lf 136355079848104) (lf 136355079848104)) (node (lf 3506497) (lf 8781397857995132813332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 774704907479523460) (lf 3187075) (lf 9224480007033692536858) (lf 774704907479523460)) (node (lf 11879653521) (lf 1135017068199903304) (lf 11879653521) (lf 11879653521)) (node (lf 133605361377491) (lf 7527082316872943042590) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371822294) (lf 137447141097505) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14362787992) (lf 918841536568459288) (lf 1125991174495584294) (lf 14362787992)) (node (lf 1531963) (lf 5829855753602429288464) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9298059832039456702516) (lf 1794139) (lf 1794139)) (node (lf 140204578824383) (lf 7748380185467472363532) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960982613844549646) (lf 1116982328389730334) (lf 1126015363751493702) (lf 10551960982613844549646)) (node (lf 17114325167) (lf 8043555118842196099096) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 9298140910026889052236) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 945833992576647182) (lf 3522847) (lf 3522847))) (node (node (lf 15637881001) (lf 900818892459933748) (lf 15637881001) (lf 15637881001)) (node (lf 1044953874766045380) (lf 9297933718055750565916) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16913105068) (lf 747686059164614682) (lf 16913105068) (lf 16913105068)) (node (lf 3195211) (lf 9224254823753788719124) (lf 3195211) (lf 3195211)))) (node (node (node (lf 113811198713999) (lf 3473791) (lf 1107975676205809700) (lf 113811198713999)) (node (lf 11363464596172608667668) (lf 954876383787122766) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 117112149942421) (lf 8043708244528061857822) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712016089) (lf 945863679390810145) (lf 16712016089) (lf 16712016089))) (node (node (lf 14564139161) (lf 774708756574732316) (lf 945863679390810154) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 6641539514444890226704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 7379535399074901999670) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 945832893065248780) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 954870334661230632) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 7527109335172172431384) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 9372063014101892137072) (lf 1827025) (lf 1827025)) (node (lf 3326251) (lf 9224254820455253835790) (lf 3326251) (lf 3326251))) (node (node (lf 11879686285) (lf 1144021519816441908) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 8043600157037493141532) (lf 14832738501) (lf 14832738501)) (node (lf 131957436039342) (lf 1125988427864424474) (lf 131957436039342) (lf 131957436039342)) (node (lf 3391829) (lf 738675005982015514) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p39182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf46558d54a5831c0c38085b8a57f15e4048870f10394af695b8816a577025c20e47278af21cec42b881a8e1f1c3c39352b9907a4ade43c8754a50f4a1c400471981aa032a382c7dd0e0a1c6402852b5873e005c1dc52b381de1d2c09952b18f26212e430884aa55f07240ce52ad8e021bfc37e861d0cbe198431d848f051e09bc955c457235746ac13452a981e2037a953c7010dfe4a962ce863aa5470efc1d4526d89d249b2946d28d07514a862d58cb8833b06240ce4cab8b4e32aa94fc0c70c714a5e1ec83b4a52b0eac945d28d03254a06381870103aa16ea8c7c7130e5520a62cc82df10521c1e383918ea4571c0437f858f0b1218ec3208621091948160bd922aa3830a549024d0f8f8a0eaa412c8250b3134362cc91c107d134161d38cd1a51a06423a5c74b10da1ce2421c70f1085326638187010b7600d42dc4c038ce20f443ebc859108a1f5a5bdc01100091dce38987728e1b0254392870d0e7603b2388c6fd0e02343c38186ff0b1e16242eb928b0e2212fc26184c71a1634145bd83ad01e21232388d2810dfa1c0468787031a1a1bfc68886f30e2232646014711a52a02ac94086fd0e02343c37992970ce2214c42d870b0e2221ac39e8cd116f64a760be80eea537093c21d860a99a31bfc37e8d110de6030405f8d0b19a2146494cc31d0d6d4a5e16382c116f602fc66852958e061bfc2eb85d90dfa16241cd838f252a300c02e814ea52b4a0437e87011a1e1c0c68686ff1a221bcc64cc52106461adc949886b06ea0b14163870b19322dec41f860b006a10dc68252938646148433886b72523214c947c86d10d5071e420870d0ee2071a8f6c59923da209270dc7cd0ed60652703ce1b003e381a73ece35003e39f2946c7690f9720543e5528b8dfa288451192898c421682943c85710dd4a0637e87031a1a1c0468785a51a0a169c9408c98a50b1c4c39f5283832e0782940ca21144600b60168004a4ff003c002527d825e1d2c385873901dd49ee02c8004a4f30e9c3e2c5990f8a49de42f8824a4eb0024002527381e2036a938c521064604bc937c7510e2221cc35b4ea38c4e3a8a936c2f723b149ae0b081189d471bfc37e86a509fe3a8a934c1eb2305499e38186ff0bad499637e855d0b2d2f7e932831706262f7a932cbd70642303a931d2430f7549869208132a47b15e491e8476a4bb15e492e86d0a4bf15e4905925da46a205a92bc1830a52495a43bc87710f221a292dc18306520d3c1ce5259a49a140a8bcc391070245e292bc5510b2d49562c085830739494e1d6852b080949463dc837ca30716648c181e4a49f10fc20e524d88c2118c3138506a4970e7c1db5237a46e0df2924c61d0cc1491e311865e97631bd437c8bb0a48b1c4c41152438e1a2152920c5790e9621b440c44718a1e11c2096d22302591e06436878088e314ec238523f830614cc02e814c88e312d422a857908e248f640c87ff90da1ffa40fc711103e15e291dc57d08391fbe41087eea4730df490592378f6e48d643c8876a46713ac854479d90da1e72918c4d70d091d0608687f7109a1d02774c2f91dd148be17c90eea45b09641968197041148ae099922984fe1d343cfc8570f3d489e31185a0a44b0cb412c839ca4471d441be87110f7d48862aa8502a43f1b7c2fe4e2b9c4e38ac1ce521d869e0c1290dc743243320e43bd521787d248568d481e6a4271f843fb5211902a219a904c32324111b5637a85450da9483e36b86648f5b21e43d6520d8dea152436a520b8dea1b52904c6f70a420df409987b9240f21b43a552058df61824901c37d108621143de52018fee35c64268862900b21e44024ca1a3520faa64fc28b033d209e413859899371c0c3808ca11936169464f47d1902a1f423bfc7030e0235c2384c7090efd47fe2e683ed23fb46a40f451fb801a00128fcc015000935c62d485ab1ae147de38186fd0bf51f8642687e09d471bfc37e8ea30c3e1a928fac7c510be1e423bcc77903221c1c3b2476b8e121daa8f9c5c7231947c630f85a0a3df0fbc1d551ed8e0a1d840ca51eb8ef21c1c3fb84588eeb47243ba51e988b2479e1d591e5a32e1fca396c85f0e59478e091810aa3c309ac8d584588ff720543fd482b905616628efc59908b220ae41587f990721fe28eec0170009476e00c80049d473a8c2c485810a05476622d826d23571fec40a87989d471bfc37e862723561a9a748cea308163a428ebc299237716648dd826ca3ab005406851d3824602f28e8c01b003e36fa8e7c82b0b3147360ca91cb8f22472642f8760a38f46ec2cc51c58e021bfc1ca838f0c7646fc14651c390be1c628e0d1810fc146fe38086ff090218e28dec59904d646ee41591b990721e5a8dbc1eb236b46140f351b387de46928d8d19f07d946be2cc840b105a46b68d383eca3570e3c1c38304a33346641d351a98efa469e40a87e4a34b467c1f551a3802600128bec5c722f946860f583ef0bb9467e8c487e0a33b0fac8cdc3ab23331f748cbc85f0f89465604b8086a327001c0025191803e393a3e7c8610f9d463e3bc81e6a31b16648c181e8a31721343bc51898e0e461e4148598a2fb45f48c2c59923071de48c0c84d10511db6430876ca2ff08642e381e8a2fb08640f4517b9cae086474d5179831608c28bbc437049a16a4304517587320e548b9c1ad03c1) (ReplayFast.packedGroup 6 0xa406d480b8fe221144054c9b8e06326c65385ab0b4e34fa653c7030e0235a42d48d40909f20e4427486590722192649c7011925326e3818701194d325e6548e5c992b1c049718c9a992732546648c970b4a324a654ce530932393a3bfc70119521c04658877f196535962e291ae9a97472c1354cb784ee47b2654ccb11a96169c65447618b3249dc3b045c18e021bf42e08d7b0b4e32da6b1c7030dfe17046bb868b1a611cfe38186fd0e7d353e37f86fd1aca359c3448d629a8f1bfc37e8d4f1a8e1a246a652eb909a20da974c5c30d96218a973c4ef236146262e484ef07d9218e34c918910c54b9627692d8992b1c0c3808c94a5c7169c68b4d4983e6079a658c70319621dfc6a44ccd8d32480422d4cc98b4e16a46644c95999a32542d58cc6a5c3058407152df82c2047a96ec28f23754b6e24c92d99056116a657c5cb231932b600f8e3e994f32b465785a5194d4b3636585f0a597058404452c983d6176241ac861106932ce2d28cb2905f20bc2cc439b8d1e1a341cd5191a32238aa934d2690bb14af62e68d0ca42f173490b52b385f646d2953c3cb074d328665081e8a52f17b42f585c0a4fb01c40398c589a8713bc2e491a4998b10042eb473f998a350c2f48d3e81df05ec05782c301dd1ca607783cf0e521cfa316c62d0b4149c60628333029d49be37d824d0b52182a8fcc25b015120ee2e285ef07d2469c41d51c58aa61bc274fc559096137a607d80ce9bc710f420e4dd7800e00240a44dd5888a14942cb46098df618226e9c44d0151053e0c1814e9b430c8c35a475f8a261bdc2a08179062e1a34084833f0ebe1ad26c1c00d252d35fe2658557087e165a688c5b10b6600ea668c3a508620fe265dc179085201e464cc579257a057a648c1090d1a099c81b4c0382f60c54083812e81d712ec0754bb382f60c7c021813296371bdc28c86b690ab18841d0848108c91f6e04e81d700751f5631186a68fa70f642dc475599a20ea239ec209080a1772395c72b0e531f0c3ed4725815e146c959470d908e1bce410872887a3093c21d809087370e6c2d186ff0dfa1c046c187030de60f443928bb3058e131c338885510ae210438685a30b821bfc37e86f325362c6a392cc9907351c3601985ba87a31c041cd87030b710e6e1c78d7f0b120e6c1e8814f0dfe1bf456c8adb23250f461e886fd0dfe1c046c185c10b26163c38685a507be355a386c6ff0dfa1c046c1870d098e0b1c6f48c3a8e1b0f442c9858f07be1bf437f87011b0617043798d57086e1694261870d19760934162867110aa215c420860a8e1b1bf437f8bb315b22b6c96e43d18dfa1bfc61d817b1afe1c046c185c10de60e8c96b870d1aae10dc2d284c31bae3a4c60183d106ce0dd415d82c5058e1f4c3ec87d51a2232ec5d988791042215c017875510b61c9458d80d701a619a404a8d751922048c24b815a8e1b1bf437f8c3b0dfe1bf43808d830e1a0b141638cbb006a2eca386d2d71afe1bfc37e87011b0617043798de31766131c74f85a7197600cc58d824f08761cf4336870d1ac20eb46b680af1baa36846e9470d82f60114386473d8b8210ec12786ff0dfa1c046c184c702f6215442d885710421c9439e809501de01140578d61075a35b274fc6ff0dfa1c046c18de31766131c6f4c17b0de619c442d88210e7a03b26f1d2d702f61bfc37e87011b0617043798031006a2c6c65d824f0876169c7498e8b1b423a7c335861d10aa18e442b83ad0e4a358402280949b431bfc37e858f0b02190c24c84b11ae9300e21b85a50986300a6c0c621238935fe37f86fd15b22b6c93a4d7382f60c8c69ec52124de4a8265cc17b24e132ae1ca838f03120a349534ca5831247e2647c17d058e131c0758e3d0ce130de439875190421d425e8c61d0b4121ae4358c37182204245e8486b90d631e40828d36987330e464782f905f63912647ce6505ea39e23afc87502ba1c4e389875e9873378c70182f71bd12ebe2d382c51633480c3054ad18b821c0437e8d3d0b4e3292435c107020632323dcc2fb03cd17061c792cd0b120e6c37e87030b8230e40a7800925911c460bd927c8e1708242ec45c18dfe1bf43818d810a42170438586f310d60c8c35b45c18dfa1c0c0bd87011afe1ce42e08baf098e0b1c07645c18dfa1c043818d7f0b820b143888cb88b831bf438185c11ae61bf438186f310a61c046bf84b925964b6433847118dfa1c0c5678ad125b9170637e87030f721bfc6c0832302f61c046bf86f301aa035c647871105760d141be80f10dfa1c0c3ab817b259a1c046bf859307360e6496d92df163200bc0548cab0b8201a46eb8da10246055a96fc7030dfa2b3c568824b19724b760148004a5b71c0c37e8031006a2c641258cb8995700bc0188caaa5b300ac0148caaa56705f495952498e021bf492452d78e021bfc23e86210c714b561be80ed0f761cee42b873aa5a71eec1be5263a4c60df2968c17d01de0254967c73b10ae1c92966c00725971c0c37e92c9959e2b4400247ab8e261eaa3d1c8790f454b1e0bd81050a8249069208130a2f70b1c33680ef1c7b216c71cc8210e7938d671a8e39079645ec71e4e399c72393c10c8e8c9c6b392474182191c694b1638186fd045a17f2961ce8b08163a6a950c3230265355638186ff0bb132ae38186fd195616949504cab8e06)) (q (ReplayFast.packedGroup 6 0x4d229dbc28f03654ed6105828f243146de8db819ea76709bc8de53b186a60c1296ed2dd0369451600f9144a75f13fc9b453ad803e44829d5c01f1df54ea600f8f76a74f007486753a5864a0c129d1c3a124114e861d08004a73f05d406d4df9865a09441ce4df59bf237d41ce521f8456487a9cec61f0c6e1aaa9cdc1db2733002c0cd41ab853206aa9cbc29904d14e5625880dca727036c26784b0a72303c4067538f83d6079a9c6c7cb074d072e0e581b0a46f48dc369538b8bfe098c04351db83120e7c8ed5389850206729c3c46909be116299ad3350efa1e6497a53858562036a9a8d3510fcd35de6bb81b4a707199c31c534d87b24d329c0c7cb07554dfe00e8f3aa3eb47d41d547658d561a9c1ad91c48e0f1c1c3b2537d83ce1e5e3cb826aa6f7137c1f792f0a6f3007c84d5377803a3cd29bac0ad25394dce22584d107bd4dc600683b8a6df13cc27c8596a6db004c1da536b88fa118a9b4c62708cd4d9e0e982a303654d9609c8116a6c7102c686536184b2018a9afc3ed26bb484c22c535b83aa06c29acc22526af073c0d853558232060c09d8596a62313ac9885353874e013c38f87cca6a31c240f2534f843607929a6c00d24954d2e20583c2a6930a6490c53478eba0df29a2c40702a202229a1c01b1e794d061cf85a0a67f03c499ec00900794cee1589339859a0372822c01f20894cde078803ca66b00643fd91a709d64bc422c933387de11a41dc53318f7e481c601532f851e06dc0d9532d830a060406e532ba63a4c7a930d2610b314ca60e481b2a64f0584041532588d2115a991d187239e462c8dc92f4a64307240cd531d86024c7298fc61f0d5a1aac36f86bd07394c76181839ca637136c067469b8d36168298cc535066e053a98bd28f0d694c560e48198a62707240d8531187da484c69e530f8ff61da2986c22d03614c2e13b92faa60306d40d9820b036e4c02984d2fb032a0a3c3b281b52316082c0f2530789d634f417a87f723b24c168c59303851e07a410581b4a6031de40f252ff8c3e1aec35552fd88da479a97dd1cd04d146668cc83e8a5f306440f281b7041606c297bc39f23e14bd617a92c784d6079c13792a183d6067a328c8271096194265dc34919754a6607880caa52700641dc52618ff6115a926c82b1a79489600c819ea3cf479c22b5209831247c2902c135023945ee27582f507da09b46f4c79b0fcd368627583ec9a7b13ac22d4cd18c0e210c40c4c8f8ca6116c36484df0d592ebe24592b48e5313143944879849a2eba436c17b24c104b60bd812c90c305ec69e485f8636481242bc6f72525213637c917a908b1454963483987424932392c4c10e4920ce0bd920881df13040774831801237a2416c6f9191d03ae0be80ea9047145c66848218dee368240ac6f9253120360bd92a08f870b4491246718df219c2337c6f90cdd19ae37c866a8cd31be4334413182f604c2097c17b025d04ce0bd81328da31bd436846d38dea1b4a367c6f50d9d02360bf808c811f05fc047466d8df219b2359c6f70d6502560bf8094812305fc04846058df61812305c6fb0c1503a60be80e881cf05f407340ed82fa03b235bc6f70d6d1ac637b86b08d6b1bdc35a46078df6181a3d9c7c30f651e3e3e1878e8f0f1f0c3c347538f861d4a3ecc82110191ed641087d88ebb20843ae479b8f6a1e6a3a3c7b50e8d1cd63da87348e3f1ed438f4745902a1d12399c8150e651fc642287f08fdb21143f6478b908a1e2a3c1c8450f051c5e42b87169013215c404480190ae20023d3c8570f4d1fa643687e88f5f21b43d7402190f20082408c87910211d0e41c87428e6320e4398471b909a1c6a40ec8611065206e42f88308b3320b42cc4579904615e240cc81d0af1205e40d85788f7f20642bc47bd902e15e21bec7bf06f91c563de837c80431c5401047178e2e00828d1c39f234505660bc815882b705e40ad415d82f205720abc17902ad024e0bf809282bf05e40af526f886e49ba6ebc1831bad49c602c9270a5e715446f151c58dfa4712918c701246147e60c391f89ba7061c6e943b780320eda58dc31d16351f6e00587da993f005464f43d182fe0f42601c51518054a6e37d929aa55f002c9575253888a494a0a5c18302950ed61cf83b48153061c0544149830605220a3c183028d05360c1814c8c371c0c30d43b3873e0eca1dcc39f0771118e1d0846288c30e8423052f18b9a0faa8bbc6fb22ed0ec61cf83b088cb0e8423244678742119a0d8c18b036146fe31091be8367062c0d941b5831606d20d7c18b035d1bc637e86f08d0b1c04342419b8312066a0ccc1890331067e0c4819e82eb06040ba46ef8dfa1bba376c6fd0dd91bae37e86ea8dd31bf43744d83873e360a91fc333247d1eee0e2837d0f761dc642b8770a48b09b43cb81e68f830df42bc92450f811ede3db837ca5df0df43e187c0a43309b40f48797a4321e5a976c16101094b8e04b8062a59b137c96f527783ca06940c852118932472e274918187da20de909845a884b16648c08836883f087410d90b4847310942bf841e846b08d41c18238a35f17141f44d7b8b864b323c4c8790f1135de147826c9ad31d840c84d67801a0f7a6a0c3a11a7f189c2d047e58d3248443f2445f88be16823eac6ff0dfa1f52664c4df19670b7c8ec4cb19c9e395c1e58e48994f) (q (ReplayFast.packedGroup 6 0x37561c38dd49aff0e1c6bf4e07870e495a3e1c3870f85380e1c3925a8b2f0e1c2cb439d870e0e72186c2f705f63e7a185c30b06fe0c326e0c00701ee346a6dcc4990785368e23491de986b30d46454d93820a303a6c0c2f7195d17c610592dc884b10942f84d798f3609aa6bbd28b0751358e04b805e9aab15341a6925c9a9f0d343694d478a9a0d343e04cbd983e31f40818d1e989313fc08c4bd9997a2f640818c4c976f2edc62a8107189134ee22e85029a7301c403785c09a37025c01c4d17841635da68ac2c7098e19bc67fc6091086216265ac2fb03d130d669a8103186932c617b9218995713bc17d91fe9947001c971472b8e560f3a650d1c9032532762758458992b46e41344c93826a019a63cc46d1a1d30e61f7806695a30fbc03247d5801e04d406847d38d9633323bfc68918f11cfe24c92608e1711a41d447038e1207a2380c00b26411bfe0bd831f0092490237ed2b702b5164e0ad87130af10e6612083988b1f001c9d0458185ee07a21cdd1fd07d10e660ae8093072b1c3c3ad438f83c200ea1c3c73f04160e1c6498e4e870f0e1c1ca91f70b1e0e6c1e2858125860eec20583cb1d0630e4200800d0e7e0e641ca91f707360f1438186ff071e176410481c9192a00f406b877e8b0332d41c3839523ee163c1cd83c5196230e41f78db91cb10e562c9858108364b1420e43878e7e082c38186ff07320e541c78387046647dc93385d9080e0fbc0f585c12321163e1cd83c525810e6e38187010b1e1f4c1cd8e570b9a163c38592d71d261cfc10587030dfe35542eb92f703d60fbc75081e509d21df48d392f08b1f0e6c2c78e57196a101c8fb92c28b1f1c0c38086ff0b7606dc94081db24ce17641f781eb0b1e3414703458fa50239f21cdc39b0b1d16262e6921887371c0437f861d0c7649242d1873f04161c0c2c4858115a235542eb83ef193a328c1cd84df0a021f5416f85cd19410e6e38086ff0c3a18e423486fd071e0e1c352830707363a649568e789947065c8ba4c9d8e021bfc30e863908d2394c9568e448b1f1c0437f86fd1946163c64e861f0d4e1a9431c863b05be137c234826f23c239122e0c5cd0b81163e65591f7080e163c7328cb58e7e082c38186ff0b9a20bc6868709234132ae2c78e650b1e328c39f8399070e08dc75285c50b12114c2c08501041620bc8c3870923a207a427582df25be380a651c58f19463a643108ad099473a8c7298c9d8e7e082c649c5cd1925325e2e6918c95a30e848df8cab0b411cf61d092748b1f3a442c745c1a6a20fa21cdc73d15a20e6c2e0473d8e061c0437f873d07361a2469c8d3b0b4e328a39ec6ff1ac61cf42d38cb50d16327239ec7010dfe35e43458d328b1f1cf42d18e5d192e163c72c4ca9884a35ea2c7c6870b26163c2c4858107be393c20d92d7081614042588ca91a9d325e93383ef0dfa1c0c2fd84070b92343264ac399070e06cc1194c398e061bfc1cc838f0bba4f141da801304111cf639e8e910d0e163c2c4858125ae14042588c971a8d1cf634385a30e7e082c1c783871b823a447248e4f0b920c1c64a8c391aaa07ac39e82051b260fd49ec473d871e0e1c18385890b021cf46c08da30a02481264ac7030e021bf41cc8395071e0e1c68b8d1b1a2a191c64a801f19fe06b47154e918b961cfc1058c929b8339742e48dc10e061bf420385fb1d21332e6658606a7a7170c2cc538f8b8e079270dce1b074d4b660db81eb03214b26432877aa52f0fbc1d3526987ea3432915c9d70bce273a8e8c7030dfe462c3f083ed25e24a5c8d051ad831216823bcc77903cd2dee0c48b7aa34346840f25183a51e1efa74dd29b0e1a0f423e2c7c507513a368d6877c9d170fbc23492929c7f0bdc8dd4e3589d2116a710c4e925b137062cc91a7105e1c2438186ff1a1a0fb41f7839b271e17726dfd1c704d136e62e28d0c9b63016c0024da3872a0e3c146922a998b0bdc2e591d6995b211c71c80ec8e7f1cfc9e98e8d198a32b239fc73f0e061c042dc8da307b21c0438185bb03b61cf26d1c59327a6160420d919523a233142c993d30b02106c8ca85c507320e541c783871c5636c410d8c92998b4a0439f4c9b8432460a39fc73f19361c2e38186ff198a1c2a665c84310fd326e39f839f23f51c2e38186ff07320e3c0c4870a99271c0c37f92688e7f163c2c983df27a6160420d8c9b0e7e32c42e387030dfe332c8ca92690b1e164c1ef93d30b02106c64d873f1962162410d8c931b720f2c6e04ccb8b261c0c37f8589080a175a649c58f0b260f7c9e985810836326c7458c930e7e32c410d8e351b7e07248ca873c99374f4c72c8e831d1a3a6c1e58c9b1c42332c38186ff07de0fd42ee82051b45326e9e98e590b9a326c3b087030dfe4b240c84ccb8b9a49e239ec7030dfe164c2c48399071e1cf264dc1bd036e06c471f4c9399264a5c64d4cc78fe221fa39fc7030dfa1cfc94b8cc70bce332a9ecd1870b32462c3e581e51c9232c41d34d6983e635a29ebc2f724894f561e59278a7a3025c9e853d38e061bf42fe53d1800e00ea9e7c5f90de14f361678684a79705240a6832f019d4f26297832902994f1e2918506a78b00641da4dbb86ba05d26dccdb91b76165a9e1c62709fe11929e0c357277f0b3415853bd8016067a9ddc40b07d14ee60cd819d03d609bc9be534985ea) (ReplayFast.packedGroup 6 0x194e36586528c5f06040c1811b1bfe18bc607c2f70b9646d2317c1810306046c6ff82f716260e4c1c68397070a061412394b907de52dc6c584011bd613842748df510aa3714317831f02621d3c3c181f9031a09dc1468b6904d602bc8fa462f8302060c08d8dc51bfe0e4c1c68c110d12303c3178ddd051a09dc5f354b7830652dc021890912161682a5cc1eb030e060c0328d8b008e010c60254b78302060c08d8393071a0e5c1c286211b792c4e58981810306046c6ff8187162a52d617b8de4962706040c1811b1bfe0e4c0c3838d072e0e14a5a8ddd09d237d442a8dc51bca0a3417b8277162552d60c08183023637fc0c0818302360e4c1c68397070a13a4a328df48c5f0e340c08183023637fc1c98397070a50d431b862f09d211946fa54b38ce616e2a58c6730b7520de41b83eaa95f13a48d2518f842e1702646c411043617023bfc77f0d1a1a2c646477f8efe31c26dec4e91be936be6de801f1b5d353e2bc918f012532262a68d4e82ab055421d824f0f820df40938e3925390556127815502a60df43798e391911529651a8a37030231c40c1834d068a21aca568d02898b38e437984c52949529e0c082bf0c6a319aa51c18110ea18c4a5354758b060e1432b9474a87f06044ac895b03060cec1a08c6b295a21aa753c2c304960df4a1f86f329451b360c081830206256c4ac94ad10d6061c586843b062a16441c981770c661a14a4a8c8b0d52168c75386b510e221cc421881f0d9a509aa56c583070a1964a3a54ab8b060e14a54c6f10dde188c35554a78d6a322aa52c439253a528e0918094a87f092ca1f54a18c6a30a2a4fc5b1007d527640b949b90121282a4cc18703022c041278c72981b06040c18c75020a303263bc181030631daa4bc181030606145948105168932261e88123253930ce61981031911525608185211915524e0c08183030a2d440818b34a923024ca47c70f0e2952363db87a30541522e15c9489a68e057aa43c18103061a3c3458c349b2706040c1868918ef364c63b548584324d22a41c5c505f213bc8c486cb0fc9520605983aaa8ff149497f51fd8a5247f2a3ec1f30321012e0bd817f009551ee10d85c70bdd51e608894778a520532a3ad1f10dd951ce02e93e8890f120c2438596a8e30abc9f0546f865a0a32a36c33504a20822a35c6230d5951a6a1984ed0e81519e30f86b90d5551961d086212359518e3ca87f704d61164137946188d20342a2fc5610dd951762e38598a8b718e416a863ea63b0d3c0cf931d033951662368458876f0e7c1db54578e621d9a900c45924021a5aa2ac5b707bd514e0c3818300220182a28c27723c14c3e9878194a89f1b5c2fd544d891e03723e9c5c30fa5512e0c08185055e036aa24c187030202126b3c591030e16540c280371ace00fa8e6d1cd04d546f613b91bca88f09dc13554458ce618eaa21c1870302020a90ad2f10b9a4852a20c12f02b64adc3a4543fa53a1cec969543d8302061406d543b815e02b46bb5439803e366a9fbc44327ed50de16882c9036550d60088205033d34ee291854f1a7550ce276845aa863058496f8117285f14a40a7535387ea4d4aa16c2c9033950ae01e8037099611342cb53bb8b8a4eeaa14c25f04a6021aa13c24f08761822a12c5f30882106aa11c59b0c7218f419882d1073950861ae85610bea1bc2967c2c7098e03b49678092a83f0e842ab841d0b1a12c2a0ec39f0b2a16441ef541b873e16142c383dea8330e8426584b0a82f01bc1a4815ea82b0e7c2bf857d07bd504e1f883f3102d5046163866ca81f13b422c540d840607f41ce41fb83f608041ce51e588ae47941d4465d86b6156432e86f0a8174a3c3b75409a7c6186c227803aa80f1ae43535405855206d2a01c7350f99072e0e4800b0396067438081b306ae0b241c353f9a7f25006208840d22614ffe1b0856102e94ff698a82c926514fee16681b2a7f33dc42058f6aa7ef095403f80a8a7eb0d7c9e253f386b61bb2990c54f26414fc61fa83a6a7df156c6dd535f89d24d7a9f6d1830d694fae2748458a7d314cc0a753e7801607640cd53e5801607640ce47478e8e1f9a9f1c44b0c354f7600581c927b94f8611681b4a7bf14ac2cb53dd83360cb40ce53db865e019a98ac00b26294f662ae86eea79f0ca402f53c58aba4f3a9b7c2d701b54db62a8855708cd4d561e583a8a6a31264988532b8cba4712990c4cb1ba94c7e20285da8cab4f3432a85a0a63b0b2c96e52e38abe158430052dd84b20c9c1ce52d789de1a62962c7350ff94b0e0c381850016072401b52c1a3ca1162956c307022d4a2e00b80caa50316440c3858b030a00dc00680090919499e92e84410c36106c11c82630abe020a92ec4410bee095c30d525b8bbe176492bc4470c3538fe2e58e3ea4931b5c32f5241812e001c651806123fb0ccc0a551f78bf601fc2fe51d1899a1a128dfc4ad0c4a118a8d0c0ad01d5464619d82b524a145d6290928f240e1e0435a813105f607da7cfc52100923a960988c370d693a8e160866c9d4309243034e998ab20d6c32e86ec9d27132c26c80de9d230024003814e9d0704fc73ec00f019139e6200936c9ccb183472e835f0bf5397630685fe9cb3149429584649bf318342ed4387870e37e272bc3872655394e1c3931e9c9f0e1c9aa4e49870e4dba722c3872639)))) (q (q (ReplayFast.packedGroup 6 0x30240c08bc9067e061459a818715ee2484491862f0b2205dc2ba856d086a10ec2178cbd186230942e985cf186a2f7c09386b510ea4bbc16182b9058e2f4c5ff8c330b661952093c62f0b0606040c183850d0e1a2c43585f30ddd04963178181024a524c08181290256049c1b382f3287e30cc2638155186a525441081f990de1cec07641558c5e0494a498103025204ac093943f1866131c0c08183068221ac19e8c59067631ac1778187161a0c542c181770b2a0554618843b03f22edc2ea8c7d008a147c20988470de6207c048840f00d231fc2fc84208827061c0c08b0d08760e5c1c2860b1bba169c2f08c4707f306b411941f98876010c0fb87850de602520aac181030e2c340c185cf0ba231f403280451b2104ae0c381810c5e04940818b0d03061bec37b8c311916173c2e88c7d00ca01146c24129830e0604317812502062c342c18183070a091c120824f176e316461885d1025217d4a544129830e0604317812502062c341278c310306091c5db85d1186a1aa43bf8e6105ea39da093c1810c5e0494081895912b60c54a4981770306049c2b584bb0982131c6428c81186651d4a53886b25de528c3189486824f06043178125020625644ad94930306049c15c82c7057e31ac6198c67295a21ac3198c35292a521c410887310d248d40948545190a196c69986cd186104a60c381810c5e04940818b0d02ee207c21d86d11862190c6994127830e0604317812502062c3418a949302ee1c54977925106fa1e0c3f6884310ea481c71c84c502523a9c09581550f82049c94e41558c5e04940818181188e31ec0c38b0d062a16541cb856502aa181c61885b50c3607e461a86b50efe17cc2fa927d18fd07e60c381810c5e04940818b0d062a524c0c185d10b9e2edc63e804303f22ecca1d83f882ab01a40c0862f024a040c2c185950bc2104c2118c7e825705dc092831524a204a497788750e2a210c3878187030218bc0818b0d0b06060c1c2812b012215940218045176e32f42ea85d3186a30c435a8ddd0d0e1dfc2f086ee8253061c0c0862f024a040c5868315030610d421d8cbd1862173c2e98c35176e010c8ba41258c5e0e4c0c3818102ee060c2ca8397070a061451b8a3518e22e1c58a81250252218461986f9098e519c681886b069a15340aa8d3110ae168c30d85e1197e349492e8cc317a20904037871529161e2c5fb821f03420ac265fc1770c5e06046388187162a06145c3886118661be42638129024a060c51a8a3728ce340c435834d02aa34c42a6842f00e204ac1238cbf0ba230d4290881f10e61ada095c7150f821c3c095809090bb148435b48578df2215c3388d3510ba17449778247197d218631794a5025204940c38b15030a2e1c0c08c71146a28dc0bb818328ce340c43586f510c234c4127815525de15ac26088751a521adc3188d3490c328d451b8da6825304940c38b15030a2e1c0c08c71146a28dc317817703060de415c82c7057e2fdc6198cd7295a21ac2a686330c6a30d46948521098202bc35b886110e6010c022881f197e32f421d85d31a610496317836f06e20c7c094831b024a0c8c65f8cd71a6a17446988187162a10ec0c28b8725a213042638d290c6a30ca6fac80108ed37ae35b843523052c66127843b163137860c1818715ee30243178247049e2f742e88c309b7b144c3584d1f8b9e364a614c181030618bca338c29190e041428a9497030a18c431980cd18de316c26080af057e347a643c62f1852525ca33818103060614484890b1a0621ac64386310c6603346038be70a1e130415f80b11a3f3764276847310064a1494e4c878302060c5df834d0a82061c57a85910726061463b8d930a261ac44348871246a210c36886430d0a168c94d8d1f181530a6a33862f0b220e4c0c3818103060614083810915e623e447d8d0310d61a3c29f834118522f3c18b86b310d221c491a88430da2190c34285a32536347c5e54c29830206140c18b1d0c6218cc0668bc7177602c46ec479d8302060c317946712462484681886b17920cfca49817705ce521c17c86310c6630a45f882bf016249443ce827c986306040c18c310206321a6d3cbd11a6716441c98685030e061468fc5b3293d340e2c183851b7930ce3178c331a6530d63178181030630d2634c10317e130ce0c0818318652fde31781810306340c634810517ed33461f791e68c5f519c3174ca98b22160c0c081852729326e35586a90c464f12589c5c719351ece3d988748c5f06040c1811b0c5e378237ec5c31951189631284ad08cd18be0c08183023637fc2c183851626347c3178cd11b7a1bf2668c1870302256c4e688b10106369a317c1810306046c6ff8cd11626347c2c183850c5e36f65e886ec9a3f347ca5a89b69b4f01bc6d34d1f830e06040c58ddf0106085c6d34caf8c1a17f2589c1810306046c6ff81810306046c6f282f7041632ba37ecb130302060c08d8dff0c5e36f430e8de51bf60bdc6388d371a3e0d342a686cb1a6210ec6ee86fd1079377612786069a3f060c6048ddd197e17442e98d351a3e148419180451b8937760c18c090302046ca5c831f0086173c69a85211b8b1adc61b81309b7b18bc6c581810306046ca5a8dfe9b1728d451b85a08c5f06040c1811b0c5e3792668c393071a0e5c1c283a11b793046127843b19a1) (q (ReplayFast.packedGroup 6 0x160c0c08183070a18bc0358129020e04240a9886b024a03bc2b285670a7a2f140958bcf062e1ad443888432952060c0c3818115e617842f98ddd179504ae0c081830c5e054c435806b0252042408388f911f61a6c68141258302060c083810911f223ec3438d0281df06040c1862f02a621ac077806b0252041c0c28109163a131c0c38af30df2160c0bb838505ce0d9419e8bb9098a04945e786b510e6207c21d842f17962f142fa8c9b0ddd049607786f90c5e01ac0948107021206040c28183163a131c173836506762ef419e8bb9098a104c3c382ef06d2061c5798177072e0e1409588191086103c5e18515176e17445e58c11024a0dd228ac04703ed103e09581810306173c2078bca898b06040c188f911f6144c2878bcf0c5a2f1a207c183030e06045798397070a04943038375976a17841fc42e78302060c317815310d603bc0358129020e06140848b1d098e23e40c38af311f61be42c1838505ce21242078bb70626091c209856d0a2614445e78bc30b9e2f2c1ba8606882721d40c08177030615e435a812b179d103e0c1818703022bcc0bb840f0af210d421d8bc30ba62f2a207c1810306103a173c0ef0c5e01ac0948107030206140c18109163a0b1c0c38af30df205dc1b88bb705ce103e2898511179e17545e142e78c5e060c0c0806b025204240bb80ef0df2041c0c38af3030a2c741638371176e054c43584c711f223ec2c1838505ce2f3c2e88bcb18220dd62f0869b0ddd0dc6189824725dd0b9e077862f00d604a40838181030a060c0848b1d058e131c0c38af30df205dc18b86b525de21cc1278247103e2f2c5db84350ba62f0a0a9c0ef0c5e01ac0948107030206140c18109163a0b1c263818715e61be40bb868f0a7e0d040a98bcf0a260c5c35a887310ea207c97784350876091c5e18bcb0ba62eda0a9c129068201ac077862f020e06040c2818302122c74163818715e61be42c881770b2a054c288850f17862f1c2e785d517962edc1898b190b4616945e083ad07bd054e317806b0252041c084812b0a7e03bc0c0818503062c7416384c70df205dc2bc9285030206140c180ed163904ae0c1818703022bcc21a843b1786173c5e5412980d606043179467025204144a1894509de13ac9448e96825306040c1862f28ce24244858d0310d601ac5df8541030e2bd40779497058e131c37c817702a60b9c605812906e2091c5eb85d30ba230146f58c768253060c0bb9497030e2bd40c08bbf0a820b9c605834d025210d40958d1f18090b9e127843b0251054e0c08183177e18bca3389091216340c435834d00d6061c57a949701de1be40bb85130a22143c0a98c77180a301c60585d50c6e093c5eb8be70632049a0a9c1830a26144463b85cf180904a60948d4e8257061c0c18af502ee15b421a8c050ba6173c5ef8c7725de21d435a41258b4e4a6a077c0ef00d618bc09281050302041c63a8945128614540c18595072e519c6818c2910d631dc29f8d9306461adc434923502560da4a4c86d30b66178430d412b824a18bc0358107020a060463a8c2918ee0c8c28a86b710e2210c43492350306519c4a189451a0621ac6c9853f01de061c58085910726054c1b386d10c861a142d185b30256182c6394153824a18bc0358107020a060463a8c2918ee0c8c28a86b710ea21cc0c1946712862514681886b0dea03bc0bb92ef02a60d1c5fb4153830225140c28b451286061c5808591098a31b42db865481df01ac3178125020a06040838c75128a06145a289430a2a060c61f94671a0630a44358c771b260c8c35b886f0e7603bc637863518b602b46ec8855250104ae21d843918e616c4636412580d618bc6438181030630340848bcc80d718bc2c88393030e060c09289231242302457b806b0496093c5e98c31025630cc2d98bd10d0904ae092806b03060dd40c28b35098e03b4092806b1bc230d40c1818715ee091c5ee862f1812093c61885d3183e14741b88739251e04ac35a412982a61c9c0764127898e0b1c96a406b8306061c0928af703022f240358183024a3024317818117920cfc0c28b351242248c0bb81270d0e0b9c681886b0dea15343ce840e824f060c0c3812515ee049c04986f3030a2cd409492cf186504a60948183024a30240c08bc9067e05dc2ba86a906fa0c4420946a98306049449089230c5e060437a8d870d3621aa2bac1850306049459a82bf082718cc5f84129824e060c092818715ee04a4049812b030604946048c35062e1c8c0aad28f0d6504a60c08183024a2f240c38af70b0616540348071184a108c092818303022f240c38af700e230940378be30c5e04a4435812b024e30242f085f71912332c6184129830606040928bc9030e2bdc0aa8c25025201bc5f185f9295504a60928183186a04a40c0856518120c5c37b8bc9067e061459a8921124605dca458bff295a103e61982c729110bce3ae815e82ab060c0928c35025206042b28c09062e1bdc0938bc9067e061459a818715ee2484491817700e2522c5ff94ad18660b1ca484129986a04a4095c6870b060e140c081830c5e30d40928c090d1621ac376892112462f42094c183024a302418b86f7024e06045e4833f030a2cd449089230c5e05dc35a887310ea4bbc15c82c7057e2ffc6198bf1295a21ac2a6881f09825282093c183024a) (ReplayFast.packedGroup 6 0x103a951c82524c2465c95155258b92173488855238932102c9885521893250cc415c5c91055547e2e491ceaa3b1ae42eb551b88da1ff43e6882f28b254661f283aaaa2f081431755158ab21ba2a89c5cd0b8a43daa88c60d0b79543e2e4882eaa1b18ec9f294faa3a711a48e9550b8b8a1734889550985960ac2a83c3610de154168f785deaa0700f401c825f03c1194e2e18652aa0346e42e391cea9871ae4a619466a9ff1ae431f54858b8e5212a7ec01b1e4553ee2698684a9f3140c03554f784ee302aa7ad0bf0b8642eaa64c61d29914c1617b9187260a38fa962d2c508ad4c0e9818268a9e753cc88a85c3222553ce2e585c722d553c62e685c922291dd60f9947d0eea394aa77c4c7109937fe0ea8dfea9db0fd40f99214a25709bc895863ca9d717b434c54e987de176aa73c4e905ee47fa8dec2f72379539640284a2a9c7069c13454e180363ccaa6fc52f0919498e931866c9b2336440c954dd8ab21bbaa6dc5c91b7d532633994c90c7614b42464c3f987e4682a6ccc0b105d535e07b803ca87f50fc32f5285a50a220a329d1cf109e194aa6ad18b03d6394a665d2c31995534e30e906ea9a31874a6454cf85f209b2a66d20b2997057c389c71311055326339863ca5eb503c3fb92f50ff9531e339865ea7bb13bc1f553138c7a18ec35d848c99974f7498981c90e0206cc0ce825106ae332aa62c2f72031530e35294c186aa1bc2a5fc287033d52f631f863929770b548e852f5a3161e6c97a54b78d5e52da94bc3c5252d52e617a82f9210152de137863ea96b48540f5862ea95b006c78b54ab994607ac3aa41278df2049aa54c35f0bf24f62a53c2a318e9529617a8703a37620bc0d48702a947028c1ce470b878a1c2a3ebc66f0fae0f3a694c3fd1a5150b60f5942c9b0b0fd46c254a1827e0e72650c1b71941527e2e68c84a93350dc14654978822456a997c277265d52561fa83aaa5834b0413654938b8a1662a48c5c71909522e04b80608e9f1e2c3a7548985ee09b28bfc2f522fd521e1ab82308e831d0422c5475843607a2a39c2f92221517e0e8803ca87f198c1ad93d8a877098c130803aa85b0fbc651532f905e36fc3b5932ea41f483c41753c7858e4f1a9a2c20b268950962038088a82305ec0be80b4a80703bc9e3ce3d01d94f161de83a6a76f17349dac4eb0b3246c43fd9395878234f2606c7fb18194e0640084729b0b36148e9532fa65e46829b7c01d1e7d4dae00f9068a6571b5c3565329899600f2981c72d0f214b569c0945c8ee700dc6e9803c838b45dc0e28773109145ee8bd804ea5830434940c7450f3149f626884d515e949c614793e0a49320742d6520f8ed646828fac01f20d9468613b8192a3230b24146517b811600ea8bac20b0ae944ae33385ae9f3f007400f8f4a9d4f007c8324e97a20e410417a912a9cef06d416581b09cc30abc9944e5385ea079a6ffc1b3276a06c26fdc4a90f0937ae07280ba9bc30b440f04ddd8072341601b83c5036e34126ecc2af0365369e23682772529364e13b8dbe9b23515c05d4c2989d630a26c3c57b0b0e106a6c2d4030755355612a839c9a9f07ac6514d4789921232699c05f00c614cc0a54d31836e35da694c4030b2d34962a893c69a3f04d40654d1b84ba098c0314d038306061c02f4ccba86e0e7265fc121021532f61e585cb0f892f4e2758bd2977f05e45df4cb987fa02940314c9f801e100c0a080669937171c4174c95a39e46c43fc83c108b5324e8e286a699170aac644c22b0369321e980828f248931ee1ed803a98d30d3c1ce4c67869e31ea5ddcc8718d22eec0838c6698d304246344c8797ce335c0828c5a990b0bd4640c82f23761c249814c7f8b8a17347b14c7d85464dbc0d94c7b86a206d263bc6d70d4931d60e881b298e73cbc2058f2898e30184199806298db07540d94c6b8f9a0eaa62cc28f035d311e0c98c3f992a1d9a61ac35f0ddd30ce10381ff0739302e3b5879b181530c62e68f5898534b041d44c2589d60bd48f04c1f8dae1982608c4eb07d530363b487991817064c0db93b704d1302619d87ba97ff2ffc7a94c0585f645fa5ffc01f1f0903ee07d803c97ef17341f64be38b9a3c4a5efc00f019d2f76253846297972f2c79e47618b921d825ebc3c50f892f4e9ae83ea979f07ac4064bcd8b9217347b34bcb803e3cd25e4c3cb0f892f1e27485c923bd2f0e17c84ed23b12f0612b8230977f1bd46a3412782fa049a5dec17f18212ee60bc8d548dff147c37f4bb78b9a45ea394c17d0e5121e637c887886eb0cec1ba437182fe0dc25dac31123212ece0358e52909b05f44264b878c424daa285c24f0a150b9e12182e696330b2ca164b15857e468257bc3211f3d2bd60038d1a90d71bdc65c40ef898e03ba430c43b1bb9215e00b848b249520862639410901b003c649479d86b64caa3c3c623241d1e1631192488f0717341f4477f8a422082393c52110191b3619994728d531574a12469b86c2517a0e5d2c30395195629792708c5f062464f462d888602a22bcc60d0b75142e21d80910e1a3772284c50b0af614222bac2af036914561c4838b22e5131626185a50cdd104e1288230881f0044102819a86eb0c4415a871485cf17ac30441539f06102c7c8412b84a60d5c0d6823082530e441c5828c824b03b415087a30e6d03be163866e80d7))) (q (ReplayFast.packedGroup 6 0x2a6476b86310c6a177c56089f103d609dc0c88d73036e2484029803a8907062c00083e7076a42cc33990b909062954298c3cb2169120e0c583e50cae16742749559217d0f960c5800107ce0ed4859859d08ce42dc85a8483217a19cc85c83cb14aa2944522845507ca4a8a241c4991552294453683a507ca49821f3c18b1c4e16741f7869108ce42dc29883e7217a120caca95910b2e111421e90b509322a041de8a50ab2b062c348859d08ce42dc1f390b101c6037416682b106b60d3c08f86ad201242fc275959385f228d2ac8c18b0abe05bc7a390b5081a1264540448383165624241958781ee037a241d591031642c42ce8189051e09a43cc87cb090618e431e82c906620a3415880f306b20372241c18b08d2120cac355898d06136cac2c0df01ba55ce1ac82b0aa7f007485a43e78b3a0f9caac859d0d220f9c32f95890316119c85b90b10312418400090bf09d22b04318863313e209dc9c88fb487cf5624298818b0b3a1a4423390b707de389c36495732b0a1ae485f869309d217244338aa9234e0f9c85a840b077642ec52a86e32a7d1a4e2748692ab0b1a442ce86750cc6062c8589573051e564413486b9217e1b24ac25591831642c40c490610b3a09bc13b863d090a3ed2ac2d5890f2a35c4ac286938b921a4aac2c18b0b3a1a4423384e9216d55ceac48531031616743488467216e389c0c48ab3158211545509585147e55cc85f86d92b22165c33a84850c76198c8c8c32523215646559818b088a10f452f9591151d5616ac48ac1031616743488467216e0b7c3559584ab1314c4348818b1c4e42c42ce81890d5e562416f95810d562aa485f8c1105f21a2c8048ac5023e1a6c2b0958b0cea165c222843d14aa2a14ac8c3bb2169562e31d86390cc60cbc16480c705195626357818b0b3a1a4423390b72b121aacac28a34ab131abc0c59573217e167435283550a621a44ac4958b2b1f0ac4ac6c2c9059e18eaac5c3550b3a062407180df0ac2562c31d8639064a0b4c061828cab17062c71384db05b6165c3428445088e16f496e85d8ab131abc0c59573217e167435283ef0dae42ec85a93638b8a4d8aac3c3ab216555ce3488687061655cc08c83292af70c1c1a780e2aae71a1c1858531031616747138353060e0c94193863f0c76134c2ec844702ca165a6bcc30b060e0d4c08c4c11831642c416f82f90e33047480445318a5614cc000818b0b3a1a4423390b72ae642cc2988a9908da4a647da453183160624348852b2ae642cc2ce85310c7218fc16a826f0a6642c423390b707de13a427590bf20124bfc18082df051a09ac05587990f960eac22a891d10d62aca348c3ef0b3a1a44299852b1cb214c42ce86390c7e0b54137818b216242dc24780010312304416f826b0f321fec69e900902320c9438c828c9823062c97f811d217e40242e48c108d23123c1f7818b21620624830859d000235e439a90b70d2209bc13b8fb510ae42cc8f384690c7a034431f95312b161014ac49467240a55ecac3558b8316111c21e85fb21761f4485a5589880a1ae409a830aab0f16740c58a350d5a561627490beaa63133499bc5590cae12c2348c18b21620fbc6bc8735216e123c00086912166215c9258fb508d2115c3f987fd0e5a1e6c05e826b02420b7c08e900905f2041c85f939d13e11a460c590b107de35e439a90b7091e062483095310ffa20bc22d933703261d9c8dc826b05be1a44a3390bea66f062c1f78d790e6a42dc24792fd266e3ed2a98cd7903160fbc39a90b7091e062483092fd1f6a1dac0c99337836e000499b4735831642c40c490610b3a0004232885508d211f47da90b304ee0eac94a87cd036e1cd4a9880ba9af3123c1f7818b1c4e111426585971af211a41d690b307561f243fc8457095642da6bcc18b1c4e111426585970ab2123c858859d08ca42dcac2863f0d4a09bc85f84e908b62b1456087fd0d1635e2ac2c18b1c4e111426585970ab6123c1f786af0d7242fc27485c908b630443fb90091ae2047c16f8696982334f49098c10ab0704d408c558185be16740c586af0d1a1aac85f557f87724c84232557d8aaa0372abdd0092af30be485f5577859255d616980deaae700041ff83b8aae3154c233556f93be279c1dd89eea7bf492c1da84c927bd55b600e8f46aad7045c2aa811caad3440c10e90b2aacf085c10d90e2aacb062c0025563842e087487b55618516067265dc54b19752ef637d8bbc97731bd45dc53d78b964f5a65cc007197135ce37b8d728f73172c3dc458f8316163a65ac5cb19690b9e21682e6aabf11a43ea52d9a5b2328aaaec57d0a05556e1938304aab31ae4352555784de11a461253078b9a4c1aaaac2f50b1154160ed800b03394bee13492fb0f3207ac3e59504aaa7172c0f454458c3a5112aa8c4990fa31714205859924c21f449a583a51a19546e35c85dea9ef53dca8d554f8c1a16e2aa6c3dd1b81552e00f90b0aa93007c83155478d721762aa2c01f20c130366069458aa8717149da5541879612648f2553f888a165aa9ec1eb0bbd0b760ef82dcaa7305eca9c553b88da4a8aa9cc17d016d54de2368bc6aa6b13243315533855608a40da553181ca00f2a97c49908ad3e2600d8f88aa5b17147cb552ba51e1ada3a7c74f026554a630e86730c7152de8dc886504d652dc34b552783b6) (q (ReplayFast.packedGroup 6 0x212c3cd826b04d20a3c2f180e2892b19cca94865f0a4e1a742804491892216b407983e50316389c00090b90c9a375421f83b907bd12460c585ad17ba167423190b701e60f9426f8e27000212442d78dd5077212522d7c18b0b3a118c85b83e509be12445ee800124961256859945901e23ed2248c18b216a16b4858859d08c642dc24180010fea1fcc3fe881d1096465c3cd826b04d20a3c19d80e30bc6190c33186670ce642e42f28491092a16bc326d24b263642cc1e58a4c8b5f062c0c4906101e60f947128e291c4e00041e28dd50b5e0ee40e090b305424a9c3d394128bcb062c3fc91cf0b5a03cc1f28e27152e2a0498d8dd507c629b22f1c18b0b3a118c85b83e5217a12642f186c90d36193434e93828bc7120c4f782df0b3a062c55b8647156218cc55986a70d1642fa2d6c18b2162167423190b709060f9426f8555216a16b485e84992356038a2d6c18b07ca15442aa855317ba42c42ce8463216e120c26f865f0cca199c339828f217209a43c987991b7e20743fd845926360f142d680310c0602142fd90bb046a178c2f289c0a6372f740c5859d08c642dc000924b216603c42368fb497bb0f94abe8bdca357116c14791aa97bb00045ee80cb0b3a118c98d553d800210fca7ac44300714c6e1f2852929ea140a5eec18b0b3a118c85b92b117ba03cc1f28e2703123ed4146946f06624c6ca9e85250b2e111c2ec553d8002062c1dc953d216611b44d1531baafa0f92958c48307ca062c2ce80010c7e033c4f588d10a4e3ed423680af2166240c1dc83370802053a5eec59d17ba18f416780de97bb0b2406f40f38b3a0624958863901e618f4198828d05920b4c06f818b0b3a4ac431e80f3031218e4198828d05a20b4c2be85851c4e0004a1540f38b3a2f742be858509060f9426f818b1c4e06248308001216e03cc24784cf08b61fcc8e48193036e50aa079c0010b3a1cd414192b10c7215f42c283e52636197c34e850501e6032ca7ac11101b94c6e0c580f32b094ac60c591cd899a352e33a95888e6b4c6c31e4719890a4c6a241c7350906062c0c49061216209dc7da83e50e32148c24085008e33062c24190bf0b9206248308719216642c413b8fb504de0f9426f859d0c7e149c6a585068e6b062c24190bf0b9206248308719216642c413b8fb504de0f9426f859d0a9e1cd423185091a97461c3ea87e11dae30461fa83ea8e6b062c1f2818920c242c413b8fb509be11a424091df216d1c660c590b10906062483082771f6a09bc1f284df1c4e16740008857091618f431f83b909ae0fbc6ea85cf0aa2154c2fd94f52349120e0c5818920c242c413b8fb504de1674a7f83e787ca137c0c58e27000211a4291848b0902121485990b723d20fbc35c85df0bae0fd476b820707ce165c281844f026a01821f3c3e50b3a153c2a9855509fa1a9c90e80e287cb062c2ce83e509064ac438c8fb5090242dc27490bf07ce09bc9ce43e783160f9c95884830e323ed424090b709d242fc858818920c2167439a86ab05be54f48e6473583164ac424187191f6a120439a90b68e33062c60890bf0e320b7ca3347198e321ccc3cc818b03124184a2390b08e33062c0c49061216209dc2418469017a1c646a584830316062483090b104ee0f9cac886372b2754f40ca55918316304485f83e52a3f16749cec6b90c751c6609092b103160b7c08387189823062c0c49061216209dc24184692a3e1cc48dc80bd182209aa958c18b273a42fc241818920c242c49588fb504ee27c431b83e708d2177c0f5832d28de06541c08769060e1ccc51a80bd18230484608539d8906062c0c4906121624ac47da827713e218dc2348e270b3a00049ce86a505be0c948f0828d216e0b4cabb82d108f61564a1555818896175a958c3e507ce29bc241818b1c4e167424590b307ea3b5c95890bf0d72519c31d85df0d4a0a0c1aa8c32a563062c2418481216e1a462348bc689070f940c583e70b3a00041dc84650c7218f485990b70662120c1fa8ed70d7242fc2748a9908da3ed43488855a40a560c1a983068d23062c2ce8465216e0f9431c86b9217e13a4ac090b08907062c1f3859d07ca18e42328855216d0f96958863300020f9c24183b907ca135c3484537828214da958c18b0b3a120c23290b700020f9c1dc90b321620624830863f25620fd476b86b9217e13a44f882771f6a1f54ac0d0090616564a958c18b0b3a120c23290b707ce2156537873589d21ae485f448383160f9c858818920c211a43188635090629bc53b89e30a2609dc13882731f6a122c24090b3216e479c27484eb0d6a21bc439873b0ea204bc48880c101d62372241c6350c620f9426b818b07ce120c7da848b0d23175c2d8844b07bd120e234818b1c4e42c40c490610b3a09dc4f889f907c256044f38483216e13a4275826b0f321e4439991c9017a2bdc0ca448388ce11ec6bf43e583160f9c71390b1031241842ce83e5099a120c85b846510aa1cd423d86310c6a3ed413b89f10bae0f844f385570882165a241c3e5091e062c33390b10b3a120c85e869109d242fcac8845708d21ae431f86a50d5609bc36482df0c9a4ac4135559183161a4427490bf090642f41f2848f0cce16743fa884b0c9a1b24aac4691831642c41f2848f0312418400083e7076a42cc22d8a6f14aa1fcc1d283f52392) (ReplayFast.packedGroup 6 0x5f40bf94db04be2214016c039110e00b2a6dc037013a46aa919c333073a096491954a3a81a18baa46d3831c1254e40bb87330f3209a4137940d033d4e0e13b93032a7131a60008003001a001c6348e471b1e54e439887c929294c6e74194a2a61f043c958c329243902e63cc873301714a9e24c8e4aa467096c01b51ab803636ca714d1ab1c8238a46e4827728ca3822714ce29001203c424080cea3570a3c72091ab1b9238a41d0817d01e2234493a4e299c820a3c1378e291b9246ae98194109c530e840be817b015603c471480c7117e31a2714c0f1059200240be8179237e4e840c595731185389e197814e9a6311ec1e94af382fa05ec0bf8179163a008c5794c69a4ea3722604c2c918d12f7617a87971ca529b635c94670d4e154c2918502949b08aca02481d88d2033a3fac0c9019e14bc0a647ab8a46154c2cb47a7814e07741ed803e8f273cac2778f8e8f1f1e3c27584ef22a11e3e82084e920751d9e3b3900709d240023b3c4ef24651d8e00c819c8ec343b427790148c9b193487284ef2021193627484eb2031179629285068bc7001cab24531906a35ea27ac2d301b5120e18884828937113c30d44958a6a0532249c7ab11051246299814c89070af43db43e7817e052a1f2c78f11050f8e13180a887a7188423241bf86ae095c1ce40f3887a11042eb40bb831603cc2488635037e120c858859d07a6198c14780bb29b642fa05dc189092203cc31a81bf0b3a0f4c33182c907ce1204a37818b1f6a18dcac580bb216611a424183e509be000427f8785201242ec6c285c51dae30e48ce43d381760f8c2bf83e501e6148c1e94491831602ec1f1857f07ca03cc2918483092242d4249956f07a711741e98d468927062c24890b50906279c05d90b307c616342bf83e51c4e3754225844d13c627d444a83f5081a102c2854491837e062c05d90b307c6120c21f844113be52cc29890b8837f062c05d90b307c603cc24190b5037e10fc21e84410922277c1e590b90b7218c42eb449187c606fc2218441087e03cc0c590b5017642cc23484830312418400086350b7242e41e58d31007506fe0c583e3017642cc2c6857f01e611a424183e51c4e06248308001037e0fbc6ea8449252a06dc01d41bf831642c407983e7090242f41f181bf216a02ec859848303124184248849b09261254ab789e313ce112c22683f3081627d45de8894892b11a431b92fb0bbe0a3caba946e892303cc1f38481037e120c0c489ef0c6e55dca3785de87cf0f8c05d858d0afe0f940798523091a0f4e1f38500837f0f8c2c6857f07ca03cc22e84b081770f8c2c6857f01e611f424884b101e611f41f18001091611a40c590b109060f9426f90b723c23ed422c87fd0f3609a419d818920c21fcc39680bd062a02ec15c91c91c4a38a432182a10f461edc0df90b907a60ed422394b2837f06fc0c944918906062c85880f308fa42dc2458fb507ca137c23484590ffa1e6c134828f0fe61cb405d80e501bd0f8e079846909060f9426f818b1c4e07041f18555092242cc245847d1f6a42dc22c87f30e5a02ec07280dc89230f8c079846909060f9426f818b0312418424a90b7092211640f5930e892b062c71383e501e607041f18551216a42c427c84fb217e0c2c80482f914660f04516449183160e8c1f2857d01e6148c23484df216e12348f483e707de142440683f51dad0f8e1f280f30a4611a424184df031638947148e272162062483084870b2e42cc24284791f6a42dc85a845923c21fcc3fe872d2392465c3cd80bb017a06540c983a904d20ae418a8245079630220e0c5230992153c2cb40f387ca137c0c58e2701e61244247854f07c642dc22d87f3239207042cb8527092907061f284df0922123c0c583e3216e116c3f991c90382153c07984830312418427a8193036e16fc33984b089eb0f9426f8491091e062c1f190b708b61fcc8e481c10906389c0c490610896178a1f1c18b1c4e03cc1f284910a9e0f8c80484f50b2e062483084830bca06540c981eb036e1934990844b0bb519360e086170b7917960c583e507c6402427f8761217d178e0ca819303d606dc2ed93210b790f8e0c5859d09220f942a784df216204041f190bf0a0e172417c8527296e1d9c24a43e3831616747138491038203cc1f28e490a9e185c35c85d90c7e175c9908d29245a16f20e0c18b07ca137c858859d038242dc1f1852709e613d424a90bf20121d9c2e482f9296d0f8e0c580010b3a389c24881c1216e16b485990b9091e178c3b1876923921f3c3e590b507964a9c41283e30785178e0c58e2701e60f94248854f038242dc0c49061090616740008193036e50ac8df80f101ea1a1431e85af8c720cc414645adaafe492a0e0c18b031241841f284910a9e123c24184df1c4e1674000845b0fe647240e0863d0c72149c1988193036e50ac16982e581e20a320e0c483031642c41f284df0922123c22d87fd0f3609a4135833b0fe647240c49061217203cc172863325620b6c3428643032a064c18981c085cb0cec16f818b0312418485c849101e6120c858859d0c7e0b5434286430cae1a9c85f82e5032607060c58e251c52062483081bf0382523224ac48307ca062c0c490610a4a564a248c18b216a16b40c590b10b3a118c85b848307ca137c2488495217a126422d87f50ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x123457c93af031e388c17b8e0c928b070ca0586b4911b05e40bf888d111600140bc817f15fe2c24006800b0052362457c818f1b8e11b470e86210c7d24fe2b785690d1a24ee22a84f0918b0d5c0bb814f27d206fc1ce853504a21772015c0b901ae00b40bf817912762314581802b160923160a7852f27d20f141d888c492770ccc1948afb03c62c02462c17902fe2c2c0a7942f0a5e2c242308e288173001c0bf81790172050c16688c5127604e4016817702f2028c701839d06ae2d444a281e3127d2d460bc802d000e464ca3b81e3127924ee0bc89391276464a586c3a51cfd23160bf817900a649ea0a1c17f02f22c340a188c516a2001c04b808315f6082c128833326292d460a188c516a205fc0bc814706662bec49c893b004600125a8c179001202fc9a98b050666096c029802f033a0822462c143161a05f40bf8179118a2b7c59f8053013a0ccc0a38ca50411050e586817d02fe05e40f58143065e2d4446188c515be025c93a814696a30cbc05f83e7028e14cc6514143961a050c00380971609050e5a8814316a92c160bf81790173222c05c414396a200b4297853318d2050c1d98b0498d314cc2978b51005a05fc0bc80d718d20ecc445888d16122c2c002800d005638a458143b383d605e4011802f006206641d98d891b2e3a841d2894b129a0012750c95512a600126cbc947129200125a8c02d02fa05fc0bc8adf1b2e2d140f18b4127ee3a842998b5116913a860bc817d118a230c93a814896a305e40be88c511864a9c0bc817d169614a41f08b509b2f0ca49484d899b2e07cc7094b5581e20522587c86f0f3e09fa582c5730ade0ddc1b9817f02f2051c0a680ab017e0304299853515fe2c245828b0f163621bc3cf880104fe11dc0c783a515f200d45814b0d96aa03c45aa8b0d004636240168ea101464ac41668e0302f24ff40f194779286251400253fd82f24d4a958cb0d1d42028c5aa8023262a0cbc9585353927224ec00252b1961a3a845aa802301464ac498ac2cd02ee05e41ce835726294ac65aa8b0d00463a8402a80a3006205e41bf8337028a4ac498ac93f127a0012958c23103164ac426a8005076a0e8424652b1aaca166c31f4ea1828e05241c5858701512c366c48b55059a00b40bf817915f64ac475080d7028e0524585837f07160ca419b852f0a522c045878b0918d22c340f184550d1a2bf474a8bb3046d4ac60bf817924f7223444591929d4303c45aa4d8996aa00b40bf817903d60ccc91f8ddb11162234582927b02fe05e40a39477029a02ac05f80c1161a14d457f8b09161e362490e8b009b1315cc2b7837706e605fc34686b510de1e7c400827d08ee0bd41d293531b112d560be817f02f22b7c5aa8ddb8666014c9c1858702992d560bf817902fa2b7c016857706f60ddc1b5856902ee2cfc9588b4503c62d04095835704aa08dc1188b3d0bc206849fe839d065e2d0c0c781c30ee24c546ed887d10820bec3698ea116aa17d45a953fd82f205f459f802d05924ff45a1818f1bb60bd470653c986520c129c1c05323f14a46948814689230154248531b8a6a1772957c1110a524a9e6eb80048c8314d43205291a79200240674815902a4a4433851e5874a1e3a1f1c44f07c538a60bf81790a6614a45828b0d1b670e9422a8e7e98d3035c0a4852908c12cd647d800491d30cbc14640b9911a0012016c17f02f238a472880b908d200b407880d31b9211b4723839f001a492c018888b000900b60be817911d20024a50828f11d202e42348009019e390413782690f321f2c1458e0905120b24065817706b248cc1ce802d1c8e311c0db803d006e0f1413194e9074d00b600480cb10ae0ee41ea83d7005923a67148e51017211a40be817b02ee37242368e47001a492c1dc83d507ae23a406c802d1666115459a85551ba900b60be817702fe14cc2cb816527960154442802d006d23a60be817b02fe05e458e8adf0a66015436680331c4e066c59f8b3d1686063c70440b98172382498d8e291ca231a40bb828f1c824e0c6e480f1255e033c064852f090a122c723948d05460aa447487f5073a073401e8037078a11348f28597091e059406e48e982ee31a4a4682a3051e39047148e511b66396c05c8e092706372407892af01920aa491980cf0916391c19b956f01b24a9c0be88e92ac955be06e848f23ce536e1f785dea91b0a3c7148e511b66390405c8e092706372463480f1255e033c2458e4726363894a4694db2ade0ac41c482cb0fea00f41e28dd323ca55d60b0944caadf05f40bc83592943230c4628004a55f0a3c7208e291ca236cc72d826f04d21e643fd94a0817305f40bd828f1c824abc137828b04d202e46e452afa55e528a98dd31b1c8152869538456805b05f40bf802ca63731a40be817b02ee05fc14794a305460aa4ab78e0927063724078931b006e2b740e694a0aadf07240fd819aa947389400f8e4aa91b05f40bf817915be00dc8d5c3592a1136ce634828f055e0a9c1568e411c4a52346e48db3294646aa98dc0a326360a241ce54a381e205f40bf8097110a221c93a4db382ee3894a468dc901e205f40bd817f29460a241ce801b1b66027457580c715b9528e0bb80f129463824712817d02f2033c0648489090a536c1ce8337288a39540f081bd007a00dc59e844d1ba605bc2cb54db81e2) (q (ReplayFast.packedGroup 6 0x16c4a288cf1c16385c5718ae11b56107420685c1041617fa571c583030e06042ca8083010a08b420d49458b1616541d1840500b6174c10281eb07de0e145718ae5082617fc20389451c0a382c8c78daa95cb061c0c0808507de16542c583a3080a081402d81eb080e510c10585c1128a382a571c18703020e5c1c28233010607ac4a28ae19c16387c6468daa928b07ac467493f803a36d2467c187030a3772462c535029d22363da81b506ba0e72443c3f523391fd634291d109a6118a3dac1b304a606d23b7c1cd044606c2395c4cf09aa118a38ed37107bd190626583de8c5b065c31f45dd85f615de17b8ffa8ae7132429685968adf0e041bf828c88c30d6406f44158a921bd412785e724710f3e33186ec86ef0ad4133827c86e7151434586d1038f21dc35a4177876a12320a1c4c30b561cac049402d804e457c2779042804f13ac274904a80430084069802680570eec20a402780562bcc0bd817911f22cd2012c255046d0086016802b004205ec0be8179163a03645998025117e2304002402582f605f40bf8add0aee15cc0038025004e0f8c58f8b2b166e16a40a18b21038e07cc2de8d9e82870f8c59b85a904b618b4597926f0776211c3da83ce804305ec0be802b117e05fc56e8179163a23040168069012e01ec03e8b23165e036493a80051666002c0128027163e2cac1dd8d991b9e38540f98b21009624dc38e8335065a1cc459c8b252a7206940108869163500ae580802b06b200b40be817702860b24197839d261e0dcc12d88cf00560d640a1832f02ee0b241ce837304c6096c57c80091d224fa498d437386e62c04015832f02fa05fc016930f06b205dc164839d161248cc5724373865e0b2400580090519050e580802b0ade0dec1bb837302fa05fc49f84610342062c3208329066e1fd40a1888715ce2b8c5748ae115e2063c95781c315de1dbc3469316828717743208329005603640b081428feb19041948461127e2c04016817d02fe06b43fa45dd8c820cdc194838b127e11840c581a1160200b40be817f0bba04ac3facae5004a2bfa2eec02b16022be42b7837b06ee0dcc0be817f0ee6000c95785dd15ce2b8c5748aef15c22bc40c7868d128911865808af9005622343fa888d160200ac0be817f06520cdc06c81610286221c44292af000a375c297846115d5050e49f8b0115f200ac016817d00f601f457f80010006003400580251bae009c297853302864abc462414382fa050c5818b60911b24fc5808af9005a05f40bf864107160ca419b94870bba2b92320c02b01b2190449f8b0115f20d64016817d02ee51e4582839d119e002474893e90a5e14d4230888d15d705f40bf8aef15d22bb45758af108aa1a34a338e94919f235c46782551613094c01b464196022be4015839107120b3c16587f50ee63a4429786408feb05840a380090fe92c16087929095ff235c467c8cf15fe0012581c17d1b12078c5b28b63074a2d9a572cae515c6078c574493f96022be4015835902ee0ccc581923302ee00ac1ac8af916020ccc581947902fa05fc1ce825b15de15bc1b980090caa3a440a38aeb0a6a04040878af115d21a3435a80d910d22bb4408893e96070e44104800b16312c06069802a95f70e7c2ec85df0a66111c2024af98056034c003817d02fe2bec04b8af895f700ac1ac817715f6014c051805516020e7419b85de960300b40158afb01464c3c029800706b205f446b8b01000a233c1518230960345e457fc8c903c62332467c8cb03c6233a46bc8d511ae001257dc00702fa05fc57cc887110a0012462c17d16be2d6c1f08b58828705f40f18b7d16ae2da45c28b81031e2bfa015c17d005605e40a180072941050e0a1800b1189050e0168143005605e40be8afb15fa2cfc57c94a095fb0ccc1044af982f205f40bf8adf004a2cf40138b47001a05dc6c48af9027a0ca41978b45023e2d0c0f1818f1682071c9fb8b531696113c57e8b4d03822d3c57fc3bb1c292bf60bf817902fa2b7c1d280b916912be60be817902fe2b7c0138b4700123a449f48af895f705fc0bc817d00562b7c016838b04b62cfc462800d0012009c7488d8927d22d1c57cc52f16920e945a648c582f205f4a50802b81e200aa1d9c2590411071e1bd83770b52071c937419986ae355205cc449080900ae05c9319005600bc01180b903320ecc57c819d11892be60bc852f15f1177605483e308921772462c199005600c401180b90286492c0bc88c515f3053c1999352918b035c2998529027a1184462893784b60822462c17918a6312c6268c551b6631421d9c02b005e008c05c82cd02860cbc713858707660a32446c2630bb90ece0bb819b270650341a79430833300ac0178023059a07ac0cc832f03360a320ccc1eb005600c401780230172035c166802d02f206641d98329111a31746328c5b03c6315c9fb88c518c10ece01580b9005a053c9f4852f076522360bc888d12c2258c002488d865205e4a3b832906fe07ac0cc856f06f60ddc1b981e3111a1ad44378771126e063c71181c303420ac430f863b0cb21a9a49bc179188230f462293f7188623161dd8d9903e63852446c1eb033205e417b8e0d031e24d449b8004805702e406b82cd028600b40bf817900562bf4462813d06660ca419b832f15f62c0457f888d09aa2c14006800b0052) (ReplayFast.packedGroup 6 0x1bc7954b678b3a39640008101020e0414182947728fe034c5ed44218b0e15ec490892d111224044928b85087636f4438870f1086181c2f085eb122a1084034809283f30624295852d03f201045b3832d17ab175c12e820883f3148c698852f0a5a14ac00081890bbe175c244863528de0cb412e838105660b4416982c9041201845ea8921125a22fc4948b85098e07e46de4bd58b0e15ec286859d17b22f8453b8ac115a61be46048305060e04645ea86a4981328744c58ac102f614340c5818925fe047451f8bdb0ece193418a833b026206e49114be18af6143419186b710de21cc92187510262040418292ff17b6285455e88210c86191c3768ac497b704040c581070c9a28040d3896e97b3000447588f306461adc439875102620404083830511ad2f561f08a8f178b01f42f98420970b1a1c346830712112e060c585f704652df63438306897712ec3df4b678a5a14ac2ef4129831204a25b2cc03025e2654080835327492d8e16285a70cdd2d8616380ec96bf093c0494b5b82c203725acc11906520c1a5abc0f101b92d560e681d107392d4e29a833702952d46311932a9697155c1da843d163d2d262318d2508cd2d1e361863e968b13242584b438abe01f459e4b4189d246c259fd05305ee40ba59ec44308392cde00f8b3580363d72597ca0b141a0012590c0c9019609bc23492aa80b7016c2314a47887e112ca274a45948a291c2d045ad864a0e7202dc05b0b59066602d8198963f016c9ef457380b615ca0dfc05b037d1eae02d87aa8383016c0e04b1d80b63022446c05b11192c4602d92329617016c6944b0380b630ca243c05b090d07ee02d81fa95ff016ca114af980b65032577c05b28552b9602d932095a3016c98e494580b64b721c3c05b070d24fe02d8e56919f016c724483780b639123e1c05b1ba91c1e02d8d7e8b83016c932459780b61f0a2cac05b0b2d0e7602d839c8b17007479b45838b9213a441b447f84de489222fc40b2311117627483ea8737131c968439383d6546a1c6c5cd07350e160f9870728f9061e1fa92f0830b17248e541838e8a478a0c0c5c51b4101ae0f9921680b7016c035406582320c1202dc18515f2117c0328e6715fe016c0c492f680b72bfc22f80651cce016c72184df1c1e06040098ae51b2a0b7c35081f329b648520c0c45f1c1e061c0c1805f1b2a07cc0c083ef2a35060626f845f030e060497887dd0fce470c384804f00da082c04184df25e21f9c384806d030236dc69c8073189a4bcc627406588be06142c5859500ca0e8c202805b0302060c08b893f0d42177a032ce4309be061c0c18af9070a39bc0078dcb00b611b403285cd07de46721c2c1870306340c4678060830b061422f8e6b1952512c00f8e2e830b0e341c2830508be37947218583072606040c1858b030a0e842e08d9500b6141c313894508fe372c09180dd01b612b422e82b12586383c14681f317aa2c840588bda928b36540c081830b2a162c733840507ea2f640f991ad1c1d178e0f992b28b830e841c98181070a061406d80dd095a178c158445f830e06040c181850b82117c06d8b1d051e4b0c70b8e4d127e016c2e6806b09be13fc6f782f504da49143cc81f3234e366c56892f08b2307cc65b445f95de16542c88b0b08be2512577c45f030e06040c28b1d01b62c0c5778082960706040c280db051e117c6b3800b001206dc581445f80d617041d08b110002117c9964b118b820e4c0c38181070a061406d803701ba0754588406b870a0e340358b1f06092c0e00e8b02964709dc61f4b039b4a36ac5818c3e963f06040c1811888ff060c0c2847f25152c2e2e08181030a2c2c25680dc96172c2c1c98181070a06149c24b1d8b820e4c0c08385030a4cb406d8b11895a0ac2585c5c107422c1e0c591fa960b0ebc2324b039b4a09dc6d54b0183164d02577c1ad1acd17066548aef28962c0c2e08181030a036c06e848f051e2c02577caef19512bc6000803895df06040c280db055e160c2c5850300d60b7c0c2818101ba123c06d828f16062bc400f8aef23b12c0ea1e828f1d1206040c2944d0b06162c5808def0a0613ac659806a960306040c1811719920462579c00901952bc60c0818501b60abc71d801f1d112b962c181810306162c03581170a05079626f918080db17340f2405b80b64b0c03645c1803e38ea1cbc3ef242901b60c3818100da020ca24840704160e4c0c1838d072e0e1449f85c115ca045c08c82df09be47fc5818e2a927f2bcc57c8afe8b830e843138af080db24fc2c18595083a0e14209805b1b5e01b4206801b1c6d01b60f58b05160201b42e04b01960e0fbca298b00960f06040c18be100de2f12582c18703022c4403a8b069607007c726493f927e3932580c04528723632579c583071a162c1c28af295ff160c1c6858b070a0c1c280806a95cb160c1c6858b070a2b9257cc18103060e341c28c4925592bce184850700d52bc68d6805a95df38ec2758dde95d7171c9a74ae99d1a0792573c0010006168202dc05b072e0e34104818703062b9a4a2c3df12892b9e003806080b7233c1cb838d0412100402d8187030a2b9c0c58039006e0754a0e800495cf38cc00f8e7a95cb0c14a7c4ae3819609bc234929495c3188c63b4945830e061401c48cf874607ac1f785830b2a162c20282050ba6))) (q (ReplayFast.packedGroup 6 0x82213cc13309ce04cc13c896b13160c7447e85870af614340c5852b0a4625dc4c186b710e61d441758277090e11ec86090c507ea13ac09842eb84f2062c175814085cb04cc4f189f906461434343830115ee1dfc4c8887317aa1d44020813084f30b9409985870af616740c582790a6e11a429585230e92063c13b900b0c76121c08e81190bbe175c2e690c105be0c9c1a9825d03ce0e743be86810f96431c1d483cb21851d26099850d0b3a062c4fc890313e20c8c35b88730ea204c402081f313222f5419386ab13b6047434690188a6f04cc273427985ca04cc2ce810104f209dc17a89db0c7e0c2c2ce852b0a461a941aa8305053b0c9c2ef4279826614342ce8001031638c4716863f0c7611ec2958523218a177c2eb84eb04ba248456089f10636048c13c80ad0d6e3b64475886910ea018416d87a3012e2c0c19c92ef053a08fc50a948713950b96099818b05ca139c175c2eb09123eda273c59d0c7d0bae0c584690a56177c0f5848908f617347de8e5309d647aa172c5850af600041728b0b00ce07ac099859d03160bac7cd863f0a4604742e6882885cb04cc2ce818b05d63e6c31f852b0a460b92175c1330002122406842e58bbe04740fcc32717a907d6a80826a8283262c43588fc82672f6c61e813328fe0c94361859d03f200040c4863905aa4a641464133987a14945ed81f9000204cc0a081f505ca1a3449082eb05f20bec09192991f810bae61e852503f205040fa82e50d1a2a645ed8921026630fc08e88c90b3a39640c4853707fe21ac236901d03e63ff2172c1f517b630f429288c9187e04cc08e859d1cb228d462081890ece07cc5b241f597b630f429288c9187e04cc08e859d1cb2062417287490a1a23240a083210d6a21d45ed8c3d0a4a30fc08e813305ca1bdc137818909ce02ec72f90fb21020bac0fa8be08e9328d44d181f30ecd139e0c481f305ea4232172c18905c905060998bdb187a149461f811d11921b0c0c4892d147e2b04083814115b21a3c172d02903e6401a0a0c6c303f22a8461e852515822f6c61f811d0b3a396451f892d020e14dc22a8ab30c720b542bd81890cae3a64376869b06fe0b9406d413397b630f42928c3f023a23242ce8e590d8607e431c857b0a1a04cc4968aa1147e2b0418f8107026214dc0a0874909ce115434792b715662b6432b86ed0d360ce40ad896082672f6c61e8525187e07e46198133145e2a64083868d028130ce5ed8c3d0a4a30fc08e85850af62424490868d161630ca4d1c4eb222905065ed8c3d0a4a30fc08e85850af62c2c765413391920c8461e85250b3a1b0c0fc863905aa15ec2868189026605044d1828d06fe310c346868b12b22b1419f81030dda04c432b874915524adc2a3815a988706242ce86c303f218e416a81330282268c146837f11920c845ed8c3d0a4a30fc2bd850d146a250c3448541020a290c09886ed0e92190c32b88051466115425a84a096cb13a481041418282268e0558d72828315ec5ed8c3d0a4a30fc08e81890b3a1b0c0fc863905aa0a341bf817511920c840a0850d16ca37140998bdb187a149461f811d134631062778a3493473024774413391920c845ed8c3d0a4a30fc08e859d1cb21b0c0fc863905aa05042bd850d03121dfc4348873100a1d440988133015602bc146837f134628d4081895902ea2d94619cc331ddd2d960008d62934700040c58107020a235ca3b80d5146614ec22a84b5093e007c87248c9987a14942ce8e5917b61b0c0a081f9135e268c5b288c8986f30dc3bf4b6582821b0c4d78bdb11fe0c8c61e8525135216740fc863905aa14340c4868728fe1a943bf832506aa21cc14683050ea202ac5b28118919323244ca8c3f864a35e2464c9a911fe0b7c083868d023a1dfc81b9053205221a443982e908aa4adc3a889a7180602bc46480d5127215040ad4c3d8d8605042ef4c3398123be417a8eca98130bec17b8ec497c34bbc0dd8291188d2f6e3618141170b14cc2ef4b6782c2045a320c01f005914de59f9020884324641d2891082831b0c19681f90b3a062431c82d5051a050426f84210a6e2f52210c32d0b0a15ec0c4842116160822210c4210ba607e40c4832d0b3a18e416a828d028202ac5b386408fd7000401d464184b2096c0bd859d09be1194286800107fe35cc5508acb116e1bec21d8817156600ec2c386410b0a15eca5884b08843174c299814109be0cb42c2857b03122c2c49b8209070608ec128842082832e140a085330a4a24820a0c189065a16740fc863905aa0a340558b670a1a00045ea814100c2032c48c891100621fac4864b8583120cb42ce81f90c720b5414680ab16ce1434000812101962e145608aa10a4a29dc5ea80610062297c3f5c4bd074a208c23b88010fd52f560c48bd4970b35cc5b3c32d0af614340c48041126e08241c1823b0252094412e80ab0d86175c299852508422d9c55c8ac1115e272c191886b08761adc0808871060a210ca3f86070bc217a43778ac496cf0cb4020922d031224dc10483830476094412e86c30bae14cc292842102f607e409480010196167472c80ab0a1a2d9c435898b154222dc4e98acb08761bec5c28a1d03462f6c08c881701aa2aca40bc53b08aa12d49c0881697b7167472c818b060a51fc3264b8593a622dc06b80d31566020c08c896108aa) (q (ReplayFast.packedGroup 6 0x156c07a80da9867156c2a78b47187a047c6198c0320be12ac17a916d09d628d261ec30b06a22d62619c55b0a9e2d1c08f829d18060bdc2558a3509d24142601cb4722820a7481a4be1803e006c7c34bc1978217ea5e2c59d17892d1e5a380ba8adf04a40c581890ade08ca5edc2cd06b60ac25ecca130776280a5e2c4d10996118a57bc5cd15ee443a5c0c5cf0d492d1e00f910e95ef173400f80ba93f3062c06e93c101c525ae2ce84630a9e1192490c2170432142a0cad28d032911c622a8e8108e12326096859f00020184060813524b120ce0c4818b025a000401782d701ee07842ca8259105310f403145af8b3a062416985ae902b000451a810528ed1d3622284470b711b1e4c389890b4a25ca35dca8b07762972230c46102e914de0b481190112045c27e835102670cac183412d8a6e14ac296812d0266177a29aca430bda26da096c5370a4634c409642ef895a1a6a099c5370a5e14b429585230b0e15ec2ce8001064e35e42eb8bd50d0e1a94020806106aa0c1408081190a6a2f14099891507c22442099c5350a6e14b429581330a1a0c6c098875110e61dfc1778a768a6b14dc297852d0a4604cc2868ac112420c74752412d8a6e14bc2968523025a16740c4811d0d56205451a853508f641cc17c8ff88a6b062441442e5803e4212099c13305ca1d32099c12d026616740c485270a5a14d44f884650d761b1c3b38d7902390b96099859d05ca18fa414c5dd08f7062484694b9200d0b9609681330b3a0624291852f05ca276c23d811d0d560bd417b900685cb04cc29789030a56148c17248158b3a062408e86ab0ecd1e8e2f993d888f7276c48189f90b3a27c408e86ab020e1a3481b429d89de0bec51a412d8a6e122429b85230a5e14b42958469025a1d3405d81330b0e15ec2ce85d70bbe097414e82770c76121c23d8fc31f8e1e8c5ea8041102a13ac2748f9d1f9e047441b82d90d0205040de8fc8902b24846b98ac08f470c9c10392ff023a3aec7e78f9d07ea17245e9429d8a6e14b4295812d0bbe148c234859d1f8211ec8798bc721f61aac19385370a461674296812d0e9a11ec879846902662f1c87d86ab0d4a0d5431d852b0bbe175c12e852f01760e7416c82db0d020a7487a81bd11f91d36099874d0b3a2d1a3a6c1330a5614b4297852312061d34172c2e50bbd1d364f8890313f216744ed86ab023a041c3469028825b04cc2ce812d0a5e14d431f466b8efa1d1408542e58b3a0c9c6bc86a506aa0b9229bc6c30a6d06ee0c4825903750bc60c481bb864e0822096c6c30266167409681ba85d700040178060853b143405680b311ca14ac29185df17b201045ea412d825a098436181330b3a062c0c4829d03c20b6431d429d825a1b0c099859d0b6618ea13cc0b1253907e616088148377175c0dcc52b0c7d04b6361813304f214dc2958523025a07e44fc890312d60c8c0bd81b9037606f417582f1053a35e2178c13313f21bdc286859d03161a1c35286b506aa21c443a884325de08544d982330bc217d430289f485d704cc4818383071635e4172c30502020b920fcc12d0a6e148c29582790a1a07e40dc81bb037a177c2c3857b0a1a1674000832717aa35e402080610d0e1a9412d8355073a0c142eb810102320bac13b82730f4604c46b9874d14ee2b0492182f10c36541c321867b0cd62b4a3d1c5d70b0e15ec286892d1222248435a886f24861e8c30695070c8619ec335892885d7175c2c3850d03160bac496891112421bdc18e86b5251e1e8c30682331202086410a8e7124a11e8e30d85f307c22452175c5d702f60c6c0988751240e21cc3bf8a7715820bac178c5f305df0f8454742eb831608cc4e98219042a39cc92841f98b3a262c47e831d03f2177c1938d790d0e1a9435a835510e60c143a88101026107e602081f303f2259a096c5370a4609e4099859d0d560474096896b131623f44b78983020e1a3481b827705d504b629585df037606e429181330a1a04b417889f91206276c19187a305d20bba178c12d0a56148c0dc81bb05e228fc4848a3514520c740bd86f70b0e143400086b71ae621ac43a8041008a0414977889928ee08548fc807b136d0bc6291811d0b3a1aac286831105de0bd417b84891f550bbe08e859d0d560bbc17886f70f4620a449047a38dee05ec928928f240e1dfc17d812e85e324b4560817b020e300c6f39222825b14ac29181b9037604b408e859d0d5604cc17889f9125a28fc5608277020e40dc274847b205d0bc60dd81b90a46047429581330a1a1bdc3d1817b06460bc44ed89f1020e1a343bf903710ea0ba497742f18dee06f40dd81b904ee1adc438887510864bbc10a82ef146a28a44db874904a217843028a3917020f8451642ef85de0bc481b47a38a46047409989031212248413b868d206e13ac23d9138825b167435581330a1a0ce41bf8bd5008204b43d186f71066240c4848921063a09dc414c68d1cea20a2419c6f70a1a05ec1918829aa5649423d1c11d026614344fc892d147e2b0418d827702f6041c6f39223026104b608e859d0d5604cc3d189f9125a28fc560831b020e04b470082f71bcd1e8e08e81330a1a1bdc41989031212248418e868d0d6a21d49778e7505ea37f23a4c18b04a208ca175c189131623f40a08d7302020bd402081f312de259c19383050706) (ReplayFast.packedGroup 6 0x1d6c037870f0126023421a8041008625dc9f488fca1eb1b141ce50e584c60984447941712693f26096859500020374971861b04c23f0e2e793711c593ef6629818b23a256243424f9b88561bd42a487ec84f3130413c4dc58862145c6e24ee98dea0d2c9694ecb89b60b6c3424ec385b24ef40f047ed8a2e12f440c87ed10453aee0bd8b8917462e4c5c184310dea151428f834124bd3a5637a85450862497a742d2850dab0d1c36a4b6996e6041c5b4486389d2218a314c6290b4111c621883a5016211c273ec5450dea0d1c3258e8524bd398637a85450c96497a61bc34d0da104c661b81309cb7132c266954e9c9715647124e09888e1652467c5950afa15fc46786271c11391e30f94fe9c830e845e84e258c3e5562704c4ab08cd372623e83d296830c9463387b5168136c609a8e7c9b1f01848fe8062968350dc1ce4b05840a0ff4a8d4adf887e1134042473189521cbe25785948e5b11f431083b1160a492a1ebd26b25be0ca40a740b59c9602d471240b78b922d0205ac0b51b921cc47238017073e559205ace5b016e1cb43f99325016e1cbc38d87311c8e02d4704818b073e05ec0bf929307de01346c78db10e0102de05a8e092a7211a43988e47015602dc1db40b587ae06cc0be817b051e390413b930301690f5e72d8e611d2a11a43988e4708a605f40bf8179001a492c01a803307ae2bb46288ade9cc30abc0d981b71d75396e72584991cb6528c6ec81b71d8637247308ebb1c113986a518e4b0932398472d4ec39c96126472d94a3055e2b7624792a88ec713542ca40b782fa05ec0bf9411016e09bc2348763244a4dc401a80330d9a2b7275dc17d02f63aec0c9945701693aee13b8e409d4b14cc2ca4e9582fa05ec96280b69cab17242068b408e63008472587311caa11a47128d29801203c40678289050634a272ac0210e624aa424784570fe6465c398800901e2392c1d483c5079600f472a81d51c491cc66e48e4b08da3a5439887c900420ea41e58e5518da389600f8e249d2b11b4a9c4e91a89e180412b94869d1b08a4a024e898a9e141a740cd3906ba045a73fc48f0fa139ee22485da9ceb163491d4bb582a2123c071409982c202643d7c39d106e4d9204cc2270132020a17ec31104ce2ed43d782fc9b57091418c837c872b02441ca8daa9ce71ad494384729ce30d444a244bb82fa12ea58ec3251639127e3de8805093d1d2e056831b162a1d2c0974e6f8d3a491a735c551087a1652587cb1b01662c3a733c4d32a69397e1cf8b069b0710046c14e5986fe0e2c1184e57823e046419493e89ca70e7c8ee4e4d83e601b2724c219271d391620885c507ea0fa2721c0152ac138ee62982a70cc538de1fa91989c675014154835d01b538c600480f11c5938be1ed80389c5b00f401b844d07bd38ae9e580ca9c53133c0654e27813e0212711c26105960e7270fc0af0a361c4270ed1ad0411385e36b85fc8adb040c097439980de0d242b2856d0731383e0ad87571c174a3c3bf402b885600aa63bc6f506221a3c91b44938a9a01e42f694cc87cb482c1f2821e85cf0b9c03c834918ed0a7e3688493053d04c62908323026138161a2854b02bd38061bf838b046d37f61af86ec98133b0c6048eca9beb175ca3685da9bdf0d3c4a24de786560e726f2c11707421d9c51b895b1246040c80385778aee3fe26efc5530a013776a13870d16bd375e2af855701b9375616c839c90bb0c8c42e4dcb82f614848c1877e9b8f09842da93e29b8b12f41d2923c9b6f16c49184db586fe1afc3774db3874a3f7a6d7c67f0b2936ae19f815c9b4b01bc12080929b3705e421780711b35368622a853b2939367e2ab80e29b37152c64c4d998206151c37f4d978a56365622285949b1b001c651833300c1362621986068057150c0154d7f8776128a6bccb1b016214646fa886e96bf10ec5af4279857e09e239cc739251e2c6a6b3cf4f2ace42da6aac21d04323d9a69cc32506a20e72694c88d01b52076137881c9a4b102c10c91fe9a071a640f486c904161802664c4e90b9a0bdc9af84590fee462c6b894eb03d132de26b843f0b2932ce37185fa9953270454485e9152528565428a1527f131de95c815e98d3000401b844d0079319630985bc98c3184c2ff4c5d8c2617ea629c12d00020b6416782db18a615fc57780de98a70b6c16780df18ba0b6c1678c5298bb0b6c16784cd01bd316e524844d1149285650a89f104ce28d262bc5590d4931564b4818f131d314e0968c490b2931462ad84b0989f243448e83bb12290c5618a81032881313603f91789897037c624c55b01b53116130812d0316062426782d70b2a184c0f04c4383165422389c15b0e261b4261fc6fb049a1eda601c5470a9a2ada57bc189017e0a323bdc77b0abe155c071877b180610642a8857f025a15f42e0855f0aae2bdc2ce8467080e2d1c0c5828f187e037410c82cd22d20ac45db834f023e416a601c01f0ef615442bf812d0afa17042af855715ee2d1c60180e3187f16740c580dd13f20b34158834f136e047c35682f505ee417a57bc18b15ee30ce07180dd069e4efa601c2171f0d1dee5f0816f0ef62f844fc808895ef1674356811f18051dee5f0855b0112082c04282550ab2153c5a38af70b3a30cc35686a505be0d4419581e924aa1dec8dc8c3f051e007c1369132987f)))) (q (q (ReplayFast.packedGroup 6 0x49746f2875f053e1e3c016875507920f1c1de8a91114e245c4a886f7008a211214fcac3146e248c5638a8712b60a7c34585490206383a13ec2d90cb217d437281b504572be4046417785b2098430d83130ba6134c1cf93730d0a05cc1d08003008616540bb80ab019200bc37185390ba60e842cd85e104c20b641be822b061e080c19381e10d4e55ac284827d14f2244c5388a2b020e21aa13ec3a10a120684321843104fa196c0d6802106e60db414f8511056a207c43986b713aa0d2c56d429f946e0d04563427d88620e84284829f0dee14741bb86b706d60d9c4378873103e1e7c15a89f30fb209f215ac3a1073e1e3c1e4802c853f2b6c50f89fb14822b0c1a382b504ce1a3c14f422b8dc614e4321859b0bc209841ce83390e3206fc115835d06a2199404686a72ad6153c0c6875f06ee287c45c89fb125e0ad4022851f10bd0dde28e83771136242c0228d7286ef0c5c35b886910de48d43cf920b13fe0ddc511475f93ca29e44a68a7114563244504471986721b8c29c86430b36178497186010aae1544332834f00420dcc53c88a3137e25345388a2b00de1d7a1b9c719120a248c497891f1266242c18e851106e51c66218851f0e3201146b98ab515b612dc31447199172226c45688bd06460dca1bec59b148a243c0248045113d05ce1d08003066614bc1ce859502ee03040b99383007105ce20c8173045e0222189c3a1073e166c00180430bbe18fc29584d326e6123418984050182015401c431387420e7c001852b09a6123420280c9005e017a024c90f1ae62982021c6330ba20124195804305b209847618c670739010e021800306fa0c4a33bc4db00790c4e021839f00060f7c189803b0626010c1cf80030cee3b2c716467784c6126c38c80490086166c33b86e321ea0d3c1a886650aae1802341c17f103d012602486830e331b0c2ca468380860e7c2e780490c62237c18985d10c66000c0cf86b90d064494849910122a60bdc4cb89dd031e25c2341c0490626010c001839f07be00ec13186b912ce1a1424d86e321ea18c434185cf0ba218cc38c835706b218042a8811f11b627344f9898514e226ac54d895b158e08fc18c82bd0862145c25e8bbe92cf0b6c1678c4a91bf01241898043073e0f7c00188df12ce25d246fc2db11bd25d602486c30b2a1ae4362861b008618cc34183130ba225d4001819f07421a1487a86e312f206fc1ac86010aa2047c3b38a71074a2a6a4bcc0490e320c4e2e8863305b20984761868521ea186c1158313036925d64ba8979031e27b41d289e492f326941d2899c92eb25fc1d2897891bf000c1cf8e2c8dbb1b6436e86850722186a46dc3a1073e1e3c1e5802c8fb327cc51b8267142d1c660218003073e01241ef859b1c5a00ec16d8ecb04c6126c87a86e50d861cbc332468380860e7c02483df0c6627845138683140a099c1888631149e1c6416c826121ea186c2e88c891d851c661cf83df13c2281415a83a10b36000c0ce89750b9e17443618a45133616540c785392106383413d90871c2211ac3cf94128d07010c1cf804907be000c9e6831312ce0b3c3ec4313859e18cc13090f50ba20aac761404980860e842c2857d099a136c26b86750d063ef40248a5311b6289c0be82bf01be2df41898261035a186c87a89bb0ba21ae42f0833906b6266c2808a65047a295c2a28c76809319d426d84cd0092037c189c6831dd101267de86830c66010c001871909ae136c26984cd096615f42c283a104c2186c87a85cf0ba21ae47618501045606d41ad83590c02047c73a8b5315ea0c4c4d2891b1d4229ac5188a9b0092041460443139b3229c446f899d122628ac08382bf0626387a6ccc11f07420e7c21883a50f1e256c55589ab146e2b1c49186f51b313ef6341867509ae134c2be8585008618cc1d0839f13c227b47de82610c3643d42e785d10d7227947618501074a08ac4f981b50f1e0d6408f4fbd89b61a0c26680df1dd32df40d8825706ae43d25bec4cd2b11263e15687868c531bd492f40438c6618a402180010c624e424b3c26300751f6615690f48ee327f44f38941086a26ca249cc55031e24e44d8899f086b0d2424940438c5206240c58c53011a0004021843506fb136c1be443598a604b434285950cae19642b080e28387196406f40438c5206240c58c53011a000402180e503860df626b803c8387314c31880e50312062c04680011f85010e3148fbd025a070c26d8595095e010a0e1c6291f7a070c0968c4b0cea16520e1cfbd0cb6010a046c26103c1010e2ce8fbd0cca190c629812d0cea18c42ca8539055a43d41318257008622544f789eb13fa23444d984b501a60d2c4a0941709261d644f388090aa2128422a89f0808743d412b826104c608ec09685950a7217440c48043136226344eb88bb11ee0c640c782bd02fe034c04189650692505c03792b71b5a1eda021c6f521ea0984131823b025a165429c85d1008631544c789c912d2271444988cd063212d415e817f01a624f41a6837d25a61f643b884a3003e070a021c6f521ea098c1c5823b025a165429c85d103120d2c7e480d30042020c02182bd011a10d418c818f1dd24bbc3b888830386482c10c821d1e6d10d649c94171121023615e86f5256e1d7424188811b561b445be899480870984131838b0476259c872888f126a) (q (ReplayFast.packedGroup 6 0x1514056886d1a120c5402080450a2a320c58b860100fa02a213ec311057e1adc434886f246a1cec13e9375184d09f658a8c2d06821a2c2a286d284f70a7c6038d2d1a3a349c6958d1306361bd42a286b708624a3c25d411b853e09842f985f50d364fcc0598501031a046c13e827b1a3a34ac6378d2319821bdc65d427b862209ec3d0879f0ea221bc35b8c83185602b42b6427b86220afc13f827b015a099c5fe42798bc20c5c13c427d97422d345c18b7919222e7a13cc5d304f22cc475d8b9c84f3174c14f817d04f202b47fa8fd904fa0bb46b68d2d05f221aa176c0ad02fa0bb417c837685db34746938e951a2509f638c82ed0a2a34b41a58cc084f330b43ec8341180d04be15a8e470c7e0b646f78e7101660c2c080818d128a0ce41a983550c3a1a142c291d10bc209e4422827d00b20a7c3ec812f17462e245ce8e9517250ad616c862b045509f66788ce318c63364679851d0a9a10c4314427985b237bc4a283551ce2190c34291d10b0a134c02c8e47053e02cc0c6830b020209e413e812f19de33cc3258cce84fb2e8c5ce864b16f109e65fe8c270c9630b2097c2bf063602b409740b184c2174c16c804308d218fc1d88e470c3a1884765868523a216142be827900b209f4058412fa45204ba13ec9451bde0d4c07040b3836a078202cc33300b2053c0678015041102c623480cd053e02c415a827d01662dfc5cb83130202041c2828b9481670ad423480cd053e09f4059831b057e1ce469087110202041c2828d5e84fb02cc18d827d0e720d8c6978d4d074a11dc7ef836d1fa10d8e059831b02f60d8c68c836b08e63fbc7ea836d90060be43a9812e86d711546a8874b020214121b1c43106d509f6059817b06c609f45c78ba706d70e946e6923d092e3f721b1c0b302f61bdc189885d1ae604044378505100211dc1d283f71716205c5c642b582f611a414f82b516da2dd45b58b710dee217421883a510de21cc40f8801092e11ba15ac469053e02bc15a836d06c60dac4358cd50202041c2828cf486db33ac6698ce90d3621ac0818c5e86d70d8c42e886b10de0404400850508ee11cc5dd83a508aa1a6c6a9436399fa0c5e34d93f301c10ad6057817b08d20a7c37a82b519d2337c67b85451b890ad637a86c9015e11a4066885d10d635cc437928f02022004282847708e60ad41b183f70a8a12ea15acce708aa3392058c469053e0dcc15a93f306da1bd42a280b117d62fcc5f48b2517ce10c418b952b097502c637a836b02fa02c439c8c211b8a305a1b5c6f508d20a7c5968b2b16722ca421883a516361a2c7439182856b0dcc15a864b08e20db215acbfb17f22c9c600836b17c909e616c804308d218fc30e868523a23b2c3108e4704f2037c19c828f08d209841ce8333019a2be42be86ed128a16142e983b103d6140442f82b510ee0df41b6836f068202c4594437d816602bc5b442b5a00a40d49858fa884f30b64021826108d218fc30e86850afa161476586211c8e186c13c837d27e60ad4199814d286a21ec3af42b580860984234863f0c3a0b648e882791c8e3b2c2e9861b0bc20ad243dcaf504110ad623480cd051e0ad443bcff51fb238fc7e64515837e080c28a475f9cea04ac300437d9bde0984280885e856b11a414f8021056a02cc057837d16e10ad6234829f06da0dcc2a282b5241621f439d875f08622fac0588b2c90bf047c1ac839d0666047202cc05300b200e213cc2d9008611a431f861d0d0a474476586211c8e09e4238c69b01c10dbe5f58bf123ca2fa213cc57d0b0a09842e984690762186c28085e1117a0dbc13c887710be11c446d4877914621ec29f8b1b10ee482a451c8db0e7233e44518ce091b72ea45c888a388aa0e948a74279917a0dbc46d8279175a33ec1b58d5284f321ec58d886910de48d439d920b04f2228a46dc8bd10be35f245ec50f0a32145c6af48a38a8a2e9243dc87b16e22dcc5b58455161a0df243dc17d10f6159c218920b19b6337443e8455293521ee37a82b524be14fc67a485f90be482c43e873b10f605f413c86290862337a43dcba704fa2eac5c78455161a0ad242fc53f0a8a35ba238ccfd1aae35d40be847086df0dbc6758b990e7235821b7c36f19d235745cb8d071d0a09e21b7c36f19ce2e5439cc73904f10dbe29f8689241621ec43e928f0e761ad458d836f01da2db2422c17902fa2d323eccc1b184e30b474a8c128ebf2cac13c8be88e331c6419d83411a151c6669683471a010f2681c902b208240ec793901d078f1034a73437d96da2dac74a8b7686ef0c6c15f871086e72fbc60e8c2f16660dac60a436d98462cec60c8bf518760dae1d28d7886c733e466a8bef16e2336c34580af1b650c4e059886a856b1514314429f853e0ad428c851b18410ad614f8c1b0a42356a14fc5170a3a147c615427d972e10c45c7422ba35a16840c581e082e7010c2cd81730c7d05de18086a682e70c4c16c84d30d0a05cc15682af045505ce130861b06260b64269868504fa05dc2bd8173005e036c14f860106ba01ec58191f8853f01f420e4173874205dc16c84d30d0a166c130861b062609f433280430a462b842bd85d3073e4dcc0b98003056a322c01c80d502320c2c1b1925d053e0d9e320864c856b174c23481eb07420e7c13081b715f20e744a281e1061e04740da93e102ea) (ReplayFast.packedGroup 6 0xd541a98b1d1c4a0bb41b9850285db0e842bd84b101c5073e30f86b91c8e18e416a80af073e175c0e7862d15f2103c2de8445080a1494a3f83551c49073e35c85d70c3e18e433f9529032e0e7c0578e4705aa0dac0e785bd07b60bb458184050af61494a6142ed8c3e1ae431c85d70742391c16a80af0cfe073c2de83db0746000c19683830412100c02b8b0b006e0ddc37086a7163a0bb20e7c0af0d72175c30f86390cfe0e840018e4705aa16dc12c922d08060ff402b8b0b074600e41bb81cf05d90dae35c85d706d62c0c0ff8b0b1cca15441bb436b8d72175c1968209245a0e0c12885bd0bfa397421f85c12ab651fa0cbc39f1c8e02bc196861f0d7218e416a868702020dac2eb83f707f2125c0cb8471092211bc2d195290b7a2c0c1ce8405126e08ec286857b0a661bc42f08e5d28de493c055806909761ac44358871124e210c30244bb959a377445c4197865a165c0cb846e892f0d7c1c344918c3e1ae431c8e4705aa02bc196836b0bae0fdc1fc8471073e0df4001846f08ef2c0c23ac937007511c67218af9081e4fa41aa8361022d11be1c1835506c2082402e811687f30e7c35c861f0d4e38941818525160610121fbc6b90c3e18e472382d5015e0cb41b585d7000611241fe8445245a00ea1bcc5eb17790dae35c861f04ba20dc1ce86ab0d4e1b7c37086db09ee0c5c2c686170d090c5e6d7861a815f187c35c86391c8e0b54343951b0bb2111c1b5839f07420e8c18b83b70d5215841b083f70d5651fc20285950a06010425984db09ae19d4080811101be4714308839d00420c3c1fc813114c22a8c5488ab511ea1c9428d8543085602bc1bc886c87f3246c497891f121e245c37b85190d62150c215918287ef0c5ca8d836b07420edc1b086b90bb2187c31c8447073e000c72382d5064a0e7430c826104c60df401d43b78d72187c3538e250a4a155408a8502862f187c35c86392a361764223836b07420e8c72384470d72187c07180dd09b60edc3538e25064a2c7429286190c22165427e8316876f0b541ad86591b6e4f340e7860d0de10e8e26683a3266e38921d1c5250a9e16521bec4d707bd0dde71294670dc216b21b5d51b0d721764223861f0c72391c1b58e250a4a024433f85b10b2a073c2aa83738a9e038a1b6c51908ee4a1c358436390ae0edc1464091aa360dac71285251c8e1ae430f86a7064a024422985d9088e18e416a8ae706360db41b1436baa361ae42ec84470c3e18e4723836b0a4a154c2ca84cd0cea0dbe2d0818b2b110daea8d86b90bb2111c16a861f28ce0c941aa839d0c3218441b594c30cea0c52048d51b0d721764223861f0c72391c16a85a1025a0244712946706aa0c941ce86190c220dac2ca867529850dae2be86dc8123187c2d0812d031602442478ae72a361ae42ec84470c72391c16a836b0d4e0c9418d836d060a48741a980e286db13f4089859509b6032a1b1c447060a0d8c18b83510c010dae247861f2a361ae42ec84470c72154c6a5859486c714942a8850285db136c07185550b290ad62a1842b0dee372a048d51b0d721764223861f0c72391c16a809105da149415a85950aa61a9c192831a856b1ae430f86391c8e1a1c25984db099a0d8c19785a1152e0ad447380af12390d8e723861f0d7218e404882d50637482414642ed85aa187c712946706aa0c941ce81290b410246a8d86b90bb2111c30f86391c8e0b5414482ed09660244712946706aa0e7430c86dd062b1654189c12d0b41024617684b31c8e0a24055951b0d721764223861f0c7214942ca854f01222a5c2d04091888e12cc29285950a9e155427e8e6b0ae215ac30f8687097a130418986b110de21c443988010e1e1d4423a83a3080a0104393831507ce12445ae8b4f17362bb4038824701210c5648e85a086270b546a68ab3244e36da176ce47051202ac18980ab2a361ae42ec84470c3e18e434383150a4a165426682ec862f186c1c18304862b391c14480ab0d72176430f863905aa1a1c712946706aa0e7430886f10cae0bb2189d51b0d721764223861f0c72391c16a857d0626389437086dd0c320e72189c6b90c3e1a1c2a782ed8b420ad654b8ab3134e0c8428c8e72839f1ae430f81cf09fa154c35382ab864a48720e7c2d50afa3894a33835b0db22c749e682b10c32073c2de42a581de131c71e929c84ff0aac152839c84fb170ca3a821b0a621dda13dc7b905f619aa13cc3f5278a34320e2c5a9038908ae129835707f106b609a805e82e7115c7af40b1a386465c02883ab02425182056c87d1012128a02cc04302e6016413080ad099a134c26d84d70cea02c4761411b8c961b52058c2610c3615f472380b101be06b408d412f8afa1614280411b84c2186c31f86010b3a177c2c28e7515ea47ec20240cd88721efa058c5f527e606d2056c26105b202b202cc17304c20b640588059096602b605686848163098416c8db7015b1874115405984c2174c0b9861b05b2010c05882b50c7e391c30e86210d0a47442c2857d1d96016409780cd053e02b46788ce316de33646778bed0dee0c8c35b817d086221cc40f85450a8633cc2f98cec815b09842e9861b04f2046c0568ba317422e245988b9d17262e0c37a868b0a8a10c46e540ad84c2174c14f861b0bc209ec188827d1ab635146b68c2b1ad610c437a83410c96))) (q (ReplayFast.packedGroup 6 0x300c1a6871286f732a491585ed0bd62b3a1b7ca81129e2a4c25b8bb8862b491c629859d0d4e19941a783150bbd0d8e0458443089a316c4a38a63086a26e218dc4bd096e2a5a18bc4170b290c561938b0317a90b5628e851f12590a7e129803a81d72054083810312b102be37d86f91591000e30f86b91c8e18e416a80af065a000c075825d073a0c541aa8e25053e154422085a1031604b4176d1cd0b290a7e0758e47015e097430f86b90c720b54001832d073a0c5458e835306de0bb4227836306aa389418985d30b420c6c3008e1d025a02ac24d804100a60c5ca94829f0a9e0dec4868919120224544988907123a108421584bd0bda39f21bdc17b1ae62a8452f8a8f14ee3e6c56c436f9c8e02bc196861f0d7218e416a80eb04ba0e74001831506aa0c4c2d8860127c50c5635c861f0d4e065c36d86df06de19fc30b831486df186c2c6868486270d7c1a886a685db187c35c86391c8e0b54057832d01d6174c176800117aa018457b80da85db187c00185a081d7000c30f80eb0b41073e2aa8353022a05d20a0c559298103ae35c85d70c3e18e40a0867f000654a418983f91c8e02bc1fd837b0b460cb416a818b076e0c6c2de80ab088a165429c819706de39740e78087070e03ac5478acb116e28744e98073034617ac7a941cf8312015c49b41978d56154c35340eb8d0e065c438884301d6229494d8a8881d71a1c0cb8871108621bc39d80eb039e093417641cf924a2ab44598a9d02f610bc0e740eb865a48fc57b883704760bb44778aad058603aa176c42d0c15065e6de82ed10ba2a640cb891887f719fc2d186b90bae0cb416a861f0b2e168418d922d0156010402b8b0b00ba1b84353836f07fe35cc4808889122a0fec49243ff951e2b2c45b89d307f701cc74d43138c3e0c4a1fcc43d1cd61704712437b8c3e1ae431c81410cfe000c1bd85a1076f1ae42eb812d0b7a11145728e4b0b290dee0a085a30006187c35c86870b4225ec4c0898b12fa261c2168543039e0bb41bd88711086182a1c3c76506f30d3c158436f86a20e1a1b6c2c3195a49ba1b5c361011103362a1928f0199050630f86b90c72391c16a81410d0a52ec001836e832f044c91f41418d72175c0018e47015e0cb430f86390cea05040cb8b0b1c39065e723861f0d7218e416a80af02820cb41ce86db0d4e0c0c71284f90a9e0db20a0c0af0706187c35c86390cea175c0a083ff07f6165436c86a71c4a13f4aad4141815e094470b825b04b2187c35c86390cea175c0018e47065a0b540cb86ab0d4e51fc2a98e6b0cae196492c87c30b420c6c08080ab010e050455689c914a22a0445589810bd616a40398f9082830b5406f8af702820dac4358aa1151e274c45b8acb096a146c2a1837886d72494627890d120224542f585a922c1073e25a81ce832f02bc1288e1704b609640ff83830c3e1ae431c86430bae000c723832d05aa065c1b581510b420c6c09680ab060a101408093c3087a11141db865b2a62036c57b83f8876f05440418aad1392294454088ab130217ac2d4806f1f210dae0cb86b90bae02bc1c180031c8e0cb430f86b90c720b542d0831b01560c1408093c308de21ac1b5865712ae043c48e436b82021ae471283b702260daa237c6b915662584a9883b6832f02bc12d825904a207f430f86b90c7219d42eb80031c8e0cb416a8687032e0a34055846f0d461b6432c85a1025a1654024843d176a11dc5508a8f13a622dc5608acb096a150c287837888ef04044358477096a1464176886f10e22004421847308aa2ae452a926f130511de4a9810f123111be72380af065a187c35c863905aa07f414680ab2786040412886750006190c2eb8e25076e13dc0898e6b0b420dac1fcc3a310d62a3c56c843513a50e8e4988901086a24521b5c96110d623e2176c5190d61073e37b851905d9065e05783832ab5000e72380af0c3e1ae431c82d5073e0e840cb81cf0092000c1b543778b0a1634202436d85aa187c1ce8b1d06aa389433286850b0a55721b5c6ab0d4e154c28185850b0e149434285d70dae051e12e861a80930df422295808007187c35c8e470c720b540578003065a01241a98af90b2e11da024c1cf0c3e1ae4723863905aa02bc0cb8003065a1a1c0248377245a0e8c0a385d7053e09741ce8b1d1a720ce41aa8c6701b63b2ca04803b0c8617841f1806908de0fe41b6849115b629941b58a7c89231534a6586ce88df2a9c5088955138e25fc2a681a3047e0f921fcc3f911f6243c4998913097a10c45dc43f987420e7c1fc846f02461244236801f1dfd12461cf93aa88df11bc238c01f207111be23683fd803e410a1fcc3a1073e0fe4091901108da40321fcc3a1073e3b6c2368ede87470b541bb922d07420e7c001832d074638941aa8af908e90e8e29285030afe10121bbc32d040a0a32024c1cf0c3e1ae47238639015e065c1d08003065a1a1c1458305243a0e0c1aa82090082012491f83fd01960e8c3328eca809302ac1b6817901b602fc024837715462b6c53c86f507ef15346e243779ae6246c1b5891286db25544b1894d12920dae25e83a506d90bb63df928f0d61073e30f86b90c72073c306867f2a520e8417686ab0d4e1d942a98e9f2a0e038a066c17f096e0332176c0af039e1ae40cb8e47065a187c31c82d504ba0e7433f95290742) (q (ReplayFast.packedGroup 6 0xd245ab865915620624343849314661a7c351919115662aa44f78513063a150420a82c1041d124e2138ab10df2255c0bc8189067e0b840f189a728de27bc1608493073a08ec053871511561c3c6d244938b3a0cd431d4421831610841194483813e020a23bd5631eb111be10c8f708843029c000818b046a094c56f803a87f716740c4832f253e0a32032c32515ee0192107c6f702f2062c35a886910ea4adc977815d047601a410783fa882b04040828305065224721fdc39d1cb227221dbca430c8a28f21d1c6450c9228821c3cad70c96286a1bcc0f70b290d8e07b80dc8647113c2fd431586a2396418240938d72024c2ce80ad0d4d071e0c58378815b062c61940938b3a000434386430cca491c0e38093015a255c4b285450dea0c544a984b506461a84a3b83410da222041d18551025a39ac2ca894b084e110c28b868311150c8e25a89650a8a167434386ad12b20cac1a783050a1e115408084f12936204a18ac1c70c62491a056c093038e491c629859d0cca190c096859f0d0e02b406e84db06c60c5419185510c622a9492c8101070d0c8e321859d0cca491c62981c7012602b41ab80dd09b60d8c18a86870d5a0cac1828101070e0c8a1b1c357025a167434384270b2a1544356832b060a06640df8101070e2b3c21d88ba862b1674332924718a602b41ab8179038e190c34383150d5a0cac18281bf02020e1c55b8ac5159e12d428786fb1b410c562ce846908c6491c06e84db180605e404981c70c8604b434386a10aa239ac2ca84410a0604041c383b7156e290c5678517096a0cfc37d8592815b071c35e8093038e491c629859d0cca190c3438315015a0fec1a78305073a04041c3898d04be0d8a1fdd247038e024c18a812d0b3a1ab42a883a30b2a0dbe2218363810608e218dc4b506362942056c093248e071c18a80ad0106110c034863318a616743328643025a1a1c1b1836f28d615442ca83a389b603721b7cc0302f20d3c182839d0202096c1c3815913fa275c56789b10eba0af41a486fb1b550d8e221804304c619e41ce8595069e1544a3543159c2e11043068042815b08e4049c189248e071c3198c530b3a1994321812d0d0e02b4356856306560d3c182810101ba136c2ca83630c020224049877102f2300c1c38a9313ae4fe41a4807902b64adc3ae8315131a0af41b785d11362124c6d68daa86df0af454989d700f20d24300818906f60fec1398f42862b18041a7839d047606246f78e2313620dec18c8dc3062a3d0a049c0890c020d3c1ce818912b2255c4b2894f128214ec49e809327f20d2c2f689351bde388c12f893912ba222c18c817f00e610541388f4286c7062c0cc81bf010a513c11a4093929e2594213823b127a0d2c2f686d110fe1c3c4218363111601cc049436384c60d8c8bb895c815b167433282ad01590c5613887b6815b071c35092470c66314c2ce86650c86062c34380ad062a05e4601836f08421bd41a68c37110248d43ae815f00d23a4411a83a30ee20cdc1ce823b08de10d4516848312f511be4db848312d11086321818914862a4c4fe8931131a0cfc1888337057a0fec2e881bf1362275c044849300f2078c79b43fb952605e40c5944f159e30fc95b815f00d201e411a89d686df0c540e3924718a61674332868707f6290c5498931066e0e74711825904a6513c1bd89b113ae022403c836e87f7300c2ce86650c860e1c1a68c37020222043ae815f00d204ac1d18b5716a50c5692381c70c66314c2ce86650c860004343947712ae259447c894f12820d042a283370da20e7491a8315126a388c12c825304be513c49c808906f624f4445807306df078c7b1431584761bd41a08021090502b62ce866501ba071c350864300021a1c056831506de151421083fb0c86062c343834d186e040c4408a2d0eba10d40af89b700d23a4411a44218d0e190c1b78545015a03742ce866500020e1c1fdd47706821b4443f870f129e062c01a8031126a222c042842f04963a4411a809300e624f218ac1c7248e2adc4b28a93062a12d4191c63115490c563508a4302060cfc55b854702b61d6440486430782128a056c0ad156e25945218a9314c6151c19f8103077612dc0ad84a310121d62056c32306de02b45128315128d0dbe4ab8a33062b040c1c340ad800212dc18a9477129e0d041dd80ad0da10c5625b8387186e040c43e8a2d101235fa0e3d2470b3a1994321812d0d0e1a9c352834f01ba136c18a8e6b07f60dbc210832308de071c52f8ab312c22a3c25b83bb015a30da237c8f9123a0c8c627890d186e12dc056436f82264f22191c5650645071e1fd812d0b3a1a9492386650d4e0d3c06e84db062a39ac32186870a4210840e383238ace15142a4836f14a1071e923859d0d4e1a94332834f01ba136c18a812d1cd61084290832302f60fec37a86430d0e11bc0e38c3688df255c4a783ff128d10862ce84450f8613f4182955b064a10841be83ad0c7d10862d885d887f704b42ce86a5248e1994353834f01ba136c18a8e6b0c862adc4b28ad91526151c0bc86f707f60c14aad830f064a0ca44d889fd126214841ff8a63088a00d44c682bd031e2c3c55283ad298e0df21ffc4b7077610ac1fc43fb8dee04b47358a9309fa044c3e185951262298c2138521096e0eec1fcd4e50f790ede4a58a7b070f) (ReplayFast.packedGroup 6 0x176a1c7c443063201ec2ff437194162a2451689e705371bec126c33b05f9050e0c580010312050c227844b038b023401d4143831601141b082b10286037c9ff93af02021634342857f2a0e109c057824d038a286456482bb0c9212e414d93f50462104c5448253135a150c4c3837114b2111453983e10dfe2ae4088892486e312e41dd85ab0fad0a6e2c686851592062c2ff89cf087e296414d8987034616ac874429b887a000421f83b50b1a16740c5818903c203c40949312838b0c642c6868503160ac42f081890536286c45a83710bfe274421e843f0bb629740e2898904b207820e2c24f03460adc0e243718002062c118841304a6176c222803a8633062c221846f0bfd0a6e2c686850316062414d85a706321b1c0f0825904a617fc21e85da8633062c21f84450bfe104c2ed429b83160ac42f0842703120a6c44b94271082490c18c82c1058a27644b681e101e204a218cc4b90ce10a6e25c818b057619247c990e9223219bc10b88591086509c3048893047608c2126c0af01be17840c5818914262ac455682bb049a26040f0825901e200d4017823b04a6269c0948a51115627244f785a502fe509c1a183192405093615d8aad0bc2109c2d3824d0c120a6c2ff89c9087e068c0e28a50853720fc9478849008a4ffc1b0818b0462104c12a89a711560a6c519833b06e10a6e02286870d3e043c559877f1239050e2c68685031601141b082b10afe541c2f08151031201a420b80a103c20e7418784c10416508403d84f102862ac44c08aad0a1a22aa0a1c0af09f2050c50d8ac9116a0e3c0bf824d056e144c38a833b0536325c05d4513908621821c7ca8b031637742d48a5d088a29d41c780bb2196405c2e683e105ea07a490d810c871f05fc12682b7031206f48458b5f052a523a0a1c427071e050c2868a88871f0b140c58897116619242d3824d1d3a43a48e0913c8287109c1c784450286143452c414384960eec0a1438f871e1434539438f82fe150c25c857f084e04b434383e10a261a7428184530a2a192450c838f1439145625c949d094214744028acb10a22d8a289cab90a1b169c6ee44f9884e1a1c4b6898912f6261c44784b90c92150c0bf84f9088a25dc1c7898b07c21a744c144f992e61b1c1dd916289e3058402244c1882e021c22785fe8143105c11380a1010d12ee55688ab1566509c48e8e0b107d124e1ed85b888ef062c1298e27046110861298232871f147437d93ec867f0cfc49e807311150cfe03c807111250b9e629818b03120b9a188c44f18a600040c5818902ae344404642e78b6602320abc001089e024e225803a80cb0eec3eb404588ee0c440ab80930b3a062c07180dd06b60b3415886d70cb20114233806506b61a7c17384430472108404142e78976047c213800106c60224173844f08961744031833f12b22a1452a88af14de26a41dd8071008e3ab219fc08909260cfc4af894b128e253c44586f90a2205fc1ff433f89820e3c37c8a3d0d7604246f842e78926109c173844d067e12e455e8a8b07c229d219fc0af0112047c2788959146a2a1455c88af139629bc19f85eb00e2366c7c68c7f0a2e477a278c08909f10b9e05780890926047c26084f105ce13e61c7894b07c2253a1c7c179071e28b45338109067e14442c9438f871e0f844de44f181122af44af89d1071e2a2a25dc427087a111422384490e9a0d8c25d84c1897212dc52e44bb815e0224249811f09822af44af84bb151513060448493023e0b9c2608947129e2574445893d0b4a0eec0398f82898312ec51688a513822a24524810900de169479644bb871e26dc449810900e231ca1c7c179069201e464c84e318e50b9e4ac8a8514aa2ae417389ca80cb167435580650c75011604980e303160d6c06e82cd05621964188869d0d4601141c742e78b4a0b9a24bc59d0c71124e2a38543129d0e3e2bf812d0b3a0624281958b022d011604986a30d3a038c0c5835b01ba0b3415886590dae11dc18881570d0e114c9d791bf008a124c24b88f9125a05e42a389290df216342bf84270002062c0c484a1100a214475187bd12061474061812912221f0c224874d071d125e2ce81892b15124e0968001097212dc4948a5d018211342228d8f029101162138493008a151c081833f02b61d5c3ac928f1012128425c877f15a501160bd842712be258437c84b90a4252742a1894f087a110421f84430472252c4ae8947111601a42d280451d35124e0bd8943147a28fc2a386f909721484a4e44778126062c32180e317b60372237c25504610c4618880e2882b18f407e85ae86c7062c119823504aa021218ec00103160624a814311a672024c1ad812d03160ac406e86d906f1055e049812d0316038c06e835b059a0ac436c815706c6165217fc2170436439a109c21303160bfa0abc0930316038c1ad80dd059a0ac436b84211392055c241820f04260bfe2378f488427062c10b821b2191083e23b80ba82af024c071835b0316037416682b10dae10844e48b570cb22ac44ab859d03121a1c107831d1466055c0808103123a2d4cac5415781760d240c4815713de0a34197830f0662247417f8ab30f661dfa0abc3490df205e4160831105fe1ec43d6875d0f6e084c0ab431d8b3a062434f91910c75083e4ab809301c60d6c0c580dd059a0ac436b84211392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198c06993ff0c8612cc0c4828d232204a42b7830f065e0cc40aa85bf0ad605ec2d58a5d13120db456445aba78e20820bdc8f1119a236445f88c711de23540bd8437067a21e20aac001031606240f085a3007201f415a86690b3e214c0aa88f2856b2ac45458a5d12520ad4569459fa78e19a22a4c54913d5164e022851d0b3a03e41c38091025a165427c81c308d2152431e41c389b6070a2b8c679063915b650589b50bda28822b3c48528dd15262ce8189051a1af431c409b813602441c3804502c21072243c17f02fa221204dc04502c2026a0bbc6bd02ed07de35f86a68263089c9c5409b812204b41c3859501ee011428e83610202024409683870b2a12cc07c818b03121a1c06f82b10c861b5c32c82350ace15242b585a3013602ac146919128de0c3c6da832f0006546c2438377008204c43348853251e1e0435989af13a628fc11e81e303ed04c65698131125115ae048812d070e165430d81290ad31214001409b812203e41c3851d008a062c1b080df0562190c36b8659046a04b42ca856901362ac42b584dd0d7612147f2841f1e2d15ae0488387025a165426880028137190c048812d070e1654259859d0cd2026c42888e711c220142a184a109460eec46c84d10c722394737845511d515a64e8809b1199087610e821b01751526022851d01be062c07c83610562196404883870b3a152435c86388a93062c1b082b10cb204b42ca84d10a91159e0c5851d01f201141b080df05621964a8f45658a1e368224dc263093515262dc831c8a6302a401c451d812204b41c3859501f2147492384db0cf2135c18e451d808a024409683870b2a03e427cd5870927062cab94387808a16742aa8561070e1a941a9832b02ca0c1218dc18b022b2f8487540f9863604540488045025a03e4210c1650b290c6e08a83890122011409693b1070e03e42ca411581220114096831b0d72000c08a84d10ac2165218dc31b07ab000401e43a386e216521c3c59d0aaa1584356437189a200f218dc2cb01bd04561c483810b3a1a9c352811506090246048831b008a1104227860f0d72167435383530b3a062c35386a5022a073c9d8808706770e2c119431b808a0244a8e95470b3a175435386a506a60454aad42d583160b5214fc001031617f42fd841706ba10fc221829f04610bf622285da85ab020411a42a583160d649df429b85360e1c558429b87462adc3238a12849b0d64621424783160d7421040a181422b242d48a5c8143169c2d58a5881370b1c15240918142024432c84f90926026a087c3d50769026e050809109f201140c581890136111415380d318d2041e0f082590bb5026e04d8091008a00040698038813713e405080910cb211342dc804501a631a4165831c8123011404d869d0d3e043c08e93ff013e01141b0809b0d3a1a7c087811d27fe167405086630c66314c27c86d700021a1c04881070e920cd4043839d087e1472083c29b0bb610f448a88a5151228b45058a8513ce05ec12386fb020e093214dc9ad132623fc4ca8891132226a437d824f067605ec08382fc812301141b0809b0d3a1a7c087811d27fe167405086630dae167c000818b080e021c119874904a618c401d83db0121043e04d869d0b3a028433186330d3e314c27c86d7008a0d843438337073a08ec08793ff0472040450a82d504b60dc49fc85d5063614640bf83e10535146644b826711310c6e1f089e285ab1a1c27c809b0d3e167405086630c66314c0228361066e0e7411d869d0dae043c11c93ff0202062c11a8a1505aa097c318851906ea109c2cf831b0b4602421b8c8a502fe0dc21bac2391512286451c89f504ce4fe218dc6fb0c1620f4421881106360dd44f5431b8a1e0c6c298817f0ad224ec455453186e214f440c4375915228bc507817f06e90b566298361066e0e740538264821f011404d816101be03c45a9409b8b3a02843318c530dae01141b082d5021e4ffc06f853101364f24355409b8afe04b42cf8565013615222b2c57f025a167c000856500c615262a481488acb15fc096859f031610f404382330716052c2a4c0c124b114c6022810f06c215fc096859d06660e7412d955b02961aac91f88c917a9043e2ce8111021d0b5627c82d5036e00042eb8445089200ea28ec2590075146601a80de85ab13e416a84450bad0b5607980a109f2190c28c844901be00bc4c3898112ee25ec4b988fd0df6150c16a817b07fd146605084f90b3a198c62980010316062401d85190ce6078228cc001007609642ec44f9814201142ce84f90622198a27cc0d309f114562ce8e3a84c309840ab44f9889e0004225803889e3062c12b8232808f011c28544bb80020e3a087c10f0d550e3e16b803881431ae405040cd859603320a1ccff0ce1033616b80de81430284629859d2aee18ea050c57f008a541c2f083610d0e050c309838f09e24ffc034841701420e7435e84f90b46109c22280cd247e1762066c4bb019a22cc44488b7114a227437d817b0a421dfc2a184b7230503366ee892515962a2452c85210efe1bdc06644f18afe0114a83814306c2184c0c584f1087a11142ff85bd04a6058411844f18afe0114a83814306c2184c27885150a2f0e7435e85d68a2b094412c8c61087e319227cc3db08a10a6e5038a7314520a6c4f144f18afe0114a8381430c26) (ReplayFast.packedGroup 6 0xf9e3ab83e71e951d5eab482170436434a3a9c46900051d4631d863f09a64f323a5c55f08c11d2630a85ba8e73155c20e4735889616c4021425584a209546994727855e038a392c28310610f961a583e48e470e0c7404565896a159238cca6d0005049615c81248e27121439a4629847218a2248c34d09211c462e494ae8e1f17249af46ff84b24a0a378c5c9242118b61a6862c825f04bc36a40598b6601620d6c00f03591b8630e94c68dbb002c66546d9859637ba36ac5251cd51b3e2688d96816b02d472846c78c3e4c4a35dc61f29851ade339861d0c720cc4a6846b58cc61564330468183a61a042dd46b399361c2457546b1899a1652355c2771e851a0e1ae835701b50fde34188c311b223945d888f707ee2372351c2b9058e286a350c2c905611a7e00f8f6a8d3b4d341ec86310b7d18ae2ab85590c01024610e818b031218aa022c0450122153c72542c18d720c4a048c09105811a0e0bc817d11850c8e20b8323062d19fe2648e288cdf1bdc37c8ad28cd7155c2ac85fa8633000401d8157013e0c62334c4410c0117b64f385ed136519262ed8445007118b62a6815e8c5741f410b906c8c2703c40a745aba632177a2c9c557083515ae2278e7a87cf184c7bd4213831606241098f4285ff0cbc1f342eb805e036a0ddc4cb089a16520cbc21d05fe445a054c4cf01b502864d989e700f22502048c0a9008a04b42ce80910376014c05084cb089a16542a78559032e1ab408c8335243a00c406d40a181520284000803d0ad616ac18e40a1812206ec0298057014a15ac315809701520114096859d0316133c17585950aae153c2ac81970b261ab408c85d1066a17fc90e837b0142198488b90e722763e4482a916f0b9a0bfc9a4462b808a04b462984cd0e5e47422b5c091037602940548045025a16742b585bd0b7200bc0ef84cd0b2a153c2ac862b0d5915ae2e88045012206ec052812d032e15ac2ca462b9bde036a314d3f9041e27022c9c18b0b2608d2309c2191eb518260c58f4d04323d722f5ca590bd629220ddc045000206ec2d6c4cf099600e22d5c2cb01b5028605086c68b2716740c5841306261b7c2e885fa8a77173457442139e6e086479a420f8426083a239c89518b614649fc43d581e2052a18bc08508320c5a0ddc6b90375096e0c58f511f2208647b041bb812204b400081970b2a06ec2238d1b0896183c30b825b0976502212dc1bb0002024409681970b2a111c0c581891a36183c30b81e1281106ee0cb80911616175a048c0a9025a16740c583d50ba617540cb8091037611cc2ca80f3010a17fc1898412837711cc12d4197808a16742a78c56812311cc2d583d50baa14ec000825b007606241ea85d50ba601142ce818b05ae06ec12c81970d4e08240f0837f012216e212dc3d50baa04b42ce825b08920bc42c945ab87aa1754239853b025a16740008039007a11240dd8593832e165229dc045025a16742228ae518ae1652239c3d50ba6011426684cf099616e40008189063a00e41c4893687ab06240548045025a1674a8e85d104ba2f541788afd06fe0e240cb86ab0d4e11cc1ea844f07c6165404484cf0be61e7406d44738bea1d221eac59d0d4e1aac0cb80a90106045c022812d0002062c0c48503095a0ac4378860f0c1a165405984cf0ee50cfe19f894f114a01bc4e040f99286226403789b68153011409680010ab603e41ea847307c602a4224853b0a3b14742eb453b81f2000409680450ab60f5423980a908920f8c2ed447381f201142ad812d0a7611cc022456f8b9e16e2054c595099e02a22b5c4c9099a125a2a4c46d0e7d14ee0528594815302a412f8aee88df062c237451d83120cd449b44f98b3a18f21eac04507aa11ce264800287ab03e4022855b025a027c2ca40f9808a035407c408f811e3a6c3918a59153a29cc3f48822870f225474d89f486db231ca77898881f303e457842c1808a04b435c80032a3617642648e08856b0a64a0141558486093c44940f9808a156c09684cb0b2a1114225951c8123195c378406586ba08ca022c12d0316011404880f9070e165403284db09ae037c1ac85710561019602280f900ca1e142498091025a0e1c0a4d5870b2901961c38091025a165428e814900ca121405580450b3a03e41c38091025a165427c81c30c8612cc31c869d109a026e55e8a9f0a1e2ac429d845502a9019605580450136167407c8387012204b42ca84f90386198c06986430966239c03284d111ca18e434e88eb0a7611542878155894211cc3ff880680cb0d8406988f10df2239c9ff812d0b2a12cc00088d907aa00e418e802103ba01945a1839d058223846da88d10a860fec47983ff0a4222fa0a4c0450a3a026c2ce80f9070e0244096859509f2070c33180d327fe190c25981550292239c47882c1056a019646c800100720c7403e85a311c210ac03242b584de05ee2ce84d10c79052613780450136167434380f9070e0244096859509f2070c31e82bf06c21674096859509f2070c33180d327fe190c259800109a20f5401c8dc1063a0774076807d0292168c1ce8e391b6a216c33782b482ab011428e859d01f20e1c048812d0b2a13e40e1866301a6190c25985930a9213440aa89f711a20b1c0768e3910b619bc2d1831c82ab024409683870b2a1344022809b0b3a1a1c07c84f90386)) (q (ReplayFast.packedGroup 6 0x4b40228507020a2a1405988c3068216740c5818908ca119c3958595037e11ec8148f332032085c4e0823522f2099c62e85fb011a41640de897a84cf04b402285070b3a119c2568dfc837f0114000868f0d1a2a4c5478e990c6e2cbc13389e6820b2a1405988c306820bd4084880911f2253a059c045025a0a7405985071192154c08288df01c50416059812d008a141c2a9830b00020a74a3b8a2d031626dc300853500f22ffa059c04506160a7451688c3025a062451a81bf099e04142ac8e990b2a143445b86e90dde195c1c0838307c228a43a68449088a02cc3f548b7825a133c2ca85ff188a055a286c559000251dc5168045031608d42fa8dfd06be178451c865708de11dc51e850d113104164618045061628d45168001053a51dc2a5818b148623741a6823511be178450087bf11021d7408247bf808a0c2c51a83410b3a062c369920b0d120a643238a3f0c9a28f43188464820b062c72c834d008a0c2c096862d0f7e01c40828899121200c4017933f029506fe022830b00020a74a3b80e3037e237c46e41bf91f601141858a2d146616742338a35005a0eec51288c3053a038c166800128ee062c32c8a3d116e08d472c8031037e04ac2f08899147214364b780710a1922de47d88c3008a0c2c5168a330b3a119c51a802d0776289426c8809093e04b44db821911fe17fc37188b691f7230c14e80e3059a0114185800128ee062c4fc82b106b6237214ec045061623f451a88c311f220249ff8a43145a167406a80d314661994500802d0c9623ec14e84eb22d923ee2068f3091f3167406a8466918701141858001031623e447d88f10c02230c5169477136e14d447e8a350ec223fc88e84ef204923fe022830b042e3cbc14e8f9691fb011409685550a0d23c60c582350d062f02461c8fb11e2180446148fb808a4ffc47bc0dd1d32036a478c341008a23dc05d88fb05f23d9c6aa88f091f30d04022815101ba036c4648e9911be180446e88c311ee23e417c88fb9e46087447848f9817601148148d550212272a47bc341008a062c17a82f720323ccc10c88f188222702461c341008a230c17a82f720b9237e0c582351cb245e40df85fa91bb01141858a2d136e180429a80791e5e3e5c14e8f62919301140968e8891870d04022902505f24472404c0450ef62d94814477b89de01144d1449f808a14241a0830b0316193405d8a3505ea531224ecbd914150fce4de89c5074a26e21a0c8c3008a0c2c1a083f3093a1026022812d0aa2141a1f9c341025a167402284091692155c28383f28813011428483f2868301141a08509093e007c46180450616237413d8a348683230c022830b0682102424ec49d146a13bc816449f91860114185818b20160a7405d449d808a09ea204c34107e7230c022830b07e60a740c5954a87e7062c00f900a8683114c022812d09be141c2a985550a9e25ac234853911be230c022830b0b92127455b8a331502255c37a834104f61a2c0bc840d08122acc3188ab11a1e1f141f984c31931127646185c908d214e42bf88df11920114185859d0002127c321865f0dc218c41be864511e21bdc3bd9477144a05e41dd84b7093a2024a09919c91e301141858a3f14be0eec13d477b808a23c413d4645945a2a4c3458a8e893f11a4461804506161dec24f8a2d15261a2c3228a8f0c622a2a24fc8c30b92237c4788e691cda46943e283f107e6127a478c3bb0f891dee0c5877b2195237e46488c3008a0c2c096859d0316218481590ef218228b414e85070aa6153c2bf857d1466448420583bb224e28942fd83df0b620edc32f877a91a304b4000924b0772132c6ca48c99186011418588c91b9223744688a3491bb13a4277902e91a3232446180450616062c468829d2162236e00f827a91a3062c80588cd803e40b2464c045025a1424283854f170d231e300862888c3118406e48c3808a062c866801f226922f60c59288917738942ae86ba9173484c9f545239a76148c91080e2892b0cdc24a48b788961652457c3550ddd22ae0098066914b0be413548a3887e170241cc595099a134c41c489780f636ea13dc27b21e251cc80f427b84f6224417d913484f740b417b904a8247048c13d4893888a0f7a448c2f905ea4442447d4312071222e31094bd0a4e3722068ccbf01a11dfe02291f08cab06f43bf45ab8caa16aa444c20b26b521ee3138879873e01142d04877874221d60228d3e80b7003402d48738c06176a438c4ed0b960beca198ccd0fee1b248c58601041632d2437c6ed04621802435ce9710c3218417d82f720552186917901c90bf07cc3b5870925f1214e04b8d8c8287169426181429093187c35e863a908b094c8b948418052037a41fc2591ba910962e28424907b034c041482188d22f2240cc5570109205e193839c902b03c457948138c2217f2408c01f1de1201e0049390900b006c00f8eac900712649724801808a489a3ffc4eb23d11fa61a88de68fb312dc73047d785a234e23e1c54b02b91efe2a5815a893f150c1dd84b7093d1ee631f85df08d247ba3cece5d1bf2101c3ce47b396aa06c21cbc05f00c207ac1cb47b18822086c8ff47ad8d36045c08f85291bbd1e8600f8ffe8f3f007c837479d87de1e0a3c2c2d727f51e0627584ef22711dfe14c8b228ee3529c1ce475f86a6020a3abc3ef17a5) (q (ReplayFast.packedGroup 6 0x1d643ad873b0f16087c14881a312de00bc07688d685ab0114185800128ee04242f0804700d204b4364854d069a0b54316875b0eba1e2c44086d3064626dc04484830bfa10642048595146a1a2451f85d1132a08f410f83431466037426d83b6868704b4084804708321654022830b081228d4253864086470114185800128ee011c034818b05aa0c8c500862d0eb21cec1ab89f90562035c62988d7147a131c5b04323808a0c2c0009477069a153436481090bc2011c034812d0c96191c3168a33147a1d742668881064616542a787be85ab0114185800128ee0d342a681090bc2011c03494cc8213011c08482d5068608340714343808a0c2c1a1836b0dd2290c0848a33071a0edc3258c53092628021c6c343008a0dac374810905aa0c2c5168a33008e05b41c683c122c90e3652185350bce13c451c436b808e05bc08482d506d6038a1a1c2d50212011c2ce834306d619942b086e706c602221b5c04702de08321a1c64305aa0424023859d00020d0c332865f041a034c1b58897045600da1b5c0450616011c16a8343148604245198a2d0a8601a409689b7010e14d41a5920b10fe1fc40158a25089a135c2ca4343808a1bbc61a836a84e71be4139926285ab011418581090b3a10245a4849f0c8228d2133c18b26750836044835706c50426084820d0956127a106c045061604242ac8a43008e01a4000855b28ee18b43ae88810aae08344db8363145a099c2f38a3906ae28041a6854f146a14e41a082990da21a2451f85cf07c228a2133c045061608344db81090aae156c1b1835714021564521800128ee0d342a78539008e01a43df8881048f1d743164109808e04b41338595013e01141858109041a26dc023812d0002021412380d515dd042609682670b2a0114185820d136e30d4521804700d200042218441087a0b5444c8a3928ee04241e88721056b4adc316410983120422133c045061608344db8c351486000426788d704ce28041a3829c84cf0114185820d136e0d5c06c826706c50836023820b041a036404484830b25099e2678557025a00042548c4315dd08361058047008a0c2c10688d5099e035409680890906155c2ca420d808a0c2c5008343008e0d04096859d031203940be82b901b6312c0b694dd14861bd414e859504ce141c14c81a3146a25bc29f82b5095a1984404876704320834905888325de0c3c0f8883f13290ad60228b47043245c4277905a853b0d04022830b025a12cc25484a709921334265850511a228f45128a350c8e049415a829d207e455c276914e856b41248b384ed22b90a7615c83cb0569099e022830b1486082c096818b0a0e28d43b085350bd228b42208a38837f10dc2d28d14820b553c21140f9851a18f2059c4a90561011e02380b301f21ce43a580dc81f3011ca9e80b2808f02cc023855f04cd03ae00f901e808f011c0598045061604b42ce80010316102407581bf28ee28d44db81790a820d2414e80f91e6605747908da909d2138495b82190f2604145a4841d0e0e3ca42138443088228943de889914720f346ee40f9853a03ac022830b037e26dc05980f9042e110c24f810508390a76022830b016610240df8a3501d6011c791880901f2041459e41bf808e0534a7e8045008e0a72075c047008a03ac13d801f029b0d04022818b298a02ea084c0411be903ae022830b0166102451a800128ee082c20380eb145210f420e8105071a2022075c045061602cca548a43069a05e40c582350bee28e42048a350a2210cc08480eb1131042602294a91486062c11a85e122f239642218031033210745128a010aae1f6451940eb808a0c2c0c58235016617dc51c94a914860d342f08047049e011418580b3081228d42a0815b0eb6210c6c4404781660d04022830b025a1674000818b02120bd40df8409083a28d4221843f087a28941da8a2908f603ac484804701f239640a580c108ca47945174047808a0c2c084834105ea02cc2048a35037e10742218441147210fc000843d076a28a423d850d0bc251dc2a080eb1212144444c824f0df605fc213812d0b3a011c4ca833302960534060804108ca28bc95f878f08d61e4a286c899008a062c11a89b701f20f9c1fa84ef12423d5a23dc0b3037e099e20e844127fe36ec2fe8238837f04240598105093e0114185834105ea154451a801b09d61e4a084c3410166011418580bb021210243bd8a3505f2006c7b341098166011409681050a0e02cc096859d0e5604142ca80450616119447c8267037e042431b80f28213276c4a0810913e1099e1a0804506160624a5c8c41210106fe2ce8465068201141858277037e0be462041bf808a12047e741058b3a4db2059c341008a04b40c488c3016606fc133847b29720bd417c81050a1223f44b5894f0206245417f80c113ce09dc7e7447b84ce06fc022847b0a1a14244048a848a1b011481481891ff20d04185859d12d614344f386370c8a12acab8450d84ee12047ce447b8166011414ec34103160bdc799801b2031099e059804504f60d04133829d05ee1034799429d881a3c8a133c04505ea0be42068f66837f02cc1a08045037e099c17a82f91ece10344484267837e01140598341053a0bdc1338f32853b02cc0228f2304cf103413d41bf825a011428380b306822a1408281bf093e202417b94e0837f) (ReplayFast.packedGroup 6 0x1ec015812d015a05942ca844315e21fac16b807b025a00ac05681650b2a11042dc8443087a1fac0c58189020d02b603d812d015a03b408485950886046c3f540ad80f600ac0968001015a042408b85950882110c2dc803b00f604b40c5818903c20c741c588330c2502b603d8045025a062c0c480ad0aae165422084430b721fac0f0811187060e2c18340af85e20e0c18340ad808a04b42ce80e3069e071c183865f065603cc2e0407b805604b42ce8707087e01ec2e085950cbe0594056810880f700ac096870709b201ec25984d101ba3a4c165803302c6310c32180450b3a197c3d1809b031606241ee81e1025218f204dc0af090e00ac00080ab019604440af884d11ce23bc47588e5013622120afc0af15622a7c5648abd116a026e21d856480f700ac096870709b203740b18e9309a212cc022859d0002062c0c4817b05920ac4321865f287e1e8c2f0807b073a0a3411d80ab019604441b6809b058a19b4426885911de210c2d3860482bb01140a6c325060d046e22184ba821300ac2a8855f023d03be0f993d681db01141c08389060d01fe02285fb0b7219e4376407d849a00bc06f407b8662125a023c5ed13f900ae023802b008a236a023c02b068202ec17a814c8057011c022812d0b3a0424076807d00fe1b8c372802b0982165425481c3079d00ae076810900fe1b943718045061601f450085e1008e01a41a0859d0bea089c51c86fb01de0f3c629839d061e00ac10a807b113205fc08d815d12de0adc38a829511fa119c24f415d831606240f085a31bb9046e022830b008e00ac03d8899021201fc2fa8a390bc2144a015c0450616042403f85f9145a03bc519854301da1b8c2ce807d0dca0f3c50085e1008e01a4096800128ee0d140af875b0fe200ac51284d715be1652077c0450616042403f85f9145a17d451c842d0df603b4371807d1402190c0238069025a000432b8a3d057603bca3b808502f2152c1a281bb144a1314261885110b64adc40f815d09c6141c51a40ef808a0c2c076807f02121b8c09682ef023501fe022830b00fa2804076864302121784023859d0002290c33286610dea03bc1a38c53136e089c117839d061e01fc03d80d50102226446b8a2d0bf64834173896f090e0ae4441824b25dd01fe022830b148603bc4db807d0b3a03b43308665099a28041a38643021217840238069025a0004a3b83170a9a01fc9058a2d11021d74702407d81da190c08485e1008e01a4022830b000201f41b481a3147a08fc74c80d9148651dc2a694cc834703b4022830b0cb2068c521423f80fa03b4084804506161674333865f047e52a42f989b7048628e211fc045061628b407681090b3a199c32f86e3146612e403e86430bc2011c034812d054e06fc512823f042a037456f84d90b2908fe11d818b031226dc2ff823f12de16d40f042158212011c022830b0bea01ec51c824f113101f6076864302121784022830b000206241208a431d3219645198a3d04e6034c46b82a700fa17e42fa8a2d147210b468a85a30b4e21144b7407d858e05f437c84b901da042437286e30c8617840238069008a0c2c09689b70982165403e8a2d0262150c1ce830f037e28945e284d10a0a28bc51a849f08aa2024250821525de203a0dfc543077600ac40584a280fb05f437c80ed0c8604242f08047008a0c2c2f9807d081228e444c8a35087606fc2b28a2509a228ba139c045061603b41208a430cb228f474c8a330972011c08486e3025a037413984c106f109ce0768643021217840238045061617e42fa8a2d010a28e4017842d12de2d8c2d38cfe848303b432181090bc2011c03480450616167400086c90346197c06c94770a9a09020d1c109008e011418580ed0c86178403480010cb628cc2a281a302de51dc120c34d2999068e022812d0b3a068c283846683470114185812d0237062c2828367146903be36480ed0c8604242f08047008a0c2c096800104160d2c26086010bfa10642048595146a14fc905887d248603bc65b82e70ced03be022830b0212011c2048a35025a10642ca80ed0c8616740008a3d0cbe1c1c2678b1f094a289446b878f005a0f2c07740ed8212011c1a08045061604b42ce818901da1a6c521811b136e4b8c26086010696165403e84b30812226451a817f0482068c50080d9092628cc5a482b318a60b243b38a3d076e09cc4ed41a3808a0c2c076869b1486042408d8601008e102451a853f136e04b497184c10b2a12cc1a585fd0bc20d0414e82990522068c905896f10fa0b9c921866d14790a76022830b01da1a6c5218109023618040238409146a14fc4db807d1132090426092e30bc201a409683e5093e191c41c8a3c8237011418580ed008e0204516807b113210bc034800102360a94249824d11ae314c4b78a3d04964b3a08dc045061603b40238081145a1a6c52181090bc201a40968a0105aa0c8c2ca8e93144a0a74519811b198e00aa14ec045061603b434d8a43068e000406a829d11ad0c8e022830b01da1a6c0238081145a04242fd8447145223f41f08a3485ab03b40b7804681db011418582d5148603b46fe855913f103b6022830b05aa290c00094770212011c09689b70112020c24184190be6170420493f3147212cc51a82430a8201141858a01136e0d2408485e1008e01a41a0800102be)))) (q (q (ReplayFast.packedGroup 6 0xb2431e40b3808e00d4096859d031604a42ca80e90ae618f40ad82c90165056e05480e882ab28f43238a4281d316740744129808e028401a859d0a9e03a632f826701c502be0228132814300ac0228119023e0cdc1834047805604b402380a1015e03a42ca4105869e312a074cc4b069e03a408f40f393ae274432389b4815f028402380af09920372057c4b30142011c1bf8383070200d4015859d0002062431e828d1a3e02bc298804700560dfc1c08189006a167431e828d0156028419c807b020201a4044835706be0c742d1856f07ee1a8c94e87371c724adc42d867115161f0c4af40af89960372050c1630055011e0158163025a01141bf8383006a1abc03d802b008e1654050846901e202bc08b811f118a137c2a7855309f6038c24683571cf2360c044860100624f8c463833f06f62f347b18f971f1a0bdc90040af87020284078812d06fe011c1c1807b0056062c3f4834f06aa022407186010956153c2468119118a39e46c1803127c60cfc056c37b17fd02862ce863d01e216ba023c59d09aa105201ac04718a6028491886330c6202b4096803509ae165439a802b00021a7405780cf006e056c0aa838302520414079415580560114183839d02aa045a0adc02b008a15540b58307073a04740aac0a3118902be6299231025a135c2ca802b0062059408485a318a601ec022812d031606240578405025237d41c185ff0c520cfc18382b10dd60dd41bd8ddd0a322252057c10912d6314c0158045031601043ea80af060e0ac41b9811e815f168c03d818b031239940aa823506f6231c19f812f070d02863198631015a04b40228047006a135c2ca896b0e6a314c03d802b031619cc659871d06fa0fbc2ea8401014200c4084823504ca0e740b586e7067e0dec7cb87111f19028603d802b008a0004067803727d214dc6e98383060e55aa01ac12d09ae1654629802b008a00040c581890b6e078401a837d07061c740678401060e4fa4ab54047825a01140568631031218cc629807b005600040c5924b015e136c2ca896b008e19cc0218cb3014206dc01781e102120e0c12c82530c520c1c2ed83ef080a1f540b2833f023e154c1bd8f1b1e863dec6d38f8c814304b426d85950002492c0c480a1080a11d42ed40a198a600ac0008165095e00ec05180e3055a0e72023c12d015e136c2ca863112d60004925807b015a18cc629802b1d96056c01d85bd2a22098c2e885cf073a05ac0aa804707c614dc07888c4808f25ac29c802b008a062c02087d527a208d43148047063602447a98f63198a3e5a048c07b03160284048827718aa3f2c10b8fbe812301140c48091213a42b485283c720f9011e000924b00f60624023815f043a275c4dc83f3137a271462a89c10dea384c21487ec82bf0004925818902be084c1f98f3a82bf062c13b8c551e2608647884155805601140aa415b9d96168c09684db0b2a25ac629807b005601140c58189005e0b9c0ee8109073a05ac7328235067e18a409480410faa0e1c097837b02ab0d543d6412f8d563c6a094c12d0312082498f4113881649a2057c0ad0c6218cc00080cf015e2314578810505ce00f2084c07b0056041e0b48084820b015402985da815f314c0578673063902be000812d015a314c01580af0b2a1a1401e81dd073a05ac079c11901d3153c06e40af83162df2056c02b025a062c19b832b022e04742aa82ec811f037c2b8849280f702b4047807b025a00040578557099a53d42ca40af80f6314c056808f0056037406f84930cb205945ad841d0472110414f40ad80f604b438380ad196d023e03d84db005601140968001020a155c06a8595088210f4221808f00c2045c07985db065602ba047c12d00f6136c08285570b2a10f4220808f0666176a047c07b18a62bdc0968613025a01ec26d81050aae1654220843d0bb607ac074802b01aa041c08f84df0886109c06b80011696314c203818b031201040ff803b03c2168c047889d115222cc45088950a3204a41d2820b0a7643ba047c04502fe023ca548109049e182c04ac70d0129042654e8acf14b2257453986f50a9a1fb2047c08f0252257403789ce820f04b403d84db020a155c2ca844101aa00ac022832902260c1c61e83550bfa0dba082c07b09b604b40838595015b042405683290209041e0838001088600ec21e83b5088215fc21380f100f6136c01581010b3a03cc2ed80e9066e4c643198463107e010441994c90672058c2d189f901c60d6c0108129155a2b3c52c895d139e22cc25b86f50a8a01bc1cc8c988253055430588470de61fbc04a889d1152208c45041078002110c01d843d0882062403080f30bb60cd41d94105805605942a8811881d301ec31880f2815b00ac02281652af6042203dc129015a01ec2ce8001007a03a416582d101be132431e40e9815a000403d803d020e057c131857d0b1a00ac0c5818903c203a40b0810481d3062c083815f04c6000403d803d031207842d180ad096600ac022859d01ba036c26484a9094e3a6462181c706720dfc08f812f0c7a00ac0808189051a02ac1fb80e9105a1cdc56b895f256e15340ad415f80f6000401c812981ee02b208dcb59023d041e03d8107015a0004a6b410780f616e4056857d0b1a00ac022800101ee00e418e8c4d0596036c06f81610952108c34d85fc815b) (q (ReplayFast.packedGroup 6 0x1ec010818b03120c6c1bd807d82ae185c04640478b3a1994010807b031609842fd823506f6011c765829b0229011e01080a70002077463d403580f600842bf80450b3a062c1e786ef062217fc118841304a60bf418c4021805604b4010807d006a038c07b8420806b01ec059804711be180401082cd00fa00d4015812d0b3a062407880f701a616542b184fb00fe0dfc1c1834f051a045c0a7809106f6186c6c1848d0c7d024601080d3005601fc1a78117059a03c40c4837f051a01ec02380b311be01f409680f70b2a231c2b184fb0c0202ec19f809b005e024203fc0210056034c07882cd006a167403f8117014218fc0c488e88177011c03d80b311be18040c58bfe81430084069802b00fe045c03e859d0166062c16682b10cbe01ec02388df01e2180401a867301421b340a385d6814304b401080f1005603dc2ca807b00fa02cc069856309f6123403f8117000202841c5814f0146100403140a180fa1674059818b00420b34158865f00f619cc02388df0c0200d4000818903c250242ec407f80fa1674059818b00420b34158865f00f6011c46f812d01ee1654463802b01a6158c27d84df01e21804022800103120b7c0508b1d060e0c9c03f84690ce60784a04837b012204bc8f08f8c81670084166802b025a03dc06985950aa6047c08c80a11c05023e03d802b008a062c0b2816310dd01f6047807d025a008426785950a9e156c015811f02320ca4060814f095639e46a3407d825a008426785950a9e156c015811f095601f4076811906522bdc01a859d01e2023c246863b07b23b2a047c02b025a008426785950ab6153c08f80ed02320ca457b807f806a139a03ec12d0042133c3974047804201ec0158045025a011c26785950ab6153c0448c3d023d011e010812d008e13642ca80310211011e010803500f600ac096808f00fa314c26d85950a72011c0b48109023e0224017855313f201ec044809b00d216743218665041a06642f0830f065e02cc37b80e901e601fc4a38a63144a1a2c248407d811e0084015812d0b3a01f432f80bb25bd01f603d802b020a01f40b3808880fb04141ab807c820b008403e82cd0926099a047c08f00f600840158045025a16740b092cb13f230f432f80bb8aa60de2047c0a101da01a4010803500f600ac0808045025a136c2ca8539011e05a4173808906a20d8c2fa8d39060e1784187832700fa071c32180b30dee03a4079807f13be251c531897301762662079c07b00560404549894f13ce25ec05d899e81d300ac0808957156e27bc4d38981017705e40ac834d057a09149a340b380f62a3c52f8ab300ff12dc0df407da5c200aa010c02118a601f4050802b025a01fc26680b30b2a156c08c8e03189501fe03f807d06a6037203fc07d0042314c03f82e7006a25142ec40a1808a044203fc00100fe00f2047c07b005601140b4808501120d4461e83630aa647da03fc12d0042135c2ca807d006a000401b808f06fa01fc08280450b3a0c1c0ae838b06520c9c31f8dd3075a22aa03fc02118a604b426b859500fe01f401a807b0b3a022404b809d1a720bc431f92530bbd023e01085b1025a135c2ca807d008a028401a83270bb101f6015808f023e0084629812d000205942ca84d7099a00e418e803d0cf201f2047c02118a604b405980bb0aaa165426b808e817704b401080dd0167153c35840af80f606247a182131e7a102c4e040a1820a0c1a03fc165005500860108035092d008603f80a10056059406c80af054e190c0968595096601ec01a866f09a202cc1fd8021063a168c074859f11ce238446c88f3017622fa074c66f00f62a2c4948ab114ba2b4c05dc5430a420ffa059c035254902be096802b00fe05942ca80a10002093424982c906e213e2050c07f006a00ac096859d02ca037c2ca84c90c71026e0c4833300a624da03fc02b008a026c08c811f065201fa04dc0350b3a03740e0863880ff0c1c1a780da808f55ac0154035808a02cc02380bb0dda190c096859509661bbc057803500f600ac0c480a101d2047419b807f0c6e03cc57b828d073a04c430885ff095211bc04d40f3808a04b42ce800105a20b4c1648aef079d01fe0968045008e02bc01580e9023a0cdc01a80b30176165437686ef0142167431e84d100f6167425486630a2a034c1ce861100fe0c72074c0e9008e02cc05d8045025a1402074c035008e02cc05d812d0b2a011407486ec8143011409680a10a0203a62ce8bc5094a1cac23c84dc817715842a980a08167011c057803500f600ac096859d016603a433081290292156c46885950996133c0b088f1017603cc7be801d229103ce2ce803501d2198403d8149025a02cc2ad8595099e00ac023812909960584478860111a202bc05d80f30286006c7ca41438b3a00d40748661029202cc2ad812911a201ec0968595099600ac02384cf02c223c405780bb01e60dec2e783f304322d1a079c18b21ba00747aa40bb80f61804022818b01e6083c1f3814302aa0a6405d82f721da08747ab414380f6282c4698a1b141e280c2b6842b0d460e9450385d50b9e264c50c823d0285052607480b3005604b40b28148825303a4059802b025a056c0b2876301bd03a60598047006a00ac096800102520b2c16680e902ca0e8a0adc55b0ae504a62ce818b0562036432f40e98b3a) (ReplayFast.packedGroup 6 0x4a41d081050c4204a48e791b9105e1dac38481f9025201f4234848117923e8c13d944680fb118c255807c820b20bc80d885f020907e609483a12062416481182f70b02079c10581f303623b240db91a103463e9a098d0071ff217247fd950f0e1217742f88580825f023c0978131041a414481090530b9216648d3950f0e1240bc59f858103ce082c0f5879d03f2413a106c15f011d07e62d186cb1936209c8e7876b10962194106820b036a06c414781b70ca6193c0c981910972078c974869509c207e2106cc9b0e12160437e840b2059057e1d088bc82a722246bd4143803a3cc2098c08f10ee40ec30f871918ce04c4827860d26b21a0440b954682630b7c2e281c1204104be0479005200221dc80385c91ffe166441791a70e1204bc8018ffb1ff217242ee8152825f102c44486fc81d317243f28bf68137368c1dc408f81d2023c04d812f08a6142430e901909d24024805830b05ee362a047c09b0c4621e409780e9011e026c806900f0796000c35c846907521f243e587f9292611640c59014825f03a40979010811f03a4809809b0c46023c43c900c811f40242e6808e81d7102c05b40e9813603a430e815e81d311c404d861d028603ac106820f0262172482281bd178e1c441d280e8841f114c80387671ff617248ef91cf08d215dca5b420d81d6050c04d81310b9216648c387fb1ae22f1c71a8469091e54a437086af0d921a4a0e3c27704d103ae238809b01d6050a0e1c5c50b9a4092075c4530c461c6416f80eb0b9a07060018469230e343c8c583ef0726079a000c0010e7906fe0009192837700049d041a3800249fa0cbc0012345001600080048317137c570417f8006389469d86e0811f000c047804682bb4b649e8414f8e624aa20a1c3fd025f029c04d410984de511204dc10901364044097901902ba405a096d1b30771026e096809b10f6050a096c109013604b48088115029e4062096c09b07b221dc0bf4109825a04bc084809b026200340c4c71126662f1a0a7cbc708d24d32084c3fd025e026c3d081430212414c81785c905320f6442b814e82ff11f43968b870762153c2f2417b88161bc20afc0012681050e23e8b871b92222c744412f813604561cf877e821311f49a6409b825e04540848143013640640aec159201d026e084809b0285056e0788691019d026e09885c909d2543c8e785990f361fe48d39459182205647d18ec7001e40b48ef809b272d05662e484991c41050e0a1811482af102c10c85c9231a46c4347842482ab544494b8df8829f364c7d2414987ea343a082c0010209050e00081090252050c0a7901120260e8480793d507ea05220a7c0eb119a0a6471f8130828704240a1901120124064094900f0b3220bc8d38709029e405480582f702a716040f3820b03d61e720a7c0010742102c9348149a3263b020a1c09107f904c600f904a825317242e69028821304a4084412f88e24032096c01f209104a60008d410c3e1ae438c834f2b1d04260848115a092007c80b411181e22bd2084c109201a403c088901310ee03cc808411190ee404424c87d1202a126430680030d7211a466885d68213042423884530c3e1dfc001871905be007c2348453205a0a648dd826d0f32148c3e59519142d043e1f78392817702ec0014109800235041fe4105a3263b1204dc469013503ce3a9954081db036c9f780de81d320bc41287c50ed6206c234912b032502ee234873e816705b404140af8002394a056c27708da4aaa053c0011c8102860009274813709bc9c8405b8c4211f402d40958d6e0a34a6840918c420e84048407d8c4252f4232800300f9024600085a0811f11a45eb407f85ee554a03ec5270a0d01ee1578c6c808f00046a086230d7219cca598719288a16fc30c8b1d064a0b4433086db073901162798d30806b00045e8402b89aa134401c40218146073401b40018042000401a802b0896113c01c402b80560084052856b0042112428e402b80fa011401a802100f600ac0c592ed046a0dec03f804707b62bc2023c001007201ec01083c5084e062c0c48c69008e165c12c81e1071203b4165820906ea11cc020824f012a181a03fc035004200043244047804200040c5818907020e0c71781e0808b00842bf80450dde0d84023407d806a008403d802b031617ec2ff835f008e0584118825318d1011e01a804511ed00d6010807b000200d40238445088e112401d807d0bf617fc1af847680fb00840238449006a01ec042818b046a0cfc223808e808f0084000810f006a03d403e807b01e200840c5804715be00c403f8235067e023e0568035004215fc0158045025a1ba437788af055a047c07184ad0a0101fe03d802b008a00040c585fb0bfe39641af83070826047c08b8063285d011e03d802108a2027c01780470bf617fc1af8318808f16f403d818b011e0f9c0238a89149225ec2d4819704b5011e04785bd00fe02444b98935079601e40234091831608d403d8091128e17ac03c8f53037a02ba048c3cb0b52011c03c895c811f062c11a85bd00f627044e789b912d216a403fc153082210348b0407d8042062c0c4807c808f18247c2403580f60354015816301a60584010859d031603d401a8665008e08c4047807f05363b2c18883db06f6024400d8f851ee20a6424e409183163d4c00e90da80ff))) (q (ReplayFast.packedGroup 6 0x5fc9d64367803e43f20bfc01f06d20394004801302120d9c0bf8efe86cf06941b3436986d20d9c07281a5003e0424009800902c203c45ab9273091e0a3c590813506963c0c589945d22fa07ac8d382df05cd0d2e0b0834b16ad0da61b3836901c90dae004813529150da600f8009002604240d28ef1026a03f404b8345161601821b3c267003e004c08480e500120d9c0bf8eea86cf004c1fa875306c7479c247834d81e22d6a1a5ce5b0c1a19ac25886d705a50d1627e8169023105fe09a809700c2017c1f781eb01e205fa1a0c2df2599039600f80e4866f14ac24640e581ca44247f0912d061b09dc130c5cd061903960098109066e03942e68341034e17340098109061a09bc75e809704c205849768083080e4fd48d8834389be38921a0c0130212039489080131fa604240d0846d1de2001c04b816125da020c20382d507de55341058ca300c207ac0ff813b0a760c5c26f823306064b7a072cfc521e243f413b846d034e1714775809701ca443497683dd07b6058418b841909ee393a19bc1a5066d0cfe1d5820f0f990cde87e83f51f8a11b41d587cd0f3643c413b94e31b4d098600394c904c25342072caf527a203940db8d90866b171408942b9832635dc3b483c50e6637ac57a429d857215e2084c00d003e04220bfc0971a0a2bd2084c17f021221dc8a1417f853a009c084887722120bd42e691d722ba0cd48ad86d702fd0cd62e682f523ae45748bf877d0f96000c3858046853b0424134c8772259083e3b5870924ed0426006801f041e009c13481090b9a183400186b9053a175a084c5cd05ea45f48eb9165061a1ae40844269804e0c44275826921f90c46275910d0b8a1d4c8ef420f803e0c441078323832e0694778420f804e083c275912104d309a41f7860d2a39083e18885cd004e13ac229912122620c8c77881bf0b36083a18dd1e907de0c6a191c5cd03e630448d48e48863b1264926412f9cba04bc6fc431b800e025c0df92411b1e01842978a9a863300348904311803e43c2187c01f1fa50b0626f8d648027007c59b8013004e0b0400d85cd061e069c186826f05fa3c5a186c82f061a36fa0d3c277241e069c6df430f9d5a06960f985cd105e35a438481a500d90c363b581a703250bf60788db085e31f549c3920485df11b4a4a42edaa36551c1f7860310750b9ea33937b2a350b568cd878285a71ae43708e2529662b942eb42c580061ae492985d68583006c34f4141a8ce050471242bd8c0651ea15dc61f05810ae631a80028303102c0c042b7882246ba009c877002507a62e681e885671b5c3348e16854b0e84400429f891e2d5a10ec3f518d5043e220841c8027007c009409b851e2ed2009c241043a006c14f810109d63e0c7ae81bd0b9a004c7bb861f021d004e00984010135043e2e680030e3211a416f91e9021e1de214fcf5d0b9a3dac17a91d71f0e000c35c955728890876120801b043a04042758f6b0c3e000c38c846909160b7ca288f16853b11a43ab429b85be0a5630f8718843b0a5410e41478afe051a14ac01b100a3e041fa827389d609a63a991e884cf007c8844263803e44b2130c097005503f61ee80fd15e90346234845501a1096e0508fe2849b2c4c87e424180363e0210ec01b1eed085e0db8d68828706fc77f412d88d204b2098d1a717ed04a6236814881db082c62c408f8902000a03ec39f000900361cf800d000900d630685d8804f009c72f808e804f009c0a1807d011e04c482090392056407422982af0aea082c1e494e727c2102c81e4027826204a403e84530a12009c0a1808f006a54ec157857501da082c0788fab1f3a0c348c64035a8e20c2c094823b20ba409481984e905ee00d20e7c5c5047504c60a1807d011e114c10b81310dae188c38c80031c4a34ec0e787268263188c229813118ce1c6210bd53328e204c631184530e321ae4098955b060a177c2ec838b24ad085609f805e804f01f40a1821508a61424013830b04f600d651b8034842b085403e414380fa114c10b821d028640fc24c82410f1e4104415845a848301f410b821d028640fc05d85cd2039050e04781430482417c125c4e90b9216648d887fb04870f0471a42418932056481b87d1003a417479993e102520a3c39f94d9015a11a413788071f55050e0a1808e847f088c9ab41c387964f541f08db88287070c0a185cd204d050e08290570476416c0ea930d028508ee20587d1254611548d841c3893202ec2e681c30ea62934aa0902323ce4d9c9ac860d07de145a10ec21700fa401410e8159200d08767fc85cd0175085e03e9039042a412c2e480272092407c13d92e92a1e02dc8e790470e12101c4328d02842b114c80f85cd0427187c107c71903830b7c0e041f9882202da097c1eb041601b203ec07d025e40ec047807b209a40842e681f92085083638c86b9060a556c19285d90f7218ec30187c70cce49220fcc643055e0f2c6fb8df317924f5441383f10f9e007479593e1209e102c9a58565236104c631186730e321ae431d8c67274904be053807d811e04bc03e903b209a04c482985c92a1e1e6c3849021205e2cfc68b85808263410c08285cd204104163a98bc880fb21dc097808f02620414820902b0b9220bc384876b10c240740f4820b036206dc8d08fa10c42120403e4105811e04bc43b8131011e) (q (ReplayFast.packedGroup 6 0x426417b83a102c2001422490970d9603a426f83d087a7009c0539483212d0ede17b85c7076e349414c84df0c4a425a1e8d2df24d60ca4633830682ff0e840bf4343895a0abc4208dd886130ca4184429b88d2137c1e940ed81da422407691f501da429483e85cd001a425498290ad0ea64a8a0f2c1bf1d9903b6076936b01da41e400690870816171c9b79091260a42a43a992bd0f8a0fd41e283cb1da6428c0ea93d081db03b4aa280ed0b8a07949da8ff883cb03b40f281e90b150796076800d20ea17147d7846d030a113c83f41858b8a1cfa076c5c5081603b40c28027030213ac3f187432a920bd45db91810137026c086418581da079420a80f10b8a102c0b0801f16b649cc247865d030a46041a1907083cb00340768ea70b8a007c22640ed81da102c2ba820b03ca009c2758cab081247fc14d908c83cb079407685751bb2074415783d11c02223473f872687a30abc73f92e083cb03b42ba8dd904a6074410585c50816003484194e7213210247fe83d1106e07921e8c00d26fd07960b092df088e0792076c00d01da3a9caa8879e81db003420585c5039e03b2012c00901e231b40ea935b0552009401b41e9801203c4a53876f1c660f441ce40eda10610bc988818523023ff484c84df0ea6061484c84570fee1ff400e918b0f363cec96f82df06020c0c0f4826d16aa03b2227d075055e4a8ca9d84691a523eba226d53b1f5900a615785751bb211243da80291c6611320e6c0f1055e15d46ec81cd1c6649cc226c161046d11261578ca71bb1111e2478727085d10de0b0939325c110be8488499212d10b626f8624884b0bec074442385ee1b2c0744415803e4dda204c2f509d647fa1ffc3ef10a50ff6234940e87f7007479c43f9803e41c21fbc4df23c606fc76843f389ca0eac38b941287e31404294811687cb527c01343e39b7e20743e243e187ea1c421a5c4110b8a461c35992bd25d60d2a1ecc2f723690f4609b828901910f3e1478adc879b529c00480f1102a38cc7158b11092a2e121e4c12110290f1e292852929150eee6c081a91c7d0086719802107390ede10c8cb0804705840028b5b25c203d401182b106ae020a1dac2fb07090ece1c88232876346348d8820b284904f609e811c875b09bc6c243a98d964b5a1d1c1d727310e6616f8c808727082c655438d87ea350a1c3c27711490dee2e5930486f3170c982437585f213bc96043738b9a17142e4911c86e317342e4908086df17142e490ac86c71724a964225873a08943d9431b8b9a172485f430d880e05e2152c5cd0b9243ea13ec7990efa0bdc0f3826b03d611fa133c4072311031606285aa84ab0e2c12a425b87021c8a010c0070041093616886fe841b10fc39c41e38b924f720e0c2530fad004e0c6801282f3172c681414382f23262072d1a727a5012684a827d212d01162e692e6807f007c9a1801381ca004c01f801f221500fe00f803f002607040729159074202ac12d403f80260934072830d1fc5004e00f81430002078c0a1862704ce06f412680e500263f9c14c800d188e09bc02286b9000618ec23c87f500923b2c16c88cf013e00fa0f1c2a5028506ae17a80268287050c00f81c12211050e00f8267037a09340e080e5002606842e6814323ae209c417876d041e078c0d541438286009c8ae81611fc202bc5ab927309520a9c71881e1108a027604e80828287173408082f50ef207cc7f0915d0c463bfc0a180f1012e2bd41e2820c84cf093432a81bd04ce0c6c00f8363004e4ebc256910e86c746843b4873304ee0e8488781bf237e474c775431b861a0932133c24d03820c34133414382860e7c8a1424d803e0c6a0bfc4ff278609340bf431b86360e8487883630b9a03941b7436d87420d8e0df8ef0867f0fd49c6431b838244b215cc4eb05ea55545db9345258104b6275812d23bd070600681c084c312d41fc41c186360cfc13081bd03820ae42e6801f241e3bec1b18fda85730d9c0e0c01f05721734417820f03d616648d381c086c71734417820f03d6004c04b836d035a0dca0e0c5cd03820b9a15cc261067e004c77581bd06360ae47e280f115ea0f1400982b90ea60d8ca16875484c303948a2801f0636004c072833f2216098413785cd034e3c047f1800f0c3e1c4c0788e3115ea2f7c0db83c5112611a4a5542b984ee11b415c420d841a1c641a8875e867f007c0d290fd06360cfc0d281bd07ea369c1b1cfc50ea6004c8f4836306e50cfe0d280e522150c6e00f831b01ca43c42e6912f037a065c6b48ef0863744841b890f108da0cfc07280131de2025c18d816125da020c203925d05aa0fbca8e431b88da02ac01384eb06350cfe2e683f503e60cfa1b9c4eb004d0dc60098fd306e243c41b980271de203c40b0813506d62bd45ad8ae502310dce00984eb06da3bc21b8c0e521e217341b7d12f037a35a21b6c5cd234a20bc1f78d4f041d0da62e685c522050d2e2f7810987de07ac43940fb8012077c07d40e581ca0004084424d800a031493541098026042407293c309fe0e840df817fa4d614bc1eb40e5801a039207ec3ef05a9039600f8013021203940bf834b1df604d407e809706d606b40f5824d228e00241b6434b86d2004c08480e502fe0d9c2e681f30142166c0b0834b16ae49cc32e828f248a0b7ca03436d82c24a64295831686d3) (ReplayFast.packedGroup 6 0x2b60048785286e074499e883109a238b204ecd8701d1008e1e8802316ad01fe04e80ad2136457c8848fe1225a09dc17b807f04d6082c3c88ca1036102b604e80ed024644447e290f109d2054c87e81971dd602b4013827b070e4a048f1415384ee3032091c09d02a603b43219525015a009c284802d061609ec0918fe91fa637446e78599260e1d148d387fb021604348c481e327d6147c2a5842904c1048e0f2812303063bc40cb819283cb44d413b8c2517ba11b40f9914b032e3c12056c0ad02a5064ea9b912080ff09dc17b879700fd03b6a9290a101da41da0a9c09d02a6426c8af91091fc244b413b82f704d61e443cd91c90326326c0db930d22b5054e0a9809d1f8a4444a9b8157801a43f20a9c09d03ca009c0ab93e1051e054c15c8fd283cb07940abc09d2a4a055c0a98fe51fce3f4c36582f710c5054e0ab809d2a4a054c8de81f5aa6e0c620c1c06904ee16641c38cd70e8a1e54a1b828d0662042c0868d711a6a217434c82b510d1055e04e952502a63fa4997913482a74284076c0ed09d24f8414780e5a10a0bdca4487990f2a469c8c58d71061a0fb204ec09d01ca009c0a9815720f23f1c88a90f3070e1e648d3845f28e2444a0abc153013a0394013818328e253c4321815703ea3fac111d19f08bd07d617d94f10a1213bc09181f504463bca0fac4ef05f60e1c2cc87950e8a469c8c58d71021a462465a84350d31055e7f7932f2271054e04e80e5004e055c0a9947103ea13b413a8d651f9509d61088799070e524c87b4211a34e1fec9ca918883eb550c88e41c7872615d20a9d471000103960e394f101ca41e40a98fc681cb02740e3802729e214240c181f527c24c340db80e505f613bc11182111ad23afa108c4ef051e048c71f8ef281cb0a3c072913883eb07d417d84ef044609d41088fed02463c2a13acfeb02463c22111c1bf012e001c51b839718ce0c220fad16b1fde44e417a827703e9084620583d28307027428480010ece3ecc9f0828f200242a417d830b210e28dca4481bf0f32060c76941c7813a055c108802704464f840e38fcd223e172499790f884470dcc18e911b01d6447a0e3c4991a7a1ff43cd828f2a423f3c0e390fa8423055c04e80011ff241fc84093e109320a3c5e1907282af02742e68141a76a009a04ec09d015b51c4111409d813a08440f2800d07a2137c01192e1051e02b4a798fc71b2643ca056c0ad1f963f3c0bd8fcc815b02b40a081c70f321fec71a9459093244120a0d0f702f643e2056d11f21f6441c24c80ac813b0274a3881e5013b055c2e68161001a02741e884df1aca0ec40a082f704e902760b0809d26ce4d6c636820b00b6137c13a8d811aca44da13acd6522d5055e0ab8223aa6605841578dd900521c9c5aa82eb095e021420d8d87087a140463883d682af05842e6821102ae0276111809c82af00340b08c7d02ae082c13a843725c206cc175881882af058463e81b102ae06d2098c4e9291249b43cc83c102610a4e04b8007006d09d6147805b09be09d414980eb02b254ec7f8429385264cbc236913f030a4502149c23b1fe509d613a8cb1225205ec8934275a2ae4554205849923010846000947103cb08b473b930d27c21dbc0abc16100b6020c011802f16b5048e0f9812282a74cbc8794141a26e44fc7eb90f7224e44ec2368cbc81cb4cbc7f78e3f1f8d016e08f8e03023101162f0800120ee055c000805b1e7a42140728045014e050202dc157000203940f290671f62421402d908f20ee17141d081bf1da205fc7ff948505ea427c216815280b7016c0ab41e582ae00040728fb1210a003484781a100d2386470a907703ca3ffc10880a7213d084617a85c7239e46ec8f991b905260a5c108871704d609d496941e5a0ee4f0c2c784691da20fd496a4157800200342e28fb12136423c236908520ee055c833801b294a45f48ef8f3d06823ffa0abc00120ee055c79e821b0695055e0d085c508da000470c8e1500d251743e291df24c21f2c25b83f281cb00040769085214203947ff907705f23ec41d0949120ce52148bf909f0efa18943a283f681cb000407690a102ae3cf407281ab8036419a072c3a10b1e2c1c768908f01ca39120abc0ed0002428484290770b860bdc1bc906704324864147829925c212b484f415398221d1c8f140ed80024284000909b1f620034a9b908e81d31544280404981ee12a45ad40238a9e14042c284b08003000443b80ec8003000483e90ad21120dbc00f930520d90006076887700020dbc00680ed2a8a0e84011907f06860012011c40b210241d41d081bf1d9e0fd49dd93d50fbe008c83d400181da21dc000404589be13fc0d587b08003000420a80ed0002003420585c70742011400e8f451e720bdc6ff8f41037e0f2ca2e833f1d51011684190991e760bdc024842d0f61008e41a8152800303b41db80ed074206fc07480010046009c205804507f1008e013840b014e008c84683d32115008e2058023008a42ba011c2f50816171c1e98ed51bfe0fd49ea90aa800303b407482c1000242340ab906280030e840008023014e1e7a011c161037e102c32180232a2a007c83881e50d96108c1fa84df07ae395c6c38d5885830b041e843d38d9613bc21240e981da003407483b7814e0b040a0c14126d103a6841840b21320edc83283d32106))))) (q (q (q (ReplayFast.packedGroup 6 0x30606b801701c20304075910d0c4621e487e85c5000611a49978d0f1f8a0fbc1fa836b1dd5030600b80d7018244342e280e882a7000c23486b923be343c26f83ef0d76546c0a385d681d3000c23491df24c2137c24781611176519c97092ed01120c04151819881cf000c23480e681c342740f4804481af005c07080d72a6651c405ac295016a0e2c18240d7802e035c00b802709d60a54001811518ce11a4aad84592a361fcc1f7919717a60eac1b440e1802e0384311953301d208b49f0930d1c2e1b5c73b81438c22388c41b81f681d3005c07080298ede042c074802902c201fc002811715fa4c6457d410b860220dc13f8c7481d7000c23485cd01cf477c26f839928cd038600b806b002e0304070800d0ea6039c1b485c52236550488b40e78e7e44145e4911881c3039400b40c58ede3a343b840c18b9a005c30f80030d7211a407280c524c2477c24784df0d7615ec2be834502d2123406380c10ea20382062c6b90006187c1cf8197000a0ebc062951b2a3a0d1412e82090d760dfc1808c9281cb1ae430f823f01ca06d40d9822903a620dc649946681cb1ae430f958d106e1d9206bd30d27c2034630f82950d721b6415585d90c1a1d4205ac2950d720c1405a82952ab6496a05ac6bf052a0c94a22407f8ede0584a538e8d0f5d01ae3b7822d1cee003441b92df09ee05840448083022e105c04b8afd080a546a011c499191d005e0688023002e009c03f94f10a120c2c03580b50346035c07280ea816b4c340db93e1051e08b42f080690342039c05a90f305f20dd4277826d19861e541a48d7104421a64123878c816b0a3c17d83b51de613bc13680b50b31039e88a8f0d0eea44e2035c30b29e2142403581a301ae039c075d0f305f213bc51b40e78a12039617d8a37260a1e0206bd115190a44e2035c0e500d6442477f827b005a53b2035c0e500d6035c77681132225039603580e5015e43fa072c2fb01ae3bfc8a1802d03e648541f78bae81af178c1118f0880d7457c88a8f0d22d644e420582f500d60fd4057915081a3008c00b802702461d9c9f0828f215241e417d908704da1e6405ac795234e462c6b8826702f1005e0118509002e01fc05580eb0bc208b49f0830b004e0a3c07280b52a4a00b413d8a371986068c0bd80d121e23bac1368de918210346a7680d11de102d6072802301d6009c9f0828f0616142403f80b528e213b406b81a3146e0bec17c815921f1035e0ac82110f32035ca6790f881af172409881431ded02d600b80e5004603ac013807f28e24c340db93e1051e0c2c1168e770bc2142405580690342042c0d184eb146e273419e93b7016a447c87d8e630442126462382e3149a1e343c48aab04e238e43db80d701ce08f458188ca821713ac9db8eef07ea47a423483cc81cb008c07593e1051e1d9c08590a101ca41da085c02301d64f841478027021651c40138371238e054ca67907282a752240f2908a8217054c84640eb8046142400b807f061603ac085802d004e09ec51b817b034606041c68eea830353b477894911e0505ee88894ed03463c12086c469055e34a2085c37300460502075c02301d503be17b8d4881d700048428fff213a524483b40178302008c03f81830a1201a40d0830b03a2005c2f0822d27c2009c14780eb01de43c41528575063a43e2077c4ed05f22f0c9608cc30a8e0d2411082f30f1903ae01384ed261a06dc9f0828f045a178418580ab0b960bec66180d101d60e1477840eb8b96050ca3888031ded034617d85cb09da01a40d085992582491407787450ff60d240f881ed0216503c10f851b0e9d005e03f802303060744185818106e60434013801721ee03ac878401786e6142400b80d1015e43f2068c64305f213b403481a104221e64433826b04da1a6434b8271068e0a843d487a50eba4a3c3168b1b0e81005e17c84ed06e6005c88681b1221d005e00b910302f6441200bc2f904221e64135826f002e034418e911a81a30be4276840b08be460438787e30e860342086c02709da0bec08681e3038e448477881f31a9248543be83ef0ff60ff495a41c782863bd420581c683c70bec0f1913322623bc41d492c91a91078e0a18ef502f63bda0a1c2fb1a9208443be410d8b321feca19940f096a0bec27687450216146c0868547234e02ac03493b52312078c21482611b3a21b41b2814284c3123c0a880e3051e03ba0c0c07f030202bc883418180fe008c0c181d103024f84013828f28e209842e69135063a4502130c2f504da1e548c585cd05ea35249da8f0483a30c2c2848197001e0014435878f146d060601381d103021e0489a8ef9227e07cc20591750a7506061b982f50b32469c0c081f3190d0746013837303a244d48a09523227d074601383731909060678781811e09060e0e8947100fe008c0c1800104f642147ff908f213a41dc2768017199211a41dc83ef03c61f8c3f08743197e518a0e8c02303060c2c0e8907320fe41dc7fc8499000249c45e141d18046060c2ee85090ece07449f08027051e03940f28131211507962e593510932101c43840e58b9603920e8c001213a427c0d8c6cb0fa634dc247869b0dd60aa40714183a11a4284803800102a74f84840930709320abc85741238002426a011c02300fd03b61fa85828047008c074c161055e49ca011c1610045) (q (ReplayFast.packedGroup 6 0x187c41791cf29b246ec42f87f9109e09bc16f82f100463ad2073cf650e7e4b6c23484df0e4a24fa05dc0bb1e3902b604d80e7015a04cc09b86d70c46501a09bc115105e473ca6c885f0ff209bc17880f282670c0c0a340f3904e1f3c75880f31d69045641387cf1ec23d94079c1c325b5039e99780e71e25026e04d81d50c1a544408a82c4813753dc5f180ad01361b5c31181771916089204dc5cd1ec203cc7b2402580b204f4014800902a60d8c0128f8d1f1e102c934882f1d5e1c243cd8f5f05ee4af4a2381e707de2f3c78c402586c600941b1953b028207341b1953b0282473c3fc94d904de04cc11d809a826706fc3ea82f10b3604dc633813282a7016409e80290012054c7c685c5081649a46b28eaf09be4cbc78c9205060200820a9c009005204f463f8153004b4cbc012814082a70024014813d00b231fc0a9932f039a05020a9c029027a31fc0a9414198fe08ec78d40598052002402c814082ab17249da41419e4a3db461893b480b300a400480590282050e7c7837b1ebd05060138bcd276901660a0800d052a000c35c8a4d060a556c19288490bbe1764269852b0c1e183402c8e310919050601480090282009c1b193b51f1a1e4c6b2409b9ec63e5c04d8eb2828304f40148009004e31fc9da82131ebd04f6014800d1ed23d6c09e837b1efd04f67bc80eb1eb503f60ea8c6d26b654442bc8155059e082c1ab83c503d62c0c9f8806d1dd903be30682d281cb02c43ee404d8b9603ba014c01d001300240269085214241dc2e582f7190241da004c15f005244b407e90f10052013489a800922420f840728ef080133dac00485cb032e3bc40fc913101e22934a5382250716085c3b940fd809a00a4896913503ea3f4a03fc743237201fa014c15f00520134a9280fd260a442207ec029009a54949828029009a54949978fc5027a43f41f080fc827b0134a92932f015e3f12014c04d2a4a44449978fe9001202bc8a580f100520394782402983e64c2440e8028821300cc031409b8b964614077407f8ff20be42769433013609b2035c48f178501360359085009a01ac7b58109224201fc09e8ef10ea631b49ad8357022a500411b82d504ae0944a74413d8b9a050203fc06b021201347b58269224204f43a981431de2001c03f80ad02d205e4103802082f3000c242880d035a2c2c05184fd127d01fe35c861f000e44843a984530b9a05a40bc81eb00fe081c98094990ea105e635c8003000e177caa383ef080618449b9919d091a137c26a945f127d05a63a98453205a0a542758c67060a556c1948c3923d1050e2e68028827b048c8984109809a01ac2e68f6b230e462c3f092eb021217348c3918b105e1dac52694a7044a1afc97c81eb03e6177c2008ef0821344c4a008aeb056e0424a3d406b809a01ac075815f2135048e208821b05da07ac5758c8d0eee0fbc41a82bd2a3901ae026806b01d6057c7c0406b80d6050c9ad8c6d06ae187c09186b90c1a563458185d8824708dc12b82512a8d0456306921f0d022c0caa3410b8cce15e2035c143009a04f403583e5022a163c8a180070c3e173400186b902461b5c03f86a72a8e05a408541238d72000c30f817880d704f40a1804d0472065c2c781bf22b6048c8a1821b138601ac15d81ff046d05e60bc826f0ea218ec63a94fa82f3000c23486b90b9a4c2460592fb03d61f9c3e6828f05ce2d043dc4169a6e650ea0a3c3010449050e09e814310ee3bfa0a1c04d1cbe04f40af85cd228605060018469005104f6075804c826f18ec3a884d30d0a0b640d78381072208da026d0f120ee013443b91091f8a397ca7b90fc8247525c7c0411388da456a026c0af009a03f677580e581e20084070c2891d05008607894a70041013643b910921fa0fd40048f5d01e201348868a4d294e089414480c9019e04dc23487ff004d0136078800907ea17142088e451c6e1f741e291c3232e00e41d5808b08d20f2402640d780024272068c045213903160488016816b13dc41b813c81130a0c9ce40178112005a035c0032a3611a407e4017802e01aa03fc1eb03fe081c13f93008053217c10e4017aa6600a400b406b80d6048c03f90f3225a44dc20585c5016a448c08992bd1de60fbc42980c4816b005c0cb8ef301ae44da03fc06b0246005c068910901c2450c8ad85c5016a084c03f8efe81c3048c00b81971dfe456c06bc5c50169034603580d12226171420580d721fe044c77680c507fe3432068c00d00d6048ca85801701a2009c10982f50b3245348d3840b27760fb41f784df2a3654746ff81470d750346001846901ca02d403f8efd17923c1a05ad18723161ae430f8d491ad2393416f81b704161d940d7406b80d602261168e77261a4f8400b861f00061ae406880e102c2020c044825f088620dc49f86a726b617cc3d587510ace551a035c06b028243c4a89801701ae448405a800308d2343c10983ef01ca5474933849b25d905060358017016a035ca898141002e000c23480e502861cfc5e4913c82871cfc89440d7802e187c58040b5aa6600a601480b480d7005c03580d7045a4f8498680d18c3e0a5435c80d10556385c31d860f00b1035e00b806b004e035c18880e98b9a0306275800308d22f4c22c83ef0fee5354a8d406b802e01ac06040e1845a39dc98693e10c4654cc70b86d70285) (ReplayFast.packedGroup 6 0x2f3c5894179837a353c0c8416982be05e40b4882e82f3007c1b6912c82d307cc107415d905e1dac68787c507de0f140ae416782be4eb400f832282bf012c172414f8c1a396c33584b0828f142404d81070a01027e2ca809f062d04267b68f6b0a923da207ec011028207eca5f8050817b38941aa9466815f002c0a0814e8097012c102939b015e02f40258109028e03f400f83bb1f89029e18180a681fb02bc07e41538b9211720a3c0af017a0c3a084c10902b6051a05ec04b2a4e012c05e814702a6012c05e80af02b7187c35c8003286a103c10293a30bbe14ac143828103ae1234028857d0dbe389435388370a050196976808504aa01920a3c6b9081e081458285d903ae186a098c1fb074608ca05ec0bd003e051c02580111f1204a459a40bd8096004405780bd0282025c0989435040a0a1c699805102ce0214041809d06a2047a05ec04b015e02f20a9c109009502f60088141286a081414380bd00a1051e00f91350096051c89681090325051e098804a820f025c20c81068097012c8ed801f1de244840a3913521e20fd42e687531a1d053e57c94bf014d051e1fa85c90e2244b4687829b234905060ec9388827b0cbc6b1410980220422098c3a116f5042620782050802042473c412985ee044e2e68140821b007ca5640bd812e08bc05e40fd803e3fa205ec08302ce34ca053c39d15f20e8a03ec35100a30e740fd83a28097476c028807d0096007c05790fd1f8a3baca92901f07ea17148868131017a189c05380030d7211a41d6950c817b43f4139910880fb002c03e804b166e012c05e801f001606ec05790fd1f8a3bac884952507ea11b497e91e9091e137c0b0811325c207f458c805a817b002c03e8051801606ec0258367009604342cc87cb015e007c88482ef1f89012e005807d003e173402580bd00160144991903880a302bc005801b1eee044c0f58051286203f4181826f033a4f944a2405186020142089c00b27ce4e640cf81d7106e50c41978b6681fb02bc00d937d17ba3ddc16f888e8097007c05e804b0b9a02bc75e800b00364c8c7568ec702fe058477f846d24c2477c3e2848f09be0f145ad92e10fb603d402d404ba8ca002c02585cd015e051c38182df05ea0ba417083f501fa09bc4178599257a46946878dbf0e121f2c29e84df0a1e0a440d483a700da10ac25e81ef25be37b46f887c081fb02bc0cf81eb1626343c0898fe4809702f42e6813d05be002c057814f02520a644138dbf109609bc07e819f03d6012a028c33316cd012e417871f009616648d387cb07ea4af49f881871a1e014402784390a7a12f428794812661053e5a884df0b32469c0c34129a2ba04a47f34147803604140948f16827b4ecc00591b6826354140ed829c817b519409893ab0262007c057800b1dfe3c1475e82f7003611b4756813d1d8e02f49508c0e826304c400f83bb229504c60578131003e0fd42e683bb18f23fa2098c01f026104ce2e5827c821b007c77540e787ea11b445c80e681fb1bd437c8e8f0532193a072c377066d02f6137826b23c21e6426f8733017a048408e8119064a059c18340af815e0e8465240bb881a10448a340b183b65442057c62f040a02ec131810d017653c431781eb015e0f6407240af821a02eca78862f03d60a2c00a80af1dda02c487f40e5821a02eca78862f03d60a2c00a80af22a202c478640bb817618bc0f580fd09d204cc60788110b9a18bc0f5828b002a0392099c0fd017618bc0f580af181e4eb207ec0bb021a04cc07e85cd0c5e07ac1458015016102ee05d828b002a056a072cc1107ea03920a1c6e50f5905068e7882f23721c24963413d8b964bd205dc10d017504de00a82850402067a099c10d015e007c8a540eb826a03aa058c3f5016104c61dd915e816302c4412411580364ea2086c10d022a188c00a862f1c860a2c35c82030c7620fc36d86a715a20d4c93941158c3e0a2c35c950d000504360ed8e42816708bc059410b86ae49ca082c01f048103f600f8f0481e7007ca9240eb88d22052012c5550049039e27492f081a344c4602902c818b469c3fd92f11d164faa05dc01f222102d61c480b48113187c04440ad8002034204dc007078d003e0078d1e80f7005c8344009818a002202cc18d0011005e00b8008805314942804021804200245e540258a9e2d5a011cc9f1972053a010c009003a06aa004c00900420fec01080291e6e17340118877004200a479b85cd004600840148f3f004200a40758f3680474c147a2402182be00a4004813d00b2008c7b680251eea3d642e5815907c254ec7b98eab1e2a01ec01081391ede208440a40258052008c7b6813d00120094618809b03aa31b4147807b1ee612640858650813700a40118009027a30c40828f6e804b073c7b8402380b204f401480090046050c012807b179a4cbc636828f013602b40988dff1f320b7c96d882f09be217c9028eb6815b3d9c0ac8f6481373c4c0988f1e804b2f34997809b004a02b441794d910be09bc98292a32abe3ada056cf61021a2f22012cbcd004a3c4a04dcbcd265e045441794d910be09bc07982fd004b4c1478f402380b2009409e8029001a0024011809b1ebe1734412882f232e1c2407e409b80120034014813d00b200940118f8b1ebe17340824023813602b403d8c6d051e4d6499780bb01ce))) (q (ReplayFast.packedGroup 6 0x10f421f81112481008e1d081bd000e008c156822b0466078c1494023812e008c0b68683010a49cc07180f71b0e12bc585924080470e840de8107000e08cc581802304a9041e1c083b28183025c1d081bd264e4bb404e81ed25bd012604f802d0036012401381e7013e007c1d0915f07764422024c049020d027e1d080130182027c9bc40c1802600b400d8097264e05840248107015a03c4939822b0525027e009801b004e027c14780c100020ae40c140c1805a006c0608dc109ae37ea060c047005a027c14780270036001c0c382f5248a48640f5820b1946358c8ca81d7056614cc6eb8594813f009c009802d0036025c003810d018212a40ac84af01ea03c406a8083013e08bc12a809b073a1b0457041598526056457a40c1808e004c00080c1030505661cf859b0dae291ca2a8660821b4aa43c380ac805b006c04b83a1037a042401a80f501ee043408a8161004e0e840168013030e4de40e882b90532427a016c047004e0e84284802d0ece285c14c909f276a429a016c0470742142400f802d142e0a640d38fe6822b0e8404280e30aae12c201ac097074206f41498af5006a506406f80cd021b0734158403582de00d2084c097074206f4078829315ea04142658c51096200d66eb8084803700d401f810900360e847b58f6d1eea05647b94109803600d45f08047021a0e8401a91cf0ff2042407881bd000e0a648eb8dbf07c609bc1e28db1019e4cf40138469020a0bd42478172821b0e7c08a4109821a006c7b9804707420e7c0848f14821b043401040f98b3607f407c4165873e4ca4716414d87420e7c2cd94df091a14ac296806728de18ea079c3a1037a001c07880f3020a05346249415059600e405181e0829b0e840de800728322d1401c80cf01463782082d2a923562d5a079c0f1073e38c499e857d099613440078460806b0e840de839f0b3600d41bf838107060ab4079828d255249cc25483610cc219cc0f08e3081e70e840de803507020e0c07981e1073e166c082863d239a38c41004105874206f401a838107060784156839f0b36001c2348e671c62123420186c30bae50243728665091e0412079c035055a166c339944529a203cc33186b50c2e15ca01ac00702ca05a401a81e904060e7201ac16902ca00fc1d0839f000e05341ce832d065e0cc40ff8067006a1ada0a6c03f0b36001c15380f503e2064c16880df0d6a05d4577813b0346019c0a685250239068e0f5826f034507a615380f503d1080e3629444806b14ac6a3848d0dc215f401a86ee83ff03c407041e983e20b720b4c1e902d207fc100c201166d0436023810c8403011c0688021021b069c08641ff874206f41cf800701e236c4007863700461764153808d26e600f20fec59b0c7a0cc431c4169807e05a20f4c165073e166c0038207073a0a9c07a81f10cc61ad406d84a902ea07d4716416991b607a2082c04707424984082416587222c0c0518391071607f401f800700c6017c299816902ca07740ff803a82d30e842cd80070afa03dc254802b0cea1404230863d10aa0a320b2c0070146018c1f7803f073e224c01c803b01e205a458581650236137c02391a483ff0e7c13280630c32224a0fec39f000e07f4051825104a6095c01b803b00c603dca58889283fb0e840de823083f30e7c00380a304a200ec0fbc89300c507d61c883a1073e166c1688aff1b6218ec2968d4683e30e7c16c82db0cfa19ec71641ef85b20b6c14941ed86a20cec18341e9874214241858641146d079e18583a10a1213ac51b81d104f507964f98985031e26aa0f1c0f104a9075e04b883c83a7074c0eac2cd05960a4a0e9c34f000e380c1ce83271ac5074602393b4839b0d5c1ac8082838f0e8411c8d671385068e0d180208387485c8598e1b032106fe86890d9079643820c2cfb5216a42cc85d8185217906f636e80168377011c9dc41b5808e49e20d9c0470e7d02be26f80ae8363011c7a681b11eae000c23480911e9e00349518f4a83633d34048824b1e9d06be0238590815f02f4057418588da06120d5c047104906a602385988347011c8f6403f809600fa0cbc2f52af105ee0bd90b483270b2427a40f38c3a19cca68944529661ad433183db0ae50116022906c808f064c02380f30096004c2e690768327007c02340f381e6011e02380ef8dba0022023c5cd008d026636b80ee808f064c00690b30636065c85b8753008e3b5c1fa83ab0f921fe464e90092a7e3d1c0b090b5001a42cc1d587c90ff247a48f3952f09be123c85e811916ae4c645704047a16a55b40c98197216e026485c81a3078a001c04b80392a9e136c0df80690636178408383bf008e04ca0d1c09921720c6c00690b30ea655340838c292011041e04b816125da041c18b8417033b026c7274099863600348598753079600747a3809726aa1f1c3e487cf0ff23274804932725da08bc2038099078603d4aba4197874221d418d41938b9a171485d4191802e41820c3c01f03071a1c0bd41338b4618340a78aaf1bba22b2062c13309d203120c0c04b211e004c8a5417b809641dc009911082f30eec2e580d082d30e2c12c8d3282cf0034860415f8b321f2c13c412f8006437a068c16702d2007c0af8013226a20bca9b80b70e221dac3848fd3080e0fbc1fa8ef101a204bc897801b02f23daa068d13101a2) (q (ReplayFast.packedGroup 6 0x6c1d081bd073e166c0038e7500c2016c2bd857f25c615442ae8dd701c62d5c2fe865f055a123404080a3073a1adc2cd865f0742010c352863f0616193417f8095946e256c081892281030e840de8d11282a071202dc007083a11842c38443087a016a030c007095e083420e8587088610f401c805b80c231c41ea4023870201141c483050052003c00d83a1037a001c07a80550c860a9c0f880230a12193455f89cd146e285c47684c7067a049202acdd7006a507c23040458052003c02280a50146025c5a1841d0c56154402d80f51bad011601493270052003c0038055026a011403092e31bc50156014800f074201541c0838301020d5436f8142810317f4220841d25c618ac2a8805b80b6038a02ace750052003c1d0839f000e020402a809500c204eca6f809d087e228c657871c813b0e3c01d4095887a100c2e985c10bf9015673a805f00c604ec21e92f30b8210742fe92e300aa046a040ce750052003c0038b0300c6017c58581390aba204c1ce40558b361aa45c04045826a001cac18551008a029495d404580c2020c9794029880e003c1d081bd000e17dc024804500aa01a404b8419045e02041b59583005215a436a4081801e178400d80070082009c040955b042a0c12040c3a1037a020485b90c505ea226c2858a3a8103011c275829f2301015600383a1037a0124022810b0462028c73a8021000e0e840de8049008a003c2fc801b0b3608c4209825303f206b402f803700760f6c18a8e07017e1ab4012404986ba2d0c040855f082620a420e4045801e012405280a3012e011420e4049801e0e840de839f00aa02542bd857d0832154424680211cb2047c1a883070462104c1c88253051a1d4c0244095874206f41cf8007013a39d4927841d007600e42c382d704a604ac071848d03c20254a0f409d80aa003c2fc83a1082e089c117809d062e02f40a380c901820e72064c59b02ed030607f81d501b502f608f811b03a620dc07f80da813b16140ce4055801e17dc0038055080601845a985d680ab003c00383a1037a09540228055045e17dc18b924124fa027402f8b530bb102762cd85d528b62c0a02ace59083a161c21e814b00c101162fb83a1037a1064335948701c5003e1d081bd000e003c02a82391b0e025c05d8081008a490412a843d0466106c0e68d9e808b015411c800f017602041cf83a1037a041c04b8d8700360114003809d00be32e409c841b051a15f42a8848d023e07b441b875304a6012204ec05504720e840de800f017602040838b0306a2047c15d809c817708e404b8d870106157c20d843d264e490202ac01b074206f4007806500aa06c2032c3a1037a001c04b80652329003e078800e815708e402ac23500ba270c00e802b883e436a007c01b074206f400380c1001e028c04b81b1005600f40db81e10b46015402ec40d0822436a02ac021006608e40d880ab1496238c02a8431074a29fc02e89e9057e0074394405d81560104063863701f50156534805515c60322019c235047206c41cf83e70176270a015c00f012e006c1d081bd0362008405180a500560304055839f000e01041e2803307be168c05e805d07de015406480cb04de11a407086350c6e0e742dd83390c06033c0758d77048a043447a8ad5125e05f416186f9063e1eea086c3211ae624ac09388c081f7245c6b98a9081d705540d840cf847206c4010839f1342386c05d40bd83d6014c06480cb04de11a4075405d801e025c019823900360e840de81b10042001c4068067004e017400185090616193451b8a87032e500202ec3a1037a031ca8d802587420432007c02b01820e840de839f000e00e401b800f03c2224c9b0400f8182001c01c80371b8e02ac00d83a1037a01042db800f00c2018c09a8b030bae1ae4284805c801f001c01b80390b6e0774060802b1b8e003c23481b7078a006c1d081bd073e01041f786cf01c20e740128db1026a06b40b5826f04b655ac0f5808305be070c01081b10eaa02ea012c0ab074206f4012805d874202f43268abb157e23b4458824f08760b1c1cd400f800e00dc01c80ab00360e840de839f0b36010400780cb019e03ec2db863902b2017435c85090c9a2aec55f88ed153626ac4588249087604420acc3a100825474284864d14e22aec55f88ed153622c4219824f02230b1c25f92d081f709340fb402b81820e840de80070b1a15f420d80fb005600e401b800f09960f740f0942908c103ee00380a3012e03ec26883dd0066003c0659409022103ee1d081bd012e006c003848501f505561f390d3017620ea07dc2350afa16141d0839f001e032c28180550ad219344e68a711536295c1d283e681830e840de8107018246540ea8af51b0e1c1c06f40c1800e030401e803901f60b4424d8db1019204466ed80550bb503061c080c103be0b4416594151b624e7a060c01b074206f40108007006e030414180c91bb60154a8d810d8a1219340f240eb832a4e9a060c2831b61027e003803d07420e7c04f84d10d8d027e2cd863c809327b44bf818f134900b607a839107020e8400380df01b631446248585099a132457f8aee8047166c15381f1183d006e023802301a2006c1d0839f21e243bc8799073002643eca9b815502ba3f0407580268047006c04b802d013e01240608023232a020c2af8d870836) (ReplayFast.packedGroup 6 0xbe014801b0046003ca0f80dd005e103a014c00f00960e840de801b004606c42cd802901c60d5c1ad834f006a08e42fe8441083a154401589cd12b601bc45840358c0200d2014c01b000e16b4a0f800f00960e840de81b10b363a7c258854f005200ac016862b006b01744e188a700de2542015c6ad023e1932014ca8712b601c44584023812e05b40e680e30152045200dc01b012e008c059800f000e07ec028813d033d008e00d8097001e00a40158083017605b4011402b803600a46c38407012e01a4007804b074206f41cf80070082082c024802b039a0d7c1a880e324e6164c3838427087a11049e892411946076c08092df03d6137c01a803700720f2c29d90b2807314ec85a40378a7642e201aca5b113e29945138949049e15341ca402b801e0e840de81308053025c0079195010a01941ae8023826e014200dc00f00960e840de81b10036008c11c823500ba071c4e1802b1caa42fc10d90ec8047003c01180fd0b360ab437286650c0217f4315810e8047006c007804b074206f40d8859b1cb200b4028835f06ba0ab433284af0046047c030864d150e256c03888b105d6103a011c3a10a12140409d81168037166c01486d7004600b400d86ac804700a436b800f00460acc3008b5115c21074195862b131e0142014c00f074206f4014402d801e0e840de8e5900f9006e00783a1037a006c01480231cb20d740284029809602ac0d8401b874206f4007804b0362006c0118239004b01744a880751385008e36b82b30c02154420e401b874206f4007839f046a396402882ad24e6056a007c3a1037a166c00d800f004600a40168069004a18042fd82570462521c1ae83510cca02a425780350d5a0c4c293860f0b2900d61d0803507e2142201ac3a1023e1934543807712b50096014800f0dca00dc05180070dc6009407a839d014a00d436b802d00d2008c00d83a1037a03c407b8595028a00e401d811d27fe193454389cd00f2256a01dc1450b360c9c192832b0372019a01cc59b0a4a1eac293803b0c7d00960148025054e00a40078025000e07c401c8023006a17fc2cd86630c1a0592012c0370146003c01486e5073a0384014800f0dca00dc051839d000e00e401e80a50dc60e7c012803b0d9e1adc1be81fc804b00a400786e5006e028c1ce8007007200f401180350bfe1b8c36b802d00d2008400d83a1037a00940218b0300cd010e2cd85cf0d9e18fa012c1391bb6009201cc00f004600d42ff860d007100eea3793da8073003c01180350bfe00a4372802d00d20e840de859b011a0b2c16c866301b607d49ff4037801e008c01a85ff00520e840de839f0b36001c01d844b008600e401b83df06fa023426582cb0cc500ee0078023006a17fc1d081bd000e50ec04e803b0c1a0782021c00f004600d42ff839f0896136430683de806b003c01486e30dca00b403483a1037a001c118825304a2010c051803b00be018c26c84451d4900b60148023001e006c1d081bd008206c404b919525da00d436b802d0a1219344584035801e008c8ca8227012e02141d081bd000e17ec01a81d501a60a4c01c81e0806b003c01185fb012e021401483a1037a166c00386650cc203540f78d11011a0a4a016c5e107421b5c2fa85090c9a02f2014c00f004600a48ca822f044e025c0038109006a03dc07a839d005a17ec040814d03f900b6014800f004646541178227006a03d41ce885301ee025c042810902de4bb4003869b005a16540a2947f2ab6358a016c22f044e0e7435e885307420e7c2cd8587088a140c24693d11766070431f4029874200a40168361008b0d6c02a80e301ee3a7a016c02d0052025405a8023001e0e840de8007046217fc02280a5012500b60148095016a0e840de81e1059600b2022c023001e00a404a80b5074206f40038231013615f443780f7008a0e7c01e837d1d261a8404f409b87420e7c74f809b07be033407a803c816b008c00780b50c2217fa05ac04304a603dc0fc4095808a00a4011800f074206f4003809507060e4405181dd0c2a1d24158803b0bfe135c1ed825504a23a7c02f80e30276108204ac0290046003c1d081bd012a17fc1af823081370e8474f81bd05620e7407192e327fe1a6c05a8594812b1834007405586c20d6c06d40458052008c00780f101e6010c2ff8615008a0d841ad9272808b03c41d081bd000e011401e83dd1d3e037c5ab82b1059236c49ff4045874206f400381df020a0e7474f813f0cfd00e601c85b5006d010e1d081bd000e0d7c11880a3161100a600d83a1037a008c00786010bf6396412b948704620d74939835d06a20e840de859b0d06038c07b84b10a9e15ec08f86ad004e052c32680948047003c00d83a1037a166c01480450046010c02a81b1283e016c97185510aba038c158834f0d5a193451b801d04f50156022804300aa03dc014800f000e025c20c8417010605b42ca809b017e1bb497f955b279e0c1205fc0450086015407b800f0052025c0788023000e17f4040814d01f10206688868480870114014800f00360e840de859b0082010c03480970832105c04180bf0bfa020425480d501b216541498af50cc216cca0d40bf8bc20e8435486d70a12193445880bd8a162aea040c09701060e7c2cd80070bfa199432f80d31a220df457a4043804601140138029001e)))) (q (q (ReplayFast.packedGroup 5 0x469c9f883bd005501060038ee6807f0e840de40298e0a00a201bc001201d00d600b906680134034000c037001203bc000400981de000c2348037007e002401a8041219202640d990ca808300dc0038ed9001a430419a803f806e015a004c877007e002401b80350396431201fc009006a072c01b8000801300dc0048001001200dc43b90c4806f012c009803710ee4de201bc01f0d72000c01b803f0026012c01a909f013219cca2280ad0112030c06384890ad20d142ca8b670f4e20da01bc03f0026012c321801f006e421414c80d7015a061c10c80a10b12166c16f81610d721d949394037806a1834321845303420034003814f0006547416280e5020a544201ac0ef001a1a1c01a805b0096004c0c081ab232e001c76883f50ea60eaa01ac01f01de003401b90c1218e00d401dc0071db100de077801f000100d61fa80348003001c02b800d0002010401b90b31f3e4b7c00582df007607640dd4037808600da020c03709be1d4c020800d09fe1d4c26f803321a100ee18080a6806f000401b93a31dbd00de02b800d1db600c60018469006d000602b800d00023b6c0188edf039e3b8c0018469036600ec77280991dc100c600e817f03610006000800308d20034021805d21a642cc09181b1006202448684031806206bc247834d1f71017600184690d72015c006805d21a206cc019818b21a90176006808f216606bc7dc4043800611a40214001801a015c83283f5000200d48354001800600042f0801d10ee1dfc04c860d00f641bca8e84990a5602e4099405781de016a027c407009e01b404580730416015a02dc00d219e1a1c0978469000e010c76e4057810e06c202ad0c3008f011c0684053808e057a028c04719290126023812c808b011c99a4043808e0522020c047110d00f6023953a8077011c5e44039808e52da01bc047254500d602393d48067011c8ef4031808e4982017c047239d00b602391868057011c1f44029808e0faa012c0470d31008e02391ba803713a49ae8152801f003c0a8927316ae0a3c035400fa8d20f3c9604007800e0014003800f0282003c07e801b001e012c1d081bd073e0ce401181b1004a058c0b8835d06b20d8401492a900b6180402e81c713862a545068a83030a192c10d90ea805306c41d0941f01aa314430084b3099a01745468a95141a238c3238124804b006c1d08045005e00a4007804b074206f400d802303620e7c003802501c60bac06d92730152066c01884b100ae014c2bd854f02321234015802d0c0200cc02e8a4b14d20e9453f402b87420e7c2cd86ad005628dc54d8a7114ae0e94435402583620dfc0cc86010049) (q (ReplayFast.packedGroup 4 0x7440008026802713a4026877d234e1fec1218bf6801f014c0b340038122000c00b80070026003c01a90b503e6003486783f5257a00b438d918b009d003e04880030052003c8509077008e426c0008018801f0244001802920ee011c84d80070026008417b84e9001a423c07680e7091e3ec45ab800f02c23ffa014c029000e069400940298122000c00b8007002644240bd83e102ad006607480268027024400180171dba3bac768801300c5000e00380191de2012c76e800300523c1417b80608053024400380191de23bfc00180e900023b1a00cc6dd003201540014019806600fc36e80030096433c00c8045006e00a201fc033009600fc0248041009600fc01983f50006039c27482f7296a3eea024c04b00060004074900e807f002c0e4870107ea07ac0da802d078a1c6c8bd40338122012c36e90d880530244001804b00ca4362001c0912212000c87e8019031201248888001203d000e0489109006611a423680031f8a4444145862f2a2e475427481eb1dd604841fa8028806702448848bc7006602bc8884035812200d2002c03f00090196062804080b301640d8406382f23c12030c1c9001606ea02fc00b025101760038ed680b7001c7664057808e4302021c04720c5008e16f80228083003486b804100a6437a015c3f50f96) (ReplayFast.packedGroup 3 0x11a43f1803923721fe443294d3003e5222010c0910026005c83283f500b5007e71a84e90c960092002c0910006003c00f804b000a000c01181a900560172002c00500060244005802080470034007907500961b748594021801e007e00f8190801f000c048818d002e007c0074013803e000a007c00f00260004020801d805e1fe405b8e350782000a007c091001d004e0488013001f003c85b40198062000a009c18d004e0744001400f8006003c04880071dbe014c00690d0801f0634001800f002600740e88059004e001c00681611db600f40288eb909be49cc96f828f0045004e01d800f8006063400780130082))) (q (ReplayFast.packedGroup 2 0x4fc49b183c5037e02c48714011800200140258013002a0f84a9b8eb9002204a47db4015800a0244025805f2189004e00e80050122012c00a8129218900060488005002e010c0488017002641940008091002e01ec7fb802f00fe000c0188040800302440028013002e000483882f700f613a4010801b02a6) (q (ReplayFast.packedGroup 1 0xc002804b00160024002804b000e015a004c1132181001e00282f705ea002486b400380020044025804100320244025800303521f2c0038edf07ea) (ReplayFast.packedGroup 0 0x1e003400086dd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39182 : (runProg 6 (evenMask 217) (s39182,get4 s39182 0) p39182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h68 h69 h73 h75 h85 h89 h99 h101 h115 h117 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s39182 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7404,(R u65 Z22 65)⟩,⟨Z1138,Z4470,Z1138,Z1138⟩,⟨(R u118 Z1969 118),Z5136,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6347,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z346,Z3885,(R Z7511 u85 85),Z346⟩,⟨(R u122 Z1348 122),Z4626,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 Z2172 122),Z5293,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3093 122),Z6543,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z618,Z4134,(R Z7646 u85 85),Z618⟩,⟨Z1502,Z4773,Z1502,Z1502⟩,⟨(R Z2342 u101 101),Z5656,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7003 u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4290,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5004,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),Z5871,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,(R Z7138 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z3763,(R Z7427 u85 85),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨Z1174,Z4510,Z1174,Z1174⟩,⟨(R Z2027 u101 101),Z5163,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6388,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z389,Z4014,(R Z7538 u99 99),Z389⟩,⟨(R Z1385 u11 11),Z4666,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2212 u11 11),Z5370,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3141,Z6672,Z3141,Z3141⟩⟩,⟨⟨Z671,Z4170,(R (R Z7688 u89 89) u99 99),Z671⟩,⟨(R u32 Z1534 32),Z4906,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),Z5723,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,Z7069,Z3392,Z3392⟩⟩,⟨⟨Z936,Z4340,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5040,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z6080,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3569,Z7192,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z247,Z3828,Z7452,Z247⟩,⟨(R u32 Z1209 32),Z4548,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z5198,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R (R Z6449 u85 85) u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z498,Z4052,(R Z7578 u89 89),Z498⟩,⟨(R u32 Z1426 32),Z4702,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),Z5535,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3194,Z6933,Z3194,Z3194⟩⟩,⟨⟨Z715,Z4202,(R Z7732 u89 89),Z715⟩,⟨(R u32 Z1576 32),Z4923,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z5765,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,Z7089,Z3445,Z3445⟩⟩,⟨⟨Z1004,Z4390,Z1004,Z1004⟩,⟨(R u3 Z1783 3),Z5063,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2679 u115 115),Z6148,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3619,(R (R Z7227 u85 85) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3868,(R Z7489 u85 85),(R Z295 u69 69)⟩,⟨(R u96 Z1245 96),Z4584,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2131 u73 73),Z5239,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3047 u115 115),(R Z6490 u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4090,Z7612,(R u75 (R Z563 u67 67) 75)⟩,⟨Z1471,Z4735,Z1471,Z1471⟩,⟨(R u37 Z2303 37),Z5616,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3253,Z6965,Z3253,Z3253⟩⟩,⟨⟨(R u75 Z761 75),Z4246,(R Z7783 u99 99),(R u75 Z761 75)⟩,⟨(R u96 Z1608 96),Z4968,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),Z5816,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R Z7112 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1037,Z4432,Z1037,Z1037⟩,⟨(R u37 Z1873 37),Z5107,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2787,(R Z6302 u85 85),Z2787,Z2787⟩,⟨Z3665,(R Z7258 u99 99),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R Z7411 u85 85),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1142 u85 85),Z4480,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1978 37),Z5143,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2865,(R Z6353 u85 85),Z2865,Z2865⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3978,(R Z7518 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u122 Z1352 122),Z4634,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u122 Z2181 122),Z5304,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3108,(R Z6574 u99 99),Z3108,Z3108⟩⟩,⟨⟨Z634,Z4146,(R (R Z7653 u85 85) u99 99),Z634⟩,⟨(R Z1516 u85 85),Z4777,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2346 u101 101),Z5691,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3328,Z7018,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4302,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1648 96),Z5014,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),Z6041,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,(R Z7144 u99 99),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3769,(R Z7433 u85 85),(R u68 Z181 68)⟩,⟨Z1191,Z4518,Z1191,Z1191⟩,⟨(R u48 Z2032 48),Z5173,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 Z2973 122),(R Z6403 u85 85),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z403,Z4022,Z7551,Z403⟩,⟨(R u75 Z1403 75),Z4674,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2225 75),Z5376,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3155 u117 117),Z6887,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z679,Z4178,(R Z7695 u89 89),Z679⟩,⟨(R u96 Z1548 96),Z4910,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),Z5733,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R Z7073 u99 99),Z3397,Z3397⟩⟩,⟨⟨(R u3 Z953 3),Z4350,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5046,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2647,Z6111,Z2647,Z2647⟩,⟨Z3578,Z7200,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z267,Z3832,(R Z7459 u99 99),Z267⟩,⟨(R u32 Z1216 32),Z4558,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z5211,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z6456 u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z506 u73 73),Z4062,(R Z7584 u89 89),(R Z506 u73 73)⟩,⟨(R u96 Z1440 96),Z4710,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z5548,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z6940,Z3211,Z3211⟩⟩,⟨⟨Z719,Z4216,(R Z7739 u99 99),Z719⟩,⟨(R u32 Z1580 32),Z4928,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z5775,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R Z7096 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1018 68),Z4398,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1820,Z5068,Z1820,Z1820⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z6185 u85 85),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3637,(R Z7232 u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z300,Z3873,Z7494,Z300⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4592,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z5247,Z2136,Z2136⟩,⟨(R Z3073 u58 58),(R (R Z6497 u89 89) u99 99),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4100,Z7621,(R (R Z587 u4 4) u11 11)⟩,⟨Z1477,Z4740,Z1477,Z1477⟩,⟨(R u37 Z2312 37),Z5623,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3258,(R (R Z6971 u85 85) u89 89),Z3258,Z3258⟩⟩,⟨⟨Z765,Z4258,Z7828,Z765⟩,⟨(R u32 Z1629 32),Z4980,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2460 48),Z5832,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3495,(R Z7118 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4440,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z5117,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z2796,(R Z6308 u89 89),Z2796,Z2796⟩,⟨Z3672,(R Z7264 u99 99),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3733,Z7416,(R u65 Z67 65)⟩,⟨Z1152,Z4488,Z1152,Z1152⟩,⟨(R u37 Z1993 37),Z5147,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R u118 Z2870 118),(R Z6359 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z377,Z3990,Z7524,Z377⟩,⟨Z1362,Z4644,Z1362,Z1362⟩,⟨Z2191,Z5312,Z2191,Z2191⟩,⟨Z3125,(R Z6596 u99 99),Z3125,Z3125⟩⟩,⟨⟨Z648,Z4154,(R (R Z7659 u85 85) u99 99),Z648⟩,⟨(R u32 Z1520 32),Z4818,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),Z5707,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7040,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4318,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5020,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z6054 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3553,Z7159,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3793,(R Z7438 u89 89),(R u68 Z185 68)⟩,⟨(R Z1195 u85 85),Z4528,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2041 48),Z5183,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2984 122),(R Z6407 u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z475,Z4032,(R (R Z7567 u85 85) u89 89),Z475⟩,⟨(R Z1408 u89 89),Z4682,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2236 u99 99),Z5404,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6895,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z695,Z4186,(R (R Z7701 u89 89) u99 99),Z695⟩,⟨(R u96 Z1558 96),Z4914,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),Z5743,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,Z7080,Z3417,Z3417⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4366,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1759 u114 114),Z5055,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2671,Z6120,Z2671,Z2671⟩,⟨Z3595,(R Z7206 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3858,Z7472,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z4566,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,Z5215,Z2079,Z2079⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6465 u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z510 u73 73),Z4070,Z7590,(R Z510 u73 73)⟩,⟨(R u96 Z1450 96),Z4720,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z5597,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R Z6950 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z724,Z4224,Z7753,Z724⟩,⟨(R u96 Z1600 96),Z4932,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z5781,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,Z7101,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1023 68),Z4410,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1844 u4 4),Z5072,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u118 Z2775 118),(R Z6199 u99 99),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3649,(R Z7238 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z309,Z3877,Z7500,Z309⟩,⟨Z1309,Z4604,Z1309,Z1309⟩,⟨Z2158,Z5263,Z2158,Z2158⟩,⟨(R Z3078 u58 58),(R Z6517 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4110,(R (R (R Z7634 u85 85) u89 89) u99 99),(R u75 (R u68 Z593 68) 75)⟩,⟨Z1481,Z4749,Z1481,Z1481⟩,⟨Z2318,Z5636,Z2318,Z2318⟩,⟨Z3262,(R (R Z6983 u89 89) u99 99),Z3262,Z3262⟩⟩,⟨⟨(R u75 Z769 75),Z4272,Z7851,(R u75 Z769 75)⟩,⟨(R u32 Z1633 32),Z4985,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2465 48),Z5857,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,(R Z7124 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1100,Z4450,Z1100,Z1100⟩,⟨(R u37 Z1925 37),Z5122,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R Z2813 u51 51),(R Z6315 u99 99),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3684,Z7288,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3759,Z7422,(R u65 Z71 65)⟩,⟨Z1161,Z4498,Z1161,Z1161⟩,⟨Z2023,Z5156,Z2023,Z2023⟩,⟨(R u118 Z2879 118),(R Z6367 u99 99),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z382,Z4006,Z7530,Z382⟩,⟨Z1375,Z4654,Z1375,Z1375⟩,⟨Z2203,Z5362,Z2203,Z2203⟩,⟨(R Z3131 u57 57),Z6652,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4162,(R Z7676 u85 85),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z4900,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),Z5715,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,Z7046,Z3372,Z3372⟩⟩,⟨⟨Z930,Z4330,Z930,Z930⟩,⟨(R u96 Z1656 96),Z5028,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6065 u99 99),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3560,Z7172,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3823,(R Z7444 u99 99),(R u68 (R Z189 u67 67) 68)⟩,⟨(R Z1200 u85 85),Z4538,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2048 48),Z5189,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z6416 u99 99),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨(R Z482 u9 9),Z4044,(R Z7572 u85 85),(R Z482 u9 9)⟩,⟨(R u32 Z1419 32),Z4694,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),Z5414,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u122 (R u118 Z3189 118) 122),Z6904,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨Z705,Z4194,(R Z7717 u89 89),Z705⟩,⟨Z1572,Z4919,Z1572,Z1572⟩,⟨Z2401,Z5748,Z2401,Z2401⟩,⟨Z3433,(R Z7084 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z990,Z4382,Z990,Z990⟩,⟨(R Z1763 u114 114),Z5059,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6130,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3615,Z7217,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z290,Z3862,Z7478,Z290⟩,⟨(R u96 Z1238 96),Z4574,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5230,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R Z6480 u85 85),Z3032,Z3032⟩⟩,⟨⟨(R u75 Z557 75),Z4082,(R Z7598 u99 99),(R u75 Z557 75)⟩,⟨(R u96 Z1457 96),Z4730,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z5610,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3249,(R Z6960 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R Z746 u11 11),Z4234,(R Z7776 u99 99),(R Z746 u11 11)⟩,⟨(R u96 Z1604 96),Z4957,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),Z5795,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,(R (R Z7107 u85 85) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R u68 Z1029 68),Z4422,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1860 68),Z5093,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6230,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3658,(R Z7246 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z320,Z3881,(R Z7505 u85 85),Z320⟩,⟨Z1321,Z4616,Z1321,Z1321⟩,⟨(R u122 Z2165 122),Z5267,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3086,(R Z6532 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u75 Z601 75),Z4122,(R (R Z7641 u85 85) u89 89),(R u75 Z601 75)⟩,⟨Z1485,Z4768,Z1485,Z1485⟩,⟨Z2333,Z5642,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6991 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4280,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),Z4995,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),Z5866,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,Z7130,Z3521,Z3521⟩⟩,⟨⟨(R Z1121 u54 54),Z4462,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1950 u54 54),Z5128,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2833,Z6324,Z2833,Z2833⟩,⟨Z3703,(R Z7399 u85 85),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z7407,(R u65 Z23 65)⟩,⟨(R u118 Z1139 118),Z4474,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1970 118),Z5137,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2840,Z6348,Z2840,Z2840⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3886,(R Z7512 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R u122 Z1349 122),Z4628,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u122 Z2176 122),Z5296,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3094 122),Z6556,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z621,Z4138,(R Z7648 u85 85),Z621⟩,⟨Z1508,Z4774,Z1508,Z1508⟩,⟨(R Z2343 u101 101),Z5658,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7005 u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4294,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5005,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z5872,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R Z7139 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3764,(R Z7428 u85 85),(R u68 Z178 68)⟩,⟨Z1180,Z4512,Z1180,Z1180⟩,⟨(R Z2028 u99 99),Z5164,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u113 Z2930 113),Z6397,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u68 Z391 68),Z4016,Z7546,(R u68 Z391 68)⟩,⟨(R u75 Z1394 75),Z4668,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2214 u11 11),Z5371,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3147,Z6696,Z3147,Z3147⟩⟩,⟨⟨Z676,Z4172,(R Z7690 u89 89),Z676⟩,⟨(R u32 Z1535 32),Z4907,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),Z5725,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R Z7070 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z941,Z4342,Z941,Z941⟩,⟨Z1712,Z5041,Z1712,Z1712⟩,⟨Z2628,Z6088,Z2628,Z2628⟩,⟨Z3572,(R Z7193 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z261,Z3829,(R Z7454 u99 99),Z261⟩,⟨(R u32 Z1210 32),Z4550,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z5200,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R (R Z6450 u85 85) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z501,Z4054,(R (R Z7579 u89 89) u99 99),Z501⟩,⟨(R u32 Z1430 32),Z4704,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z5537,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 (R u118 Z3201 118) 122),(R Z6934 u85 85),(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨Z716,Z4210,(R Z7734 u99 99),Z716⟩,⟨(R u32 Z1577 32),Z4924,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),Z5767,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,Z7091,Z3446,Z3446⟩⟩,⟨⟨(R Z1010 u4 4),Z4392,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5064,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2692 49),Z6155,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3620,(R Z7228 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3869,(R Z7490 u89 89),(R Z296 u69 69)⟩,⟨(R u96 Z1247 96),Z4586,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2133 u73 73),Z5240,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3049 u115 115),(R Z6491 u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4092,Z7614,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1472,Z4736,Z1472,Z1472⟩,⟨(R u37 Z2304 37),Z5618,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3254,Z6967,Z3254,Z3254⟩⟩,⟨⟨(R u75 Z762 75),Z4248,(R Z7785 u99 99),(R u75 Z762 75)⟩,⟨Z1624,Z4969,Z1624,Z1624⟩,⟨Z2453,Z5823,Z2453,Z2453⟩,⟨Z3489,(R Z7114 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z1044,Z4434,Z1044,Z1044⟩,⟨(R u37 Z1874 37),Z5110,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2790,(R Z6304 u85 85),Z2790,Z2790⟩,⟨Z3666,(R Z7259 u99 99),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,(R Z7412 u89 89),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1148,Z4482,Z1148,Z1148⟩,⟨(R u37 Z1989 37),Z5144,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2866 u54 54),(R Z6354 u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z353,Z3982,(R Z7520 u89 89),Z353⟩,⟨(R u122 Z1353 122),Z4638,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2182 122),Z5305,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3109,(R Z6580 u99 99),Z3109,Z3109⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4148,(R (R Z7654 u85 85) u99 99),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4778,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2347 u101 101),Z5692,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3331,Z7020,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4306,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1649 96),Z5015,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),Z6042,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3540,Z7152,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3771,(R Z7434 u89 89),(R u68 Z182 68)⟩,⟨Z1192,Z4520,Z1192,Z1192⟩,⟨(R u48 Z2035 48),Z5176,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 Z2975 122),(R Z6404 u85 85),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z459,Z4026,Z7556,Z459⟩,⟨Z1404,Z4676,Z1404,Z1404⟩,⟨(R u75 Z2228 75),Z5381,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3156 u117 117),(R Z6890 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z680,Z4180,(R Z7696 u89 89),Z680⟩,⟨(R u96 Z1549 96),Z4911,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),Z5736,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,Z7075,Z3399,Z3399⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4352,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5049,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2648,Z6114,Z2648,Z2648⟩,⟨Z3579,Z7201,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3852,(R Z7460 u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z4560,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z5212,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R (R Z6457 u85 85) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z507 u73 73),Z4064,(R Z7586 u89 89),(R Z507 u73 73)⟩,⟨(R u96 Z1444 96),Z4714,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z5550,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3222,Z6945,Z3222,Z3222⟩⟩,⟨⟨Z720,Z4218,(R Z7740 u99 99),Z720⟩,⟨(R u32 Z1581 32),Z4929,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),Z5776,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7097,Z3452,Z3452⟩⟩,⟨⟨Z1019,Z4402,Z1019,Z1019⟩,⟨Z1821,Z5069,Z1821,Z1821⟩,⟨(R u49 Z2699 49),(R Z6190 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3639,(R Z7234 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3874,Z7495,(R u3 Z305 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4596,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2138,Z5253,Z2138,Z2138⟩,⟨(R Z3074 u58 58),(R (R Z6498 u89 89) u99 99),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R Z588 u11 11),Z4102,Z7628,(R Z588 u11 11)⟩,⟨Z1478,Z4744,Z1478,Z1478⟩,⟨(R u37 Z2313 37),Z5624,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3259,(R (R Z6973 u85 85) u99 99),Z3259,Z3259⟩⟩,⟨⟨Z766,Z4262,Z7829,Z766⟩,⟨(R u32 Z1630 32),Z4981,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2461 48),Z5841,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3496,(R (R Z7119 u89 89) u99 99),Z3496,Z3496⟩⟩,⟨⟨Z1095,Z4442,Z1095,Z1095⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),Z5118,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨Z2797,Z6310,Z2797,Z2797⟩,⟨Z3674,Z7274,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3737,Z7417,(R u65 Z68 65)⟩,⟨Z1154,Z4490,Z1154,Z1154⟩,⟨Z1997,Z5150,Z1997,Z1997⟩,⟨Z2872,Z6361,Z2872,Z2872⟩⟩,⟨⟨(R Z378 u4 4),Z3994,Z7525,(R Z378 u4 4)⟩,⟨Z1364,Z4646,Z1364,Z1364⟩,⟨Z2197,Z5330,Z2197,Z2197⟩,⟨(R Z3126 u57 57),Z6632,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z654,Z4156,(R Z7669 u85 85),Z654⟩,⟨(R u32 Z1521 32),Z4827,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),Z5710,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R Z7041 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4322,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5022,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z6056 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3555,Z7161,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3794,(R Z7440 u89 89),(R u68 Z186 68)⟩,⟨(R Z1196 u85 85),Z4530,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2044 48),Z5184,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2985 122),Z6410,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z478,Z4034,(R Z7568 u85 85),Z478⟩,⟨Z1413,Z4686,Z1413,Z1413⟩,⟨Z2242,Z5405,Z2242,Z2242⟩,⟨(R (R Z3180 u54 54) u58 58),Z6897,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z697,Z4188,(R (R Z7703 u89 89) u99 99),Z697⟩,⟨(R u96 Z1559 96),Z4915,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),Z5744,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,Z7081,Z3418,Z3418⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4370,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1760,Z5056,Z1760,Z1760⟩,⟨Z2672,(R Z6121 u85 85),Z2672,Z2672⟩,⟨Z3596,Z7208,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z287,Z3859,Z7473,Z287⟩,⟨(R u96 Z1232 96),Z4568,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z5216,Z2083,Z2083⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6468 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z544 75),Z4074,Z7593,(R u75 Z544 75)⟩,⟨(R u96 Z1451 96),Z4722,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z5599,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,Z6952,Z3235,Z3235⟩⟩,⟨⟨Z739,Z4226,Z7758,Z739⟩,⟨(R u96 Z1601 96),Z4933,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),Z5782,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩,⟨⟨Z1024,Z4414,Z1024,Z1024⟩,⟨Z1856,Z5083,Z1856,Z1856⟩,⟨(R u118 Z2776 118),(R Z6200 u99 99),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3652,(R (R Z7239 u89 89) u99 99),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z310,Z3878,(R (R Z7501 u85 85) u89 89),Z310⟩,⟨Z1312,Z4606,Z1312,Z1312⟩,⟨(R Z2159 u58 58),Z5264,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3080 122),(R Z6519 u89 89),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u75 Z595 75),Z4114,(R (R Z7636 u85 85) u89 89),(R u75 Z595 75)⟩,⟨Z1482,Z4751,Z1482,Z1482⟩,⟨Z2327,Z5637,Z2327,Z2327⟩,⟨Z3264,(R Z6985 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z770,Z4274,Z770,Z770⟩,⟨(R u32 Z1634 32),Z4986,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2467 48),Z5859,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3515,(R Z7126 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z1101,Z4452,Z1101,Z1101⟩,⟨(R u37 Z1929 37),Z5125,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2821,Z6321,Z2821,Z2821⟩,⟨Z3697,Z7289,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3760,(R (R Z7423 u85 85) u89 89),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1164,Z4502,Z1164,Z1164⟩,⟨(R (R Z2024 u99 99) u101 101),Z5158,(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,⟨Z2891,(R Z6368 u99 99),Z2891,Z2891⟩⟩,⟨⟨Z383,Z4008,(R Z7532 u99 99),Z383⟩,⟨Z1378,Z4656,Z1378,Z1378⟩,⟨Z2206,Z5363,Z2206,Z2206⟩,⟨Z3132,Z6660,Z3132,Z3132⟩⟩,⟨⟨(R Z667 u73 73),Z4164,(R Z7683 u85 85),(R Z667 u73 73)⟩,⟨(R u32 Z1531 32),Z4903,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),Z5716,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,Z7049,Z3375,Z3375⟩⟩,⟨⟨(R Z932 u114 114),Z4332,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u96 Z1657 96),Z5030,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2518 113),(R Z6066 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3561,Z7189,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3824,Z7446,(R u68 (R Z190 u67 67) 68)⟩,⟨Z1201,Z4540,Z1201,Z1201⟩,⟨(R u48 Z2050 48),Z5192,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R Z2994 u114 114) 122),Z6422,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4046,(R Z7574 u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z4696,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),Z5417,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u122 Z3190 122),(R Z6905 u85 85),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z706,Z4196,(R Z7719 u89 89),Z706⟩,⟨(R u32 Z1573 32),Z4920,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z5750,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,Z7085,Z3434,Z3434⟩⟩,⟨⟨Z991,Z4384,Z991,Z991⟩,⟨Z1770,Z5060,Z1770,Z1770⟩,⟨(R (R Z2676 u114 114) u115 115),Z6132,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3616,(R Z7218 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z292,Z3863,Z7484,Z292⟩,⟨(R u96 Z1241 96),Z4576,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5236,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R Z6485 u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4084,(R Z7601 u99 99),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1458 96),Z4732,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z5611,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3250,Z6961,Z3250,Z3250⟩⟩,⟨⟨(R Z747 u11 11),Z4236,(R Z7778 u99 99),(R Z747 u11 11)⟩,⟨(R u96 Z1605 96),Z4958,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),Z5800,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,(R Z7108 u85 85),Z3464,Z3464⟩⟩,⟨⟨(R u68 Z1031 68),Z4426,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1863 68),Z5095,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6293,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3660,(R Z7248 u99 99),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z334,Z3882,(R Z7506 u85 85),Z334⟩,⟨(R Z1329 u58 58),Z4618,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u122 Z2168 122),Z5272,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3087,(R Z6534 u99 99),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z605 68),Z4124,(R (R Z7642 u85 85) u89 89),(R u68 Z605 68)⟩,⟨Z1486,Z4769,Z1486,Z1486⟩,⟨Z2334,Z5646,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6992 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4282,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1639 32),Z5001,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2472 112),Z5867,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3522,Z7133,Z3522,Z3522⟩⟩,⟨⟨Z1133,Z4464,Z1133,Z1133⟩,⟨(R u118 Z1962 118),Z5129,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6342,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3704,(R Z7400 u89 89),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3716,Z7409,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R u118 Z1140 118),Z4476,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1972 u101 101),Z5139,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2862 u54 54),Z6350,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3974,(R (R Z7513 u89 89) u99 99),(R (R Z348 u67 67) u69 69)⟩,⟨Z1350,Z4630,Z1350,Z1350⟩,⟨(R u122 Z2178 122),Z5298,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3103,Z6561,Z3103,Z3103⟩⟩,⟨⟨Z622,Z4140,(R Z7650 u85 85),Z622⟩,⟨(R (R Z1513 u85 85) u89 89),Z4775,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2344,Z5671,Z2344,Z2344⟩,⟨Z3318,(R Z7008 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4296,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5006,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z5879,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,(R Z7141 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3765,(R Z7430 u85 85),(R u68 Z179 68)⟩,⟨Z1181,Z4514,Z1181,Z1181⟩,⟨(R (R Z2029 u99 99) u101 101),Z5167,(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,⟨(R u113 Z2933 113),(R Z6401 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u68 Z392 68),Z4018,Z7548,(R u68 Z392 68)⟩,⟨Z1395,Z4670,Z1395,Z1395⟩,⟨Z2218,Z5372,Z2218,Z2218⟩,⟨(R Z3152 u117 117),Z6700,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z677,Z4174,(R Z7691 u89 89),Z677⟩,⟨(R u96 Z1546 96),Z4908,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),Z5727,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R Z7071 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u3 Z942 3),Z4344,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1723,Z5042,Z1723,Z1723⟩,⟨Z2645,Z6102,Z2645,Z2645⟩,⟨Z3574,Z7195,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z262,Z3830,(R Z7455 u99 99),Z262⟩,⟨(R u32 Z1212 32),Z4554,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),Z5202,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R (R Z6452 u85 85) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z503,Z4056,(R Z7581 u89 89),Z503⟩,⟨(R u32 Z1431 32),Z4706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z5543,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u122 (R u118 Z3202 118) 122),(R Z6935 u89 89),(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨Z717,Z4212,(R Z7735 u99 99),Z717⟩,⟨(R u32 Z1578 32),Z4926,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z5772,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7094,Z3447,Z3447⟩⟩,⟨⟨(R Z1014 u4 4),Z4394,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1818,Z5065,Z1818,Z1818⟩,⟨(R u49 (R u37 Z2693 37) 49),Z6174,(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3632,(R (R Z7229 u85 85) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3870,Z7491,(R Z297 u69 69)⟩,⟨Z1250,Z4588,Z1250,Z1250⟩,⟨(R Z2134 u73 73),Z5241,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3051 u115 115),(R Z6492 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z565,Z4094,Z7617,Z565⟩,⟨Z1473,Z4737,Z1473,Z1473⟩,⟨(R u37 Z2306 37),Z5619,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3255,Z6969,Z3255,Z3255⟩⟩,⟨⟨(R u75 Z763 75),Z4250,(R Z7792 u99 99),(R u75 Z763 75)⟩,⟨(R u32 Z1627 32),Z4970,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2456 48),Z5826,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3491,(R Z7116 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4436,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u37 Z1879 37),Z5115,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2791,(R Z6306 u89 89),Z2791,Z2791⟩,⟨Z3668,(R Z7261 u99 99),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,Z7413,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1149,Z4484,Z1149,Z1149⟩,⟨(R u37 Z1990 37),Z5145,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2867 118),(R Z6357 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z374 u4 4),Z3984,(R Z7521 u89 89),(R Z374 u4 4)⟩,⟨(R Z1354 u89 89),Z4640,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2184,Z5306,Z2184,Z2184⟩,⟨Z3115,(R Z6588 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4150,(R (R Z7656 u85 85) u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4779,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2348,Z5704,Z2348,Z2348⟩,⟨Z3333,Z7021,Z3333,Z3333⟩⟩,⟨⟨Z883,Z4310,Z883,Z883⟩,⟨(R u96 Z1650 96),Z5016,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),Z6050,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3542,Z7154,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3773,(R (R Z7435 u89 89) u99 99),(R u68 Z183 68)⟩,⟨Z1193,Z4522,Z1193,Z1193⟩,⟨(R u48 Z2038 48),Z5177,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2978 122),(R Z6405 u89 89),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z471,Z4028,Z7563,Z471⟩,⟨(R u75 Z1405 75),Z4678,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2231 75),Z5393,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3157 u117 117),(R Z6892 u99 99),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z692,Z4182,(R (R Z7698 u89 89) u99 99),Z692⟩,⟨(R u96 Z1556 96),Z4912,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),Z5737,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3412,Z7076,Z3412,Z3412⟩⟩,⟨⟨Z967,Z4354,Z967,Z967⟩,⟨Z1749,Z5050,Z1749,Z1749⟩,⟨(R (R Z2649 u50 50) u51 51),Z6115,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3589,Z7202,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3854,Z7468,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z4562,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z5213,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6458 u85 85) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z508 u73 73),Z4066,(R Z7587 u89 89),(R Z508 u73 73)⟩,⟨(R u96 Z1445 96),Z4716,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z5581,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,Z6946,Z3228,Z3228⟩⟩,⟨⟨Z721,Z4220,Z7750,Z721⟩,⟨(R u32 Z1582 32),Z4930,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),Z5777,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R Z7098 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u68 Z1021 68),Z4404,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1826,Z5070,Z1826,Z1826⟩,⟨(R u49 (R u37 Z2700 37) 49),Z6195,(R u49 (R u37 Z2700 37) 49),(R u49 (R u37 Z2700 37) 49)⟩,⟨Z3641,(R Z7236 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3875,Z7497,(R u3 Z306 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4598,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z5258,Z2145,Z2145⟩,⟨(R Z3075 u58 58),(R (R Z6499 u89 89) u99 99),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4104,Z7629,(R (R Z590 u4 4) u11 11)⟩,⟨Z1479,Z4745,Z1479,Z1479⟩,⟨Z2314,Z5625,Z2314,Z2314⟩,⟨Z3260,(R Z6975 u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u75 Z767 75),Z4266,Z7832,(R u75 Z767 75)⟩,⟨(R u32 Z1631 32),Z4982,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2462 48),Z5852,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3500,(R Z7121 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1096,Z4444,Z1096,Z1096⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z5120,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨Z2807,(R Z6313 u99 99),Z2807,Z2807⟩,⟨Z3675,Z7276,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3756,Z7419,(R u65 Z69 65)⟩,⟨Z1159,Z4494,Z1159,Z1159⟩,⟨Z2002,Z5151,Z2002,Z2002⟩,⟨Z2873,(R Z6365 u99 99),Z2873,Z2873⟩⟩,⟨⟨(R Z379 u4 4),Z3998,Z7527,(R Z379 u4 4)⟩,⟨Z1371,Z4648,Z1371,Z1371⟩,⟨Z2200,Z5336,Z2200,Z2200⟩,⟨(R Z3127 u57 57),Z6649,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z660,Z4158,(R Z7672 u85 85),Z660⟩,⟨(R u32 Z1522 32),Z4854,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),Z5713,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3340,(R Z7042 u89 89),Z3340,Z3340⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4326,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5024,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z6058 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3557,Z7168,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3820,(R Z7442 u89 89),(R u68 Z187 68)⟩,⟨(R Z1197 u85 85),Z4534,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2045 48),Z5185,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2988 122),Z6412,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4038,(R (R Z7569 u85 85) u99 99),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z4688,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z5410,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3182 u54 54),Z6899,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z702,Z4190,(R (R Z7704 u89 89) u99 99),Z702⟩,⟨(R u96 Z1560 96),Z4916,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),Z5745,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,Z7082,Z3420,Z3420⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4374,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1761 u114 114),Z5057,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2673,(R Z6122 u85 85),Z2673,Z2673⟩,⟨Z3613,(R Z7215 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z288,Z3860,Z7475,Z288⟩,⟨(R u96 Z1235 96),Z4570,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z5217,Z2084,Z2084⟩,⟨Z3029,(R Z6469 u85 85),Z3029,Z3029⟩⟩,⟨⟨(R u75 Z545 75),Z4078,Z7595,(R u75 Z545 75)⟩,⟨(R u96 Z1452 96),Z4724,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z5602,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,Z6958,Z3236,Z3236⟩⟩,⟨⟨Z740,Z4228,Z7765,Z740⟩,⟨(R u96 Z1602 96),Z4936,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),Z5785,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7105,Z3460,Z3460⟩⟩,⟨⟨(R u68 Z1025 68),Z4416,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1857 68),Z5089,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u118 Z2780 118),Z6208,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3654,(R Z7241 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3879,(R Z7502 u85 85),(R u3 Z317 3)⟩,⟨Z1313,Z4610,Z1313,Z1313⟩,⟨(R Z2161 u58 58),Z5265,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u122 Z3081 122),(R Z6529 u89 89),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4116,(R (R Z7637 u85 85) u89 89),(R u75 (R u68 Z599 68) 75)⟩,⟨Z1483,Z4757,Z1483,Z1483⟩,⟨Z2328,Z5638,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6988 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z774,Z4276,Z774,Z774⟩,⟨(R u32 Z1636 32),Z4989,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2468 48),Z5862,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3517,(R Z7127 u89 89),Z3517,Z3517⟩⟩,⟨⟨Z1107,Z4454,Z1107,Z1107⟩,⟨(R u37 Z1931 37),Z5126,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2822,Z6322,Z2822,Z2822⟩,⟨Z3699,Z7292,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3761,(R Z7424 u85 85),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1167,Z4506,Z1167,Z1167⟩,⟨(R (R Z2025 u99 99) u101 101),Z5159,(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6373,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u68 Z385 68),Z4010,(R Z7535 u99 99),(R u68 Z385 68)⟩,⟨(R Z1381 u11 11),Z4658,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2210,Z5368,Z2210,Z2210⟩,⟨Z3134,Z6665,Z3134,Z3134⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4166,(R Z7684 u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z4904,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z5718,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3376,Z7051,Z3376,Z3376⟩⟩,⟨⟨(R Z933 u114 114),Z4336,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u96 Z1658 96),Z5036,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2519 113),(R Z6067 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3564,(R Z7190 u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3826,Z7449,(R u68 (R Z191 u67 67) 68)⟩,⟨(R u32 Z1203 32),Z4542,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),Z5194,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R Z2996 u114 114) 122),Z6428,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4048,(R Z7576 u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z4698,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),Z5455,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u122 Z3191 122),(R Z6908 u99 99),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z707,Z4198,(R Z7721 u89 89),Z707⟩,⟨(R u32 Z1574 32),Z4921,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),Z5751,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,(R Z7086 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z993,Z4386,Z993,Z993⟩,⟨(R u3 Z1772 3),Z5061,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6134 u99 99),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3617,Z7220,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z293,Z3864,Z7485,Z293⟩,⟨(R u96 Z1242 96),Z4578,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z5237,Z2110,Z2110⟩,⟨Z3044,(R Z6488 u85 85),Z3044,Z3044⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4086,(R Z7603 u99 99),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1463,Z4733,Z1463,Z1463⟩,⟨Z2292,Z5612,Z2292,Z2292⟩,⟨Z3251,(R Z6962 u99 99),Z3251,Z3251⟩⟩,⟨⟨Z748,Z4238,(R Z7780 u99 99),Z748⟩,⟨(R u96 Z1606 96),Z4960,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),Z5805,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R (R Z7109 u85 85) u99 99),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z1034 68),Z4428,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u68 Z1864 68),Z5097,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6294,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3661,Z7250,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z335,Z3883,(R Z7508 u85 85),Z335⟩,⟨(R Z1330 u58 58),Z4620,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u122 Z2170 122),Z5280,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3088,(R Z6536 u99 99),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z606 68),Z4126,(R (R Z7643 u85 85) u99 99),(R u68 Z606 68)⟩,⟨Z1489,Z4770,Z1489,Z1489⟩,⟨Z2337,Z5652,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6994,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4286,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5002,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),Z5868,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,Z7135,Z3524,Z3524⟩⟩,⟨⟨(R u118 Z1134 118),Z4466,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1966 118),Z5131,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6345,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3706,Z7401,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,Z7410,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u118 Z1141 118),Z4478,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1977,Z5141,Z1977,Z1977⟩,⟨(R Z2864 u54 54),Z6352,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3976,(R Z7515 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u122 Z1351 122),Z4632,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2179 122),Z5303,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3105,Z6565,Z3105,Z3105⟩⟩,⟨⟨Z628,Z4142,(R Z7651 u85 85),Z628⟩,⟨(R (R Z1514 u85 85) u89 89),Z4776,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2345 u101 101),Z5678,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3322,Z7016,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4298,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5007,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),Z5951,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3534,(R Z7143 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3767,(R Z7432 u85 85),(R u68 Z180 68)⟩,⟨Z1184,Z4516,Z1184,Z1184⟩,⟨Z2030,Z5172,Z2030,Z2030⟩,⟨(R u113 Z2936 113),(R Z6402 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u68 Z398 68),Z4020,Z7550,(R u68 Z398 68)⟩,⟨(R u75 Z1396 75),Z4672,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2219 75),Z5374,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3153 u117 117),Z6710,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z678,Z4176,(R Z7693 u89 89),Z678⟩,⟨(R u96 Z1547 96),Z4909,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),Z5732,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,Z7072,Z3395,Z3395⟩⟩,⟨⟨(R u3 Z944 3),Z4346,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5045,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2646,Z6110,Z2646,Z2646⟩,⟨Z3575,Z7196,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z263,Z3831,(R Z7457 u99 99),Z263⟩,⟨(R u32 Z1215 32),Z4556,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z5203,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R Z6453 u85 85),Z3006,Z3006⟩⟩,⟨⟨Z504,Z4058,(R Z7582 u89 89),Z504⟩,⟨(R u32 Z1432 32),Z4708,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z5547,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3203 122),(R Z6937 u99 99),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z718,Z4214,(R Z7737 u99 99),Z718⟩,⟨(R u32 Z1579 32),Z4927,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z5774,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3449,(R Z7095 u85 85),Z3449,Z3449⟩⟩,⟨⟨(R Z1015 u4 4),Z4396,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1819,Z5066,Z1819,Z1819⟩,⟨(R u49 Z2694 49),Z6177,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3633,(R Z7231 u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3871,(R Z7492 u99 99),(R Z298 u69 69)⟩,⟨Z1255,Z4590,Z1255,Z1255⟩,⟨(R Z2135 u73 73),Z5242,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3052,(R Z6494 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z4098,Z7619,(R (R Z586 u4 4) u11 11)⟩,⟨Z1476,Z4738,Z1476,Z1476⟩,⟨Z2307,Z5620,Z2307,Z2307⟩,⟨Z3256,Z6970,Z3256,Z3256⟩⟩,⟨⟨Z764,Z4254,(R Z7796 u99 99),Z764⟩,⟨(R u32 Z1628 32),Z4972,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),Z5827,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R Z7117 u85 85),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4438,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5116,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2795,(R Z6307 u89 89),Z2795,Z2795⟩,⟨Z3670,(R Z7263 u99 99),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7414 u99 99),(R u65 Z66 65)⟩,⟨Z1151,Z4486,Z1151,Z1151⟩,⟨(R u37 Z1992 37),Z5146,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 Z2869 118),(R Z6358 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z375 u4 4),Z3986,(R Z7522 u99 99),(R Z375 u4 4)⟩,⟨Z1360,Z4642,Z1360,Z1360⟩,⟨Z2189,Z5309,Z2189,Z2189⟩,⟨Z3121,(R Z6595 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z647,Z4152,(R (R Z7658 u85 85) u99 99),Z647⟩,⟨Z1519,Z4782,Z1519,Z1519⟩,⟨(R u48 Z2349 48),Z5706,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7033,Z3335,Z3335⟩⟩,⟨⟨Z894,Z4314,Z894,Z894⟩,⟨(R u96 Z1651 96),Z5019,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z6053 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3543,Z7157,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3774,(R Z7437 u89 89),(R u68 Z184 68)⟩,⟨Z1194,Z4526,Z1194,Z1194⟩,⟨(R u48 Z2039 48),Z5181,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2979 122),(R Z6406 u89 89),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z472,Z4030,Z7566,Z472⟩,⟨(R u75 Z1406 75),Z4680,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2234 75),Z5394,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3158,Z6894,Z3158,Z3158⟩⟩,⟨⟨Z694,Z4184,(R (R Z7699 u89 89) u99 99),Z694⟩,⟨(R u96 Z1557 96),Z4913,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),Z5741,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3415,Z7078,Z3415,Z3415⟩⟩,⟨⟨(R Z984 u115 115),Z4362,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1756,Z5053,Z1756,Z1756⟩,⟨(R (R Z2652 u50 50) u51 51),Z6118,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3591,(R Z7203 u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3855,Z7470,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z4564,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z5214,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6460 u85 85) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z509 u73 73),Z4068,(R Z7588 u99 99),(R Z509 u73 73)⟩,⟨(R u96 Z1446 96),Z4718,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z5591,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3233,(R Z6947 u85 85),Z3233,Z3233⟩⟩,⟨⟨Z723,Z4222,Z7752,Z723⟩,⟨(R u96 Z1599 96),Z4931,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z5778,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7100,Z3455,Z3455⟩⟩,⟨⟨Z1022,Z4406,Z1022,Z1022⟩,⟨(R Z1843 u4 4),Z5071,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u118 Z2774 118),(R Z6197 u99 99),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3644,(R Z7237 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z308,Z3876,Z7499,Z308⟩,⟨Z1307,Z4602,Z1307,Z1307⟩,⟨(R Z2157 u58 58),Z5261,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3077,(R Z6506 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z591 u4 4),Z4106,(R (R Z7633 u85 85) u89 89),(R Z591 u4 4)⟩,⟨Z1480,Z4746,Z1480,Z1480⟩,⟨(R u37 Z2315 37),Z5632,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3261,(R Z6981 u85 85),Z3261,Z3261⟩⟩,⟨⟨(R u75 Z768 75),Z4270,Z7838,(R u75 Z768 75)⟩,⟨(R u32 Z1632 32),Z4984,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2464 48),Z5855,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3509,(R Z7122 u89 89),Z3509,Z3509⟩⟩,⟨⟨Z1098,Z4446,Z1098,Z1098⟩,⟨Z1924,Z5121,Z1924,Z1924⟩,⟨(R Z2810 u51 51),(R Z6314 u99 99),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3677,Z7277,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3758,Z7421,(R u65 Z70 65)⟩,⟨Z1160,Z4496,Z1160,Z1160⟩,⟨Z2013,Z5155,Z2013,Z2013⟩,⟨(R u118 Z2878 118),(R Z6366 u99 99),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u68 Z380 68),Z4002,Z7529,(R u68 Z380 68)⟩,⟨Z1373,Z4650,Z1373,Z1373⟩,⟨Z2201,Z5337,Z2201,Z2201⟩,⟨(R Z3130 u57 57),Z6650,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4160,(R Z7674 u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z4887,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),Z5714,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3343,(R Z7044 u99 99),Z3343,Z3343⟩⟩,⟨⟨Z920,Z4328,Z920,Z920⟩,⟨(R u96 Z1655 96),Z5027,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),Z6061,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3559,Z7169,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3821,(R Z7443 u89 89),(R u68 (R Z188 u67 67) 68)⟩,⟨(R Z1198 u85 85),Z4536,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2047 48),Z5186,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2991 122),(R Z6414 u99 99),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4042,(R Z7571 u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z4690,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),Z5411,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6900,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z703,Z4192,(R Z7714 u89 89),Z703⟩,⟨(R u96 Z1561 96),Z4917,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2399,Z5746,Z2399,Z2399⟩,⟨Z3432,(R Z7083 u85 85),Z3432,Z3432⟩⟩,⟨⟨Z989,Z4378,Z989,Z989⟩,⟨(R Z1762 u114 114),Z5058,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2674,(R Z6126 u89 89),Z2674,Z2674⟩,⟨Z3614,(R Z7216 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z289,Z3861,Z7477,Z289⟩,⟨(R u96 Z1236 96),Z4572,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5222,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3031,(R Z6472 u85 85),Z3031,Z3031⟩⟩,⟨⟨(R u75 Z548 75),Z4080,Z7596,(R u75 Z548 75)⟩,⟨(R u96 Z1456 96),Z4726,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z5603,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3248,(R Z6959 u85 85),Z3248,Z3248⟩⟩,⟨⟨(R Z745 u11 11),Z4230,Z7768,(R Z745 u11 11)⟩,⟨(R u96 Z1603 96),Z4941,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),Z5788,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7106,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z1027 68),Z4418,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1859 68),Z5091,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6212,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3656,(R Z7244 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3880,(R (R Z7503 u85 85) u99 99),(R u3 Z318 3)⟩,⟨Z1315,Z4614,Z1315,Z1315⟩,⟨(R Z2162 u58 58),Z5266,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3082 122),(R Z6530 u89 89),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4118,(R (R Z7639 u85 85) u89 89),(R u75 (R u68 Z600 68) 75)⟩,⟨Z1484,Z4763,Z1484,Z1484⟩,⟨Z2331,Z5641,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6990 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z4278,Z777,Z777⟩,⟨(R u32 Z1637 32),Z4990,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2469 48),Z5864,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3519,(R Z7128 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R Z1119 u54 54),Z4458,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1937,Z5127,Z1937,Z1937⟩,⟨Z2823,Z6323,Z2823,Z2823⟩,⟨Z3701,Z7398,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3762,(R (R Z7425 u85 85) u99 99),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1173,Z4508,Z1173,Z1173⟩,⟨(R (R Z2026 u99 99) u101 101),Z5160,(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6386,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R u68 Z386 68),Z4012,(R Z7537 u99 99),(R u68 Z386 68)⟩,⟨Z1382,Z4662,Z1382,Z1382⟩,⟨(R Z2211 u11 11),Z5369,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3135,Z6668,Z3135,Z3135⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4168,(R Z7687 u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z4905,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),Z5720,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3380,Z7052,Z3380,Z3380⟩⟩,⟨⟨(R Z934 u114 114),Z4338,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5037,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),Z6077,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3566,(R Z7191 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3827,Z7451,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1206 32),Z4546,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),Z5197,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2997 u114 114) 122),Z6436,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z497,Z4050,(R Z7577 u85 85),Z497⟩,⟨(R u32 Z1425 32),Z4700,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),Z5459,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3193 118),Z6910,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z714,Z4200,(R Z7729 u89 89),Z714⟩,⟨(R u32 Z1575 32),Z4922,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z5764,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,Z7088,Z3439,Z3439⟩⟩,⟨⟨Z1002,Z4388,Z1002,Z1002⟩,⟨(R u3 Z1774 3),Z5062,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6136 u99 99),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3618,Z7223,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3866,Z7488,(R Z294 u69 69)⟩,⟨(R u96 Z1244 96),Z4582,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2121,Z5238,Z2121,Z2121⟩,⟨(R Z3046 u115 115),(R Z6489 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4088,(R Z7604 u99 99),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1466,Z4734,Z1466,Z1466⟩,⟨Z2295,Z5615,Z2295,Z2295⟩,⟨Z3252,Z6964,Z3252,Z3252⟩⟩,⟨⟨(R Z749 u11 11),Z4242,(R Z7781 u99 99),(R Z749 u11 11)⟩,⟨(R u96 Z1607 96),Z4961,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),Z5809,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,(R Z7111 u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1035 68),Z4430,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1865 u99 99),Z5100,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6298,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3663,Z7256,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z336,Z3884,(R Z7510 u85 85),Z336⟩,⟨(R Z1333 u58 58),Z4624,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2171,Z5287,Z2171,Z2171⟩,⟨(R u122 Z3092 122),Z6541,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u68 Z611 68),Z4130,(R Z7645 u85 85),(R u68 Z611 68)⟩,⟨Z1490,Z4771,Z1490,Z1490⟩,⟨Z2340,Z5653,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7002 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4288,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5003,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z5870,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3525,Z7136,Z3525,Z3525⟩⟩,⟨⟨(R u118 Z1137 118),Z4468,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1967 118),Z5133,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6346,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3708,(R Z7402 u99 99),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39182 ok39182)
