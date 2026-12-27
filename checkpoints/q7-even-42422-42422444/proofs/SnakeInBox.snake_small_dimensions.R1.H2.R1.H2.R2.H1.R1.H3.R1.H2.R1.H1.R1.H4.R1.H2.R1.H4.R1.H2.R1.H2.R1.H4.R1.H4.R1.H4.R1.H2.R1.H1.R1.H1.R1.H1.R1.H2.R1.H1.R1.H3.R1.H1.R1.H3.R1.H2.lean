import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s27762 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 1324087979945549858) (lf 9150566937645734903848) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 59928820162573) (lf 1157516374034399258) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846315731) (lf 135255500439656) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797121271134789642) (lf 6862900443329807499280) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1564847) (lf 7896125297933001785398) (lf 1564847) (lf 1564847)) (node (lf 48934106587207) (lf 141302814310504) (lf 48934106587207) (lf 48934106587207)) (lf 13946297033705294348346)) (node (node (lf 1243022086335823893) (lf 6198817663272125448220) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622837) (lf 1117004866230616140) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868826) (lf 9396125708) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326223)) (node (node (lf 33537051025429) (lf 9297969747952281223198) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295867593) (lf 725164211797442572) (lf 14295867593) (lf 14295867593)) (node (lf 1876133) (lf 127553416003606) (lf 1876133) (lf 1876133)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128487) (lf 8855355984270085161004) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965263) (lf 1157552658589745188) (lf 7583965263) (lf 7583965263)) (lf 9298276040563618513076)) (node (node (lf 43433863553039) (lf 8043708236831480463376) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 981884782781349942) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068499) (lf 6124958618387998687240) (lf 135804653068499) (lf 135804653068499)) (lf 114852675792886373586534460)) (node (node (lf 118208171548823) (lf 8043555121041219354652) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107757) (lf 1135024762298269782) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 8560036925811680657422) (lf 14832738461) (lf 14832738461)) (lf 3522841)) (node (node (lf 34636696870935) (lf 837756400565698590) (lf 34636696870935) (lf 34636696870935)) (node (lf 179225630408775) (lf 725162012908371982) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361844068098088) (lf 9076545766473557393434) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457357))) (node (node (node (lf 92919001325703) (lf 711652306357305368) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 8043618181331607306286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399313) (lf 1157562554328760358) (lf 14027399313) (lf 14027399313)) (lf 135805189939383)) (node (node (lf 113811198697607) (lf 711652312464211992) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 747672312182259720) (lf 5973385241) (lf 5973385241)) (lf 1056881)) (node (node (lf 84628054252200188107210760) (lf 8043681221830785957916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 141303753916449) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 10066509844) (lf 778333) (lf 778333)) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 9150666011339979096094) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 1157560353694859278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 893035) (lf 11006738468) (lf 893035) (lf 893035)) (lf 3490145))) (node (node (node (lf 7379454317793767399558) (lf 1117004865827602467) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532865973856010252) (lf 819754096684089396) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1089988771796639890) (lf 16778535034) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 136905775456473)) (node (node (lf 82209907429036952849055752) (lf 8043681219631762702360) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 8855419050058031251528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087635) (lf 78074720927756) (lf 6376087635) (lf 6376087635)) (lf 3449251)) (node (node (lf 87421711769747) (lf 1134992876461064220) (lf 87421711769747) (lf 87421711769747)) (node (lf 466993) (lf 9127862280) (lf 466993) (lf 466993)) (node (lf 2105561) (lf 16509747220) (lf 2105561) (lf 2105561)) (lf 3506479)) (node (node (lf 29140078370853) (lf 9297996775047603634216) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107537419) (lf 141303753916436) (lf 6107537419) (lf 6107537419)) (node (lf 15436726446) (lf 9224416963235979001894) (lf 15436726446) (lf 15436726446)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1080956278002286632) (lf 127005875314855) (lf 127005875314855)) (node (lf 120960239378572) (lf 1157540563290570778) (lf 120960239378572) (lf 120960239378572)) (node (lf 66528305913909) (lf 16778215532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112710479126669) (lf 774698309201002512) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719405) (lf 7896134305132256542774) (lf 3288719405) (lf 3288719405)) (node (lf 65427317907539) (lf 1157562558757945448) (lf 65427317907539) (lf 65427317907539)) (lf 138555311407290)) (node (node (lf 1237015) (lf 6715326497336932417564) (lf 1237015) (lf 1237015)) (node (lf 12685107355) (lf 1117005965742243918) (lf 12685107355) (lf 12685107355)) (node (lf 8389369941) (lf 891789699281633292) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 33537050976269) (lf 8043600158137004769310) (lf 33537050976269) (lf 33537050976269)) (node (lf 14295834757) (lf 10805673996) (lf 14295834757) (lf 14295834757)) (node (lf 15638257831) (lf 137449020801046) (lf 15638257831) (lf 15638257831)) (lf 3375433))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678582280) (lf 9150512896649229615148) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436448785) (lf 1157560355171254308) (lf 5436448785) (lf 5436448785)) (lf 9298276040562678857908)) (node (node (lf 43433863667727) (lf 1080943083862753296) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686353) (lf 1116992771602710582) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164759) (lf 675614712372822024) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609606779068)) (node (node (lf 118208171532435) (lf 6862999529118679597084) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107357) (lf 9298276025712291807322) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 115458251046926) (lf 6376087583) (lf 6376087583)) (lf 3375389)) (node (node (lf 52231030431771) (lf 8043699237328807100446) (lf 52231030431771) (lf 52231030431771)) (node (lf 127007486189767) (lf 1157516373229092878) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899561) (lf 10335649818) (lf 136904835899561) (lf 136904835899561)) (lf 3227987))) (node (node (node (lf 110510650499205) (lf 1134990677302861848) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034107016) (lf 9150485876150976970798) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1522266157846528083) (lf 17248600134) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9150697582724241866934)) (node (node (lf 927837190414786694) (lf 8043537104443686584344) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437260579666835849238) (lf 9298239979323086733370) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564384981) (lf 127552476479496) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 972878685320454294) (lf 8043708243428550230044) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341871) (lf 725157614459142152) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 84669643309076) (lf 1056857) (lf 1056857)) (lf 3260711)) (node (node (lf 1318945) (lf 8855211866882985787432) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 141297310679060) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930637) (lf 9224317882944665042980) (lf 68727060930637) (lf 68727060930637)) (lf 3195235))) (node (node (node (lf 106507) (lf 1080981565829988387) (lf 106507) (lf 106507)) (node (lf 12684992677) (lf 8043744285419708792884) (lf 12684992677) (lf 12684992677)) (node (lf 48933972369429) (lf 1157552660871446598) (lf 48933972369429) (lf 48933972369429)) (lf 9445854496202495295672)) (node (node (lf 6493974569610265067656) (lf 8043708241229526974488) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639543) (lf 9298276015816687157320) (lf 8120639543) (lf 8120639543)) (node (lf 6107586587) (lf 6124994649384040972300) (lf 6107586587) (lf 6107586587)) (lf 3383707)) (node (node (lf 120409073885339) (lf 7379454321087469649950) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 1157552656710696968) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 84672461881366) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424567)) (node (node (lf 99517413531813) (lf 8043681228427855724584) (lf 99517413531813) (lf 99517413531813)) (node (lf 7181295627) (lf 747686058896179222) (lf 7181295627) (lf 7181295627)) (node (lf 13577380161132188794928) (lf 127556637229126) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3482023)))) (node (node (node (node (lf 1122437) (lf 3277179) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 9297969755648862617644) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027448519) (lf 1098966830100152346) (lf 14027448519) (lf 14027448519)) (node (lf 1675407238955171892) (lf 1126015363751706706) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 774704907479523460) (lf 8043600150440423374864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583703085) (lf 9150539923744552026166) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 137449758998636) (lf 65426781003799) (lf 65426781003799)) (lf 2072701)) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845856923) (lf 1080980467258097748) (lf 16845856923) (lf 16845856923)) (node (lf 8389369885) (lf 9529622542) (lf 8389369885) (lf 8389369885)) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 7527109338470707314718) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369609349) (lf 1157540562351046668) (lf 15369609349) (lf 15369609349)) (node (lf 16577781959) (lf 6125057707475405668378) (lf 16577781959) (lf 16577781959)) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 684626310546522128) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 8855419034664868462636) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448525) (lf 17248337958) (lf 14027448525) (lf 14027448525)) (lf 66528440148023)) (node (node (lf 9961593105864873598986) (lf 6862891440528599253016) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93091568025198314593222676) (lf 9298077849736501100602) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191327264458147414166) (lf 82472499068936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093889002893577470014)) (node (node (lf 7895918115861830975622) (lf 819740902544556060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091061) (lf 1117024657439916144) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 135249460641806) (lf 6375989279) (lf 6375989279)) (lf 3490077)) (node (node (lf 86440483642843358226989070) (lf 8043735266125826129950) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1035945575865450695) (lf 891801246435426318) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136904835670185) (lf 91270471270436) (lf 136904835670185) (lf 136904835670185)) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 963857187447529502) (lf 92919001391241) (lf 92919001391241)) (node (lf 1425580) (lf 963865986225324078) (lf 1425580) (lf 1425580)) (node (lf 120410953392339) (lf 17248878696) (lf 120410953392339) (lf 120410953392339)) (lf 66528440393833)) (node (node (lf 9346855575561) (lf 7896017195049270280216) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 1135009369135480890) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 137448081276936) (lf 14564368585) (lf 14564368585)) (lf 3252619)) (node (node (lf 32437673631771) (lf 963856090620674076) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 725162012505718792) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 11140382740) (lf 1827025) (lf 1827025)) (lf 3457321)) (node (node (lf 270353) (lf 783718702595293224) (lf 270353) (lf 270353)) (node (lf 15638077641) (lf 2105364) (lf 15638077641) (lf 15638077641)) (node (lf 13429788193594314408012) (lf 127554489745446) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342691))) (node (node (node (lf 1155085) (lf 7600743184681767469072) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7896044233139708969014) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711230484) (lf 1107994370789785670) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 69827377979451)) (node (node (lf 7674638256168252833928) (lf 8855419023669752184856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 963882478899740748) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356819) (lf 90169349013516) (lf 138003676356819) (lf 138003676356819)) (lf 3178765)) (node (node (lf 120409073868947) (lf 8043555122140730982430) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105533) (lf 1125988426656464904) (lf 2105533) (lf 2105533)) (node (lf 1990885) (lf 738672809508896790) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 810742502202318980) (lf 9298077839840896450600) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1486246156383649802) (lf 1157533965952270358) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 16175145137) (lf 137452242026566) (lf 16175145137) (lf 16175145137)) (lf 3277173)))) (node (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 8043618180232095678508) (lf 26940786663461) (lf 26940786663461)) (node (lf 122609439662223) (lf 1157516374705487908) (lf 122609439662223) (lf 122609439662223)) (lf 136905641074869)) (node (node (lf 7527046286980976582788) (lf 9150485859658302554128) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702701) (lf 9150548930943806783542) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415315) (lf 6124949611188743929864) (lf 135804250415315) (lf 135804250415315)) (lf 68727329366109)) (node (node (lf 87421443301523) (lf 711654511487467548) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 9150666042126304673878) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 84671925010446) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 8043618172535514284062) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358554284164) (lf 1107974028415385612) (lf 125358554284164) (lf 125358554284164)) (node (lf 66528037642313) (lf 9224110711864247484442) (lf 66528037642313) (lf 66528037642313)) (lf 3260747))) (node (node (node (lf 1188989886728962057) (lf 927820693310300176) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318121808009) (lf 1116987274044571692) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432137) (lf 1157552658723962918) (lf 14027432137) (lf 14027432137)) (lf 1684415537855774774)) (node (node (lf 113810124972175) (lf 6641539518842936737816) (lf 113810124972175) (lf 113810124972175)) (node (lf 134153036562613) (lf 8043744288718243676218) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901719) (lf 6125057697579801018376) (lf 8120901719) (lf 8120901719)) (lf 2105473)) (node (node (lf 7896026205551422750854) (lf 8855274910680699322396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 141301337702433) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 1044913186124136462) (lf 14967070879) (lf 14967070879)) (lf 3522847)) (node (node (lf 86441664369572614550765582) (lf 8855419026968287068190) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035945575865442438) (lf 88520216379406) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150634525732254580904) (lf 9076545771971115532324) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 918834384642424867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723173) (lf 1135002772065714222) (lf 59927477723173) (lf 59927477723173)) (node (lf 133604958691475) (lf 16375881844) (lf 133604958691475) (lf 133604958691475)) (lf 113643749955258445950812216)) (node (node (lf 82208726765350394861289480) (lf 8043600154838469885976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 855785096552431766) (lf 9150512912042392404040) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564270233) (lf 9076842994153359736840) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 10404224882845128286218) (lf 981870489130188828) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516157) (lf 747686057956655112) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 14093533204) (lf 1810641) (lf 1810641)) (lf 3391789)) (node (node (lf 1319057) (lf 8855256902879259574312) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443769480) (lf 141302814277652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503843503) (lf 137450094542886) (lf 15503843503) (lf 15503843503)) (lf 3178861))) (node (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450159) (lf 8043681236124437119030) (lf 1450159) (lf 1450159)) (node (lf 16443449557) (lf 141301337915474) (lf 16443449557) (lf 16443449557)) (lf 69827243630683)) (node (node (lf 115459056910483) (lf 1080947481909264408) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639129) (lf 9150666036628746534988) (lf 12416639129) (lf 12416639129)) (node (lf 999920078253867162) (lf 9076545758776975998988) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326221)) (node (node (lf 981886983818403986) (lf 6715425577628246376478) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1450145) (lf 88520081440780) (lf 1450145) (lf 1450145)) (node (lf 1908965) (lf 747680008763654166) (lf 1908965) (lf 1908965)) (lf 3522881)) (node (node (lf 1026919682631049348) (lf 8855401018067335692328) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7315529805) (lf 141297311383574) (lf 7315529805) (lf 7315529805)) (node (lf 16846332147) (lf 135254024044626) (lf 16846332147) (lf 16846332147)) (lf 3252619))))) (node (node (node (node (node (lf 17314365450) (lf 3449251) (lf 17314365450) (lf 17314365450)) (node (lf 1324087980348203042) (lf 9298140890235679752232) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12249124504285802504204) (lf 10805788698) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2007157) (lf 137454523727976) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 8043492064049366286352) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433743) (lf 9150503894947532996662) (lf 1433743) (lf 1433743)) (node (lf 48934106587159) (lf 1099005863232700520) (lf 48934106587159) (lf 48934106587159)) (lf 139105067032763)) (node (node (lf 1243039678521868309) (lf 6346391615862070296604) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622825) (lf 1135019264740130892) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 134149814779916) (lf 6241869901) (lf 6241869901)) (lf 3375377)) (node (node (lf 51129237069845) (lf 6863008537417445982238) (lf 51129237069845) (lf 51129237069845)) (node (lf 15369609417) (lf 1157509776025010188) (lf 15369609417) (lf 15369609417)) (node (lf 1908967) (lf 10067214358) (lf 1908967) (lf 1908967)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 9150503889449974857772) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 141298250907684) (lf 5436465169) (lf 5436465169)) (lf 9298276040563618382004)) (node (node (lf 25840603750411) (lf 954842294296150032) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879686289) (lf 9150666024534118629430) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 78074452492296) (lf 122609976631447) (lf 122609976631447)) (lf 139105067245789)) (node (node (lf 118207768879239) (lf 774704906270769180) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107741) (lf 9150666044325327929434) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 747675610717143054) (lf 16980353181) (lf 16980353181)) (lf 3195163)) (node (node (lf 52228882915351) (lf 8043681222930297585694) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167279687) (lf 1157507577135939598) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621361843598065704) (lf 108861986488346) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490125))) (node (node (node (lf 110512261111943) (lf 783709901133471768) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 9297996778346138517550) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948497) (lf 13288128545) (lf 16174948497) (lf 16174948497)) (lf 1117028513516142806)) (node (node (lf 113811198828687) (lf 6641584554839210524696) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772698647) (lf 9298140900131284402234) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901705) (lf 9224119709167897591816) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 84628054252200188107194376) (lf 900805695837372444) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 141304022384673) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 1125982378402168852) (lf 778329) (lf 778329)) (lf 3326245)) (node (node (lf 8191210140627843104918) (lf 1080950780444147742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098593320968) (lf 1125988427059118094) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1007723) (lf 134151425392676) (lf 1007723) (lf 1007723)) (lf 3514795))) (node (node (node (lf 7379454317793767399556) (lf 112158642372643) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90673421238059478307602444) (lf 8043618184630142189620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1089990970819895442) (lf 17249026170) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 136905641238745)) (node (node (lf 79724190736521) (lf 9150503878454858579992) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 9150666034429723279432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909905947) (lf 639588120148426764) (lf 52232909905947) (lf 52232909905947)) (lf 3482023)) (node (node (lf 102815008792731) (lf 6420223629252828135454) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 17248092168) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 16778215444) (lf 1777825) (lf 1777825)) (lf 3391797)) (node (node (lf 1315075283132653602) (lf 837761898123837480) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 7181279243) (lf 141304022384660) (lf 7181279243) (lf 7181279243)) (node (lf 1974385) (lf 1107976775717978150) (lf 1974385) (lf 1974385)) (lf 3408241)))) (node (node (node (node (lf 9798992004) (lf 3187075) (lf 9798992004) (lf 9798992004)) (node (lf 127004935774343) (lf 9298275998224501112872) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695823) (lf 1157552657918656538) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 135256305746036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552868493) (lf 8043564121643404345360) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 8855364996966898057270) (lf 3288719377) (lf 3288719377)) (node (lf 52232641470487) (lf 141303619682412) (lf 52232641470487) (lf 52232641470487)) (lf 138555311210682)) (node (node (lf 30238650343447) (lf 6862900449926877265948) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 1135020364251758670) (lf 16845873339) (lf 16845873339)) (node (lf 6241820701) (lf 9224317869750525509644) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 51131384569877) (lf 9150404802561591132190) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369576581) (lf 17248124940) (lf 15369576581) (lf 15369576581)) (node (lf 2023655) (lf 9224317875248083648534) (lf 2023655) (lf 2023655)) (lf 3424585))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678565896) (lf 927836089694666796) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965257) (lf 1125990077601628196) (lf 7583965257) (lf 7583965257)) (lf 2023543)) (node (node (lf 9961448981879765196810) (lf 1116971880881782800) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1482805) (lf 1135007170112225334) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 693629111150739464) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609204125884)) (node (node (lf 118208171532423) (lf 8043591149838238384156) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091067) (lf 1117012562812010586) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 127552879132686) (lf 8523604055) (lf 8523604055)) (lf 3391773)) (node (node (lf 34636696838159) (lf 9298077834343338311710) (lf 34636696838159) (lf 34636696838159)) (node (lf 113812943986823) (lf 9529729038) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803273) (lf 134150754304026) (lf 136905372803273) (lf 136905372803273)) (lf 3277139))) (node (node (node (lf 92919001325701) (lf 711654505380560924) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550791341) (lf 8043708253324154880046) (lf 12550791341) (lf 12550791341)) (node (lf 185823237144659) (lf 14094180434) (lf 185823237144659) (lf 185823237144659)) (lf 1117028512710705334)) (node (node (lf 927837191354318991) (lf 774702707247513624) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11437512781245968597014) (lf 1080966173606936634) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14564384969) (lf 9127690248) (lf 14564384969) (lf 14564384969)) (lf 3195139)) (node (node (lf 7969822190145161576584) (lf 8043735265026314502172) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 1157503178686709768) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 747687700647411732) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309863)) (node (node (lf 270367) (lf 8043564134837543878696) (lf 270367) (lf 270367)) (node (lf 13490512009) (lf 88521021014036) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 1044925280752042020) (lf 68727060930605) (lf 68727060930605)) (lf 3228003))) (node (node (node (lf 1812062219) (lf 1080983764853276707) (lf 1812062219) (lf 1812062219)) (node (lf 11611185293) (lf 9298239976024551850036) (lf 11611185293) (lf 11611185293)) (node (lf 51132995624981) (lf 108862456561734) (lf 51132995624981) (lf 51132995624981)) (lf 2056315)) (node (node (lf 7674566190327676371080) (lf 8043744270026546003992) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 1117002667207360584) (lf 3825639449) (lf 3825639449)) (node (lf 8255135771) (lf 82472767504396) (lf 8255135771) (lf 8255135771)) (lf 3178761)) (node (node (lf 102815008776339) (lf 7895963155152276619294) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105535) (lf 141296371859464) (lf 2105535) (lf 2105535)) (node (lf 876579) (lf 6125057705276382412822) (lf 876579) (lf 876579)) (lf 3359035)) (node (node (lf 95119098552453) (lf 9298059825442386935848) (lf 95119098552453) (lf 95119098552453)) (node (lf 7181393931) (lf 1157516373765963798) (lf 7181393931) (lf 7181393931)) (node (lf 13577380161131920359472) (lf 13288439878) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506545)))) (node (node (node (node (lf 11074117765) (lf 3309947) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981128999046) (lf 7896026213243641315372) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912858267791) (lf 1157559254988521498) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028053) (lf 9224471030620763357266) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918820095555379332) (lf 9150404794865009737744) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288670225) (lf 954863185017077814) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907479) (lf 141304022384748) (lf 65427317907479) (lf 65427317907479)) (lf 68727732084845)) (node (node (lf 1252047977422454807) (lf 8855148809891132719132) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 1135023662786642004) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853205) (lf 82472901722126) (lf 14832853205) (lf 14832853205)) (lf 3293461)) (node (node (lf 121506572230797) (lf 7600896314765679738910) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554317000) (lf 1157552656979132428) (lf 125358554317000) (lf 125358554317000)) (node (lf 16577781927) (lf 90170288537626) (lf 16577781927) (lf 16577781927)) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 702640709056036880) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 9298140892434703007788) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448521) (lf 1157533967026012198) (lf 14027448521) (lf 14027448521)) (lf 69826975031351)) (node (node (lf 96216999387271) (lf 8043483061248158040088) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 918836587021303866) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 9224047651573859532808) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457138711704186634616894)) (node (node (lf 7896026205551489900690) (lf 7600896313666168111132) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12684992669) (lf 1135039055949430896) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 137448483930126) (lf 8523603999) (lf 8523603999)) (lf 3359007)) (node (node (lf 86441664234464075638292494) (lf 954849990877544478) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 963883583378350214) (lf 945844441963970574) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9150666052579048063176) (lf 7305658340891777351716) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424597))) (node (node (node (lf 110511187435657) (lf 1080956277062172707) (lf 110511187435657) (lf 110511187435657)) (node (lf 1523884) (lf 9150666020136072118318) (lf 1523884) (lf 1523884)) (node (lf 118211795902611) (lf 1319020) (lf 118211795902611) (lf 118211795902611)) (lf 66528305946681)) (node (node (lf 26939175854093) (lf 7379517368183718068248) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 9150503904843137646664) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 891787500258377736) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 50029859676187) (lf 8855419025868775440412) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 1157507576733286408) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 891803990382395412) (lf 2105567) (lf 2105567)) (lf 3506473)) (node (node (lf 1319071) (lf 7822230227550390878248) (lf 1319071) (lf 1319071)) (node (lf 14027399305) (lf 108862456250388) (lf 14027399305) (lf 14027399305)) (node (lf 13429734148749316948012) (lf 11140956198) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3178857))) (node (node (node (lf 15944059559947) (lf 7895891089861657165840) (lf 15944059559947) (lf 15944059559947)) (node (lf 1360121175547961382) (lf 8043618185729653817398) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14564368595) (lf 1157560357452955718) (lf 14564368595) (lf 14564368595)) (lf 68727732002907)) (node (node (lf 10403111059) (lf 9150566928849641881624) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 8855419052257054507084) (lf 8120639513) (lf 8120639513)) (node (lf 122610245066907) (lf 91268860657676) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 837756402579759250) (lf 774706005782396958) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515697) (lf 1157562552315494408) (lf 1515697) (lf 1515697)) (node (lf 1990887) (lf 9076536757075279380502) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 1026919682631073957) (lf 918826691416653864) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1486246157188956170) (lf 1157540563022135318) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16174948529) (lf 127557442535506) (lf 16174948529) (lf 16174948529)) (lf 3309941)))) (node (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 9150485875051465343020) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165199) (lf 11007172644) (lf 13893165199) (lf 13893165199)) (lf 139104664461493)) (node (node (lf 1171471) (lf 9150503874056812068880) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 9298122883533751631926) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 76974940848136) (lf 119311441649815) (lf 119311441649815)) (lf 68727329366077)) (node (node (lf 100615582834835) (lf 6641584557038233780252) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074909) (lf 1080981566769725526) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 90169483231246) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 990895282853224588) (lf 8855274911780210950174) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125358554316932) (lf 1157562552583929868) (lf 125358554316932) (lf 125358554316932)) (node (lf 66528037642281) (lf 91269800181786) (lf 66528037642281) (lf 66528037642281)) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 963849490866135056) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 1135001672554086444) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948557) (lf 141298385125414) (lf 16174948557) (lf 16174948557)) (lf 136905775538391)) (node (node (lf 113811198713999) (lf 6862900447727854010392) (lf 113811198713999) (lf 113811198713999)) (node (lf 134152768102564) (lf 9298122885732774887482) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401625) (lf 90169080578056) (lf 5973401625) (lf 5973401625)) (lf 1056895)) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 141302814277665) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 9076842997451894620174) (lf 14967038159) (lf 14967038159)) (lf 3178789)) (node (node (lf 87421577519247) (lf 9150566932148176764958) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 141296774512654) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 108862657576996) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408225))) (node (node (node (lf 7379382255801213173892) (lf 963882476215304227) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 7896026217641687826484) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 17248977012) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955258445145505848)) (node (node (lf 82209907356971112272592904) (lf 9150404799263056248856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974287311014) (lf 8855401035659521736776) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 1125974681821478920) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 10404368998033204142090) (lf 9150666010240467468316) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516153) (lf 1157516372826439688) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 15570108436) (lf 2105565) (lf 2105565)) (lf 3457325)) (node (node (lf 303139) (lf 9150404808059149271080) (lf 303139) (lf 303139)) (node (lf 6107553869) (lf 17247862804) (lf 6107553869) (lf 6107553869)) (node (lf 16108011726) (lf 891803992932794406) (lf 16108011726) (lf 16108011726)) (lf 3260781))) (node (node (node (lf 42334217707533) (lf 6862891436130552741904) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226791) (lf 8855337975369133785142) (lf 12819226791) (lf 12819226791)) (node (lf 16443482325) (lf 1108000967859552338) (lf 16443482325) (lf 16443482325)) (lf 69827243630651)) (node (node (lf 29139004497941) (lf 9298275989428408090648) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 9298239989218691383372) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 108861046964236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162383)) (node (node (lf 981886983952621714) (lf 6862999530218191224862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105521) (lf 141296639574028) (lf 2105521) (lf 2105521)) (node (lf 15638241445) (lf 9076545764274534137878) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 1368103) (lf 9150548923247225389096) (lf 1368103) (lf 1368103)) (node (lf 5436448781) (lf 1157560354231730198) (lf 5436448781) (lf 5436448781)) (node (lf 16443662547) (lf 137453047332946) (lf 16443662547) (lf 16443662547)) (lf 3277175))))) (node (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 981877086199955496) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432077) (lf 17248239642) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867093) (lf 16375513196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95117487743109) (lf 711647914417700880) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105872015) (lf 9298077847537477845046) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426915254343) (lf 1157559260223012968) (lf 65426915254343) (lf 65426915254343)) (lf 138005018534075)) (node (node (lf 1243039680132481045) (lf 6420178592157042720796) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1531963) (lf 9150666037728258162766) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 135249326424076) (lf 8389369947) (lf 8389369947)) (lf 3408145)) (node (node (lf 33537051025421) (lf 7600878300367170224158) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758963845) (lf 738678858970333196) (lf 13758963845) (lf 13758963845)) (node (lf 16577798375) (lf 134150485868566) (lf 16577798375) (lf 16577798375)) (lf 3293511))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 9298077842039919706156) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448841) (lf 1098968479837356068) (lf 5436448841) (lf 5436448841)) (lf 9150688575524852891828)) (node (node (lf 43432789794827) (lf 9150548910053085855760) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686381) (lf 1080963974583681078) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164807) (lf 8559928836122088685576) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245757)) (node (node (lf 118209782161559) (lf 6862972507520915324956) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 9298239996915272777818) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 9076545759876487626766) (lf 6376087639) (lf 6376087639)) (lf 3244315)) (node (node (lf 34636696870927) (lf 9150485867354883948574) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167328839) (lf 725164211931660302) (lf 179226167328839) (lf 179226167328839)) (node (lf 132506789404873) (lf 115459056353306) (lf 132506789404873) (lf 132506789404873)) (lf 3162451))) (node (node (node (lf 84122371432581) (lf 918817891967852568) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118005452542083208) (lf 837765196658720814) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728595) (lf 13288874054) (lf 1728595) (lf 1728595)) (lf 1117028513516142774)) (node (node (lf 783713206245908614) (lf 6715371531134182948888) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34638307581975) (lf 981886981804605498) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973286937) (lf 108860778528776) (lf 5973286937) (lf 5973286937)) (lf 2105593)) (node (node (lf 828750302635278472) (lf 8043699236229295472668) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341879) (lf 725156514947497992) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 738675003700232212) (lf 778321) (lf 778321)) (lf 3162407)) (node (node (lf 8191210140627843104910) (lf 1134993975972691998) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399367) (lf 1157562552718147598) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930667) (lf 135250937036836) (lf 68727060930667) (lf 68727060930667)) (lf 3539297))) (node (node (node (lf 1006739467) (lf 963883575726948387) (lf 1006739467) (lf 1006739467)) (node (lf 11879686309) (lf 9298077846437966217268) (lf 11879686309) (lf 11879686309)) (node (lf 1089990970954113170) (lf 945864784204152902) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9445854497302812229816)) (node (node (lf 114908697059469) (lf 918817895323631640) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 9298239987019668127816) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 747674506507747340) (lf 6376087579) (lf 6376087579)) (lf 3514795)) (node (node (lf 102814874558611) (lf 6715371534432717832222) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564861) (lf 1157540562082611208) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 1126015363751493652) (lf 2105553) (lf 2105553)) (lf 3424565)) (node (node (lf 1315079681179164706) (lf 7600959370658021179432) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 7181393999) (lf 725164212468531222) (lf 7181393999) (lf 7181393999)) (node (lf 62129722695729) (lf 1125991174495895590) (lf 62129722695729) (lf 62129722695729)) (lf 3441009)))) (node (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 819750800968704134) (lf 1116985075021316136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436465223) (lf 88521021685786) (lf 5436465223) (lf 5436465223)) (node (lf 1675407239156768820) (lf 137455329034356) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 95118293049477) (lf 7379517363785671557136) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703087) (lf 9150512902146787754038) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003847) (lf 135250735710316) (lf 65426781003847) (lf 65426781003847)) (lf 1135045111048782010)) (node (node (lf 47830836387863) (lf 7379409283991684235292) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325083) (lf 963886876946251860) (lf 12819325083) (lf 12819325083)) (node (lf 8389369933) (lf 9076842996352382992396) (lf 8389369933) (lf 8389369933)) (lf 3522833)) (node (node (lf 85837127663781805736280084) (lf 819742002056183838) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369674957) (lf 891801246301208588) (lf 15369674957) (lf 15369674957)) (node (lf 1892551) (lf 1125982378402873366) (lf 1892551) (lf 1892551)) (lf 3457353))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 954857687458938924) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416017) (lf 1157562554194542628) (lf 5436416017) (lf 5436416017)) (lf 69827109511255)) (node (node (lf 9961593097067841052682) (lf 1134986279391297552) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64324987297813) (lf 8043681238323460374586) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 747672307484491784) (lf 135804116066455) (lf 135804116066455)) (lf 69827243728959)) (node (node (lf 118209782210711) (lf 810733703289798684) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 1135026961321525338) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 9530343438) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 52228882882575) (lf 918821193858514974) (lf 52228882882575) (lf 52228882882575)) (node (lf 118210990497927) (lf 10805690382) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803241) (lf 135250265948186) (lf 136905372803241) (lf 136905372803241)) (lf 3293523))) (node (node (node (lf 110511187370117) (lf 85770362970140) (lf 110511187370117) (lf 110511187370117)) (node (lf 12483674284) (lf 8855401021365870575662) (lf 12483674284) (lf 12483674284)) (node (lf 185823505580115) (lf 17248698450) (lf 185823505580115) (lf 185823505580115)) (lf 1112522164304265398)) (node (node (lf 927837191354310790) (lf 8043564126041450856472) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93696104730989123407757334) (lf 9298276008120105762874) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 134149546344456) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 972878685320454280) (lf 954848891365916700) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325111) (lf 88519813005320) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 11006148628) (lf 1827037) (lf 1827037)) (lf 3326247)) (node (node (lf 270365) (lf 8855220874082240544808) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 141298384551956) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 108862791794726) (lf 62129722466349) (lf 62129722466349)) (lf 3260771))) (node (node (node (lf 122891) (lf 1135026961187029027) (lf 122891) (lf 122891)) (node (lf 12684992653) (lf 1080962875072053300) (lf 12684992653) (lf 12684992653)) (node (lf 64327135158293) (lf 141300532609094) (lf 64327135158293) (lf 64327135158293)) (lf 69827377979499)) (node (node (lf 7674638256168252850316) (lf 9150548914451132366872) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 1135017065716875336) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 6125012663782550487052) (lf 138003542139091) (lf 138003542139091)) (lf 3211529)) (node (node (lf 120407194820755) (lf 8043537107742221467678) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548473) (lf 1157559253780561928) (lf 1548473) (lf 1548473)) (node (lf 23757406242) (lf 90170020102166) (lf 23757406242) (lf 23757406242)) (lf 3350935)) (node (node (lf 99517145063557) (lf 900812292907139112) (lf 99517145063557) (lf 99517145063557)) (node (lf 1486246157188972620) (lf 10805755926) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 111225898279994892218925104) (lf 134153707094086) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539313)))) (node (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 9150404810258172526636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448463) (lf 1107974029354909722) (lf 14027448463) (lf 14027448463)) (lf 139104933028021)) (node (node (lf 918828891648401540) (lf 819734305474789392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703081) (lf 8043744286519220420662) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 1157562559563251828) (lf 65426780905495) (lf 65426780905495)) (lf 68727732019293)) (node (node (lf 1252047979033067543) (lf 9150296715071022415900) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 9298140915524447191126) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 9224047654872394416142) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 990879889489084556) (lf 7822257243650597011486) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 116561924391044) (lf 141296640294924) (lf 116561924391044) (lf 116561924391044)) (node (lf 15503777959) (lf 7748371185964799000602) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 711647908310794256) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 9150666019036560490540) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948559) (lf 1157540564095877158) (lf 16174948559) (lf 16174948559)) (lf 1684415537923154006)) (node (node (lf 113809185431687) (lf 702645113209454616) (lf 113809185431687) (lf 113809185431687)) (node (lf 103366442524836) (lf 8043708259921224646714) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061472918) (lf 84671522357256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093889002893577273406)) (node (node (lf 7896026202252887867526) (lf 7822257242551085383708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091053) (lf 1135043453995942008) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 8560181040999756775438) (lf 14967070935) (lf 14967070935)) (lf 3408159)) (node (node (lf 86441664369572614550798358) (lf 8043744273325080887326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035941177416278150) (lf 1157540562485264398) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9150666052579048063144) (lf 8560036937906308562980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539285))) (node (node (node (lf 110512261177481) (lf 918829986595848227) (lf 110512261177481) (lf 110512261177481)) (node (lf 1523886) (lf 1080959576537169966) (lf 1523886) (lf 1523886)) (node (lf 133605361361107) (lf 1056876) (lf 133605361361107) (lf 133605361361107)) (lf 113643749955258445950943320)) (node (node (lf 44531361898509) (lf 7600878297068635340824) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 918844283602698312) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 9224317867551502254088) (lf 14564368537) (lf 14564368537)) (lf 3285391)) (node (node (lf 50031738724379) (lf 9150566931048665137180) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 725164211529007112) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 1044926379994693652) (lf 1826977) (lf 1826977)) (lf 3522857)) (node (node (lf 1319069) (lf 7379517376979811090472) (lf 1319069) (lf 1319069)) (node (lf 14564270217) (lf 141300532297748) (lf 14564270217) (lf 14564270217)) (node (lf 13429788191944845393964) (lf 134151559610406) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3211625))) (node (node (node (lf 24740957888523) (lf 8043465042451602014224) (lf 24740957888523) (lf 24740957888523)) (node (lf 1360121175547961358) (lf 9297996782744185028662) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14832804051) (lf 1157562556476244038) (lf 14832804051) (lf 14832804051)) (lf 68727732002875)) (node (node (lf 14161207443) (lf 981868290106933272) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 9298140910026889052236) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 7305658327697637818380) (lf 138003407855771) (lf 138003407855771)) (lf 3244301)) (node (node (lf 981871590655615122) (lf 6862972508620426952734) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515681) (lf 725157614727577612) (lf 1515681) (lf 1515681)) (node (lf 16242229476) (lf 91269531746326) (lf 16242229476) (lf 16242229476)) (lf 3473729)) (node (node (lf 1026915284316102788) (lf 8855364989270316662824) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1486246157188972554) (lf 1044923634303172630) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1153054011328954544) (lf 14093746258) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342709)))) (node (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 900814491930394668) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972559) (lf 17248321572) (lf 14966972559) (lf 14966972559)) (lf 139104664330421)) (node (node (lf 25840603766799) (lf 9298077826646756917264) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 963870384271835190) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415255) (lf 9224002615577585745928) (lf 135804250415255) (lf 135804250415255)) (lf 114852675792889672658288700)) (node (node (lf 118207768879251) (lf 6862945485923151052828) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107765) (lf 9298276023513268551766) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 91268994875406) (lf 14832803997) (lf 14832803997)) (lf 3473689)) (node (node (lf 1302559) (lf 9150422816960100646942) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 88520215658510) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 8560036932408750424090) (lf 62129453998121) (lf 62129453998121)) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 79173293203472) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 7896026214343152943150) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432081) (lf 1157559255793827878) (lf 14027432081) (lf 14027432081)) (lf 136905775308983)) (node (node (lf 96217938911367) (lf 7895918115857467949080) (lf 96217938911367) (lf 96217938911367)) (node (lf 134153036538020) (lf 963872583295090746) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973385289) (lf 9076536749378697986056) (lf 5973385289) (lf 5973385289)) (lf 1056893)) (node (node (lf 13745439023113) (lf 9297996768450533867548) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341791) (lf 17247862817) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 1125977980356362254) (lf 14967038111) (lf 14967038111)) (lf 3195173)) (node (node (lf 105014031999119) (lf 9298140884738121613342) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874311) (lf 1157559254183215118) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052578913616040) (lf 115459727441956) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440993))) (node (node (node (lf 7379454313395251101828) (lf 981896874993221667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068316686594672459788) (lf 9150404814656219037748) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1089990970954121427) (lf 16510099574) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 113643749955257345633878072)) (node (node (lf 82209907429036952849072140) (lf 819738703521300504) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287310998) (lf 9150548940839411433544) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626206978131) (lf 9076897037348888281096) (lf 67626206978131) (lf 67626206978131)) (lf 3350935)) (node (node (lf 10404369013426366930954) (lf 1080949680932519964) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516145) (lf 9127075848) (lf 516145) (lf 516145)) (node (lf 1810593) (lf 884756) (lf 1810593) (lf 1810593)) (lf 3506477)) (node (node (lf 319523) (lf 819747499614322728) (lf 319523) (lf 319523)) (node (lf 5302231051) (lf 141303619682324) (lf 5302231051) (lf 5302231051)) (node (lf 16108011694) (lf 1044926380263669798) (lf 16108011694) (lf 16108011694)) (lf 3309933))) (node (node (node (lf 42334217805837) (lf 8043483056850111528976) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419407) (lf 9150485880549023481910) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269854716114) (lf 1157560358258262098) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827243499579)) (node (node (lf 46731190542357) (lf 1116976278928293912) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 1080976069211586636) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051418) (lf 115458116829196) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3211535)) (node (node (lf 1286173) (lf 7896017198347805163550) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 725162012774154252) (lf 2105505) (lf 2105505)) (node (lf 2007269) (lf 108861718052886) (lf 2007269) (lf 2007269)) (lf 3162439)) (node (node (lf 30239724216359) (lf 963862687690440744) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628109) (lf 1125988427595989014) (lf 7315628109) (lf 7315628109)) (node (lf 16846348531) (lf 15570141288) (lf 16846348531) (lf 16846348531)) (lf 3375481))))) (node (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 9298239969427482083368) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832738445) (lf 891801247240732698) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867061) (lf 16509747308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95118293082253) (lf 6715371526736136437776) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419407) (lf 918834387998048310) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254295) (lf 1157560359734657128) (lf 65426915254295) (lf 65426915254295)) (lf 138555311407322)) (node (node (lf 1243039680132513813) (lf 6641539521041959993372) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1414197357230645274) (lf 1080977168723214414) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 6241869853) (lf 137448349712396) (lf 6241869853) (lf 6241869853)) (lf 3440913)) (node (node (lf 51129237069837) (lf 7896026205547059920926) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369674953) (lf 1157515273583230988) (lf 15369674953) (lf 15369674953)) (node (lf 15638257863) (lf 135249997512726) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 918828890439909420) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965261) (lf 1107975679092113444) (lf 7583965261) (lf 7583965261)) (lf 9298262528114529304756)) (node (node (lf 43433863536651) (lf 963849493550907408) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174686377) (lf 9298276005921082507318) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 9224011622776840503304) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609606975676)) (node (node (lf 100615985488019) (lf 8043564128240474112028) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 1080983765792981082) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 108861181181966) (lf 8523604059) (lf 8523604059)) (lf 3277083)) (node (node (lf 52228882915343) (lf 900806795349000222) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 738678859104550926) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608430249) (lf 127553684439066) (lf 128108608430249) (lf 128108608430249)) (lf 3195219))) (node (node (node (lf 92918464454789) (lf 927825091356811288) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 8855337970971087274030) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50033618231379) (lf 13288611910) (lf 50033618231379) (lf 50033618231379)) (lf 1117028513516011702)) (node (node (lf 927828394321764486) (lf 7895963151853741735960) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 65424633159703) (lf 9150666026733141884986) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 115457848393736) (lf 8120901657) (lf 8120901657)) (lf 2105585)) (node (node (lf 972865490711134344) (lf 918820094346887196) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228243487) (lf 1157502079175065608) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 10334978068) (lf 761945) (lf 761945)) (lf 3211559)) (node (node (lf 8191210140627843072142) (lf 7527046293573482151976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14564270279) (lf 88520752545812) (lf 14564270279) (lf 14564270279)) (node (lf 68726792478765) (lf 137449960325156) (lf 68726792478765) (lf 68726792478765)) (lf 3162467))) (node (node (node (lf 1812045835) (lf 981901273039798307) (lf 1812045835) (lf 1812045835)) (node (lf 11879686285) (lf 918833288486420532) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 1157540566243360838) (lf 1744981) (lf 1744981)) (lf 9445854497302006923448)) (node (node (lf 114910844559497) (lf 7896134288639582126104) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825655833) (lf 1080973870188331080) (lf 3825655833) (lf 3825655833)) (node (lf 8255135827) (lf 9395404812) (lf 8255135827) (lf 8255135827)) (lf 3547567)) (node (node (lf 120407060603027) (lf 6862945487022662680606) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564857) (lf 1044923633363648520) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 1108019656671526932) (lf 1712289) (lf 1712289)) (lf 3359031)) (node (node (lf 1315079681447600162) (lf 7896107275837910876200) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 6107553803) (lf 1157515274254319638) (lf 6107553803) (lf 6107553803)) (node (lf 62129722499121) (lf 115462009143366) (lf 62129722499121) (lf 62129722499121)) (lf 3457393)))) (node (node (node (node (lf 11074084997) (lf 3244411) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531660455) (lf 1134999473530830888) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5302181903) (lf 141297579819034) (lf 5302181903) (lf 5302181903)) (node (lf 1675405039931916340) (lf 137455463252086) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 112711552966797) (lf 7896026197850478526480) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 927841587252805686) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 141303753916524) (lf 47834326425623) (lf 47834326425623)) (lf 138004951417018)) (node (node (lf 47832447000599) (lf 7600770212876601507868) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845889723) (lf 981901275455766612) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 1125976880844734476) (lf 6241755165) (lf 6241755165)) (lf 3178773)) (node (node (lf 85837127663781805736280076) (lf 7379535385880762466334) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14295867525) (lf 945844441829752844) (lf 14295867525) (lf 14295867525)) (node (lf 1892519) (lf 9224470997635414523926) (lf 1892519) (lf 1892519)) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 963864886713696300) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 11141390374) (lf 7583965201) (lf 7583965201)) (lf 69827109511223)) (node (node (lf 9961593105863934074890) (lf 5829873772398985314328) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11363716799950966136868) (lf 8043699252721969889338) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798002144061571270) (lf 9126969352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093889002893577470046)) (node (node (lf 6715326495144419672198) (lf 7896026204447548293148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058205) (lf 9298276037806919712880) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 134149948997646) (lf 8523604047) (lf 8523604047)) (lf 3473693)) (node (node (lf 52231030431767) (lf 8043708244528061857822) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393151111) (lf 17248141326) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789159081) (lf 137449289236506) (lf 132506789159081) (lf 132506789159081)) (lf 3342675))) (node (node (node (lf 110512261111941) (lf 900806791724818462) (lf 110512261111941) (lf 110512261111941)) (node (lf 12483674284) (lf 9150548926545760272430) (lf 12483674284) (lf 12483674284)) (node (lf 185823505596499) (lf 15570575464) (lf 185823505596499) (lf 185823505596499)) (lf 2039929)) (node (node (lf 1187857) (lf 6715425574329711493144) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1116994970625966138) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 135249057988616) (lf 14564384921) (lf 14564384921)) (lf 3227907)) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 141296371138568) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1107975676205760532) (lf 1827033) (lf 1827033)) (lf 3424553)) (node (node (lf 270361) (lf 9297942731852075089960) (lf 270361) (lf 270361)) (node (lf 128106595147913) (lf 1318932) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 115459861659686) (lf 68726792233005) (lf 68726792233005)) (lf 3309923))) (node (node (node (lf 221195) (lf 1135039055815114787) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 1135006070600597556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632852) (lf 1157559257941311558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979483)) (node (node (lf 7674638256168252850312) (lf 963853891597418520) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 9298122895628379537484) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439131) (lf 84671790792716) (lf 121510733439131) (lf 121510733439131)) (lf 3293449)) (node (node (lf 120409073901723) (lf 6862963501421172195358) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 1157560353292206088) (lf 1548449) (lf 1548449)) (node (lf 1892581) (lf 7305649325995941199894) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 125906229502117) (lf 9150503887250951602216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486237360290627594) (lf 17248206870) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 16175145169) (lf 135253218738246) (lf 16175145169) (lf 16175145169)) (lf 3178869)))) (node (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 819749698637578284) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 747687708901818404) (lf 14966972615) (lf 14966972615)) (lf 136905641205973)) (node (node (lf 918828892453707908) (lf 8043618164838932889616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7583703057) (lf 8855401025763917086774) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 1157562559697469558) (lf 119311441748167) (lf 119311441748167)) (lf 68727732019261)) (node (node (lf 1252047979033116695) (lf 9297870667660967264284) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107771) (lf 981902374967394390) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 6125012664882062114830) (lf 16980353243) (lf 16980353243)) (lf 3326231)) (node (node (lf 990895282853224602) (lf 7896044219945569435678) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125358017413252) (lf 1157559254048997388) (lf 125358017413252) (lf 125358017413252)) (node (lf 1908841) (lf 9002749782979330211866) (lf 1908841) (lf 1908841)) (lf 3244363))) (node (node (node (lf 1188972293469110281) (lf 819734300642795536) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128104447402121) (lf 1080958477025542188) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448465) (lf 1044926383820439590) (lf 14027448465) (lf 14027448465)) (lf 1684412239320891446)) (node (node (lf 96217938927759) (lf 6198817661073102192664) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 8043735281518988918842) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 7305604282303086018568) (lf 5973401685) (lf 5973401685)) (lf 14093889002893308837950)) (node (node (lf 7896026205551489900678) (lf 8043618171436002656284) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091037) (lf 141296371245064) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 8560235084195285319694) (lf 14967070927) (lf 14967070927)) (lf 3490079)) (node (node (lf 86441664369572614550798350) (lf 9150548917749667250206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1035945575462789254) (lf 1157552657113350158) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855486620552901755048) (lf 747687705345048612) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 963865983540641827) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 1116988373556199470) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 2105452) (lf 120410819158163) (lf 120410819158163)) (lf 113643749955258445950943288)) (node (node (lf 26939175854089) (lf 7896026202248525037592) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968320663) (lf 8855365006862502707272) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 1044909887589253128) (lf 16711885001) (lf 16711885001)) (lf 3293443)) (node (node (lf 50031738740763) (lf 9298140883638609985564) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 738678858701897736) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 13288128532) (lf 1810649) (lf 1810649)) (lf 3375405)) (node (node (lf 1319065) (lf 7896026211044618059816) (lf 1319065) (lf 1319065)) (node (lf 15638012041) (lf 141301337702420) (lf 15638012041) (lf 15638012041)) (node (lf 16174932143) (lf 135251071254566) (lf 16174932143) (lf 16174932143)) (lf 3309929))) (node (node (node (lf 24740957921293) (lf 684626316653428752) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702695) (lf 7600959378354602573878) (lf 11879702695) (lf 11879702695)) (node (lf 16443416787) (lf 1157552661676752978) (lf 16443416787) (lf 16443416787)) (lf 68727731871803)) (node (node (lf 14161240211) (lf 9150666008041444212760) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 981896877409255500) (lf 12416639145) (lf 12416639145)) (node (lf 1126021967399051474) (lf 8560036924712169029644) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3293453)) (node (node (lf 981886983952629915) (lf 8043564129339985739806) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 1157503178955145228) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 8560036930209727168534) (lf 16443580645) (lf 16443580645)) (lf 3506497)) (node (node (lf 1026919682362613892) (lf 9150512894450206359592) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1679437) (lf 1157552657650221078) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 134154512400466) (lf 16577896691) (lf 16577896691)) (lf 3211639)))) (node (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 8043699245025388494892) (lf 57727112241189) (lf 57727112241189)) (node (lf 999913480378695822) (lf 1044925284308811812) (lf 999913480378695822) (lf 999913480378695822)) (lf 9298276040563618513108)) (node (node (lf 43432789811215) (lf 918813497277120528) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 9298140897932261146678) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 639585915219591176) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792889672121417788)) (node (node (lf 100615985504407) (lf 8043537106642709839900) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 1117010363788755030) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 7305658328797149446158) (lf 16980353229) (lf 16980353229)) (lf 3490073)) (node (node (lf 17044242358287) (lf 9297996769550045495326) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 141296773791758) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 747682207786909722) (lf 66527500509225) (lf 66527500509225)) (lf 3391821))) (node (node (node (lf 110510650499207) (lf 702645107102547992) (lf 110510650499207) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 9150404811357684154414) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948553) (lf 1157560355305472038) (lf 16174948553) (lf 16174948553)) (lf 135805995245751)) (node (node (lf 113810124955783) (lf 8043492068447412797464) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098981675520925860) (lf 8855419042361449857082) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901717) (lf 91268592222216) (lf 8120901717) (lf 8120901717)) (lf 1056889)) (node (node (lf 84628054252200188107210772) (lf 837755301054070812) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 141303619682337) (lf 8523341883) (lf 8523341883)) (node (lf 14966972575) (lf 747680004065902612) (lf 14966972575) (lf 14966972575)) (lf 3260709)) (node (node (lf 122606218043535) (lf 981871588641816606) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 1107974028549603342) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 127554355527716) (lf 8255283307) (lf 8255283307)) (lf 3473761))) (node (node (node (lf 7379454317793297612932) (lf 1080976068271767587) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068532865974057410572) (lf 9297978767246163886132) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 981902380739747986) (lf 17248993398) (lf 981902380739747986) (lf 981902380739747986)) (lf 136905775554793)) (node (node (lf 82209907429036952849072136) (lf 8043618169236979400728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107986675685179542) (lf 963880279876485192) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8255152219) (lf 5682236762817187397644) (lf 8255152219) (lf 8255152219)) (lf 3416479)) (node (node (lf 10404369013426501148682) (lf 1116978477951549468) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 499761) (lf 10805641224) (lf 499761) (lf 499761)) (node (lf 1777873) (lf 16375513108) (lf 1777873) (lf 1777873)) (lf 3440943)) (node (node (lf 1351717) (lf 8043618178033072422952) (lf 1351717) (lf 1351717)) (node (lf 7181393997) (lf 135250735710228) (lf 7181393997) (lf 7181393997)) (node (lf 16107815086) (lf 9076843010646034153510) (lf 16107815086) (lf 16107815086)) (lf 3342701))) (node (node (node (lf 9887797121270329483274) (lf 702640715162943504) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1433767) (lf 900819989488533558) (lf 1433767) (lf 1433767)) (node (lf 1761367) (lf 1157562557281550418) (lf 1761367) (lf 1761367)) (lf 67627146502203)) (node (node (lf 46732801155093) (lf 1134990677437808664) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 9298276018015710412876) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241050) (lf 127552744914956) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244303)) (node (node (lf 15944730714125) (lf 8043591150937750011934) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 1157507577001721868) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547813) (lf 115458787917846) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 1324083581899038754) (lf 8855419032465845207080) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 7315496973) (lf 738678859909857306) (lf 7315496973) (lf 7315496973)) (node (lf 16577880275) (lf 134155988795496) (lf 16577880275) (lf 16577880275)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p27762 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154c1be836b0a220c8c2a5818f06c606bc0a781c313193c9e7988f291e4d3cae795867f02913cc63628aa90ac20df41bb82f31e5e3c5a793c6c515522a4c25f86c3155618143638aa51e4e172454385cb142e1ae41bd83710cba200437087071e622da478a8b6d112a15dc14b86290c3e3c942b9826f03d216d2798c6c515522a4c25f86c31556181435c865d100a1b8c3a888010dc21c1c3638aa51e4e172454385cb142e0dec1b88f2d1e4a09bc1c183d703be3214115862903d22772792c071011622540e88f249e5f0bc417989dd00ae2372796c295052e277402a88949e5715841be837702993ca63638aa50d862aac1c08a870b923c9e5b583d719013c9621780e09e470c743504f219262023c0cd4f1f8646144432e86a11e3b1ffc78dc819102d3c6678a8895005e3c5e0a688dc9e2b15941be837b011603c2787cf0f14c13c4e3038c5a9e231b0c55586c515522a4c3028c5a9e1f07a415f4f0d8dce1c82785c1e905693c26644855b0aa613dc63b84e715412f865f0865117b12a3e547853113193c1e74b87fe9e0b202c3e34f038ac20df41bb814900360532780c55b06fa0dc40cd4eff86e20dac51483129de318047784efd80da0fc277dc21f14111b4e00187ab0fc21b4a77cc58b0bb53bde36386c30bb615cc3444ef58b1a0ee2779c1bb02e9271e2cd89c68dd7202c37542039caa080a778c6c30d0e13d45144eef894e0ee2776c0f700153bae15681e69dd31b1c2ed85df0b1a0a0c636840f17753b9e15081e9047d3b9635f84b90a4a152a771c4b90d7e0ba41a0863106c6196c76087729dc30dac2a981c482cb05940054edf83aa065a76ec54b0d663aec3dc432f865e07540b381969d9f3b3c27c4edb8bf215d276cc4d108f93b4e29b8ed31d9117d6363843f0be93b5e103823e9dab1b1c2fa4ed38a2614541cd4ed18ee20d8a764c4331d9215a2767c45f08c2180427e476f8ede0d8a766c1e904913b2e2fb86449d930f1c20f464b8756002a323c6470ae6192a763c5fd0c853b1637387c49d87081416c4ec18dc2200275fc36304ba1dc440c87589d7b20643d847c18dca1f042a547a38a9e107a3aec50d0b9e098c201875d0f861e8a3b7c76f1d7720944114dc989d2372275cc8190ec53ade123802b07b11c963fc87249d6b15e41cc4eb3888a03e2758c5b10cd12e1e150832d03d22e165c38b8506fd30ae6158c2d06fd1d960eb8ea50ac20dfa396c19105621cb440187649d5f17f42ba4ead83d20cb415b4eab8b1215d20a2c1d702893aa628f86aa9d4f074c0eb88b69d4b075c0a546fd87e21bf440687949cd339a43a34ea38f2e1ea2409c7b710253a862c685749d3f162c2ba448b8916120c2a54e9d8b16193274dc6bb0d6d3a6635e851106c606443b88e9790321caa74ac8190fc53a4e3d4880f8ff2203a748c3c907613a3e13580909d1b15fc2ba47d990161f62745ce5503fd3a263e4856c9c9f1d2438ac7e10e2919fe00d8e708cf70dec1b88017002a09ba33ac56506fa0dec04580ec8ce71b0c33986750cf619fc59646798bfe393a339c6c30cf22b143398ad08cf319e43368ac28f0b1edc3c24e879c8e1d12733c40b1c7d1d3636386c51ccd1b7636e874c9d0b1d341d286dd0f0d28a60fd86c30ab6154c51485fd0b161a1c72784f89d071b343bf83a4945307ec36386c30ab6154c1be837706d60b6c514856f0ae2176c2ee86870d12102c13884db060a0a0c0e28c05175e01ac27c8e7f17de1c8e0cf815f01621c8c740c80d0df939fe2b2855301ea107c73ec4a7005204e2614c2170446087c5b78c29001e07d273dc1dd0d8e1b142d985b50776085c1d08e7983fe1e143db874a9cef0eec1df8b6f00220e5a73ac6d3000539c6008800a96c71b1c362859d0b3e2a8a514c6c3145217e434386c516c6187a733c59d0b3e2c625b1c55b0aa611dc27c4a2998be30140ee86c70d8a1b0c62d8e67189a1804343868909b601bc2ba858d0b063124628865116c6177c1258283175e315c2078e43145217345824b63989215942a9840b083e39c43ca86cd0efe0e841d283bf092a2d8c5f78011003239ce07a800a9ce30fd42e08c569ccf399c222855b0aa613e2737c5cb18ad39b62468e6b874a113c3bf8e69901a1e9a733cc0503ba1b1c36186870ae6176c2ee840b05062ebc62b806b1cca170471f47978ff21e5a364c6c9000539962748c048e871b743a14e6386ee0dc415c4e33800638cc0f3470f90161c3a730c06702fe057272fc01b00151eb63db87ac9cbb182c72dc56d089a1f3472cc7e10f55395e1e485b29cab15b43a3880d0f91394e10f82009ca300540054e4f8d8a0ddc1b586430c8a12a416c4e4d81fe2f72725c17f020d39263e6856c9c8f202c39d4e45856a1882378c80b0de1390e2e086d09c3f387c3cb46cf8ff21b3a720c03f01dd295e3198a56961318c45844e3f9c4a0fd271ec7b70f351b461f987970da238ee36780029c4b38943cb4e399c4e1e5271bc6c5094a190a36cc56d0f9e1b5e36c86d7000538d6010800a9c671cec40586c89c6301bc12d83ff02fe0202717c019001538b61d28e2b8efe1b34365c6cb000538a63e48e27901a1dfa712c6d10f971f2c2b64e23894e1192710c5cd0b9e2c9270fc7f90f95387640687469c371b1c70cc27f0bb9385e0ee82029c2b10ac14a859d0bd5) (q (ReplayFast.packedGroup 6 0x1b1c57e837706d6171436686210ae617dc2fd85b504620b6c12f856d05561b0c362862316021f3436a87ab08ce317c7848c4c8d9b1b1c57e86c3160617143628b0105da0c7430382ab18a215ec0ef88630d720abc3b186df0ffe19742618ad5002e15b40fb85a70f921b343bf87470d8a2c043618b030c0e2cfc18e8c510af6218c3638afd0aca0df41bd85b50b66085c11e8231077603c461e889f03fe080414b8ee307460f246374f098c62112a3e3c7c70ad939ce0348e1f8ada387c1f84aa9913e00bc5494aa58d8a2c043618b0306ee0dc43018607057e299a550c72b10321c6254ec6e30fcd2a4e0a688e4951f0ddc1b88603057d2a1e01180ee94ff131c78f4a61801a09ba2dec17d04ae172c03b8099172916ee2de856f0b75285e32e89dd878620143c6c7e90f1918a62cc8c508c4718a42b88622925b03fc07e892c91bb004c0054895816e29623f1c0170ea30044124450d86f60ddc1208247065f003c717425f8d8e1b1436186b915562a94554825f14fe10ac26185990ea2285c14885cb0bda1f94370878b07860cbc038850d11ba097c53f856506fa0dec016803101e22252197c6c7154a097c53f842b0d8a2aa42cc86c315561d4450b85cb0d720a442f687e30dbe1d641978c8b0c0e2984190837706e2098c498c1df057d1d4619786c7154a1b14554825f14fe16643618aab06ee0dc4547860714c21d4454385c919020afc0f7c6c70d8a07bc0f485bc8ea31b14554850d11ba0bcc0e7825f14fe130c3638aa508561d444ee8071011e022c4988895052e3c9438287070e121b7c37086e30e561c6c3ba87bf1e5205024eec7510d8a2aa43618aab151e181c530850d11ba0bcc3638aa504be29fc2cc84c308560dec1b8826f03be07a41e189dd0f220a5411586e70ea92a3e3628aa90a1a2374179832f0d8e2a9412f8a7f0b32130c21586c315561ae4645865d0b92201454386e30f1a0f0c3a8c50d11ba097c53f802d00623c5444a450d865e1d4428685610ab60df41bb847d02923c0c33d8e728ea30cbc3638aa50d8a2aa412f8a7f0b321b0c555856106fa0ddc1b88a170b963204645860714c20afc0a68579002208f40fa432f8d8e2a943628aa904be29fc2cc84c308561b0c55586b90ac2156c1be83770c061d442bb85b30ae618845478a170522172c19085ed0fc61f9436f86e1102e2004350865d0a2214141798931154223741978f2a951f1d442bb86c50d861b1c12f85b30ae618842de837706e23c2a3a8c6c7154a1b0c55586c51552097c53f85991902172454385cb142e180c28684c306ee0dc423b857d0ea201c4045808f1e12225449885f91e5a18841788f0b13b91d463638aa50d8a2aa412f8a7f0b322f643618aab1902172c50b85610ab60df41bd837706e209bc5c9819b126205fc605875111ba05340a4898d81e619fa3a8c1df0d8e2a943628aa904be29fc2cc84c30d720bcc07d865d14c220140f486e313ba1d4414a8035045514363638aa50d8a2aa412f8a7f0b321b0c5558a930c0a1e8433d8c5b142e14342e58c808f430e6475a857d1909143636386c50d8615dc30f85730b65097e3628aa90d8e2a943618aab1e322a1c2e4825f15261814645835f8d8a1b0c1bb83710afa18a41cd80170569097e2b2825f005a15844c683d90b2e1b1c5528f19150e109c3618aab0b9214343628aa90d720ddc1b88a9d00e2100c3cf87a10dbe1b8c3f1881d0bda0d7c14882950d42285c4ee86030c0e3c3a4c6c3890d8e2a943618aab1e322a1c2e48b3d084e143412f802d0d8a2aa435c837b06ee0f244c68c810b36277412482470b2a085454e807108063c5c3cf86df0f76152c5478f1184d60252547c56506fa0dec07780bb016e2a3a54ecf19150e097c016856506fa0dec0788f11112926363638aa50d862aac78c8a870b92097c016855306fa0dec1bb837106d6009401483ad038e1d945fc8a9d131a043446e4f198d8e2a9479089dd04be00b43618aab0ac20df41bb8c570b963c6450b4f3181e6002a790cf2118ad3cbe2fd85749e2f097c01686c5155215841be8377098e3c5a796c6c315560c8c28886c7154a10bc14b81d10d8a2aa435c837d0cba1ffc40086df0dc21cac38387bd031e03742a5814f034e026c770898c9e431b1c55286c31556172c50b8f3104be00b43628aa90d7215842ad837d06ee0dc41c08a930c0a12fc2848f2d0b2e19743ff86df0f6211c40a688dd01fa3c82796c25f005a15942b0837b06ee0f64793c247005616545b6c27f0429097e3628aa90d8e2a943618aab06f60ddc79385970b36277412f8b6b0492172c2e48581142e2a1c0f4838114c218a43038b6c84bf1b1c55286c515523c9c2cd89dd0d862aac35c8f2d00ae015446e8895039e10bc12f8a870b923c4403880e10e161b943f585e89e231b1c55286c3155617245ca80791e69097e3638aa50d8a2aa4793859b13ba015444a805711ba3cbc796825f07020e0c7998f11142e01dc79acf0112613c463638aa50d8a2aa42cd89dd0d860dec1b8826f1e2207a43144f338d862aac3628aa9152618143638aa506f60dc45ca8b970b9618a450b81e904dd097e3638aa5085e1b1455484c7039e1b0c555807101c21c1438387090dbe1b84371872b0eb21c6c3ba87bf02823ca4498808f142e172c190825e9e5304243618aab0d72) (ReplayFast.packedGroup 6 0x2d3c38f801b003e1b945e4880704d63934120862b0b2e196a75cc6c7115200143628b31177623e417984c700e21b0c599837b06ee3adc0168031005e2b9c5048b3f0b2e3b3411f8703146e025475c86051dc70e045884eb98d861b1c599832103be1b145988bbb11f20bcc26380710d7219743ff86df0eb20972381c02d06ee0dec363802f14123b3411f81df00622b9c59f85970d8a2cc417984c70d862ccc35c8eb91dce29b4303870305613b36363855306fa0dac0118027040e2e7c0e38a55013a270a75cc6c30d8e2ccc2ad837d06ee0dc4191831d062e25745368acb032e3b9c0b18023040e270c5cf809d14a93ade0e7814301c21c6c40187069d2b15942b0837b06ee091c1ec83069c9b1b1c2b0855306ee0dac25a82e11c8b2c6c087825e9c531b1c2b2837d06f60ebc00f83ad160e03bc57388a90062027c5a54c6f8d8e15941bd837d01de22a4636c5530846107c5834bbb9e062dac5dd8c3d8d8e1b14598811d0236307658d825f0c8e18c462f4bbb801615841be8377001a05325b5c37d06ee15840a44b3d900e2cde3e1871e806716740194b0186860d8a57ec3230321289e3038f2293db1b1c4f68599144d27b636389ed15cd2bde1bd83771d990e7e2cd839e95e31c6c40187bc95ab1b8c3844ab38e6606da554c8250e651fde40687f6954b076c60e48e58ac2154c25988e518bd2a4e36285910c892a1e362837706d60b6416d85f70b2212b43214a6786f60dc4049826e91cb1b1c36288e48d9b31b463c848d191d098e36386c304c61b345994a278b3e28224f9c57f03ed27b62cd89ec806700cc5b449ad91fa18c447748e58e8e1724598875b8c622c6a3a3c6c50d862cd43188b208d9b173451d45ed816602d42ef42638d8e098a183c6c70d8a16ec59888f914122b9c2cf803516d1098e2e485cf146d011e3ad85ed0c060c1c2cb82630d8a2c043638afd0d72011c78188e5098e197440086e10fca1b343a3889f128f0a5c3e4c42f0bd51b3618385ed0aee1b1c3664047860e17b42bb82630d8e1b0c362837706e2011c2da876b8ae63912165c63117f5011e023800b0eb60c1c2f685770c06098c361837106f6011c2cb86c516021ae42b0855306fa0ddc15a86210bee17e42fd839707920f5c257823f029a2bc40fd88e5097219743fe86e90ece1dac12f810f0c620b2a3b5c37706e20dac16e820501e60c4c12a475b84c61b14580837706e20bb415a8a668eaf181c72647478aca0df41bd8377007a2a1c11f47038cba1d8c40c87fe8bdb1b0c58182630d8a2c041bb8371056e3c4c53345c586ee0dc415a45bd87ae0e5a126c6c715fa1b0c581837106f6098c1378e6f144d011e18382630d862c0c3638afd0d8a156c1be837b06e209342de826f144e172c5ca8b6b0336251c03b889f008e01242dd45bd849a0c1c2cb82630d8a2c043618b030d8e2bf435c856106fa0ddc038800d154a2dac59b814d0b96239451384c705e6021432e889f10120a5c21780e10a831b9c386424d802a00b41bb837b04c615044f9823f000a1b0c58186c715fa15942ad837d06e209bc0788a27113e172c5ca807701a2251c5dd819904fa09340b180c48a8300b42b2856106fa0dec1bb801501e22aa21cfc02f16d10c1e3628b010d8e2bf418389f30b363142183c2630d8a2c043638afd073e0dec1bb824904820074183862915a90c1e1b8837b04c609bc006800b00e200b43618b030d8e2bf42ad837d00aa227c04981d1052e10bc07087030dd21dac0cb814f02ca059c5598af7062e19dc183439f84c61b1458086c316061b1c57e837b06ee289c2e58c810b32166c56a89f304920154027889f0b7a251c04a8f0084c71b1458086c316061b1c57e85c50026098c4f9859b073e289c0fa85cb0af632021cfc26b0b890abe1cf8e290ad9098e2e2807103be1b1458086c316061b1c57e86b90a822b54261842b0b32098c51381e914ce181c18e82ed0cba1ffc36f8763055d098e14885cb0642098c2f68e950eb115062a080550e8d15063628b010d862c0c1bb83710a82180c30382b914cd1cb601080ee8a831714009807103be1b1458086c3160615841be83770f92227c2a08947012e144419181e914ce0bb439680fb15251cb60e6872c8a8315941bd837d01de026c2e2807103be1b0c58186c715fa1ae42b0855b06ee0dc40438a270522172c1908b3d16d6098c3ab875b0dd21b8c399881d029a2f6c0cb86a111ca04f40a7854117f206cc0dd89ac8f93033c3a3c5c500263c422e2c1df0d8a2c043618b030d8e2bf42b285610ab60df41bd837706e217142cb85990b362b544f987ab113e1f240e8874703d2299c18e819b128e30f41ec82470b2a386a61ec2ed005a015c47284c701f6050c1588eb90e312cfe2b2856106f60ddc0218eb68f9b00ac12347478d8a2c043638afd0b8a166456a859b13e61eac44f86c31606156c1be8371144e172c5ca80770e8d1f263628b010d8e2bf42e2859915aa166c4f987ab113e1b0c581855b06fa0dc43038a6703d207b451385bd0e8d1eae2b2837d06f6015407847478336251a36ac31114511b3636286cc8b8b31442bd86c50d8e156c1be83710336251c2e286cd8b0616d22e2c5c514ce31443618b030d8e2bf42b2837d06f607a40f6823d144e03c42de889e8b8b315c36286c316060aac628857b10c6))) (q (q (ReplayFast.packedGroup 6 0x9864ae851101f62bf4550813e844f1dcc1b142218d8a1b1c59885610aa60df41b582210c622c6c09484b301ee070a110c6c7177623e42b08553044e03cc07b8bfb09660882113c55306fa0dac11381c282c3156c1be837102c2065a113c10901b207ec36286c716622eec47c82f3098e1b0c59986b90ab60df41b8836b04c2065c301895d0cb2144419187fd0ffe1ba436f8767102e0b3434e833b0cd60c4c56540d9817e1b1c3628b31002a036400582271386049c0948c1c844f1b0c3638b3306e2036400a80bf001603cc2ad837d032e25741918bbb11f2098430181090d8a2cc417984c7039e1ae41bd837706d6171c36f87190ee21ffc0a0865d0cb200b42cb862b048e0b6c504825f044e2c022e3c6c30d8e2ccc1b880d9002a02fc00580f30ab60df40cb895d064614445dd88f904c2180c07a81cf00e21ae42a9872b102e063c34e81530cd613ec59342618d861b1c59986c5166215842ad837d06ee0dc407a80f3057211f40cb8a6d162224b43038bdc81b3005405f86c7177623e41bb837101b2002c13085c7057208a636386c50d8615842a9837706d615fc11482d90c3e097c0878b1b08a612c454984b28b8f1b1c36286c314da171c2bf82290c41171e36186c716661b147898b3084c31b1c3618b330d8a2cc42e28a6d0c0e316c5dd80d90d8e23e42e286c50d8608a412ec57d0c4108a636385610aa60ddc1b585f70bf60b842598e448443043c58d420b96221d5c53640d98d8e2eec47c86c516620884381827101b22e8c2c685db081609841058229002609ac12e875910322aca130c70306f60dac06c82210d8e16342ed840b17d62e8c2a9837d038e270c13886c516622eec47c82f3098e073c35c8377005a050438c871b0dbe1b843ac877304ba2f9c13085c706c608645048241079e14c22e3c6c30d8e2ccc1bb8371063a0ad4536426186ee0dac1a18eb884bb01b403886c70d862ccc0ef826b146e0c8412e8261051e171c13186fd015d2ace3ff8ab284532d4c5f586c706f60ddc5fb824704512ace17984c70d720ddc1b885970af619740fc87058c060ae2381c2210dc71b1c325c58d0bb908a61118a0884431b143638b31177623e417984c7039e1b0c59986b906ee0dc4114802d02821c7c37288070442165c32e85ed8c06181c15c8a6c84431b143638b31177623e417984c7039e08a401681410e361b843de87190dbe1d64395855306d60df406c81c713862e8c5f88beb06f60ddc5fb822104823bec5f342218d8a1b1c5988bbb11f2131c0e780710d862ccc35c81df04d628dc190825d04c20a3c110826311522824023805501122b9c4ae83bd0a22063c0d3854a84531b1c2a9836b06fa03640e389c317462fc45f58bbb0aca0dec0778e95041608a4454857b04e2027c2c18e7a81b30a0c3638a550452026c36286c716622eec47c82f3098e073c038802d01c60504454871b05161b8438380d88453082c135825084172d4c5f586c706f60ddc11f8be7043a282205fc6c7177623e405f85ed0d8a1b1c59885650aa60df41bd837706d603bc00d801d007e00f40e389ed0b76270c7668bf6817f1b1c3628229017e010c10585830a6315e42d9420b8d8e22a411480bf00862b9c216801d005a0dec1bb824103be1b1c5dd88f9039e01c43618b3304d628dc190828f04ba03843ac88190e09081e36385dc817f08a4363837b06ee02fc0608247040e082c2ee40c18d8e1b141bd83770b0616cc2bd8ed70bb902fe11487030d8e22a43628b31177623e417984c7039e1b0c59986b90ab60df41bb8371167e165c325809b0042008c05f8b07084631bc52a80bd138614c4060835d051e28dc7738a6d0c0e03ec32e895d0ffa065c374814f1565030636286c716622eec47c82f3098e073c03886b906ee0dac06e87070dc61b841a180c098df1b143638b31177623e417984c7039e01c435c837706d60a2c06e87070dc61b841a080c19002097c32d862b05c102fe3258023013608a459f85970d8e2eec47c88a90e061b1459882f3098e073c03886c316661ae405f80c1138629541a3828b0dc6037406c8545085204f402381b907021ccc58886e90c0a1ff432e46e38d8a1b1c59882f3098e073c3618b330d720ddc38387090dc21b8c40087750cba0d8c303832114da3b9c51b464b8d8e2eec47c88a90452192c2b28b3f0b4e154c20f8c6d8d8e176a325c009000a1b1c362855306fa0dec1bb836b0052009401581c7048e08fc4e185870af638a42d98b1b0c960434583809f174508a636388a9001200145dd88f9039e01c4504802f052631b418382290dc21c1c07080d90846026c583864b18dd08a6149802f0d8a1b1c59882f3098e073c35c85650ac21c6c3a788010282042478483d90b2e08a432d81fb0c563932784c009000a1b1c2a9837d06d6192c0128b071696071c04f89c298db1b1c4548a0905262eec47c802f0d8a2cc417984c7039e01c42a9837d06ee0dac00c801b003e00740e389c318da038438386e10e360504766c10b1d730b6412f4c6d8d8e159463647038d8e22a40048005177623e42b285530e063ae4211842d160e2b9c3258ecd141200bc5a78019083d3b3600286c70012192c0218b3f18de169c06085dc8e071b143638b31177623e417984c7039e1ae41bd837705160a4c1478a55141228dc10387030286) (ReplayFast.packedGroup 6 0x29b206ac0d701aa012c36f87b10d861b1c59985110d8a2cc42b0837d06ee046c1c08b110c0a12fc23880fd11f20524090867e82371b1c3618b330d8a2cc41bb83710bda046a091c6c700f222a401f800a8237012c36f8047102e1b0c3638b330646144435c86a107fe02fc5c541198b020e6206bc0d5001e1b1c06b811b023229b407d88f91e06002c090c37d06ee158461e81488237035400780bf0d8e1b1459889ed0b762fdc5c9801b02fe3cc4605411980961b7c40b86c30d8e2ccc1918511017e1ae42b2855b03d2398c30186a104c60366204824c81af1b1c3618b3300961b7c3628b3106461d8c0ef80d714da03640f781e913da2f6206cc6c30d8e2ccc191804b0dbe144406a81cd0e5606340a7800f0b0207d41178bcd1dfe094a06bc60705da0ac206ac04b0dbe1b0c3638b330d8a2cc406b860714da036406a80bf0d8e15941bd837d01e222a43618b330a22073402586df0e56035c3628b310c0e29b406c8afd00f209340268ee281b31b1c0268b110aca0dec1be80bf01e222a43cf86c3166614442b0837701b2053447c8381008e01e421481190805035e363804b0dbe0134588856506f60df405f80f11152205c39586c316660c8c28886b90ac20ddc35080d7029a23e407d8a6d01b20e0402380790233098c5a381e9005e282206cc6c706fa0ddc2b0814d11f203ec536856506f602fc07888a915ce0c1c06981e900ee28da06bc6c70aca0dec1be80bf01e222a43618b330a22073457e8079049a0e0406acae70d8e15941bd837d017e03c4454856106ee05345a7803111f1013636387b10d862ccc28886c51662181425f84710d8e15841be837701fa0132069c6c70aca0dec1be80bf01e222a42b08377168e00c4026c14d11f1012e36186c716660c8c0e680bf0d8a2cc42b2837d06f61c643ff80d314da012c47c84c705e6050409f802d01fa03c458888a9005e00c45048ae7009a077c0f48a3700ee0a3c1c0804708521d72026c6b906f60ddc1b882bf0492180c2cb865c809715841be837702921ffc05f86c50d8e2cc435c856506fa0dec06b8b1b0972012c45480f1036601440298a090b760bc45c98bd90cb605fc06a404b8d8a1b1c59880d716360134178804b1411013636380d314da035c58d86c70d721ffc3628b31097215841be837706e2053406c800f009a0afc301865c81b33c0c1bb86c50d8e2cc425c86b906e2002c08d82b90c061962025c37d06ee15840a68f030d8a1b1c59884b90f761b0c5998511039a1ae402b804b15ce10b42a5852d1386046400540d78d8e1dc43618b33064607343628b310d72048408e81250246270c12f82e906860d8c3638735039a02fc3628b310aca15841be837b06ee053406b80d91152014407681b30b76026c5ec8b9302fe06c206cc6c705262824025800a81af1b1c029805711520a4c50440d38ee21cd438c86c30d8e2ccc19181cd017e1b1459886b90aca0df41bd82ed01b223e409385430972130c58d8ae716d6048409289c304be0d0c1b181b9013603b445480d301ad082e2b0837d06ee04740a440d38d8e15841bb835d0526034c50481b900ae270c0908ea481af1b1c3628b31024e130c57384b91636150c38c80d911f20bb43b887350d862ccc19181cd017e1ae45bf8121024a270c12f834306c606e414980d71412015c5a341b380a2014c4f640d58f761cd436186c7166614440e680bf0d8a2cc435c856506fa0dec318825f023e270c296854b0366026c06a80ed1151046e36286c702362cc2093c6c50d8e2cc417686c31666181c35c87ff0cb2197438c80d911f215841be8377029a052402681270237047408d8b1b0c62097a026c04d009627b2093cf030015036617681cd098e03ec09f40bf8d861b1c59986c5166201c45dd88f9039e131c17980d914da082c130820b002a1b1c09389c3017e2eec47c81cf0ab60df41b88197029e059412e800b159620540b3833d0dd22c9c39985290369097636186c716661b1459880d914da181c18e8015017e1ae40b2800b1596059c59385050cee1a72105c6c30d8e2ccc3628b3101b229b43038015024e270c05f8bbb11f20bcc26380710d720ddc1b58109021a042c58d825f05ba18ac31f86590ffe1b7c39582cd12ba0a2400580f704ba082a166c1cf0a2203ec57e42898ab60df41b88196840b2f845ee40d981b200541bb83711cc60ad42bf826b03e9036600a86c7024e270c06c80bf177623e42b2855b06fa0dec1bb8371056a0ae40ef857f045e07a451b820504be042c144821505960cec166812f01e6065c048827d01dd0cee3628eca859b1b143638b310ac2154c5fd84b30eb50b2e36286c308ee17ec30f42898d8e049c4e18bbb11f2097c08580d9017e1b1459886c30ac2154c2b985950b26187c23b84af163604dc16542058d861b1c5998321024e270c06c86c516622eec47c82f3039e01c435c820514aa0d1c1448ebe8443200c38d40bb8aca0df41bd80bb01dd049e05f837706d6088416682dd024e3942166c0bf1ca21b1c1b5855306fa088406c82d70386053c31586c516622eec47c82f3098e073c03886c316661ae40b080f712ba082c28883230c06063c7838658844303643638bbb11f21b1411085930c8a17dc2ff820b8d861b1c59986c5166215842ad837706e20ae423e820a8443097c05f82211ca1)) (q (ReplayFast.packedGroup 6 0x14e1e5802d01aa07342be86030d861b1459a804b0d72014c02b88ad141e0a5c217859b18ee31a42148c870cae17dc400861f10060e043838b0300f20382214c6c30ac2154c315848d095e2c82201c6c312c2180c3628b3500961ae41be856106ee0aac176840311fe0534016846f08522bb2237c42b0b32130c50b442986fa0ddc2b0814d00221b0c362862312c20e040298057160622b44f9807914ce026406c440381f62f421a1c2dd0685100612b8096871f31a463b8bf7091e2c82090c6c50d8615842a984b102422aac323824c86870934555433b8bee15dc0ccc5850ae902fe36386c50aca154c20f8583075616ca019c03315d901ee36186c5166a15842a9837706d612cc16e8b2104be18c40888bfa809b02fc0cc85650ab60df41bd83710336013407982cd008e036403d8e7101e10c86253813081b3036402342cd8d8a1b0c1bb837100160e3c00b82b50c4501361bb836b009a097c16e8121059717dc0d8426180961b0c2e5807712c1063600883cb072d013602680d58afa0b2a026c2c101aa0df41bb856102920dc42ad819b017e180c02586c50aa612cc026824d059a172c0c6895f04c22542166c6c5147228bc130c63104c1063616080d50ac2154c2598603017e0dc42ad837d03360ddc0a4804d049a06640a786c5031a2c7c0878bf8849b1b0c3a382611641063626382e7039e012c35c818d0a220c8c12680fd0d42166c2cc8817103e1b7c37287ff0e6219640c78631145e2c344fe8adf00ee01f43d58381113d013602586c50d861ae446588b511fa23fc47783430642144417485cb09720134350428f839e0bcc263813f167a19720c6c51106461a840c6881f05131f0c398424d85e629fa0dcc6c70d8a100205fc28f03321b1c36285610aa60df41bb80bf03722a1c12f80d518ae005c00580f301ee0a240a48c5f0966093416681e906860d1c19d84018b0e16d21a3c3cb00bd0cee2b2837d06f603c41a3833b114d0d1e3628631021e2834455802f16a50d0e36289ac8677012c3628b1f073e27f2166c6c50d86188c31083810ae60eda144c0f301ee23920dcc199017e0a3c2ca81b9008e005c00580f301ee0a24158c5f70ae90a2602586c30ac2154c1be837706d612cc62b814905ba172412f8747164223fc130c10f17f506e62ca828f0d8a1b0c2b0855306ee0dac33d82cb001615d407985f709660b741db8213070207a4311419986e20dac0cc83130bf216340d8c57d0ae906662ad837106fa06641448261059a15cc12a81b10372301406bc0d712b224fc0ab89188373154c1be836b03863b8406183b9076a04a41c2800a81af035c4d08153158906c62ad837106fa066402586c3008e0cec0d885c9056206e219dc04b0d8625844ac893f0cee0c1e2e48c92859b094c1478ea085632cb40aa8ad0851f0dec1b8857f04dd0a2636185f90d1109862ad855309f909765c98c0b02fe2f62114c0f50bf6388a0f7c6e70e7106c66078b9502fe2f6a091c3cb00b9046e02586c5159e166c4f140d782aa05444df40d58bee2a4a05fc37b06e209ba03dc07b10fe01f4444407b80f201ec491404b8d8e156c1be8371017e012c0cd895c809702fc363856506fa0dec1bb837106d6012c08480d501e21d9445488f901ae011c03c8b47027a2dea06cc2631729035e2b280bf0ab6102206ac0bf0aca156c06c81ef039a1b0c3638b330a220c8c01680d716220354091818f023623e43628b31098e0bcc0d880fb14da012c08480bf0aca0df41bd837100f201f44548a3701da0064137800f03d2002c114827d0422048410641ef8d861b1c5998511064600b406b8b1101aa046c47c86c51662131c17981b101f6398c53641238d8e00b406b8b11023623e43618b330a220c8c06a86c51662131c17981b101f629b41bb83710e0a1cc4372881f0e561b7c3ff87bb0d8e00b406b8b11023623e43618b330a220c8c06a86c51662131c17981b101f629b405f86b90aca156c1bd83710cba19643508409008e098c13781e913da2e2c05f86c7005a035c58880d50ab61594204804703720dc41bd826304de003c31586c51662046c47c84c7009604243618b330a22073435c85610aa61004091854b01ee124c2598b1a83730ffc5c141b1839a06c206ac04b02121b1c2b0855306fa0ddc1b5814f0386270c0a980d5164d035e02581090d861b1c59983230a221b1459886b90ac2156c2a9837d06ee0dac30284bf0372053c0e189c302a62c9c27e84f90cd6111434e881b0dc21ecc23780fd01ad06e636286c716621b0c599804b02120c8c288856106fa0ddc06b81b3897e073417980fd0363050c550818c824f0ba41a0836282430ddc1b582d90b260b7208dc04b02122daa06ac0d501af052447c40d58d8e0dac2a9804b02120df40e189c30d862ccc3628b310d7215842ad84c705e604340858b1b04be114425984fb0c56190431f866b0aea034c3038a6d0b021712069c3230a221a74026cf1d0cb1012e08d804b0dbe02fc36380d716fe035433f804d01a62c441c08ae681ab1b0c3638b3300961b7c39580bf16fe03541bb8371187a23e415a82cd14d9035e06b86c7017e0dc41bd80d504de28dc2b2837d00ee096c4548be701da03c433f825104a603cc13e8eff1831035e36380d500961b7c40b86c316660c8c28886c516621ae451386a1151e) (ReplayFast.packedGroup 6 0x2fdc09388ff007601044568a0f052e0bc42f587e70fd22014060865a824f1b0c3628b350986012c2cc842b0d7215842a982f3021a2c8425a862b13ba196a01fc6c30aa60dac1be80b50036071c4e281cb003e00b402586c5166a02cc576859908561b1c35c803f0b7622b4020829711fe17ac36186c5166a0bcc261804b0b3210ac35c85610aa61f9c3f587e90f86201438e878f0cb605041e080c18c56125409240b580961b0c3628b3501662bb42cc837d0aca15841bd837701de22b40608029029623fc01880b516d1030602586c30d8a2cd40598aed0b3215942a980c1176e31a420f840f1615030605980b58d8e1b1406085ba816715942a980b30756107a059c6c30d8e15942b08b0b016602d401483d90b06176a05ac6c3161602cc02988ad06fa15842a9837706d6052c0e388ff138a027c5a5802f141e2cfc2d38c6c8167012c21086c300a622b414b81d10d8a2cd435c837d0aa60dac016801b0086071c50789c50b36027c2f580df0fd6020e3e1870a80a70df42b2837b1c81013636186c5166a012c35c8603009a165c0298f0311fe0bcc263865d1002200c3f28083007e251c456403f8d8e1b141be856506f603bc01f803d0b75020e04180710d861b1459a860300a63c0c47f82f3009a165c35c84c70cba200440187e50e0e073c025809b01ba22b405980b514b22c2c14684210bd5037614b842f01b9020e02586c300a6020c45682970d721b1459a86031e0623fc179804d0b2e131c32e880110061f943e4408386fa15941bd80f1003203b2029c04d00a60f5c0414125896a2c82041c37106ee013402986c70d8a16ec11e857d0d861dac2d940538d861b1459a837d06ee15840a688ff098e0bcc301804d0b2e1ae432e81cf0106014c40088030f7a0354092812707022c0c02584270d861ae41be855b0aa60dc4798819712c2143c2a584f9165a13842728c08824f1b0c02981250d72180c026859706fa0ddc2b0814d11fe1b1459a808302120a3c2be855b06e22c4c1cd80fd12c2065c07982cc824b0e141c4835e8107014c02683c90d860df41bb8561029a23fc06a808282431b142c28642810715842a984b10d8a048403d85f70c8501ee361837706d60d0a029c6c30d8a2cd4301837d06ee15840a688ff05e601342cb86b9098e197440387c30e3e200440187730afa1b1c2a9837b06d62bb42dd85b30ae616142c385890c4208fc77381ed14760b6c62b8aab04c62c0c02984b50499014e3618aab00960a443628b3511fe131c17981cf0d720df42b285610aa60dec0848141006222b407880ef0112002c4b080f5063e12bc0938895026d013636186c5166a012c1be85610ab60ddc1b8804d032e066c0298125029a23fc03d8aed0b322f645b48031027a22b45fb80831e6101ee36186c506fa1584092805306e2156c026819b032e15f42b283d9002a0354005816102ce03cc4e28b2d00f617dc2c8861f0c860e041d38b0307b62c2a092c05306e2156c1be804d0336065c0a786030d861b1459a804b0d7215842a98377005a0034005816501ee05840b380f315a22714596814900f60cf40e5852911fe18ac17984c70cb21ff4412873308de06d4576810d079614b2029c37d0d861b1459a804b0aa60ddc1b58f0311fe014c00e801b0032071c4e2812515da16645fb810b05b22aaa092c0530036007c36186c5166a012c2b085530086035450784b10b360e3a029c6c31e0623fc3628b3500960df42b2856106f604945768b3f07b2283c012839f01de22b2026c6c30d8a2cd4025837d0aca0dec0268f0311fe014c09282e915da03c459f88ad08070e7c50740538d861b1459a804d1e0623fc17989610c06012c35c802d00a611bc57642e98d86013478188ff000a25841be85650ac20dec0928aed07b210a401280ef012504963618f0311fe1b1459a82f30c06012c35c837d0aca0dec2cc846f17b200c409e88ad0e5a2fda08fc00d001501363618961039a180c3628b3500961ae41be856106ee03540268aed085616642618bd918ee100c016846f07860d6c1b082e905e20bcc3c4878f0f162aac50788ff104a1f0c401805102921ccc4038707115a0424092811f0caa038459089c502fe12240da440380961b0c3628b350b3231dc5ec837d0aca15842ad855306f60ddc0a68b6911fe00c409e88ad17ee03c472880f309f2302c2748b2c809b0354361840314de25840e686030d8a2cd402586b906fa15942b0855b0aa60ddc029814d07b223fc02682f3098e00542148b03012e109c2878af7141e166c5ec8b6918ee197409e880117ee200c00587bd01e6152c60584e309f22cb2214c0d50afa1b14361855b0aa60e04589861f01fa17e45eb8be309ee139c59640538d861b1459a805305e20bcc507805711fd014e1e5802d01aa180c36186c5166a012c35c85610aa6014c47f84c70916166c5078055115a0a5c21785c50cb218ac2578b2109262c0c1c08b1301fa2f5c2148bd489270734287807901c21c34384877b0fd21f1438e854b092605022e2c04b085e0a5c36186c5166a131c0e68801100e200c3e187070e3e03840a1807901fa2c0c1c08b1289171b0c3628b3500a623fc26383cb005a03540e6860300961ae42b0855317b231dc32e80fd1002201c58988030f860e043de871f16060504213850f0212122c296c4b11641)))) (q (q (ReplayFast.packedGroup 6 0x14602b804f009a1b0c3628b3506fa15841bb837100a22f741eb814d11fe01540dc40578012013c361837d0ac20ddc02883d7029a23fc02a8b1301fa03044b04055809a15842ad847d08b2114c07a812100f501460278579009a1b0c36386c506fa15842ad8377073216cc23e858508a603d403d814911fd013e019809b009a1b0c3628b35009615942b0837706e2013c0928b13097e01dc2cc859b15da283c1ec805500ae00b402888ad11fe074421780df05e61c243f4871d028603fc0c540778d86049458986c5166a013403b8c84824b314402780330136013436186c5166a012c2b285610ab616642cd8aed141e0f641c083890086015401680511606002c456842703a2037c386877b0f8a11f4229845716422cb42818ee4816b10241ca404f809e012c36186c5166a18a457640b384fa0952027c033004a0f2c05a801700160134361837d0ac2156c1bb8371016603cc07b8149024a0ae423e804f11fd02ce02686c306fa15842ad837706e205340928197057202cc47f40b58d861b1459a804b06f60ddc1248a0f0b3602d206cc6c70d8a161c04cc3c90a6100fe2c880d8806700fc04c83c9013200cc01f86c30d8a2cd4025837b06ee02d42cd8a0f0796092204cc0330d861b1459a804b15da166404c80b5809a321461086c306ee0dc405a40998d8a00fc36385870a6100ee178822a806700fc02686c306fa15941bd837706e200cc45680ef01da003c1e58581072e022c15c81f8806700fc01983cb0d860dc42ad837d0066003c04c819b12c2012c067803b0d8a2cd42b0837715da016c02e8599029208f4798825c813300b4025842f052e074401f839d0d861b1459a807101c21c343bd879101322bb42cc84c3078102661e5803e80ef0ddc1b88140806700fc361803300e2004c03b8aed01320f2409241b996260506304818a824b01345ee86c30d8a2cd42b0855b06ee0dc41028591057229bc3048b1308fa03662ff8e3681331b0c038807715da0df41bb8561029a23fc067803f00761b1459a804b01820f2404c840280ef1b0c1be83770ac2053447f86c5166a049c02540338d860df41bb8561029a23fc0ef803f0096156c1b8819b0282258407e80fb162629bc2c080d900ee01e451d8b0303d20e0450781b90065036636186c5166a012c1bb836b168e049c0178aed141e0e045c380d8807f0134361837d0aca15842ad837b06ee0dc401f80ef115a04940a6819b11fe25840a080fb03170ae4537414196f62d3c0688b9e824b00ec361837d0aa60dac09289c5038e071400a8f30824b1b0c09280710aca0dec1be803f01de22b43628b35009615841bb814d11fe00540938aed07b215e40a0802f141e169c04c8b9f17aa027404f8e7b1c362f320a0c03f0d8615941bd837d01de22b4092856100961b1459a807106ee053447f812715da0f642bc80150d8e2d2c5a7809d013e026452c8b0b0bb216d2093c4c7085e0a5c0e88599006203841e1870d0ef61e42092c03b1ca21b0c0928aed0aca0dec1be803f01de22b401d8007009a1b0c1be85610ab6154c1bb8371029a065c47f8f3101ee059c018847d09622cb45b28b13088e2c82092c03b007e15842b2801501820f64361837b06fa03bc456855b0aa60ddc1b8836b029a2d3c0cb88ff005e3cc450781c71792169c10389c502163b0c55540c1809a1b0c1be85610ab60ddc1b8814d032e23fc00580f71db20ae4027cb1301fe29ba01fc03b0d861b1459a804b06fa15842ad855306e20dac016803f0b32166c5768a0f00a2015c02a804f11fe22b40e782f3098e10bc06080e11d6e1c2c38687090f861dec3f487770f8a1c740a08109038e27140868b210962049404c8eed032d026602686c306ee0dc44b080fd01f62c4c5378381057e07a404c41258d86154c1b5837d0212071c4e286b90ab60dc45bb819b035606b44b083630316152a060c6c300961b1459a803f0b322bb42cd8a0f00aa22b402b88ff00a200b41be855b06e201c406081250336258403b80fb147607a4537412580e2012c21786c30d8a2cd447f84c705e6073c02686b902861c7c3e187eb0bd23c044b0826100f228ec58181e9070229bc589860917b90306038804b0d861b1459a803f0b322bb42cd8a0f00ae23fc5e8804d0d860df42ad837706e2066c15f80b392c203ec537403f807e0f5c01f805100961b0c35c85650aa602cc2f58421083e2c2a059c03f009a3214028802d0d861b1459a837706e21f9c3f687e90ef61d5405988ff00ae283c178822b03be02d65ec82bf055a29ba059c71d100a2cec63486c30d8a2cd435c85610aa60bcc263865b028218ac24a81090249014602586c3052a0a5c5078055115900fe01686c30d8a2cd402586b915da10ac261803f11fe0f0c3c787c30fd617ac70a8297141e0144456403f807e042436186c5166a2bb4261804b085600b40e782f302821c843bd8791078500fe3618aed005a0df42a9836b038e27145b588ff007e049c5fb403f8d862dac47f8aed005a1b1c36285bb047a02cc36186c5166a0bcc026804b0d720ddc1b882bf14de00fc23740b38d862dac47f855306d60df40e389c515da00b40938be6807f1b0c2a9836b06fa071c4e282ad024e2f2201dc6c30d8a2cd402586b906fa15842a9836b01662bb42158599098602d4016801f0036071c4e2803f18d2) (q (ReplayFast.packedGroup 6 0x14e618858b18be160c62880450842052c778858d0bb2014c0f6840f1891014e022809b06d610842c5837705b616342c185d90d8a0df42b285610aa60f64008848b051a002c25a8457038e014c0f5825f0c5a2a34249c98b013e224a245c561008a026c1b584210b1a160c2b283d90022162c1bb82db0bb2052c36386c50d860df42a98371001203d407b84b508ae052418981eb04be0164129862d0cea2a345518aa71dd2172454144898ca218da1cfc9a5013e22620f6c6c703da0e7c2cf859b15ad0e7e36386c5160a167456c427584ea0e7a210c58d0841109e07a81388843011404d86c70aca154c20f85de877b0e9431b8783071f1f843fd41e783b6079a1a1c7e1102109d6319844683fb0df42a9836b038a03cc0e3414b8b1a163c2c5814a83db1b1c362842083d71b1c36284268297160c1b5837705b607ac0f6814b03fa09d41a180f3051a0c1c271838f088d0d0e2b986c30d1212241a181dd03fa0dac1bb82db0ab6154c27d82e90ce60ef410b8e8a891331d42498c96877b143c2d3838f8c66317a13ac14b06861b5413a43438b8a30fa13ac583029607f40f6810903d60dac1bb82db0ade1ae41b88313029e03cc146830709c6111c319852b068a2d0461f8c970d6e077441687c30e6e06d413a824b18521b340ff85bf1ca909d636282750912122c0b78962829715842a984af06d60ddc16d81eb029617642c181ed077a3bdc1a1855b0aa613ec1c78c62877b140c1b8836b06260d0e079828d0c520c1e1bd83770482091c0078e5e851b15942b0867f07b1052e2c186c70296177c6398c3f190e102c31141ed83d60dac1bb82db0ac2154c257804501360df422b81c7051a097c022809b0d8e1b0c51e8a971536261c2ec8a89013e223c0f682531dee29c433a8671060e2a020f6ca3d0d862a6c3638a97049639bc50941eb8b060dac1bb82db0d8e0dc413885df04a2095420585e9021217b4189864101e617ac0f584e303fa111c0f68633187d07f66348c87091a31da0f6c52b0692053c022809b0ade1ae42a9844703fa18cc5a08c7318fa1adc64b8823105a20943e187b90e6e06d41de834303da05bc73b896886871b141a143bd8d8a1b0c33784dd13d6282c1de8ee48bdb15cc36186870622136c77f8c330bda30fa320c37106d60c4c07985eb0c5207ae1bd83770482091c0f58e5e8c5315842a984af073e31422f5c5650ac20f6433d8e5e8bd30a34022809b0aa60df41b581c708ae09c4128837705b6158425786c70d8a15941bd85eb152e2a64076826b048217a4628462383ba1b1c3628a4d149e0e942cd8e7886870d0c500859913d11716619848d18690e7e362839f0b8917b67368c348bd7223c04e89868bd3166c4eb4493891a31fa1cfc6c509261d341cf40458b1e01122e3c80d0efe0e82042c08504dd17162498add0b36279a2dec1e70ada3c1439d40458b1a01122d3c6c500962cac2cd8a048a63156c2a984fd0a5b03dc27b42e985d20b34361825f05d219c454f450f9cca3132286c6c70d86012c5928671157d011602285730d861a24281c311145230c2244c6c50911139600b81f489131224245827489873a1470b438f8d860e3c1668abd0cde2aea237c17f125d0e3e361838f157101162c5804486871b1c3628ae11646167c4ff42758d8e1b14237420383ba080a022c36b06ee0b6c5d786c70ac2154c1b8858305060954189814f008a03cc0b8816b01ee12d422b825f04ea0a36146850318e50a3627284c284eb28f454b8987152a0d2414681cb0a5206dc13a87370f861d82022c36b06ee0b6c2868343008a115c2238c508a07319c2488bf089cb123424a8bf289271b1c249445788ae30c2271c40318a10e1636386c50d860e12261cc7d091e2fea249c9f90e9a2b6a201c6c5009627b4201859d15d5122e2cd859d1491122636189d1139e19bc4e5446f94a627342cf8a46808b06ec010804500f5116607981bb02f5111e36386c5088e2d8c53d859b14f9115e62f82c717dd111e36386c513b2276c2cc89d488533954100404580160df42b08377025e01140a64427952e275c2cd8a98884327d44fb859913c9100e36289ed1419052e362814b080618bc3168a3c88071b140a5825f0c6229421e0c021037603321cfc59913f50e3e58a8671162d0e263e8856c870b2cbc503859f15c90d0e2b2856107b20bc600c8e7085d31b0c12f8a730cde29d2166c67d0cee00ca14ac6c3008e2ac43378aae851f2e6c1ff8c9284c7077474540a18142220c054888a8143027c050897681632bd457985cb143d018e0cf80b100061b3c37f406180c600140304261839a03f4177814284bb0ccc0a0424d854603b20a5ca3f14ae293a020c0410295081e22182a901dd07b6218841e837310e428a856883371b042f5418b8d860c0430a8664828307540cd412586461a7a090c5fd033103fe00885790b7903062a68551081101ee01080c480ef074403c850f0321015e1568d5680ab0bcc263854b15e204fa028c4cf0291013e0108f30809b17f434440338066013436186c5166a0df42b285610ab60dec1bb83710022005400b819b01e20afc0a68961115a29bc47f80fb17ba2d3c304803116260e24576403380a2002c361837d06ee00cc01085610032052c47f8023009e03642a9836b05b22aac5f7810f164212c425a85850cf1) (ReplayFast.packedGroup 6 0x2a14061812d038d037e0e886a10d3e2b5411080df06c2050a47ec51309f923e600b839691df00ac10a48e5802a0e6246ac60109ea03dc23145a18ca21682456c13b00bd22ae5fb8bf506fd22a6374879c914b1244225489f858e080244cc47f08ce118244ac5830ae9224e27a80f70f89222e196829906fd20962c683b490031a3c34485171001208e5c88b8f06fd2046328860c854f005c2c08811054e0e5c40dc43b1da920661c78748902b162440a4817891a0e8a40ac23104211dbe3b786b4902711fc1dc4811802e16042fa82a7054a07d2406c43d0499202e23f83b6900f11fc1d2479187ae1e42402c4a70cd20edc21983b70f8a0f343f0441188221eaa401c68f0d0e0cac3144801866218a2386c2fb0bd90b8e207870c85bf0b8c1b382de8e1b1c341d047ff8c62168a3fec2711c2d1fee11182008ff315e41e483968fe315f423b839a8fdf136c23f87c48fd30c0c2f6478d87861e3435047e78f92118a3f0c4ed09e215a23eac7d90f8d1f4e723879a8fa311dc3e7c4610f93001c1cd47c58c0211923e1c78507451efe236844a8f7b17e43ddc5770ae91cc627487308f733a8c1fa47b78736119c22647b380561dda3d8c01107960e623d5c3c507691e7e2c383c907691e6e10e81e28f23004475a478f88620e5a3bbc5870eed1e2e00a839a8f130b1c70b419d88160674066477f8776119c75a477b9c720fd23bcc40b0bc11dde1e483b68eeb0fdc233839a8ee715e400a8eb5072e132428c85688ee313342f6476d8776119c1cc476b843a098a3b4c7190d691d9e1df83a28ecb194430747138e2615b23b1c40f0ec30fc471c83a48ebb04f43adc1150e2a39d23acc1bb00f51d5e159822d13e51c462c087108eab101c1cd474f81a201fa3a6c40f1c591d1e15586248e7736ec37e8d1a8e7310d41538ed48e6f08940f1473588fe102c1dc473389d20ed41db840b08fe1cc61fa8ea30dfd1cb63d687408e570a1c1084727866a18a2390c40b07691c7e23383948d9b034471d86cd00fd1c762fc81b08e371fdc31b47058b1a1c1238cc7c110591c5e2c0801707351c4e3d6844a8e23005c0fc470d87e20eec1fb83968e171b2c384ce2707451c162fc8e8c8e070f2c00f805a8e030ffc1f846ff89d2113a37ec40f07491be622784db0d1d034e35e80d280ab073c02a46f7839a3a620d9c50b036509862608260868f00441a341238022048a092c6bd02491bd60e68afc8ddf1b14758465d8d7e197232dc6bf0cb5063e0e6818e832307340c846b38d761aca35ac6bb0d691abe35d86ae8d631aec35840db83a2036a32cc6bf0cb1078e0ed81e283cb076c0f240e183a203820a1c1cf028504fe0e7813e8d3b1af434e40038eda000a376c76d0e2d1ba63b686f88dcf1edc38946e58f6e1bda371c7b70ddd1b86401878a8dbf200c3b446db8fc21fc236ac7e10e4d1b3e3f087108d9b1fe437a46b7901a1f52355c80d0dd91aa640587ee8d4f202c3e9456d8f9e15b22a5c7c50a951a863df854a8d3f1ef42a546798f76152a33bc7b90a950d8e3bb83628ceb1dd41b140038db6000a12ec6c7007a176a0dac1cb036906de0e581b681bf074406f420183ba08020ffc1dd03fd0236046825c849b0764126405183ae014208cc017023103760e880dc8ce7076c775466980523bba333c2fd1dcd19960098e8e8caf1b0c754465585fa3ab2078c1d901e103ae0ec80ea81d3076407440ef83b203ba076c1d901d906560ea8194838f074c0e341c383a6070a320c6c11c2905360eb814c828f075c0a3414983ae0522314c6c30d55188e36286688c431b1433345ed8d8a19920e0c1d3038107160e981c48bd71b0c35445e98d861a9a103c1d9040d176637182048b8b163c70d45bd90061d3a287c3630a963b143bc450386c61dec3bc44e38b1a106c01283b8895f038c063449383ba394a1bec48d06f9122e713873c88df09bc128442184fa008c066437d89ce39aa183c06d1c7d0ba6409879a851b09f4011821484eb0c4412a404d86221b0c02642058aca00f436385db0aa61774141841e83fb38ac1d041978af215d20a5c2c108fe130a029c76d0e0101160ed85bc808712541d2404184ea100a01ec58d0b1e014c0a580450d8a15842a9837b06ee0dac2c1858b0482091c16d800f040a010c020819701ee0c1c0058457096a00f412f849303fa18b42078c7283fb261c04f888e832f160c2c5820500860104029814b0ae615842a98197060e12d4232814b008a156c2a981fd1de213f20cbc5530b1615840a580f5096a115c2c182050086010436385df06d60ddc16d837b00a60904022855b03fa3bc477f84fd04a60ba40cb8c9683fb103c619419784be014c022809b0ae615bc36286c306fa15942ad855306f6092c13581e90d1203b431084fd032e0ba4644404380a6011404d837d0aa60dac0e381fd060d01061bd805306ee0904123800f06d60b6c36386c506fa15842a9828d060e002c22b84b50082010c5468a8b130a23545448a77021a16645fb428d86d60ddc16d814b06fa15842a980f508ae12d40a4898511aa2a24086828d17f50816022809b0aca154c20f419786e20df42ad81970d8a108424986510c5a0814609846f172d10863178633136e027c452406380d6018a146c6c5051a2c2412f428d8c5a18cc54640538b1e014a0f5c01d1ce1))) (q (q (ReplayFast.packedGroup 6 0x14e74080ae80a301440968205007a1b1c2ed85710d8a15842ad857d002a014c321803f074e0742029c051025a005405d85c506f60ddc2bc82410b861b1c01e85dd0506081413885db0816046c61c8bb718420774036838904c6014c19c80af003e033c091411b8cd61714102803d0d8e176c08d89ab052902ee09682050d8e00f42ee85db0496025404b80bb02ca2582028c5c30d8e00f42e282050bb615c4362837b06ee0fdc2bc824100a20ebc32189ab0d8e00f42ee82830b8a176c2058c39176e07740368e1e80a317141bd83770af209041c1838d072219ac09682050d8e00f42ee85710d860a5400583b713a20144125808b0236048c60587a11902308419c84eb0d26280a028c12d001600f410283b70d8e17742ed825302ca014405d809085db272457c42958a62002a147c6c3008e2bd4338829483a311f41ca412d8ae21b0c0968689009b0c442ad86c30ae21a1c2a984f914521a2418284db0d8e00f42ee82710bb6102c1bb836b0b8a0a0c0268c011752071416d87231cfe2faa058c6c70d8602c2096c581025a0a3c2be81d119160ffc5cb41d18af2170c0e88c2319021b1c01e85dd04e2171461d8291843e098a0e8c57d0d260ffc1b5837106ee0dec5c2826f0d8e1b0c15f8b7b055a28442e68a6a825b0dc41bd858104de15942ad8409007a1b1c2ed840b0d8a1b0c1bb836b10de04b46498c2b17361704034825b07e2289451187e30f2504b630186c7007a176c20585c3068e165c09686931846272c5ca412d8aca156c204804706e20dec13786c7007a17742ed86c50d861ae42a9837715f6289457f8291050603b444e81d1085e0adc0cd8a650fda1f9417683190a063b0409686ad0cb612e4577434786e20dec13789870b8a0d1c4d68c80868f15942ad840912a20d1a4c3c5650ab610243618a250b8a2542437c5810d8e00f42ed840b130e21bc2e185791842272c5c9498786e20dec2c0826f0aca156c20486c70d8a0ddc1b5859713b2324c6158b9b04b617145108a230482271a1a3c59706f60ddc4c3834693b3170c363803d0bba276c14189d900da2dda4edc06913b300f436385db08162a9470f4951807a1b1c2ed840b0b861a4c5ca89511875274601e86c50ac2154c1bb836b01ee03cc25982d90c89273672381e493931b143618aff0b96288a4e1c06f07e9166e0158212868f1b1c36286c315f627c42cd8afe84170f2c1a3820b076d1f8e30387e2938309c412849ad9842096c5c9495b8096172401948e5804e0842437cc890aee3252429c0191dd91f8e72381e68f9b0074005472380d61c8a2e3c5c11c3d0e1620785c71df905860b08e50855f18b41574169840a05a463187210bfa1a5c62b838507760dec1bb837106d6171416d87cd08ae00a43f1831101e63944129800b002e09ba3f1c03d1452300461a806f0b821cca3ecc26b002607d23e6c5970d8e1b1436185650ab60dec1bb8aa71546111c2e585c904822854541826b08111c8601e857483db165c2e881ec870b17141c284db0e4205a4631479987ee0632390c03d0d8615d434585f90bfa0c443908a29187d1d461a586b48e5317f425947218ca2316a2cec00f13850e160b4803d070a324c2ba85f90bfa322c3288c8e870b16641dd85970d8e1b0c2e0859d0709174601e837b06ee1d422cec5c10b3e16641dd85970b3a0fdc2e785d08b3b05a41dd859d0e421b440ee85c518811c8601e800100da15b45e28e3d040a009439083ec8b3b16642cf83bb0b3a1b44724856d00da396471e83ed08161ca23a8c3b5003e1f32394c03d0e52119c22688e50d2f00f434ac6010ae916762cb86c706ee0dc4000885307e61d443f187930f32119c3ec8e590ba6113412b8aa5189a07e406a82b882d30eec335859d0096315c2df89d10ce219bc34a869710de05a42cf89cc91cb2ed4102802507691ca62b2855b07320e4c0dac015081105a602586c70d8a15942ad855316462b1c57c853109fa05a40b78409029e256c4e08071002a39441cc834b0a66063c4d687291e062c6455488f7021a06d2437cc5713a216741dd86c70d8a0fdc2e7886f146a19ec1cb486f8b2e0eec2ce83f713a2315c2e7859f0ba31b1c1cb867b11ca27221c2c38510de17424e8c6c30d8e167443783bb070a315c2df85970ba31f1c3ec85d107ee23924e7c47f089d16762ce85c3139b17642e2827104c630c23eac7d50ba923961cb87e386f60ddc3f1475191ca1d424e5c1db1ce5271610f81fe938708bc0fa49bf855a0792026c205007e156c2a984f7009a13e24d6c55b0aa6114427b49ab86ee0dac16d83ab0052169e22b84468a1b087c0f18e8703fd0b3612585d88237143408d82cd0b4d269600f811e9343084c22b41658012001c2ad837102ca3b7a4c3c5c50481143636386c50d861434166866f15922b342cd89e08a1b1b0c28689870b36280c33889de930f1b143618b290ce22b024c2c3f7072518d6328863492d301ac36b4963803e0eda028c3770016017c08e805092c3007c005495f9e3619e24aec4e7089d18fe31f894692a3077473947518aca156c1bd837702321d4405a474f80ca1d3a366c0650d99251e1bb836b05b924fe39e8e1d040124be35b85a28b8f171c3ca492d87b20e5a47fc22f06c30074108433986722da410f8b5a867308741128c38825b0ce41a583451356) (ReplayFast.packedGroup 6 0x15942ad80d9191205a40e78ad315d22b8c20485cb04d6286a0e7c0bb040a00cc08486c50aca15842ad837b06ee0f2c7528b73039e102407888e3113600bc12f41cf809a05b43ec821704bd06be09e8be282db00cc0b681cf002a00cc08482050082013401e86c50d8615842a9837706e20dac00581af011215d42fe85f905ba12cc15b83b70b8a0e0422b8a91154e29743058c5a835f081406c80bb008200f412f8217041606ba12fcc570b8202ec2ec85c504e2098c62041cf840a0364102804d031a073a0f6c0330212013401e86c506ee0dac2ba85fd05ba2a0c2e28456839f0dec01986c5021202ec020804d007a0ddc1b5824913de06bc2ba85fd05ba268454141af99122dcc1128c2c82db315c36386c50aca156c1bd8371081209bc1764033817600cc6318089809a1a5a019c04d007a00cc7578088806704241bb836b05ba022401e81090aa6158425985c500660134361837706e215d422b85f90572317c3168a9b1e26296a0b0c94513520544557412781ee13d40ba40d5920625c40aa896e81a7114427c40b98622094a044c0bb18c5012e361816d02d61a2a023c041001500ce084855306d600cc5b58089038e070c02383230171011e2b2855b18ae011c204809b002a01c402580330b9602ec02086c30d72034c04788b500160a540e784c702da05ac07b842f024e03744ac868b04be150463f84e10a95034e0b08922817315942ad8c57008e10240a7809b002a01c4019804b01760814020803d02fa14440c7872f05122b5440f80dd0d3a180c30280d3011602e440980d481a715842ad88a31dda11f2044c5650ab6315c023840900e2012c01985cb01761ae40698089035e230445a88cb03960c8c288818f01161cbc1448e9710ee2b5440f8297085e037434e81ab035a0d8c3298678835f022406985650ab6315c023840900e2012c01985cb01761ae40e782f3098e06bc0f681ab035a0a3c14a83230a22063c1448e9706c6179c33c42959246022c43f428f835a06ac03684c705e6073c2b2855b18ae011c204807112b600cc02585c10d720a5c2178127013e0fc43ce825f0a1e0c8c426800284bf14442848943070225320f6c07112e6246404583230a2222140c781270512269c40f83810d3a18144d941af8112034c2b2855b18ae011c2048071009600cc2e581af12e6246404583230a2222140c780dd15aa1cba0d7c4c705e6073c2b2855b18ae011c2048071009600cc08486b90216043412f80d5011607b414b842f01ba1c1c56a8ec1035e19643158946835f1a6c34c8675035e1a820f6c8a70c7e07b206ac5650ab6315c0238409002a01c402580330b9602ec0208561124628bc1918511031e0a2440f869d0c061814516800b08a611f2044c5650ab6315c023840900e2012c01985cb02120814020804d0d8a1b0c047808912e6232c444810b021a049c12f8a2f143a18fc1d383810c3e28ac0638a2d013e18145de40d38ab60dc40a78edf0176013406980d5051e0a54328869719290a5610280d90176013401e869519110a3e102803f017609760268697192d034e0a780330176156c2a984f9051e034c302825d00de315c02385c1040a010401e873309d20e04587428f80de315c08485c1040a010401e85610aa618ac25983b908163134248873081a7156c0a7855309f200cc05d80d309d2097663e81ed0bfa31fa069c95911ea0bcc26380d283db0134390404792b6011a058c6c70d8602c450f8a330b9228c2058c2570d8e1b0c71080b083a3077421440bb840a036462b81d10176013401e85750bf6316a0e8c693017631442e1804d02d2081401f803d0d8e0ddc1b585c50bb209c414185db08160b6c0e88c3f178207740368e1f04c60fdc111818d16dd074601986c50d8619445538ae90c660e9c58e40bb817600540e840bb8b8602ec0f685c50b8600f436385db081609740ee8c3084bb01343e58e5b0f2e119c1f683f7073507b601e86c70b8a176461a82830bb607745da840b060d07462ad866b0aa613dc2e18565081202ec0e881ed172a01a401e86c70b8a30ec2ed81dd1ccd07b62b2855b0812170c36386c303da0ffc12e8e5b10da1724435425d88ce0d7c5cb846d16f507b605882cd051d07462e1837b06ee0dc41b58c79104601a41ff83f310ba3892091c3f50816273c1dc40bf801a3bb2020c205005600a409181d1005600945d4856506f6007c077855306d600a40e3804d007a1b1c362837705c230fc02083af075a16cc2e88c3902d207b420184470c5e0e7a020c1d100560ddc1b5802905c2013401e86c70d8a02fc2da8295008102fe0158377004a007c026837b048e02fc12e41d1809a00f436386c503a216cc14a820483a308140e8829587560972148c96513ae043446241d183f600a40e8812382460ebc12e41d186f60ddc0fd801f048e00a41b582e10b4e07741bd837706e20dac64088ab190e17041638e891c3a385c13885d8808330e40208c3e82cb0eec1d0412d809a17f439041238d8a0ddc1b582d90c8d046e25682da80a32b0c0a88956809b013402885710d861a2408d85791911046e0288c930b821b1c01e85dd0b8a31042c0837b06ee0dc41b58c2b04e20a42026c58100a21b1c01e85dd0b8a09c41bd837706e20dac2bc804d1882324c6448c2b043e170413140518b02014205dc4e71899)) (q (ReplayFast.packedGroup 6 0x36c41c880e71ada009c16982cf04fe174211bc255064e0942073c60503b615846dd8d1b08ae07746d8839101ce214424a8dc505aa164c1688237025a09dc12884e10546099c1b0883519e2034465d436584ee0a94128423788ae076c6dd8851091e36f40ee8db1046e364c1b2832706d709fc128436588ae076c129826d066633c4425817f1a9908de22b80f702070c2411b817281cf042430281db0ac236ec68d8457000215ac0cf8d930466039c1b2836d06120b7408183f509b605dc11bc33304a5040e0ed8dbb1a36067c6c9830908ae1e543c98e270e1e1cec247810d1b7a03dc2ff846102e6119c0be81031a9908ce0ed840f1a35039e0ed8d1b033e364c08486050ac236ec16081dd1b620e4411b836b091e12546de8dc501ee17fc23082d50b260b442328513025a13cc073827710861354752823306c1039e1c88271013a190c269816901ce10d42ee40e7908e20e40738ea486d70e941b58114846f076c68d860503ba36c408688650c8e09c404e883b086e08dc3298868846f081c1548ed50b1e08da329c27103b607746d885e30b1e1772323c1db0c0a07746d8827f10ad18160ed81dd1b6209fc0ed85611b7611fc30283a50f061c5416081dd1b620e442c785dd04aa09441a68327054a04b417b82cf06c235b465d81150c7f04f46a64237846e0d82302c1db03ba36c42f3c40b0bb309fc2c785e08ba3163c2e6c4e1042106d626581b48b8b09fc13a45a7882e0ee22d2c30b04a5156e2ca802b0ab515a6108856584a20d3417b84b88ac3076c0ee8db1005616541c8827f0ab7084417b8255069a138627082548aa714f40e3445783b60e440ee8db108ae14c613f858f0a620dec1a881c704a2009c10a8211059e12e2298c53f0bc1121e136825288af076c1c881dd1b62115c24344e184a212e615083270259121e0ed81dd1b6209f401184838b1e084222bc27d0b1e02cc128828d064e0d4415082f7025908361068447869a09521fcc26504a10e460ee81d503a6076461783910cca100c5c48b5f07f203445d6842980460eba1fcc3f903ba30bc1c8840316be2f3c0ec81d7106204f45f6802701e6005c00543f983ba30bc1c8840316be07540ec866517122f3c60183f902fe0ff441980d11759100e0ec81d7003a003c20143f983b207540118027003a0fe45d08bc717ca2df45a8817f01a220ca1fcc1d903ae0fe45e58b55174a2e0409e80d110610fe60ea81d707f22dd45a48b9d02fe04f441f43f983a607540cf884b07f22d140bf8b4c87f3074c0eb819f10820fe409e8b78880708bc02c43fd83b2074c1d743f983b2074c0cf80d110690ebe13e80c4847f08fc1d6c06d175908fe0ec81d5047e19940348b88847f095c60d81d903a608fc20584210196031c617827100322d7c1cfc21d03fe1f4c3a2423f84ae306c0ec81d7047e09c413e8c2f073e1cf47138e1d03fe271410b821d189e2d7c03083bb079e0e84622439f84ae30bc0ec81d703c6085c10f821d189e2d7c1eb8060847f306c1ba81d903a60de4062807b004a00640118bed188a2d7c11f8c2f043a0e7c39e879a873f074c0eb8e271c3a0e94100810f022222da1c8c1db18350e360ec81d303ae239c439809f11790dfe3c287d686f709fc12a43778a7a07021b8c117074a0dae376878686bf162c32143478bba178439c821082df0d4429c816f03850ce62e184eb07e9021615180848633387471383a30c620802183c0f1053b0a7412842ed899a1882166c4c908a212ca15ec5830f790aee07a84a90bfe118214ac3030ddd0a3e19a85ea84bf0aa4078425d9daa17ac2d287bd0c5107ce46189d301fa246a09bc57b03e504ce0998009026d082e2fe8e9e840b145428c846281df025c04982a301dd00ce019888a83db00cc40241cf80661dca0dcc0330fc106d601981b8835f00cc769416d80663b220b4c0330ad104b6019837e81b30af41b682ba81770c1412a40b180a226f2044c153127901365218a450cde2902023c611089a01063d687f2807f1cb4226403d88160e82019c0bb18c600cc01f8089007900fe2b2855b036900f6019867b189a315c026803d0aea094c18886851cca02c2019c047009a00f401985750bf215842ad80f508fa03cc2a984f918ae17045e88c4d18b6399423688671cb500ce5f786c50d860424019803f008203640b68b1c81b3010401f8c5701b200cc08486c70d8a17240b68b18809714cc1a58edc80830364019810918ae02ec102804d0ac20ddc3cc8ea516e606bc36386c50d86010201fc0d90066042462b80bb040a013436386c50d8615841bb803f0f323a945b98be3027a010647b85c911f500fe62b80d912b600fc3198487092218ac020852b07fa0ffc1fc8033021202ec36286b906f60ddc1b8836b0112208c59c87c1105a012c16e8751131500fe23f80bb040a04b42418169007e09720b4cc7f02d231f2096c0bb08fe04b462b80d912b614ac1fe83f90d721f0441686ae825b2d0c0b48b4081b30364044812d08fe05a462f80d9011204b42488c4c82d300f43628ec6825b010408480d90aca156c0b48409009600cc102803d0d8a15842a9837706d604b425982dd076e26dc54c83cb02163a94476416d809a00f42b0855301121ca42ba404b8aa60dac0e1804b1ca105a60f680d982da00cc62b80bb040a013436386c50d86) (ReplayFast.packedGroup 6 0x139c2268e930d0119662c281968caf00940634653850609d2323c587079215e42db463f800e024a0b2c165072d18ce74187a68c5f07640e9842882370dd40e9836903ae00a4097811b02611816302806500d62e02302cb7500ce2e9205dc271017517d62c181968bcb161c74840478d26011a1d6c3ad050608fc12845d585060312190c1d303ae03d419045d3850609522e8c58b0bfe15d22e6c6930fa916d61108226836f14cc1a581b68ad70c8c34e45698b121eea17ec2130ac615542c9859509690bd60ec81d713aa234c017888c84770bf417a821281cf15bc11d812d04d2039a069c5130a6a034a2b0c3cf003e0ed2268c297085e066a1bdc4d109920eda153c5931d5d083e247844a8073084c1a982f500650006000827f0072095209bc5170bd500e6000827f026e0a9c0028001007208b41078039000208b417a83478b0207da153c039000204dc1168482826f04dc12842a18b1e0d1a09bc00100720e441348265025a0d3410780010b1e00e409b82a70bb908ce2f58626841f163c1074137800200e41c8857b0462162415085b5046609ec09b825104e70994139413784ee092c09b427b84a60954134826504f604b2150c03900020e441b2813704e60dea119c589046215ec18082fb046607da139c2690b1208c42bd824b102a083c002834d03ee0bd40964137846215ec1288253054204dc13d82f504e502be13580ae88af10d422b42b18afe0ac222bc5d707f23b52057c0af04a1109e2fb8e9e869f3b542ee400180720e4407482650b02005c134834f084e0002223c4d709a60462213c353088d0d3e01c8391025a0d3c0fb82f50001108634583af8d1e17e4314434f85ee0002074c0170b0203a2172c5db053f178414f8ed4856714d40b484cb0992046214dcd7501e6366a0dac535036902be1408253002609ac3ec82c9015e07e2139c325025906ce4af869c8313139c2264113800a03a6129825103ea07e4020832501d102be19280ae81d30d3c057c29b025901fe29081408003044c01c839104e609e4140812d0002005c020c1f905fa07d2000c1dd007209cc13c839102260a0409682c919e600042b582570496374c057802d04760d04155830105fe0acc6a88dd500fe0b9402085d50fba1f6c37286db01021834308818902fe06cc4228657109101060ee8dd50556374c34886931bb21a2c40085fd0c02136c2b98dd71b9e16d42368dd1089a01043b2407f83ba374c13c85e307fe01fc067806107ae17d2057c1dd0072374c12b827304f20e440898281025a0b2467982831a3a09c465f80e901a220dc41e80af075e178c1ff807f800215ac03f85d30dd21f7a057c00108160ffc057807f0de21bea1d7c00103ba176c17285830b1a162c03f8dd11b9a375c37983bf0c661c221a0c00f047607da172c1dd07fe374a164c26b00261f6417e81f884e710840ee803904a2374c1358cf304ca095c000856b04e617741ff85e30ba61f7471e83f084e707746e98cf30ae6160c2c6858b1ba2375c1d785df07fe09cc0ee8dd71b9a0774000856b05ca35d4164804285cb10c40ee82e5091a373c07a820508110b96000856b0ec10b263c0879707e109ce0ee885510be216443183410bca18bc319827310c2216c3af84cd0a760bb436f84b505ca04241644421881600e412882650bbe102c2f083af8072160c2fa8ed5087623e2169c00f045e0b4a1b0c0230b1e0a1c10a432d8a3205a2169c1f5065a07da150c2310b1207d4119c0050425083601583b8840f0cac1294113807209a42c0801701cf07e419282528073076c0ee8db101ce044c2c98b6d0542076c0ee8db101ce044c2c9820d005636ec1038233074a1df4375820f042e007465d8027007235b2150c1db03ba36c407381130b260a3468d856b041a00ac6dd80010ec60fdc00e8cbb000a0eec1df83970af236fa106c0e703b607746d881130b2600ac6dd80271ada11fc2478dbd0bfe1932103c1db03ba09fc6d8411383b607746d8827f03b637140ee8db101ce0b3c6dd82d308ae0e441068233074a1e0c38a83610046009c00e8d1b1ada32ec2c7837b04a2083c25c82a1061a09242ee8d93040e16bc0cf8835109e00c4089436183b607746d880e70b1e0852106c1db1b8a07746d880e7059e36ec169823304190b4e073845703b607746d8847f092a12346b68dbd004e109a119c1db03ba36c407382cf1b76115c2058421046508360ed81dd1b62039c1678dbb074a163c3be86eb03b607746d880e7059e36ec10a820f004e007410b82351ada083465d40398c7e00e2167c59511dd08366df8d4d077e082609e803881cf115c0ed81dd1b620e4416080e7004609f406683af08160b3c6de820d0ade15cc2c485950b2608246df8dbb1b8a0bd417d848d074a0ef43c186511cb2370c22584670c49083610681db01ce07746d8802304fa0e4410882f709c108360ed81dd1b62083407342cf83b60e440ee8db101ce09f42ad839103b607746d880e704fa008c16782d50b260b442e642cf83b636ec1c881dd1b62039c22b827d00460ebc6e282cf04120844270820d869a02ca104c20904a208dc10682a302590b3e22b81db03ba36c4073827d0046033420582c105ee0bd416782fb042235b42b785730b1212546df83bd0ca2370c23b862484cf09f4011858f0ad202ca073c1db03ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6940d0854101ba05fc02a404b81b601dc0eb88df03aa24dc0ec889703a62664026856306ea07241b7855d02c202c417782eb13be298c3388abf01ae10bc29981430c5217b414a80510c562ab428884c50095050e0eb88df03aa24dc0e989990392180c30c8615156e014428584c10365036e0e981d50d76035a058c0770442058405881d711be075449b81d9112e074c4cc804d0ac60dd40e4836f0aba0de41b18ed1044e020c59b81431e3616f4556815113be00bc1308ab701b618a431180510b2e16ac288812504562afc0ef842f0b96038450c807104dd054603b822102c202c40ec8897009a19c40a8842f157d08860e9899903aa062e1a580d682c3075403b893703a626641b7855d06360c8c531822100a105460eb88df03aa24dc0ec889703a626642b181c906c63b4459b8f1b02862ab414a80db156e142c26080fd0a1e068c09f4143966e020c262828881b7180c30980510a221a72058c1d9112e0a4c14b89df0ce22afa03bc04d03b2074c0e481d5016208f40a88315110601dc2a185490a8e130426284c71362268c4dd80db01ae050c0b0850305260a5c4b683af137105862b181d305de0bac4b6897f0c320a520a1c56306ea074c41788210d6618ac2f686030c2616ba06dc1d303aa050a03bc1d3047a054402681d500ee25b406b80b105de07640e9815111060a4c017831503921aec19f833d0a060d8c0bf882f010603842a286b480ef074c11e815103b2220c058804d039207541b7855d02c201dc1ad82e705e60bac4c489bb12fe19c44dc842f01ae062c315863d136a14ac359882d0f82036c110c6150c51062e0e9815103b2220c18a856306ea062c310870d01b626f42cb86030d3a207454e84d080ef074c0ea807702870cfc06b4077847a05440b081d903a6220c02681c903aa0dbc2ae807705160a5c4bb89b9075e175c4d189af01ae1084216852f0bd61ad406d871880ef08f40a8816103b2074c4418315016201342b181c90a06089c1b188210442020c14489a300ee25fc0a189bb052a180c30a80db0b5f1a744de4143847a05440e9807712fe02c40ec88830392058418a822704420d8c041828913460ebc4dc85030f6a20841b7855d0b5e18a4301861d1362142c2384077839208f40a88161062a089c11080b101f601dc0a1447181fa11c22d7c23d062a054402681d303aa036c4de81250d3a181c2e5860312fe195406a43af8ace0de42d78ed4851300c42168191828605fc070416183a61b0435f89b90ce226ea03bc1d3047a05440ec888301620dbc2b3855d06f200c44d180770d821af44dc825d137901de11e81d302a202c40ec88830062268c07d8315039207541b1828900ee05840c88381136106462b3855d0a1606440388408867b00bc14985b5028508f60ea823d12ae15741b783af0bd508f60e981d512220cf40588691062e08f44aa82f3098e1a2c35e81d503b221f40e98911009a07242b383791922035c299862d0b2e3b544a982970edd18b60e981d5122214cc35e81d910fa07243168953052e10bc281850f10121a6432e462d83a6075448885330d7a076443e81c90d6a20a4416882f1d82140c32e828b0d32249c3e085d70846252211ec3170d7a1a440e981d512220cf40ec887d016201342b183750392159c1bc868b01ae08f476a86210c46254c3158603052e1ac4413882f1e36140c34e82eb0a1224ac30c894a847b013464881d503b221f40e989110c5a254c2e58921047a2dc4018802f128216c448f423d8cde0f5c0ec836f06f2075c030805b047a2982337c01900362f0c0cf8bfc8c5b07540ec887d03ae19c42d5891f0b5b01840178b70896f07640e98881052e266a1c8c1d303aa26740a9893a8113074c0ea8088855f074c0ea81d71162054c45d40df81ba05fc09f40db82a214444de40b183a607540eb88bf02a222ca026c55d06de19ac2f581d903a607240ea856706f2075c06b86bb016219bc4cc8897158624dc46f85330a220abc14b829305162afc4ef804d1daa16b42d785d715822ab455a84c7006210b404f86a101be2b540bf80da855f075449b855d06de19ac2f58ac30a220c8c0e989990a660d2c0eb88df03b2225c35d81c90ace0de425b83630a0620bc4048e9b0c5619f455f8ed50b2e0abc56085ab155a10b4262850e855f075449b855d06de19ac2f58ac30a2219b40e989990a66075c46f81d9112e1aec1c881c90c5a131c55c87c10cba10b42118693155a0abc55a83a718d519f60e485030fda075c46f81d9112e158c1ba842f09a2143c2cb84c70c422b0225bc1d3133214cc1a581d711be076444b86bb0ac60dd40e482ef05ce0bcc17589df14e62b045318671157e10bc33e86210dd618ac31e8ab71d362ae425b87188cfb165c2d8819b155a1fac26287c08ce3159c1bc85ad1da902c60e981d50cfa19c4058466f83a6075433780898112267a384c1d903aa0dbc1bc826f002a024a383c48d0f7d1bee14c826e8da71b4c22646f38a6a12c2377c72502b51bb626a814c811f14f40e1407f811e01fa375c3010c32188a078c2a301e11ba6035800288f711e423d81688dcb077400146df876e10cc1dc46c78bfa1a3a362c01107291b0e28a84088d730f2c4b146ad8f3a0fd2159c0071de5046628a811908720aca34bc0150ea91a16367873e8cf7003471746758b86) (q (ReplayFast.packedGroup 6 0xc8e2b8856f06450ce61948ede8647125c1bd84608643296c4bc810d119d02fe00e80be863b0c744be810b11a10c76088810f11710b3e1678d2e86371b6c30741a584fe0692044c27f01110c6601385710ade0b5c0ab82130c8a12742d483030c450c5e0ed83890e8608743cd82af04c50c5601483cd09360eda183c74103c90bce10f82e685df0bac3d786fe85d701bc00142e7858e080440c848885c7003472f42cf855a3442166c21d0f3607fc157c25713810a5e2898168852b39a42254293803e0f3c1db428f89d201bc368428b895a0a2601483b684ef01bc385426d8dca0e22133c3df07c61b4a130c21f1a55097e2e185c11a79097627385c31cb5091613685a4848709c42f0423d89f600ea115c1070ce605f420042218a2e1c9a106c06d05c5039e00780e683db01b43a641e98b0e07b20e4c1db0dad06ce036876280ab1afc02a40dd886203720d4c0f1060d06962ad82ce834709dc1fc41a18afa1f42026c5850099066e011872a832309141b98242831703d4711418584ce0d820c1c535059906060e9853082c301bc19c41578bfa3a720aac5fd06bd0226013808880ff0ccc03f415380520c820a8c5950419050e2c38560827f110c12f41258a3e0a3a07ec58111f1023628e808c81c30c642d140df89b611fc23240dd8ab2157c2198397072a15f423e40db8a02153427f40d788da396a06ac495074502262c982d70429020e14180ca80ef1aa430840718b2615d2028c1d903a626bc450809d149501362bb865f0b65012e2df85cc807700ec0e981d502ee300a01dc56306ea07640e981c903aa0dbc2ae81d7009a012c028815702aa22bc43c803b12261b0414b842f00e2035c06f833f0bd61ad448b882710563aec28283171e362a7433b869d0336131c30185970c462452038c1d50096074c06a403b8096074c0ea80d5009601440ab8155010601c40e981d50ace0de476a80dd122e0c5c28286bd0b2e076443c81d7115e01340e487c10d3e207c3a986e10d3a00ec4868031078500ee30181d303aa159c1bc8ed501ba245c2cb81d910f2075c457837506de01dc1d789151202181c0178293007624c4483408383a6075c0ea88af098a131c4868077122901c602881d30096055c0aa81d50ace0de476a80dd122e0c5c35e81d910f2075c457804d03921514211842d121e24342eb807701ae241448a833f05160bcc3b74051809601340ec81d3039207541b785670aba0de415780511216220406d807107220bcc0418545085e108c216899b1326263c2eb825d01ae25d4044834905160c8c3b7408380960abc0388391098e0bcc06d81d303aa0144485850703b2220402681c901ae149c3e0854b105a150478680e10d6a0d741448083131e00bc1d7896681c3012c15780710722131c0e481d303aa0144485850701b6035c29387c10fd6207c41681d9110201341b7855d1336134406f86b50d5e17ac1ac86510d3a0222058c5c10db1020e7868541032101c606d81d300a2012c0ea80b1010601c406ac52701ad020e0e9805103aa242c02582af0ac60dd426084bb098a26544cb898f01ae01dc25b80d50106188431186eb0c7a184c4bd898301120c7407d82eb068a1bda041c077096e074c4cd80b103b222042cb85b112ce00bc07080830fd6066a06ac1d303b222040ea890b00f20e044c840778ace0de403b40b183a60764440856706f210bc216899b131e01de2d58ed480e3012c0e981d500a2242c28381d911020abc0e4856706f21f0433c854b103e1d4c74b8ebd0a823c34038899b1daa19c42d58967131e0a4c177828880e3012c0e981d500a2242c28381d911020abc026856306ea0dbc2ae85e3052e01dc30186290c4617b404485970b0a04942e485cb13220354058899500e225ec17582890702263a038c1d303b222041ba836f01fa01c4070802f057e07a44b340fd86de0de4137857b03d20e042db40b183a6076444081d512160dbc1bc80fd0c161bd44bd807104de077c0f48967005e0bbc115407783a60754485836f0aba15ac4cf86290c2611c44ca405183b20754025815310f601dc49c842f052e074c06b86bb00a214a4157804d0ac60dd40e4836f0aba1ad4415882d153a066c2cb80df0bd6022428287c1098e0e44058862281bf0dbc2ae84208163180c4138f1b105a07240ea85050d3a1f0418e84c11252186449a407783a6075406b86bb00a20764025815310f614a4157804d0ace0de40eb8ed50b2e037435a80890d1620a4416882f0a0a32447608077072219c42d585ad123901de0ec81d510f6072417984c70cba1f0434d84230a0624cc14585d7124901460ea81d30315012e0e981d500ee26640c581d500ee24dc0e989990ace0de40588abf1daa037402883230a22075c46f804b1582131c17980db03b2225c02681c901ae14cc35a882d105e1f04281842305162ad42eb8a4081bb0dbc2ae85eb057a18a2058c1d700ee237c0258ac1098e0bcc06d81d5126e076444b81d313320dd40e4836f0aba0de414b842f016201442f586290bf2088406e831b063e06040c28a6314323adc30d802d005e277c0f486671d56092206ec0df085e0a5c28783630306061c0418b3701ba067c09f40df852e037a058c297098e0bcc19180b101bf06a40d381a306c6020c59b80de81630c8c288842f052e131c179850f0a96) (ReplayFast.packedGroup 6 0x17f43434611844a088c60b460b80021b32303c0010dad180e26d83050075048e3d68e3d0012048a2f6c4d5028d111e223862086ff0efc2d1837f07450ce628e833886ab1c3c082413586aa04d40e0416782ce002a2f1c58103e9148e29186288643023c005431d863a0c820cdc2810335173e2e78d9909ce36522e7c4eb1b911736013812e868f005c1a3400d801a1f322e4c5831da916f62ab84b48ab703142ad80c88b6b17ec0048461000a15f427045b18bf6118a26bc5f90c4e187c26b83010c410bee0aa820b02ae0bec2bc86228b5f17ec23b846083fb0efc0fe44e187320e6c0da8462890714dc0b4432d87320e5c264832c8563164415840e78472039a22bc06d0b6107a601481e883ef00740fb43cd8b0e0f3208cc1190e2d0ff62c78b6c862b004438141a18bf60682168c58706290a4e2c382928517164414541858c5e0612146c27f090509f62f0827988ae17720cdc2790259008e2c9802304fa0ff4168819a8253004c094421580460a3201cc57b007102ce01185890165066e0cd827d042a138211ac13f019102ce1fe827d0166066c128830f046a12e2040c257010116b60008712878700041e145a98f5a140216ac64f0b710a166d180f31af9085616a82850429167e1dd81448adb123422540398b1200e21a5c5bf069501c62fb80708ac313ec70042e789220b9a2a0c4e91385045609e81148a6715b43d686ff09d201bc23f8e67077108f61b4855d06de0c4c11e450f8b223aba285c6dd0e8613ea271c2ad008d1066035819f053239d21edc2c102650f361e686630b650e46035819f072239d214ac78909220a521accdad01e6361a169c64f0e8d0a6638a8116815f2fa40578ce8847701a46764231862600ea0fbc40303ed07e613581f88427197c32141f785a623fc117859d042607dc14c8353047604b201cc815046207dc01c81f4806708ec01943258c023a82094c0af04d60d62047c129011d0bb6313861f06020bb20eec1dd0a1d076e00087c68253002420d828309c604a4066417d864a0ae2056c2c71ac1025e69480f71a31023e0ed808e812b0fdc0358007012a025c067817d015a0f6c0ad4105827a0412055c2710155104e20c841302d1141602e8dba8007000400144fb843e13ea263c25704e2143211fc007171208fc1ac43f1866a1a221c8c6d502bd076e00485d30506106c0b580cc811f002420d85d309c60a0c0668351011d01762c0805c8163000436c405d80ba02c46e0405d81620e4402e8d8301ea37d202ec3910162076c6ae84c71b0603cc02e8da8872302c41c884c71aba076c2b780091bea0fc407b8da900de1b2472389bf042e087c6e9821104e216a42858d2c8723076c0588505098e11b429583c307221ebc1f480028a0b02c46ae44c78afa38121f8c5791bf908ae236844c816308ac00085c1016212dc6b68d4d01ea36f427480d70afa370a058c22b00020fc46de80f70162364a1f8c22b0b8200042478d4d0e2615f42368dc284571504263856b0af215f42de806f0aca167c11583f101ea141469443f18ad601bc2e081db07121b94299422b855a15ac03785c103b6001c20789690dd21b2471987410f0e1e74387825b07420fc42b083bb07ee1c7c115459f9b0a03d46fb45659b0203d46f9454387fe38c445483f2898f15042bc857d03b6159405884c6899f01bc20786e90d59131e0ed84cf098e0ab423685c11c920e2402286db0e86184430789bf0b9e087c2cf83850a8515960ed85b71bfe170427480d71ab5151e17d862283870d440e145418b6a1502282c1db0a0a151a2a0c5790afa17042d785c90b9616b40ed87c70db2391c03689bf043e150407b85648b97369c07b8df28b9336ac07b8df68ad715ac07b80f51ad116f66ac80f51a8116de6c080f31b4d16d60ed80b08b63103c3bd86fc8b5f17040ed83c3891e0f0a2d6cd5901ee351a2d5c30f04a90f9e2b88802878715b43c287ad0786113c1f386d8898b053c26245a9881e018a058c06f0161169618285d286e70dcc064456b9afe03cc6d245659b9e142c694456199fa03d4675455b8a7e070a2a4c40b100d151e2858dce8a8b16046e044cf899e36122a1c53301e615066cd850b1a3114ce6ba850b1a2514c61528ed4885f1604217452b88da083a294c27f0541149e3a58e168a2324fc0f2450f80d61b62285c0090519141e14185e08a0b1b5c27f45038b7e1406000856c89ff087c3a0874b09f7078c15789c4863f09c413a418f863e063a26cc21505ee0842267c0f31b55131e6a080f31a8d0b461688214898b042475944b7896e364a260c3110d1d12ee09d8104851b0ff42b7827d051a066c2b280b2896f03cc6b644ad8422085417b8248893b36fc1118db088e3087c4df442f8af2372a210c2ad08da1082216c225060f072418344238e5a26fa210c1050d0a26fa200c743137d0bbe24782ee87f3133c0a3405d89d201bc23686d280b3017402c43e38506033214fc56f053e3be21e1c48f074908ae00382ad04550ebe14182508723123c319820e86e7031c1ab81c2829313a417587af0891051624783a280bb05140a484d900b90d8e2a685570961024604880950a423b7a1b0c53711f90d7e25383b686bb087c10e8ca486b71a4c33a435983aa0764048434b8d261a021a4ce1d0ffa094219fc5710ade191219ec7870745))) (q (q (ReplayFast.packedGroup 6 0x76418a837506f209241b7836900760c4c00c801b047a0b7438e859b02a7054c5d642b786d2006c11e837505ba075c0ec83150aaa15741bc84fd09f218041fd858d0e3a15d42c082490b3614b41488183056d0a4629482908bab1c7431445cd8d6611541fd45298a5201e2296c6e116ce2d5c10f8b58852301e40e981d7052114a62948111021e3a9a294c07903a6075c463810b12d50fee2c3819687b700645d2433f8032181211ec33f047a15e41bc85671daa15bc70c42b786ea0de4124836f056e07540eb8b5f1836313c62c868b179d0cfe11e85790ac60dd42be862300360da416c833e847b174411e4391894a05421c1c5811d3d0d3e3668c4a82b301e431986d502b10bd60ec81d5012502ee247861c80c70e4405d806285b7074c0ea81270d0905660cf81590c060b6a041c40b01050b9e273867085c3124436642db833e1bbc31e42d78c7a1e5c121cc610b860fcc0e981d509b6139c0ba80f7189505ce2aa81d303aa157401d852d02e50906205867683fb123c36641a78e860e220a9c56306ea188c0d3815300f1069e00d837506d20b642c6833f1d5d054e0a9858d034e160403041a7985e1a7400d837506d20b642b1862303a6075c6278c5918ba19444c588db021a2a620a9cc2f00362fb41ba83790482006c1b482d90ac6188c2c6815300c2069c0fe856306ea188c00d836905b2054c2c6833f00c1069e00d85630aaa074c0ea8127067e12ca0a9c37500360da416c85630c4616340a9869d034e09c470b86650e9507f634e856306ea188c0e9824305ae313c0fe8c0285af074c6138bff183e19440cf898a8487074c6418c25182207f610f819f12c9069e128858d005e069c2ba83830e11069e2b183750c46006c1b482d902a607640eb8601062a313c62c8b5f18ba312c30882e682a717f4324402f805e161c0a983b7000a1ef42b1855d0af21acc34a847c82a700bc2c3857900c100be017802b0a51018600d85630aaa3abc0a9402f83b2075c017806116be03f403c802f0dc2006c2b1837506d20b640d38c2f0d3a17f42c885750e3a188c19f41a783b2075c17a888700622312017c37503b20de40eb82470482007c007805a803307640e9802f00321752017c63f005d061e2c3801b0ac615542bc87770242054e34a84b28267181c27f411b80d21704380402f805e046c017812f8bfa196208dc56706f20a0c2c5834e814307640e9842900360dd41b482d8805f2d7c62281d903a610a400d85630aaa12d4332874b00f200bc34e8c2e805f01e40ec81d308520dd41b4801b05c231740ec81d7092a223c46b8c2f005e080203cc01b17d901560ec81d30ba9014672389be806b019c303401b83b2075400d8b89025e2eb40368035188a103c028809307ee314c2e086571df9014600a8b88806b04bc5d6806d03a6075c0a98029189600d4098868508fe1bac601403582a6312c00d8b8901e6028460183f703fa314a00dc5550aba01a400d80f301ea2f3c6018c4b09f213a401d83050d95006e00d812f1759006e02884db00d215540ec81d303aa159c0eb809b00aa300c0b986850622054c6308c45083e170c20786d107ea04cc09887950582009c00d8e271c3a30bc5af820101a200d41d04055813601442aa85670aba053c27c8153083e054c62284db06ea074c1b481d700aa1b440998131004e30bc16d83db0b16090a02ac5c118a50146034810903b2074c0eb803b0d820c14601811b185e009c2e682d7085204c41608c5d175a11fc3568153189613a437f87a70f521fdc39287971cc205740af8187034e09fc028840b07de0fec03c863700aa21d2356c1d703a6046c6178027026211fc0ec8429175a01a43568c44825f07640e9828300f5046e0fd811b188a1b04601836906de00ec189830500d20dd40e981d7179e1b94365878709d2312c3e284a908fe0b6c37e812f00422eb2375c4e90d991ba66038bd302fe2e32370c6e10c2230da370c21d0446307a36cc6070e951b5e3668bb2806b00d443845278c0e149a1edc3ad09b6103c1fa83db0f291b4e71386268da311fc0a9845718891b36358844e8d973984392863c8d9311fc1dd833c8d83074c0ea81748d7f11fc0f64665875a181a2c4c589032d03f60ec81d50ace157407e866508111af610e8306847b082c11e46b58afa109a359c3c91d691ac600187ae847b155411e433d80060cf2357c3ff0c351ab6207861c8d43123c24a8c7a8d3f125430e469d858e317234dc40f177d0f6e0e981d71c4e38741d28e1708fe0f6a34cc3a100061e1a32bc7970c7918fe0ec81d30836195a050c1d903aa18fa028c1d903a602840284691881e0e82345c2ad044a07ca342c55503a607542ae817502e60c4427b41fd8b820a3a000c00103f909b6000826c8a670004299425d8002097220cc0010831133e00084ce8d030004719467d800225a233cc0010dd10a3e000828e829300040a442eb80020baa177c00105dd09de000827681af000406b404b8002012a133c00104cd07b600081ec8cef000471f45c78002171a338c0010da119be0008e1e8ccf00043ad466380021d7232ec0010d95195600086c88c7b000471d4633800239d21c4c001071118be0008e488c5b00043e5462780023a22031c00100c518760008e2c8c3700047214619800239721c8c001072118561678ba68c27) (ReplayFast.packedGroup 6 0x8fe14382a0847b0e541c980070ae2118a118c45d08be15c43e442078af21acc72b8647000a0c0c3b8877682270d340894205864e0c3c04e41f5866a081a0f4c539038907661a881c682230acc027410d8872027a03cc43d00f1042e0ec810b118e0444462410b821604344eb41d992d622dc087896483af10c420440338bfe1284232402b802e00ac2ca82110b360d1c2f183530065068e239809e82a3068c04e830d02a106f6369881682db11dc0b640c3837a06ec0618255046e0c4a0eac49d043a08946e841d3843e32ea0e7c21f199106e63138e2704da0f741d04135826a07120b2cd5b055a37fa05ac5370a2611cc0b2809f016a1e3a01dc1310272135401d41ab80520d7a07dc587005219a40c584a701f60b4429b81ab0dbe13bc04f41b59c2e393c08b41af88620f441cb41ad8a760e5c2188170835711841b08464834b17ec23b8018833715e41cb840501e1061e2738676803300642304183886610fc77c401980321382019c019006505ce00c819a82e30064196416d803216d201cc019007105a600c81a482cb00642094153803211ea073c01901cd054600c827a825b00640da411980320462093c01904e5044e00c84b881fb006408940e9803203a207dc01903d103c600c81ce81db00640dc40b5803206ba050c01902d9027e00c8168813b00640964083803215bc1dc85370dbe1184191829680f3022c078406181da093414e4055826200ee17c814c805f006407a80110796129c1d983b70ade15cc04e83990316081421884730905006603081d503b2006400a809307ee0eb4001879d005e314c188803b09b617041f940198032159c2ae8408805f01841d682428037103c77e40199712006404f8019005e006c26d80548037018400d86c080332eb4030802f03a6075403c801909b605dc188808309ce3182041c02f189501e603083ad00061e1c342800700ba103c0b240718afa01c202ac3ad00f2312c247834e805f01841d681d303aa03dc09386c109b6000c017879d175a00641d68c61081e170c1fa402f875a018407b86c109b618f43cb81d303aa049c16b83ff005e0fd42e18c90805f074c0ec80828037002402a4019805e311423f80790032043408780a10b1a075c0ec831500c2006c2aa837503a607541b7855d06d20b64484898901f6002407b877709ee02d438e82b881f7018403c837503a60dbc0eb86850b5e2f3c15c80fb063902863d985950056075c0ec831506f2028204ec56f07520e5a00cc01900c2075c0ec831508fe006c1ba81d303aa0dbc1b4809d000a0024015868502ea0b642d782b90b9a02d61ba8379048e0a441a3852c813b018423f8777013a163413a871d04fe054a04ec47f0eee01840eb81d9062a0de40b9809d0b2a028613f827d09590276030847f00f2006c1ba81d306f20da40eb82d9048e0a442968017001605c445f811111b100660eb81d9062a11fc030837503a60de401280c50eee006421480a102e6091c12582910a5a1604272402f80c202741d68bcf05b6002403c837503b20dbc0eb865d188a1aac18a81870b1a00bc5af871d0776198c15c82090582085c1a3859b0dc1027604f8c45013a2f3c03080f70d820eb431e879718c2075c0ec8315075a170c1fa83f308160fdc5af83ad00f204f433182c1016a2eb4617838d094a1a7205ac1d703b20c5400d837506f20e44015815105fa1e7c0c187170491027e31f8c44813b006c2b1855501fa12c431f81f5003615542b180fd0962157427b80b500c2074c0ea809d0dae01a411f8174813b07640eb887503a622fc18a862b00f20dd41bc81ad0356027c04e88e9119a0e9c47085d711e223d474d882b153a134432085970b32232447982490c760e0a0fac1d703b2006c2aa856301fa12c418a8079179e04f45af40fd8aaa157427b807900360dd40e981d506de0da40eb88eb136a253c0858a9505b22f3c09e80fb14d22d7c20182b4816b01e400d85630aaa0dd40e9836903ae12cc47589b502160b7454a40618aaa0dbc2ae836900c213f41184061816a005417a83f7003203f40308bb9036701bc0acc5c10161018607e8061047a19e43ce815918e2323420785c11df905660308c4500f212540f640fd80c208f403c8c15180e30345d284950b8206ca05ac061047a01e419f80b5182a301c24a861d081e0f6a05ac33f047a01e40fa865d1c4e006405a8b99177e2f7c0bf8158816b03541dd80fd03ea01e424a8019067e018400d84f90cba389c05a8477047a158c2aa84b506ea074c1b7836903ae0afc16e831d0dfa18520fac33f003207d227cc33f016a119c030823d00f213e46388c65180e12440a444f9847a01e4350865d0c66389c72c844b0dfa00645d940b580f208f42b1801b0aaa018425a80b50716006430284f90d4219745d68e270df913e630281f48717180422e40b580c208f42b1801b0aaa12d403c85670aba0eb47678007016a0eec00c81f50cba389c06a869b074107d60308c070dd205645d8406183ea005c00a8369003608f41ba82dd06de018418982b784aa1bec1294061802e00140eb81d9062a0dd41bc858d005e061c1c5824900c2166c296829083eb0dbc1b482b700760c4c0fa83c9005d07d61b482b70076075c0ec8315003608f41ba82dd06f213e479385810ace0de40fa824b1daa192a27cc58d03ae)) (q (ReplayFast.packedGroup 6 0x140a023c56f0012011c6d7842b1c11011e2b7800909ce170c21f85011a3201b4091403f8422016c01f8253060a01fc2be8579015602446f981651c0637fc6fe84e708da011a055c57d1b9e37646e98dd5012b139c19a4091807e0944138821f00b6001c19080911a6601b423d40918b86098a03fc57d1abe35646ae8d6309ce0a8201fc03f00120bdc2b785790a62177201fc00905ee15e42b782e504960a04079800905ee001c19085810ade105c0e3803f02ee01fc19986fb0326028404f837b072900fe003832101e60a0420b81c704e2095c2c0857d00b6002417b82110af2136c0b384f706d2144c2ab839507960e9c0c8814701de1bec1b682d9007e14340858d74807f37cc6ad803f1bfd016e2be857100b602e4188822080b7001c190857d0af2016c22280950aca34ac6d381651bfa01b40cf84330cba33fc3408e81048a095c12880ab0121025610880951aa212c46a3409580b603d4030821f01ea111400482f70afa15e42b780950772209414f847f07760f2c17984ff02661b8c03782090ad5025600482f70ae202541e38387074e08e204ac41700120bdc2b8856f076e116c2298497047a027c28f868680c300240038321042215f42b78d1d1b3613546e98dd51aea17040cf82ad0cf210b421986810cba18f43ce8cbf19e6095c7408725079602541da840b1df9016e00482f7000e0c8410885790ade018426c805b08160ee4412829f08fe0eec08e8dcf1b361354375411d8afa087c08e8df71bea37e42e0829c823b131c6d58d2f00d61baa030c5791be6369c2148dfc80b716042be80f901b2002417b8007064208442b8856f09b2113c1e083cb0d7212ac24d811d013e016c0308407072a144c28d8686889f15f46e78d9b09aa374c6ea84e90b82113a1e0c0070642087c1e08d29093a36921e0c5790b0208440c88007064215f425e8e051b5634bc244806b078112f62b78009055a11b426384bd13a513666ac8d4708563572085c10b044a087c65f42f39992333c66682f319611356036806f1a2d13462e180b0887f15bc21f44c7937e1cb43df44bd870e202a25cc06d016112c60378132895b067c34989808867019c21943779d82196a110c68f04421a2219bc3370a4507061bb85a7038112760358132891317042a044838b821132214c5c1085111ee36c89c48847108c11544598b820ffc147444f8f7208aa226c50b0711112e03780b0819f17040ee40ab819e02aa221c4e9045510fe2e18532887717041c4443384b61a02215c5c10a6510a62b780090a650f6e27383da81c30efc11186b701c1107e11281e4817b13d405e42918b160a42208c06f052d09ce036827286430094190403f88da00fa07dc0f501f50da61b482d6811b001c04642138bee084a11fc477047d075e28a81d6805f007c01742f78b1a10420fbc00f03ed044e17b811286af106c1ab4137865604da16bc51505ad092607a8248830306140c0434589121d9432885a1102218d42d1842b0a120d1425e83a503b614bc33687688827002400381af8b0e06ba1f1c00907c508462c7800907fa09fc1b5821109b2044c12a440384b61e6a173c5bf07fe01a417343db8b52113a1d9c4150766031a1d4c4350bc1031e063841d07510f466f680571b750f366f7848f1bf10f06372879c8767110c2ed424184820ee21d6c0ed0f890ea620a809e87231f0c280438d89e6027a1c1c5ff08c900fe01f8672847303b422e41f1847207c21bcc28304a201e40644357804a2092103c587079215e42d983cd0cc2134c10343198d4610220d7c3c9035d06962be81a482f70c6410540bd811a0c4413a800b02f602f41ab437584b60ffc3a7435786ae154a1b7cd5d0d26358a1b4c54f0aae13da1b0c2ad1b090d7e35d852f0a95035636980d4826f1a0c09b42a988860aa42e4412d825a14d400a840502e100e600b803886a715442af84b086a301a4338434f855a1d9410f84010fe90d3603480b0833700540cd4347843e14421a1c4770b61020e2b88082867f11d404f433588da138a168c06f09d60b441fa432d802e1aca194c56f0ae61892026c399009a10ec0a942d185d61e720d7c579076e0ed40d7857905a10506088845906520502191c0211ca10c7628c809e862b170c207818685d30ba41a54313858e06d2181c60111290bf62af87a285eb01b430342dd80ce1b2a16dc46107721b7c29b851306f6027a16bc5370862027a168c53b02e106362bc801105261e440c681430992146429d81af013d02d61e485870af212942ff83b70762001400486b3016a1192109c58504250afe358844a856b13a4226806f0d610ace2c585dc854316fc317834306950a76328892f0c4d0a5e2e184eb0ce10a4677c82e50be6206a143c0b9098e09d20ecc0d1006d05d60ba81d902f104ae095817a811b235427a80b9062202340bc427d85060f0213dc0290769039607280928493129c1244273881e171a126c60f0d52076a041c08308c909262b884650052020a123c3ff009507d60fa85e8847f15f42fd87e6846311d411e82310ab215341d3823f0d2e0e6c3f38005002215cc30085ff083e0a0c2ac83a70a9a155c25a841f048e04fc2ee42478186031211fc475046208f41d387170ab215342b885790afa118c004805d01ee107c11f8da3048737346dd8ded1bd2015c037821f060d) (ReplayFast.packedGroup 6 0x5546d341918062364c198820b007e0c5c0be8cb4821f0b2c01840d38022043a055cda502aa06c40558335071a364a055c1b1006205540558d9303ee00b41c087411c8e195417a8328815700c40d882d902aa06440fb85ff1b260c546d38da3015611d415b80d30d8e184c19585d48157087c2ff846108c611fc24c84ed01da060c05580d907f206540f98d490b820cca0f9c1f3055a36aa199c6271c4e1d9c65a43158bfe0aec25482b6836300c42ff81b085b336940aa80310bfe0b5e25281cb05b2002416b42d9839612942ff846108e6092216bc05d049107de01f8eae82ab0b5c0188155067611146d781f70b8636ac06b8d4685af00c416c8da482ab15e475740db80da0c52051c61702a900c66cd8dad06d2364c16b8031066a0e346d783b706d900c622280db0afa00c405183331b5e170c3178e5906aa00441b843339b5e170c6d381bd1b45028e2be81ad196a08746d785c31b4e076c317831b0d4e39641998029068e25741dd87fe806300c40518dae86cb170c1ed40a389ce170c6d1848d014600543178e590769028e27380a2806306346d78cb509ce00c400a83650d6500c601880050eee11fc051c6cd00d233ba018c3c9031a1acc0d782e50ff217b4012833305be028c44888d9006229e21aac355196d0ede1b28790876b12341c8877f08910dbe1fb80fe85af364c1b482d706de0e3e19a838d87121d0c1c0cda71b5611c46a3436f86de369216bc2d707020f5c1b643819b5e170c31786db02c61d0c2bc836d0f22119c6d58d47055a26fc30782d5842e0b5216bc2d71b490db66d78cb5043a36ac1b6816286ff088c0e842078b86035c6a240998c8e026410387e886f71234366436f8afa3cba0d6c011003e1ae41e581ad07690da61b48d930e3a36ac6d3821f1b5217041c4836d8802351a1b4cdad0af2364c1b4836f06da00446d485c106e306d46d1436d8f7a0db21b7c579031a3b6c1b6cdab196a087416d8d4686d30da46d241cb839606821b4c5790d290d96233825c868b170c1a24355891a25721a3c3b708fe25721a2c48d07b50cfe0348606866b170c6d74333858e35a2114c4a704510cc62e08da8865301a465a8d190cf633ba18ec21f03a10c6e10e81d08603163c38e41bd877e06f217cc3550f490bde00881b5891a06d2145c3c905150bce0f2873d0e7e391c71386b70fee1b6c1a242e5805206ba16dc46d055a26fc26385110e7e18c418d411589220b1c08a8e4f113d069e0d3840282471234091404789220b1c44f85110e961d243d6838f008e22920ccc57b03310b4e2fd856882b7048c169815a85b317fc32c42d78aee3cba0d0c16d0442068402e82d70771072e252849f092e15f423b81f10396027a114c5fb01ea00a416d8228857f15fc09441c787aa071a15bc58b02aa134c124429d8e6a1b32140c431063901fe163807e815b02b46a041f789ce13ac6d24135826a04c208bc11703ed092632185470c99015625380f5005201520a3c14d028e0be41244253882e3bd2125c20f0ff10126012808f0642106c141835705ee394402480c8837f03d42518021037e00ea041c03f0105092607a8e7c8273001c01f839680ab015409c42458b0204a2121c0f7047a10e41c083c7071a117a120c0f5004200ea0d1c519034508fe076838a846715cc11c862106da0c0411942398ae60ca411c861e847b145428c845e84730cc42f5422188ee17ec22e420f800a1dda0bec01f1ce10106388804102f90826264833e83e315f42fd82ed0a3e145c11f410d802a15f423b87f103ba04341cc41dd88ea1a5a0e6c5590abe11f40e5c3c507320e4c00284310f55071e1e9809e8383001c01f8398826f04dc15b41b58b5a1db40de419f858e1e2440c8638828b05143b6820e832709242ba4177891a1bf2024c0490351059e037806d19bd0596007826503e1058e2e1838882b7107c2458766824708941bf411d80da103c34c4117807e003c3e6410f807e2582085c48d08da0afa077c40f06f903ae0e581cd02b503363a0874b059902ae00a84050729029e01080cc814b022c40640a3887a03aa049c3651da9024606480cb004200140e18163012501fe03f81b5022e0dc438a80a70c6501fe03f8787074a02a4052852680ff1b7437280a31c2d016e2be8579053e157c17d40478c1218da01fc03f0b82011a01fc03f0b02016c00380b100da0c8468d405d878e125c1db405b807e160428240478a8a00fe01f805d1aae011c01f857d0af2160402e82110485011e01f857900ba37a402e803f050a15f403f80f71bda379c02b805b00ba00fc023407f80ba00fc6d14047843e011a02dc4c70842043c1a380478422373201fc0070642016c01f80f7008e01866d48d191b5e16fc25c4047800e0c8402d857d03ea00fc22280f70b020364004856f01ea0704023821100de01840998d1c80c301bc003832100b615f40fa803f088a03dc2c080d9001215bc07a81c1008e084403f80610266376203fc57d02663752030c4eb0b8601bc003832100b615f40fa803f088a03dc2c080d9001215bc07a81c1008e084403f819f01220dbc09980608123001c190805b0afa07d401f80f7001215bc07a81c1137a116c120407f83ba35d2023c57d0af215946958da71c0637fc6fe8165095900fe003832100b600fc0238d291b4a37d46fd806b0392)))) (q (q (q (ReplayFast.packedGroup 6 0xa540db84c308d211ac0f7840d06bd052e01d8215008e052c0368178829700ec10a8047029603dc01f856b05ea1d2c13a812104e20c520a5c03b042a011c0368413029505e6303874b01e600fc09982751b0209c43c483468297181c3a580030f0e03cc07b803f04ea0484138814b02ee07b41e68358829735f43c48dee81f7123c0f640bd87d60fa4736404780760854023807d007608541438047032a37f203ec2871a55011e01d82150b060c4413a80b904e2095c07d804700fa34b42e083890e86079c38e82ce80fb095c036840f00fa02f46fa839f198e17041b7866e817b065405e407d8bfa01f409540bd844a381a023c0471a4e34b42e083890e861b74166818d1945011e07d827504e2011c05e85c10ed60bec66340fb8622180427a82bd0d1a0cdc0bc40bd9bea37ac300889301f602f2023c195017209d41888deb057a011c095c5fd07e20ef2023ce050b06381c1e4818d0132332c2eb821d04f6011c6c1411d8ce63442070c6d302ed023627a8893011a0c4405e812b001501f62c2814a807700ec03e80e1088a0474037824f093a00fc2b28331068d047601d80e100fa0e0401f849d064a37a2070c07d00760384037811d071a01bc01f84e906f604cc1aa411d86da04741dd840f00de1b943ce84e907de0fdc09c41cb807e143a070c03b00fa01bc070838d00de00fc0998d3500de0ad423387b105e506b62c681ac81c301f41b6803b00fa03820aec03f068d038603780030f5e12746ad8443007e37a46ff858d1db501f601d832b007601f40708d2900de13a41bd815c8317119c0e0415d807e0484698415b807e082c6b040e1876a099a03ec03b082601bc00187af1bce0af41b4403b80fa038401d815d078a01bc0ad82cf0d79056e300857d0b5e11dc23f815b1a550576070815d00760f14037865d03960984194415d81c219fc651403b81c201f41d48d27005a053c0ae803b00de34443038741043a26fc69781cb094a16ba01dc6010052062c25384f108c204d401d86ed06ce07a20aec15d1a4d0ea60708ca301c200444b08d26839734c46958d13043e06c636c889e81c301ac1e280e100fa072c20781b10b820ea40008dfc839701ac1e2807d078e087424e86070e82356c6f489bf0b1a072c6ff43c7878a03841d4c49d199105f60d885c11995057630083fa81d7162c1d482b281c301f40ae817d081e0e7403586010c66197430381b103da1b5470e87410b8211fc23284db01d6016c2d785611aba37f47028c5501c105f6035840f0c021b940f6879d08fe119426d836f07dd05760be815d078b01f4109c5790605052e32f82130296191217dc18d1bcd016e10586b505f60bf402d43c182e616ac04e40ff998a03fc6f583f70c350ef62fe86c707731a2428b8628876f0fdc3db41238246140203ec07d04cf01bc3728157887637d2097c5c11be901f603e815700de1974097826704da17041dc8d38825f04bc133433380de09b2133c06f09d20dec698415780fa01ac33e86790cba1e1c3ce83b7081e05dc08e84e902be12241dd83ef07ee099c23383330b16055c10f821d0d8a335a1dcc21f06510ede03e83b580d619e43ce840f023a13a40af83bb07de0fdc1338467071f15e41c9415f89d2133a03ec15f00fa34a21c6c1331a6d01f60af807d1bce269417a80cd198d0db624e8df282bf01f40af836d071a269403782f2871b01bc0998d3486db057c037836d1a4d0e06037824f826634aa0afc07d00d6181c0af849d041f093c6fe415f80d618cc72c820f02bd093e2e0850082bf01ac303874b0e8200542bc82b508ce1e441cd83f7051e17041668cd282bb12746f4407d80fa01bc067c1591be901f603e806f019e056467140cf88b234b2054c06f06d901f6037838106da01f40678d0080fb000c3ce86330daa181c3a5874109d211646fe821f138a078c1388257049e0c140ae815f00fa02a41f7438186e2033c684437188b237aa1b6c6b1041f0ad437f846708fe083c35943699bda110c6ab4355841634ea0e2c36703890d3e682833b1a050d1e1058e00866b15b43b6881686671d043a585608663125416c432b807e0c0a194c58b02ad0c563c48df885e704cc30380cd19490a9e24882a684031b6410042d9858e1062160c0690ced09ce2c58272854f1e243a485731cb21be2139c58f1b410856011820d0b1e366a106c0611b26120c6d441558b1e3672030c0611b4d0386156821f069e226417940ab81c21972030c5830047008c05580608167170c25c40ab830a02aa049c27f0bb20acc21a8092804702ac05982a702aa008c2fe8659007e368c68c8da71b52170413983ff0c4e33bc71380150d221f341df8cb4816705546c980b30155048e3c28e3d041902ce38e82151b4636b46d58da5091a02cc6d38651024632d400e818507fa3464160840f077902ce24680b303da346210ac6951b5200fc10a85c11a32368c036840f036107ce03681f2844b12340f6417b8e3a05ea103c4950cc507fe32882250b45064e300819283ef01b4207867683e7072428041b18c3a1fbc33b41958b8212e20c8c71b0c4d05560b480aa821f0ab434040a381461182055cd9b006300c40878155071e02ac0878031088a365c6cc85cf040d00c60188191032a364c198821f0c4e368c0abce1d1c4e08040ff82c104e2055c2a485e0832b) (ReplayFast.packedGroup 6 0x368c2758112826f009c02b413182d200346f38d271be2139c089c5c300da179c33b4071803a015a02dc11b11520dd202bc27f06d60ff4146811304a901162fe85930bea059c02d857506c60d4c1f3829f05fa1bca006c21102d204c46f380711bda36ec09b8cc5001a33ec6f5825b0b8236ec02b8044826f18042c48de900e237b4693819900d636ec02b842c826305a40f58cc5026217146d141319a4e01b4274865d0d9a1aac23f858f030209fc02d8def05c235f4013813111ca394409d821703b233ea038c1a5002a18042c4857d068616bc23b807105da1a9409b419980fa085209cc03f000e003c1cd813908e611041ec417182e215d20bac58f0d2905c62b785fb08ee05c4230845d0f9e03dc28a84fd0a9e08ca0b8c4770ade05c40ba8232832f123c28085ad0f0a119c2cf81c08047163c011419380de0dea051c4950d3e06740514191877e0e42086c0110c0211dc3f881c107a60f54076823f0942043418c868681a303d4068406580220692029c0650c160abc029418b886e06a206fc06d03da037c33b4175899a05d2068c4a90705014e06880530cb9058e23983ac82b71ebc19a406780ce18ca0a6c3bf06790176248805c829301a42d6866f08ce0fdc1c74147853a19da0a1c06f0c0d04d60178dfa80ab01b402a40d381a606b208fc5c11b81036630387410e6d02d61dd805c81470a64319400f8092003a04bc06902b1020e46e803f0251018e111826280bb0e2436e82c7113e0b540c8402f8a16058a009c01303f1003e017800f0b1a160434a400f801e00bc2c0805c80c30b1c1bf405d8252062c02ac06919c1003e050800f005e18040cc805c801f00bc050819f0972170470385c10b1a064c6c185c10b1a1a5403682c705ea1d2c02a8789113e007c0078271042e020c0ad847f074e22b43334055858e163434a857b0e9637f43fd8cca80630b1c703402f805e067c01d8d1b033e00c4017803b00da16340c9805502b235c202ac05d007601f410680550b1a1a5401f86010f8a118426d806308160e1c1d8405d8b1a1a5401f8601094a028c0bc405588fe0b646e24031805e16342cb806d0d2a067c01d8159085d00be01780310b2212940d04031814234c469985c3033e346c01784450b1a08a40b18d130dba0bac16380970636124c65180d91a5500be2c6803100aa00bc689405580620184017c4a70052094c33481ab005203d4253802f00ba015409a8147038a0532030c4b90b82170c6c64031806217fc16b80b50063018401880a11a6100c60cf801f03f6028412f83890dba0bac3c4803104e203dc08f8251046e09bc15285dc81b3007c08f829308fe050c1e780a104be06440e8864f042e16ec2f880d8814301b40c540998b82170c704406180c2067c04c82c71b8a38042418e068133067c030809900da097c0e8835d1a3502660fd81c90b8607440ea81d31991018603083c9013202843cf85f1093e066c06cc5d7046e11ba030c06108fe028604c85ef029101862cb819f01420b1c7078061013102860cb8d311c1e07d4084819f03f60b7c03681b701b2068c0508a5f055a35820dbce070d26382a0cbc197033e06dc0e4806d1a6507260ac8e08836f170c2b8816303a2064436e82170c9e385c2dc8271075617820d1cd670cc633720c5c00302b2062a0cfc16902f5062e0b18e0882f317fc1058179007e11820bdcd1d00da000c21d8dd28083160402041798bfa0ada0bac56f047105c623b81f082cf164c0bd40998b0e02620aec06902cd00ee0ef803a82b716342f040f18abe0eca026c579009901862e18587079206ac2bc84130bde052424b849f041203c404f8171071e1b0c290800502ea1e7c030840b05a105263bb85e50496001420b81a30d6502866b98cbd0cc6353a02ac029094e00bc02e824300aa14fc05084ef0461033601d8dbc811b119c25d407d81ee023201dc0cd007601f40bc85cb05d610ec6fe4037827a00da090ccfb0cf63312047ccd90cf6343201dc03b0242023c0ad81490199056e0bc808f019a00fc03e84c5042a356c18882751bd209c40e58e01052a0a9c2368edb1bfd023e066807d007605e42db806f02b6023c6f4415b8b6e13a41bd815c819b00ec178815b019a05e6099828700de0852066c03b00fa03fc06681c900de04820adc07d00d2181c09987411992100c6fe40ff99fe19ec66440a9851e1dd415a407d8076048403e803f060601bc067803b01fe02a41778120815303fc01d8121021202a207fc2bd00fa00ec07f81218ca6085207fc0ff007e0484274806f02b60dec37287af0886382a0adc15b0b82357207fc0ff08260a1207fc4e900de104c6f68d57055a1af407f415b807e001c0da815a8293123c13b81490776062a03ec07d0ca600ea0a0c21d05b5044619181110a3a050203ec21300760bc403e8215198e01bc0bc4025804a1dda0cac015035d01f603e821500de13a4054837b0af204841778d86815313a40378579024202a46be82e11bdd05e630380cc80fb00ec010821500fa01bc27480a902f21b941bd87af04560654728834e832b13a42d282dc82f30084728837119f5052e10e842280fb01bc023c1591ab900ee01d8215029601f40a5803b042a011c07b8d29008e052c01d821501e600fc00480071a2634445d581af04ea349c0908271091e34c4189819f058e)) (q (ReplayFast.packedGroup 6 0xd615d84a901a206fc12081bb11f900c601a857f025201040188035001e005c19683c905ca1fe423c80c1009a12cc14085e48063011c018805b00de01a402a8cef002e013a02dc041001e033c020803502b215fc382858d0132018a018c04101a6003c01a807901120204382809900b6088c018806919d60184682403182b208040188d82810337cc11180808113326c04b8cca810333f46bf8df900d206c203cc2b10069018e0018e0880b733fc6fe82e71c05014e11f853d018d01060208047857e00d2020c0411bd6011c0208017006a15fc68080690046109c7034047808200d400b857f1bea109c23b80190165010604b80470b82005c0204047802e00d42bf81a50fe211dc07a80c1073210e436184090442155c21384b48083016c67d4035848a00d46738069008d00d612280351a0601a40ac8e04806b0104031803500d202c431985c11cb237ac6fa80490456034c69680531995018e02080170b0200d467d8cfd1a02034c06a846d0b82326c67f825d0152018c683831f19dd010601a8041002e160403c8069021604bc02d407999fa03ec6804041806a0104033cd0500d2056470340418b02082c020405b816201bc034805519de33f402783c319d5010604c850101621eb40348cfd028e341a009c58100260b2404482b8806b091401a8d031c0a0ffc03480170b021744020807d003236ac233817f00ce195415586f101021c42020ce0507fe01a470682971b5616042e88e0b1c0a1704034800f1bda005c020805b1a5d01060078ded10a6013c66680a71b0900d6007803519f6025c6f540358b02005c2e8809d0032119c181807d0c02010401a40198c02003c1cc839b0032030421c86c301ea10242de838a808316042e08d011c0e36a46fe806900ce02ac1558ccb02ca1c441a08269040a047201ac581060601f434a80170c4e1404713803502ba174c141830f00820c2c13283c1013e002407a855b055201e4073834105fe017c1dd83a10816177a03cc0790271027e03e858102ba005c1978601003211cc23a830300fa003c098809f01fa05760ae815881fb01f42e982831c6a10540e180cb027e177a04ec00f013202741a68cfa813b027407b80fc806b340401a8da881fb02641c485010dca059c0ae85d3060a010412b815f067e340204ec0990b0214043c28017013a119c1cc839b077610e41d1840908fe08f204ec099002e03f41978169013a016c696409d8132140403b82ab013905a602d8d32813b1604388834104d202740ae860681fb02642c085d10a02005c07e8d011c0e332c02d8069006a029c6968da9009e360a07ec0990a02160400b800b01fa095c0b3804b07ee0e5c1dd81b882cf0cfc683415f80960f8415040d58b0e160406a8017065a1fe428c840882b711b417c852a82631544060892c814f0b1c1034033814e00ca03bc6930b7e01dc0ed40678262019a0abcca91956013c64f414789ce08aa0a2c5f908ee06943f8839901ea030421c86c308120c6411085570c3e12d432f83d88277153c26584fd044104de00b81a482631b3c725409d82e60272053c54f0a6a092203dc0a7031601ea04ec09d04a103fe07f8d2a823b0ee43474113893203b420a818305220e52087c283021e0942088c40501c9043e2fe8659056603ac29840fb8b8206d2077c62701de18ba078c3ff082103be72c8e270289027612a8265061a027206fc0690d5d0366079811081ab003c0e64041802e010205fc185000102ee2ac80f0816b1d2c3fe40b38bf615f42fa86b502e102860508d1a8007139c00181470f5e1e7400283b707e5028608f84b880a70f941ef80528127136c27484c104290226184848680e3003c6dd4027892a02d406a400d878602f417083e5017500060008d1b001a01b417a80271b8e140c6e0402782ea05642a2400d801a00046de8057004e35b424781ed1a350076300801d08c5016e0918571007e0112011c0030141000603880231a5a008c000805706d605b412b8d2f08761d0c08e4001804634a400085c51a66170c00683c3026e344a011c00d0046000402d80f70b5e11dc1a1847f11aa136c04c845680b70034011857d084e0c0404c840f0afa02cc0498df500b6022467e4093881e01b4049809901c102ce6638cd101de333a050c78702b5008e01180a08113005409140238046000400686bf1125008e0118089016637ea044c02301120032049c099030e383a044c099081e01b402b827f004e095418280fb1b12360c6c284e705d20fd2035c5c101c1011620780de80471714000401d8c26146c1f3400180460034000806b003a0114694406b801a328c00e8d2900de34bc32e86b700d61344699406b8c0217d4695809301b234c200ec06f09d20bbc1bd8d13011234c2000c00d00020074022c16d00ad007633c879d003a0c046fd809902bd0006022806b001a19f405f840f0002043c30080990a01043e2c4820e81b30efc0ff40bf8cf21e74035840f003a3344108817c808b19e40ab800d0cf21e74035839d017e0364044804509d207f400e8d8881b319e43c387af02ee110c6b040bf8cf21e7420784891c0900762078160801b05a46dd81691a4e01b4098800d1aae044c00e80bf198a0dac12b80d9021e37a41698dec803b355c0368cfb00ae0dac002801d04ae3314305810f07ee1fc46f641139be2) (ReplayFast.packedGroup 6 0xac116801880bf016c03181df01ee0852028c051010101764e6808080b7077c05f8dcf00b603ec6f9405b8826379c0ef80bf1b9e00bc01f800d0bea016c1568df70bee009c6fc405b83be02fc6e7807f010201e43738e47198e079410b8009000e0f5c3c8808d00bd011e0318214807300c407d8046805f018c02d802f006200e202dc211053500e60798214805f002401780571ae900be018802f01320852017c0f71afe002402b802f01ee053c01f8009000e00e404d83af0ba60a0c3298257064e05ac1f180c501ba1074151826f0116038c1cd846702a612dc02d836103ce1d043d681891b11016e0048057029e001c69f807902ad00e601c803f000e00ca029c031015d00e601c8031042235d201cc039008e35ba01ccd7d0422034c6ba8079196100ce0758d12805f00c46ba401981d209a40a84005817e35aa000c0010cd602ca000c0050032001400085fb08ee05b4007800703821fc401780bf087215f401c875707b2045c2ce8593024a111c30f402f88ee070407b80010aae04ea00cc137017d00160028dd9000300142be816d00a6004403287f101ea006401980010b3a08bc3ab802e80670014029801900ba003c02d8dcc803311dc2be801107320f4c1ea823f00ca03d40b6800f006612d400c853d0a7612ba02dc4770afa014c008839907761fc41fb80cc80a7014c04b805c80a705b4029808308ee15f4029801507321fc41fb88d5042a0eec2fd800f017e01bc17587870f3a02f426d845d08fe0e8c21d8dda80a711dc46a85fb0afa003c0a28007002e0d0c230821509b6014c05f80fd0d92376c67a8d5300c236ca029c57d001e0514003847707260d0c0eb816d06f100162fd857d08ee042c02d80050606014c05280070686118408282ec80a7014c2be800f0606016c0028477002a1fc41cc843909ae0f64265838b020b1a0c2e9405380b615f423b816d002204143f8839903ba038c20283d500a6071a085c0a7021617ec2fa410b8e861b740188e0309f6371a082c019000a016a00cc0110afa11dc00c40e58a62206c07241019ca2339207ec06f047500de01b834c81f700dc22640ef806e07da076c0370321000e01b8002804f00dc01340eb806e048a022c0370089039e01b819681c300dc18e40a9806e02a206dc0370581035e01b824c81ab00dc18d401b806e006a068c0370785033e01b80d6819b00dc1c240c7806e18ba060c0370c5902f601b83f2817700dc1f640b7806e0fd205ac0370c3102c613583ae815700dc07740a7806e0e22052c00f08ee05140198018814700dc136409f806e098a04ec0370405026601b8332812f00dc25c4093806e189a044ce47010300dc0ed407f806e140203cc037062d01ce10d82c30a2101ae01f85d080c700dc225405d80ba00042c0817480bb347402dc0310076028202ac0b1006f016402a8099006200da02cc0bf06d609fc12a81270b1e09e42ec404f892a01fa01bc03b023d00be0528058805318040b18460804b026401783c9009e00dc10e80251ac6161c0078e11022a3634014828904f6065423f840b0292343a017c0370792013c01281a706360b1c683802f1b1100de012818d0792104c2bc8587001e335466d85c10a02017471e82f51966329c13d83230816046c64e4025804a0cec707402f802a0b92012cd63004a0634668402580b60a2c70683c9009e087401b818d098e108423f813d004a00ba01bc00f031a0f240278d651c2633546c582ad043a04f435e89bf0e7a1d0435586e7006e0414080846700e61acc00a8d0a80b70f24027818d001e016c6b28e111c26335421d821d0801016e1e4818d009e383c7068d6302823342017cd431a2a363c0178cb2809f00c41ab80a0808f0124050402f843a0ab40368306801b0034018804f0ae6028401780470b16174c6e283451b8e0c4404981930429013e027800d0076011c017858b0b06380c1a28e00809f0034023802f0b1600ec226804f0b86383a027c0bd026500be006804f0b0616346f4803b005e37c2027c58d001a01360188dba801b01e4026858f008e16342c58573001a013c02d8de31a46123406d806d00c6379202dc58f0b06162c2c6804700f20034027805b1bbe01ac690405b8b1e162c2c6804700f20034027856f0b82016c25c8d2480b7170407082f700b5013e6ed8d1f0b8207ca006c58f0b1a37342c780470b1600346f18081009e025c67c404f84e617042c5858f0ade005402780ef1af502060d98de280c301bc2e08542801b163c02a8047091a163c2c185010f5a1bfc0068ddd1b3e06f4660898d05e2065c6bc400d808e12342c785830a021eb437f878500c205541d2800d081609f46bb4061808e01342b781bd05ee160c2c785730ade06d400a8c9900c20ffc049835080f301342c78583008e16342c5856f1b6636d46dc8db7091a170428087850ece0bdc65c406381261b32030c063091a01841b28cc280c312340304063891a378467b84e700d21b32030c1bd017a053202dc1bd194101362c6858f1b9a163c02680558b82374a026c56f008e005c0da858f0b1601341a68cf8809b15bc09440478b1e373c2c180311be636f40668134808316441654033821a019200ec2c70c0e02d405140058bfe082c2c585f50d6a00fc00e803302f213d422884a90932044c0768005082a03ac05d80b706e5))) (q (q (ReplayFast.packedGroup 6 0x6c008898d001635fc00f804f001d006e00080050062005c6de4019800200140188dbd00c2005e0038cc6801b003400b80d30092001403c807f05ea328a00bc00d001e005c2468005007607b41b28d32802f001400b800d8002001401880a11b26003432980490506371c007877906f9005e03c80168013028c053874300fe1eb437382ad011226fc067846d0e0e1efc10d84dd01ae041c240865b1e0e0022007c01d0d6a001400c801b004201e40074021812e349a00ec005003600ec00c8d571be237b404a8dea8037013400240198002379a00bc001001e0184663400f801e005c00c8061006232ec01d8cd0803300041be840b001a141a00bc0611989003e0308cce8003005c04b800f000234ba009c2830026008200bc00f004e005c0008d84802f0014018806300460852007c0190bfe00740078027000a00ec0408007008a391c00b806b006a328a00cc01d000a003c01380811c8e005c0358007195e026c01d80811c8e01fc71e80931c4e32bc5ae8cd116c2333c65189bf01de07b4348801b043e149426f8485084a1e3200bcd41137e087c10e8d81196215e400880610065003e00b85710bf600740078005007637c40188deb0052119c00c821501e2104467d83f70f15006600e800f004e35f4003898d1989005e000800f1bd600740078005004e35f401484670056136c06f8cfb0032005a014cded007637c401883d100ed009e0168005006202047238029004e0074007802f03c6087c6f4833b07a100be002802d003a095c0f089c1013d00b600280811c8e031c36d8029004e18ac00e803b001e01cc0f281e7043e086401682c51be2311c6218de9067637ac6f682590d2601dc113860d097e0dda016c0811c8e00740f38257000a0d2404940298052009c2ff804500fe007400385f5067e022a014c005014e142c00e4027803a01540368069005e17ec014802d000a009c6b0402f8052001402a806900da007407d802f000e17d40418d3a805f015400e806900da00b600282c701f6024c04e80d51c4e09c404580430b061de2014c05500d201b400e8005001e37bc69382c701aa01d2013ce0b1a0a34c4028803f043a333a00ec00500620284013800100c2370c65d801d1b8e024c03f8e271c7a00a41d083bf1b7e17d42ff8dc11b8a046c0218cf100ca35b2014c005006202841d7825700aa0f740258dc0803b001401880a100c20074013c005006201c2010c283004208d42ef4017800e3312009c0c300f5001e03c800580b205ec00b8013000e009c002800d0ca60a0c6ec85e108160df435a8dd6804700840dd8283075e017c3ac80850015005e003805500de03f415f8214800f001c009c0051b9d001e00980070046005c07e80b109a9008e0318d90802f004c0138581002e00b40548d9f00460b9c0148da0805b1604094806319d9004e01b801319e500a61058dd880273754014846d000e004c0508db70ba6194c182835b1bb100a60038ce50026352a003c1df008e001c01486531a3900a600383110172009c112812b1bad001e6ea81df004e37642738029019e03bc0318d1d042a00b406d8d3f0042001a016c40b04fa34fa014c0d1004f016c6e64005811a015c016817b000a007600e8601005611d41d780010e4e1a1a00ec6010bea01f414183af0ba6136c278801d08fe114408c819900de00a420585e100a6009c2b7812d010e0242014c3a51c7202da013c283075e174c2ef8053054a0054072401d8c0200e40148339003a10540294005800237546ec80a70e8601fc3c280c1101e1e5c02b817b075e095c2e98305050600b400285f5005e0efc39b80ed08fe009c26d834b011e00f4029c5df027e0324065802102dd00be12b8d550ce636d41358cf7048e3772002cdd9050615cc3bc85710f0a05841d083a50776001426d8455130a02ea002c47f0bfe15c41d7825700023754017833f014a001424a8dd6800b014c69f86730009029603280d919d9015e0bd83af014a09ac02b8037193102960308cad00c200046ea8cb901370ebc12b8089811219ca047c26b1b6d02360078dcc800f001c0804029800e00a2045c00701fd011600380448107001c0474075800e0482035c0070cfd0196003832280c3001c178405f800e040a02bc007065d00fe003867a8073001c230402f800e117a015c00708c5009e00384648017001c005401d802a044200cc00705c5002603a818e800f00e400e802f0012006400381af0422009c02b8dcd1b76331410e8d57022a04f46f78421067637b2013c0090032001c0d78057042200743c88467007237346dd803b04ba37c200cc019004e00e40698de8804f006400e802f007e001c0158019003a08446e88d5b00ae36fc013802f199204f42108dff022a01047004057805e00741088031001200646e88007035e373401f80aa805702ac6f440198012015c00c802b003a00bc0738dcc803300ac00c805b809205ea00cc01d088a006201cc02f01ce0072015c02f003a039c018803901f636ea013c21d039d007602d8031005603dc007802f007e002410a8027014236ec03785d1003a3712013c06100b600bc084803f00ca017c6b080ad01c2356c2c1802680cb00ac007805f1aad0186035802a80b70844015807f01ee050c6cd402b805636f402d8d58805708440188dce803302fc017810901f2) (ReplayFast.packedGroup 3 0x22008c0050006003c006803b0016263435a80a7000e142c6578cd100123332001c001001a000c06980168007000c024800b001a01040698097000a0d74167805c80070124002800b0b22003401d8579004a0cec273800501a6000c0368d111a5e052c651400d8016001401880a1001a0124007400d8002001401880a100c2043c00886b51b7a00140188dc7000a00c405085d3060a139c6a68cbb1ada370c236815b016a19d2005c00b001a004c00c800f064200540334019800a00c46e2803b1c1e381c17380d11a0a01946c340138016025c698401180c20194009400d800237e4005c001000a00346d280191a52)) (q (ReplayFast.packedGroup 1 0x18404b8d288007000c0078005001a00ec00580111a8e36bc07d80091b4e0cec6d5401180220014001800f001a00ec00586b501a235046c48d8501f6) (ReplayFast.packedGroup 0 0x28099000200340018007198e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27762 : (runProg 6 (evenMask 217) (s27762,get4 s27762 0) p27762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h69 h74 h85 h89 h98 h117 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27762 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z960 u3 3) u51 51),Z5409,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1940,Z6300,Z1940,Z1940⟩,⟨(R u113 Z2936 113),(R (R Z7721 u25 25) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z272 u2 2),Z4773,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5674,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2191,(R Z6656 u118 118),Z2191,Z2191⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5057,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),(R Z5815 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2347 u101 101),(R (R (R Z6987 u25 25) u89 89) u118 118),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3390⟩,⟨⟨Z677,Z5245,Z677,Z677⟩,⟨(R u98 Z1749 98),Z6042,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7347 u25 25) u89 89),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z996,Z5477,Z996,Z996⟩,⟨(R u48 Z2038 48),Z6380,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2994⟩,⟨⟨Z310,Z4878,Z310,Z310⟩,⟨(R u96 Z1238 96),(R Z5701 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2227,Z6735,Z2227,Z2227⟩,Z3184⟩,⟨⟨Z545,Z5097,Z545,Z545⟩,⟨(R u32 Z1534 32),(R Z5862 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2389 112),Z7101,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3439⟩,⟨⟨Z736,(R Z5267 u127 127),Z736,Z736⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6106,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7421,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3675⟩⟩,⟨⟨⟨Z175,Z4053,Z175,Z175⟩,⟨Z1037,Z5537,Z1037,Z1037⟩,⟨(R u112 Z2074 112),Z6448,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3045⟩,⟨⟨Z345,(R Z4936 u127 127),Z345,Z345⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R Z6813 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z590,Z5152,Z590,Z590⟩,⟨(R u32 Z1577 32),Z5946,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7177 u25 25) u74 74) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3495⟩,⟨⟨Z772,Z5307,Z772,Z772⟩,⟨Z1843,Z6164,Z1843,Z1843⟩,⟨(R u49 (R u37 Z2687 37) 49),(R (R (R Z7517 u25 25) u89 89) u118 118),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3762⟩⟩,⟨⟨⟨Z192,Z4609,Z192,Z192⟩,⟨(R Z1120 u21 21),(R Z5597 u127 127),(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R Z2133 u97 97),(R (R Z6530 u25 25) u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3086⟩,⟨⟨Z379,Z5016,Z379,Z379⟩,⟨Z1411,Z5779,Z1411,Z1411⟩,⟨(R u37 Z2306 37),(R (R Z6890 u25 25) u89 89),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3333⟩,⟨⟨Z645,(R Z5192 u127 127),Z645,Z645⟩,⟨(R u32 Z1636 32),(R (R Z5987 u25 25) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7246 u25 25) u74 74) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3542⟩,⟨⟨Z894,Z5371,Z894,Z894⟩,⟨(R u37 Z1880 37),(R Z6228 u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R u119 (R Z2839 u117 117) 119) u127 127),Z7622,(R (R u119 (R Z2839 u117 117) 119) u127 127),(R (R u119 (R Z2839 u117 117) 119) u127 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5414 u127 127),Z971,Z971⟩,⟨(R (R Z1974 u101 101) u118 118),Z6324,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2962,(R (R (R Z7726 u25 25) u89 89) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z288,(R Z4812 u127 127),Z288,Z288⟩,⟨(R u32 Z1203 32),Z5681,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2201,Z6672,Z2201,Z2201⟩,(R (R Z3153 u117 117) u127 127)⟩,⟨⟨Z512,Z5061,Z512,Z512⟩,⟨(R u85 Z1500 85),(R Z5836 u127 127),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2360 48),(R Z7004 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3395⟩,⟨⟨Z688,Z5253,Z688,Z688⟩,⟨(R u98 Z1753 98),(R (R Z6058 u25 25) u89 89),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2605 113),(R (R Z7352 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1014,Z5485,Z1014,Z1014⟩,⟨(R u48 Z2045 48),Z6396,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2998⟩,⟨⟨Z320,(R Z4900 u127 127),Z320,Z320⟩,⟨(R u96 Z1247 96),(R Z5706 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2231,(R Z6748 u74 74),Z2231,Z2231⟩,(R Z3208 u118 118)⟩,⟨⟨Z551,Z5116,Z551,Z551⟩,⟨(R u96 Z1548 96),Z5866,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),(R (R Z7121 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3451⟩,⟨⟨Z740,Z5280,Z740,Z740⟩,⟨Z1797,Z6120,Z1797,Z1797⟩,⟨Z2669,(R (R (R Z7439 u25 25) u89 89) u118 118),Z2669,Z2669⟩,Z3701⟩⟩,⟨⟨⟨Z180,Z4113,Z180,Z180⟩,⟨Z1041,Z5548,Z1041,Z1041⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6500 u25 25) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3049⟩,⟨⟨(R Z349 u69 69),Z4947,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1381 u25 25),Z5748,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2269 112),(R (R Z6833 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3317⟩,⟨⟨(R Z614 u74 74),Z5167,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1581 32),Z5958,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),(R (R Z7197 u74 74) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3503⟩,⟨⟨Z777,Z5323,Z777,Z777⟩,⟨(R u98 Z1847 98),(R Z6172 u74 74),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2748,Z7551,Z2748,Z2748⟩,Z3767⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4677,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1126 85),Z5638,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2140,Z6580,Z2140,Z2140⟩,Z3104⟩,⟨⟨Z400,Z5031,Z400,Z400⟩,⟨(R u32 Z1420 32),Z5786,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 Z2313 37),Z6919,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3341⟩,⟨⟨Z654,Z5198,Z654,Z654⟩,⟨(R u96 Z1646 96),Z6008,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R (R Z7296 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3575⟩,⟨⟨Z920,Z5377,Z920,Z920⟩,⟨(R u37 Z1887 37),Z6242,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R Z2864 u55 55),(R (R Z7699 u25 25) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3870,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z985 u81 81),Z5441,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u119 Z2009 119),Z6338,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7826 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4844,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1216 32),Z5690,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2205,(R Z6686 u118 118),Z2205,Z2205⟩,Z3158⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨(R u85 Z1512 85),(R Z5849 u127 127),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2364 48),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3417⟩,⟨⟨Z697,Z5259,Z697,Z697⟩,⟨(R u98 Z1757 98),Z6076,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2615 113),Z7398,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3660⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,⟨Z1019,Z5499,Z1019,Z1019⟩,⟨(R u112 Z2058 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3009⟩,⟨⟨(R Z326 u3 3),Z4910,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1333,Z5723,Z1333,Z1333⟩,⟨Z2237,(R (R Z6768 u25 25) u89 89),Z2237,Z2237⟩,(R Z3233 u55 55)⟩,⟨⟨Z560,(R Z5137 u127 127),Z560,Z560⟩,⟨(R u96 Z1558 96),(R Z5870 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R (R Z7126 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3456⟩,⟨⟨Z745,Z5293,Z745,Z745⟩,⟨(R Z1812 u97 97),Z6134,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2674,(R (R Z7490 u25 25) u89 89),Z2674,Z2674⟩,Z3708⟩⟩,⟨⟨⟨Z184,Z4229,Z184,Z184⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z5576 u127 127),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2110,(R (R Z6512 u25 25) u89 89),Z2110,Z2110⟩,Z3054⟩,⟨⟨Z354,Z4985,Z354,Z354⟩,⟨Z1395,(R Z5752 u127 127),Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R (R Z6838 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3322⟩,⟨⟨Z621,(R Z5182 u127 127),Z621,Z621⟩,⟨(R u96 Z1601 96),Z5966,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7216 u25 25) u74 74) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3512⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5339 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1856 98),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2755 u50 50),(R (R Z7582 u25 25) u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3774⟩⟩,⟨⟨⟨Z247,Z4743,Z247,Z247⟩,⟨Z1148,Z5657,Z1148,Z1148⟩,⟨(R Z2162 u34 34),Z6594,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3109⟩,⟨⟨Z405,Z5047,Z405,Z405⟩,⟨(R u32 Z1431 32),(R Z5806 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2333,(R (R Z6948 u25 25) u89 89),Z2333,Z2333⟩,Z3372⟩,⟨⟨Z663,Z5217,Z663,Z663⟩,⟨(R u96 Z1651 96),Z6026,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2508 113),(R Z7315 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨(R Z930 u81 81),Z5388,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6260,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u119 Z2873 119),(R (R Z7704 u25 25) u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z5459,Z990,Z990⟩,⟨Z2021,Z6352,Z2021,Z2021⟩,Z2988⟩,⟨⟨Z299,Z4865,Z299,Z299⟩,⟨(R u96 Z1229 96),Z5695,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2218,Z6718,Z2218,Z2218⟩,Z3175⟩,⟨⟨Z539,(R Z5072 u127 127),Z539,Z539⟩,⟨(R u32 Z1530 32),Z5857,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2385 112),(R (R Z7071 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433⟩,⟨⟨Z721,Z5263,Z721,Z721⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6094,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2645,Z7410,Z2645,Z2645⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4017,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1027,(R Z5507 u127 127),Z1027,Z1027⟩,⟨(R u112 Z2067 112),Z6428,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z335,Z4924,Z335,Z335⟩,⟨(R (R Z1356 u74 74) u89 89),Z5738,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),Z6793,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3264⟩,⟨⟨Z564,Z5144,Z564,Z564⟩,⟨Z1572,Z5926,Z1572,Z1572⟩,⟨(R u112 Z2431 112),(R Z7158 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3467⟩,⟨⟨Z749,Z5303,Z749,Z749⟩,⟨(R Z1817 u97 97),(R Z6150 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2678,Z7499,Z2678,Z2678⟩,Z3758⟩⟩,⟨⟨⟨Z188,Z4477,Z188,Z188⟩,⟨Z1113,(R Z5586 u127 127),Z1113,Z1113⟩,⟨Z2119,(R (R Z6522 u25 25) u89 89),Z2119,Z2119⟩,Z3075⟩,⟨⟨Z374,Z4997,Z374,Z374⟩,⟨(R Z1407 u89 89),Z5765,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2286 112),Z6872,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3326⟩,⟨⟨(R Z639 u9 9),(R Z5186 u127 127),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1627 32),Z5978,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z7241 u25 25) u74 74) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5359,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1869,(R Z6212 u74 74),Z1869,Z1869⟩,⟨(R u119 Z2832 119),(R (R Z7587 u25 25) u89 89),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3810⟩⟩,⟨⟨⟨Z262,Z4751,Z262,Z262⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5667,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u98 Z2176 98),(R Z6636 u118 118),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3119⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5053 u127 127),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1445 96),Z5811,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2343 u101 101),Z6969,(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3380⟩,⟨⟨(R Z669 u69 69),Z5235,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1655 96),(R Z6034 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7327 u118 118),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3619⟩,⟨⟨(R Z934 u81 81),Z5404,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u37 Z1927 37),(R Z6276 u118 118),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R u113 Z2924 113),(R (R Z7716 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3861,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R Z962 u3 3) u51 51),Z5410,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1950 u34 34),(R (R Z6306 u25 25) u89 89),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2946,(R (R Z7722 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z284,Z4779,Z284,Z284⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5677,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2193,Z6662,Z2193,Z2193⟩,Z3141⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5058,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),(R Z5816 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),(R (R Z6989 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3392⟩,⟨⟨Z678,Z5247,Z678,Z678⟩,⟨(R u98 Z1750 98),Z6044,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R (R Z7348 u25 25) u89 89) u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5478,Z999,Z999⟩,⟨(R u48 Z2039 48),(R Z6384 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2995⟩,⟨⟨Z314,(R Z4888 u127 127),Z314,Z314⟩,⟨(R u96 Z1241 96),Z5702,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2228,(R (R Z6737 u25 25) u89 89),Z2228,Z2228⟩,Z3190⟩,⟨⟨Z547,(R Z5101 u127 127),Z547,Z547⟩,⟨(R u32 Z1535 32),Z5863,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2390 112),(R Z7102 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3443⟩,⟨⟨Z737,Z5272,Z737,Z737⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6108,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7435 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3677⟩⟩,⟨⟨⟨Z177,Z4065,Z177,Z177⟩,⟨Z1038,Z5540,Z1038,Z1038⟩,⟨(R u112 Z2076 112),(R (R Z6497 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3046 u127 127)⟩,⟨⟨Z346,Z4939,Z346,Z346⟩,⟨Z1368,Z5745,Z1368,Z1368⟩,⟨(R u48 Z2259 48),Z6817,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z591,(R Z5156 u127 127),Z591,Z591⟩,⟨(R u32 Z1578 32),Z5950,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R Z7187 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3496⟩,⟨⟨Z773,(R Z5309 u127 127),Z773,Z773⟩,⟨(R Z1844 u34 34),Z6166,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z7519 u25 25) u89 89),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3763⟩⟩,⟨⟨⟨Z193,(R Z4617 u127 127),Z193,Z193⟩,⟨Z1121,Z5603,Z1121,Z1121⟩,⟨(R Z2134 u97 97),(R (R Z6532 u25 25) u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3092⟩,⟨⟨Z380,Z5026,Z380,Z380⟩,⟨(R Z1412 u89 89),Z5783,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2308,(R Z6896 u118 118),Z2308,Z2308⟩,Z3335⟩,⟨⟨Z647,Z5194,Z647,Z647⟩,⟨(R u32 Z1642 32),(R (R Z5988 u25 25) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7247 u25 25) u74 74) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3564⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z5372 u127 127),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u37 Z1881 37),(R Z6232 u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2840,(R Z7625 u118 118),Z2840,Z2840⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3866,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z972,Z5415,Z972,Z972⟩,⟨Z1977,Z6328,Z1977,Z1977⟩,⟨Z2965,(R (R Z7730 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z289,Z4821,Z289,Z289⟩,⟨(R u32 Z1209 32),Z5683,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2202,(R Z6680 u118 118),Z2202,Z2202⟩,(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z518,Z5062,Z518,Z518⟩,⟨(R u85 Z1501 85),(R Z5837 u127 127),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2361 48),Z7021,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3397⟩,⟨⟨Z690,Z5255,Z690,Z690⟩,⟨(R u98 Z1754 98),(R (R Z6060 u25 25) u89 89),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7382,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1015,(R Z5487 u127 127),Z1015,Z1015⟩,⟨(R u48 Z2047 48),Z6398,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2999⟩,⟨⟨(R Z321 u3 3),(R Z4902 u127 127),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1307,(R Z5707 u127 127),Z1307,Z1307⟩,⟨Z2233,(R Z6749 u74 74),Z2233,Z2233⟩,(R Z3210 u118 118)⟩,⟨⟨Z556,Z5122,Z556,Z556⟩,⟨(R u96 Z1549 96),(R Z5867 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R (R Z7122 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3452⟩,⟨⟨Z741,Z5283,Z741,Z741⟩,⟨Z1798,(R (R Z6125 u25 25) u89 89),Z1798,Z1798⟩,⟨Z2671,(R (R Z7441 u25 25) u89 89),Z2671,Z2671⟩,Z3703⟩⟩,⟨⟨⟨Z181,Z4121,Z181,Z181⟩,⟨(R u85 Z1070 85),Z5561,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6506 u25 25) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3050 u127 127)⟩,⟨⟨(R Z350 u69 69),(R Z4965 u127 127),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1384 u25 25),(R Z5749 u127 127),(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u112 Z2273 112),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3319⟩,⟨⟨Z616,Z5173,Z616,Z616⟩,⟨(R u32 Z1582 32),Z5960,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7202 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3505⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5335,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1848 98),(R Z6174 u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2749,(R Z7552 u118 118),Z2749,Z2749⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4693,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1127 85),Z5648,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2143,(R Z6582 u118 118),Z2143,Z2143⟩,Z3105⟩,⟨⟨Z401,Z5042,Z401,Z401⟩,⟨(R u32 Z1425 32),(R Z5787 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u37 Z2315 37),(R (R Z6921 u25 25) u89 89),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3351⟩,⟨⟨Z656,Z5202,Z656,Z656⟩,⟨(R u96 Z1647 96),(R Z6012 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2501 49),Z7307,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3589⟩,⟨⟨Z921,Z5380,Z921,Z921⟩,⟨(R u37 Z1891 37),Z6244,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R Z2865 u55 55),(R (R (R Z7700 u25 25) u89 89) u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3871,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z986 u81 81),Z5448,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2010,Z6340,Z2010,Z2010⟩,⟨Z2984,Z7831,Z2984,Z2984⟩⟩,⟨⟨(R Z295 u69 69),Z4846,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1218 32),(R Z5692 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2208,(R Z6688 u118 118),Z2208,Z2208⟩,Z3163⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5069,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),(R Z5852 u127 127),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7057 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3418⟩,⟨⟨Z706,Z5260,Z706,Z706⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6080,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2616 113),(R (R Z7400 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3661⟩⟩,⟨⟨⟨Z160,Z3977,Z160,Z160⟩,⟨Z1021,Z5501,Z1021,Z1021⟩,⟨(R u112 Z2061 112),Z6416,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3018⟩,⟨⟨Z332,Z4916,Z332,Z332⟩,⟨Z1348,(R Z5724 u127 127),Z1348,Z1348⟩,⟨Z2238,Z6778,Z2238,Z2238⟩,Z3234⟩,⟨⟨Z561,Z5140,Z561,Z561⟩,⟨(R u96 Z1559 96),(R Z5871 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R (R Z7127 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3460⟩,⟨⟨Z746,(R Z5297 u127 127),Z746,Z746⟩,⟨(R Z1813 u97 97),Z6142,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2675,Z7492,Z2675,Z2675⟩,Z3710⟩⟩,⟨⟨⟨Z185,Z4297,Z185,Z185⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5581,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2113,(R (R (R Z6514 u25 25) u89 89) u118 118),Z2113,Z2113⟩,Z3068⟩,⟨⟨Z356,Z4992,Z356,Z356⟩,⟨Z1403,Z5758,Z1403,Z1403⟩,⟨(R u112 Z2280 112),(R Z6851 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3323⟩,⟨⟨Z622,Z5183,Z622,Z622⟩,⟨(R u96 Z1603 96),Z5968,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R Z7218 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3514⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5345,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1857 98),(R Z6198 u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2757 u50 50),(R (R (R Z7583 u25 25) u89 89) u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3793⟩⟩,⟨⟨⟨Z249,Z4745,Z249,Z249⟩,⟨(R (R Z1170 u21 21) u55 55),Z5658,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u98 Z2164 98),Z6596,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3113⟩,⟨⟨(R u65 Z443 65),Z5048,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1432 32),Z5807,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2334,(R (R Z6960 u25 25) u89 89),Z2334,Z2334⟩,Z3373⟩,⟨⟨(R Z665 u69 69),(R Z5221 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1652 96),Z6028,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2512 113),Z7318,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩,⟨⟨(R Z931 u81 81),(R Z5389 u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6268,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u119 Z2876 119),(R (R Z7712 u25 25) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z5470,Z991,Z991⟩,⟨(R u119 Z2022 119),(R (R Z6358 u25 25) u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2990⟩,⟨⟨Z300,Z4873,Z300,Z300⟩,⟨(R u96 Z1232 96),Z5696,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2224,(R (R Z6720 u25 25) u89 89),Z2224,Z2224⟩,Z3176⟩,⟨⟨Z541,Z5075,Z541,Z541⟩,⟨(R u32 Z1531 32),(R Z5859 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2386 112),(R (R Z7084 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434⟩,⟨⟨(R Z723 u74 74),Z5264,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6100,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2646,(R (R Z7412 u25 25) u89 89),Z2646,Z2646⟩,Z3668⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,⟨Z1029,(R Z5508 u127 127),Z1029,Z1029⟩,⟨(R u112 Z2070 112),(R Z6432 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3028⟩,⟨⟨Z336,Z4926,Z336,Z336⟩,⟨(R (R Z1357 u74 74) u89 89),Z5741,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6795 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z565,Z5145,Z565,Z565⟩,⟨(R u32 Z1573 32),Z5930,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),Z7161,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3488⟩,⟨⟨Z761,Z5304,Z761,Z761⟩,⟨Z1818,(R Z6152 u118 118),Z1818,Z1818⟩,⟨Z2679,(R (R Z7513 u25 25) u89 89),Z2679,Z2679⟩,Z3759⟩⟩,⟨⟨⟨Z189,Z4597,Z189,Z189⟩,⟨Z1114,Z5592,Z1114,Z1114⟩,⟨Z2122,(R (R Z6524 u25 25) u89 89),Z2122,Z2122⟩,Z3077⟩,⟨⟨Z375,Z4999,Z375,Z375⟩,⟨(R Z1408 u89 89),Z5775,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2295,(R Z6877 u118 118),Z2295,Z2295⟩,Z3327⟩,⟨⟨(R Z640 u9 9),Z5187,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1628 32),Z5980,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7242 u25 25) u74 74) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5360,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u37 Z1873 37),(R (R Z6216 u74 74) u118 118),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R u119 (R Z2834 u117 117) 119) u127 127),(R Z7600 u118 118),(R (R u119 (R Z2834 u117 117) 119) u127 127),(R (R u119 (R Z2834 u117 117) 119) u127 127)⟩,Z3814⟩⟩,⟨⟨⟨Z263,Z4757,Z263,Z263⟩,⟨(R u85 Z1185 85),Z5668,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u98 Z2179 98),Z6646,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3120⟩,⟨⟨Z471,Z5054,Z471,Z471⟩,⟨(R u96 Z1446 96),Z5812,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2344,(R (R Z6983 u25 25) u89 89),Z2344,Z2344⟩,Z3382⟩,⟨⟨(R Z670 u69 69),Z5236,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1656 96),(R Z6036 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2552 113),Z7330,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨Z936,Z5405,Z936,Z936⟩,⟨(R u37 Z1928 37),Z6288,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u113 Z2927 113),(R (R Z7717 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,(R Z5411 u127 127),Z967,Z967⟩,⟨(R u98 Z1963 98),(R (R Z6308 u25 25) u89 89),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2958,(R (R (R Z7724 u25 25) u89 89) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z285,(R Z4783 u127 127),Z285,Z285⟩,⟨Z1191,Z5678,Z1191,Z1191⟩,⟨Z2197,Z6664,Z2197,Z2197⟩,Z3150⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5059,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,Z5832,Z1466,Z1466⟩,⟨(R u48 Z2351 48),(R (R Z6990 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3393⟩,⟨⟨Z679,Z5250,Z679,Z679⟩,⟨(R u98 Z1751 98),Z6046,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2603 113),(R (R Z7350 u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z5479,Z1005,Z1005⟩,⟨(R u48 Z2041 48),Z6390,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2996⟩,⟨⟨Z315,Z4891,Z315,Z315⟩,⟨(R u96 Z1242 96),(R Z5704 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2229,Z6742,Z2229,Z2229⟩,Z3191⟩,⟨⟨Z548,Z5104,Z548,Z548⟩,⟨(R u96 Z1546 96),Z5864,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),Z7105,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3445⟩,⟨⟨Z738,Z5274,Z738,Z738⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6110,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2660,(R (R Z7437 u25 25) u89 89),Z2660,Z2660⟩,Z3697⟩⟩,⟨⟨⟨Z178,Z4085,Z178,Z178⟩,⟨Z1039,(R Z5541 u127 127),Z1039,Z1039⟩,⟨Z2083,(R (R Z6498 u25 25) u89 89),Z2083,Z2083⟩,(R Z3047 u127 127)⟩,⟨⟨(R Z347 u69 69),Z4940,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1377,(R Z5746 u127 127),Z1377,Z1377⟩,⟨(R u48 Z2260 48),(R (R Z6830 u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z612 u74 74),Z5160,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1579 32),Z5954,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R Z7188 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3498⟩,⟨⟨Z774,(R Z5312 u127 127),Z774,Z774⟩,⟨(R u98 Z1845 98),Z6168,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2736,(R (R Z7520 u25 25) u89 89),Z2736,Z2736⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4625,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1122 85),Z5623,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2135 u97 97),Z6574,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3101⟩,⟨⟨Z383,(R Z5028 u127 127),Z383,Z383⟩,⟨Z1413,Z5784,Z1413,Z1413⟩,⟨(R u37 Z2310 37),(R Z6904 u74 74),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3337⟩,⟨⟨Z650,Z5196,Z650,Z650⟩,⟨(R u96 Z1643 96),Z6004,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z7277 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3566⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5374,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u37 Z1885 37),Z6234,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2853,(R Z7626 u118 118),Z2853,Z2853⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u81 81),(R Z5416 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u37 Z1978 37),(R Z6330 u118 118),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7731 u25 25) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z290,Z4839,Z290,Z290⟩,⟨(R u32 Z1210 32),Z5684,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2203,(R Z6682 u118 118),Z2203,Z2203⟩,(R Z3156 u117 117)⟩,⟨⟨Z519,Z5063,Z519,Z519⟩,⟨(R u85 Z1506 85),(R Z5842 u127 127),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2362 48),Z7025,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3399⟩,⟨⟨Z694,(R Z5257 u127 127),Z694,Z694⟩,⟨(R u98 Z1755 98),Z6066,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7391 u118 118),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3656⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1017,(R Z5493 u127 127),Z1017,Z1017⟩,⟨(R u48 Z2048 48),Z6400,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3005⟩,⟨⟨(R Z322 u3 3),(R Z4903 u127 127),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1327,Z5712,Z1327,Z1327⟩,⟨Z2235,(R Z6751 u74 74),Z2235,Z2235⟩,Z3224⟩,⟨⟨Z557,(R Z5126 u127 127),Z557,Z557⟩,⟨(R u96 Z1556 96),(R Z5868 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7123 u25 25) u89 89) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3454⟩,⟨⟨Z742,(R Z5284 u127 127),Z742,Z742⟩,⟨Z1800,(R (R Z6126 u25 25) u89 89),Z1800,Z1800⟩,⟨Z2672,(R (R Z7442 u25 25) u89 89),Z2672,Z2672⟩,Z3704⟩⟩,⟨⟨⟨Z182,(R Z4185 u127 127),Z182,Z182⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5573,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6508 u25 25) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z352 u69 69),Z4974,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1385,Z5750,Z1385,Z1385⟩,⟨(R u112 Z2274 112),(R (R Z6836 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3320⟩,⟨⟨(R Z617 u74 74),(R Z5177 u127 127),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1599 96),(R Z5962 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7204 u25 25) u74 74) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3506⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5336,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,(R Z6184 u74 74),Z1852,Z1852⟩,⟨Z2750,(R (R Z7579 u25 25) u89 89),Z2750,Z2750⟩,Z3771⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4701,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1129 85),(R Z5649 u127 127),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2146,(R Z6584 u118 118),Z2146,Z2146⟩,Z3107⟩,⟨⟨Z403,Z5044,Z403,Z403⟩,⟨(R u32 Z1426 32),(R Z5788 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,Z6933,Z2327,Z2327⟩,Z3352⟩,⟨⟨Z657,Z5203,Z657,Z657⟩,⟨(R u96 Z1648 96),Z6020,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7309 u25 25) u89 89),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3613⟩,⟨⟨Z923,(R Z5381 u127 127),Z923,Z923⟩,⟨(R u37 (R Z1892 u33 33) 37),(R (R Z6250 u25 25) u89 89),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2866,(R (R Z7702 u25 25) u89 89),Z2866,Z2866⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3873,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z988 u81 81),Z5451,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u119 Z2013 119),Z6342,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2985⟩,⟨⟨(R Z296 u69 69),(R Z4848 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1219 32),Z5693,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2209,Z6708,Z2209,Z2209⟩,Z3166⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5070,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5855,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),Z7067,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3427⟩,⟨⟨(R Z719 u74 74),Z5261,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6084 u118 118),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2617 113),Z7404,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3663⟩⟩,⟨⟨⟨Z161,Z3981,Z161,Z161⟩,⟨Z1024,Z5503,Z1024,Z1024⟩,⟨(R u112 Z2064 112),Z6424,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z333,(R Z4920 u127 127),Z333,Z333⟩,⟨(R (R Z1354 u74 74) u89 89),Z5727,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2240,(R (R Z6782 u25 25) u89 89),Z2240,Z2240⟩,(R Z3235 u55 55)⟩,⟨⟨Z562,Z5141,Z562,Z562⟩,⟨(R u96 Z1560 96),(R Z5872 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),Z7139,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3462⟩,⟨⟨Z747,Z5298,Z747,Z747⟩,⟨(R Z1814 u97 97),Z6144,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2676,Z7495,Z2676,Z2676⟩,Z3715⟩⟩,⟨⟨⟨Z186,Z4385,Z186,Z186⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z5583 u127 127),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2115,(R (R (R Z6515 u25 25) u89 89) u118 118),Z2115,Z2115⟩,Z3073⟩,⟨⟨Z357,Z4994,Z357,Z357⟩,⟨Z1404,(R Z5760 u127 127),Z1404,Z1404⟩,⟨(R u112 Z2281 112),Z6868,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3324⟩,⟨⟨Z628,Z5184,Z628,Z628⟩,⟨(R u96 Z1604 96),Z5970,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R Z7221 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5353,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1859 98),(R Z6200 u74 74),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2759 u50 50),(R (R Z7585 u25 25) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3794⟩⟩,⟨⟨⟨Z255,Z4746,Z255,Z255⟩,⟨(R (R Z1172 u21 21) u55 55),Z5661,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u98 Z2167 98),Z6600,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3114⟩,⟨⟨(R u65 Z447 65),(R Z5050 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1440 96),Z5809,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,Z6962,Z2340,Z2340⟩,Z3375⟩,⟨⟨(R Z666 u69 69),Z5224,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1653 96),Z6030,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z7321 u25 25) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3617⟩,⟨⟨(R Z932 u81 81),Z5393,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6270,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R Z2892 u118 118),(R (R (R Z7713 u25 25) u89 89) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R Z5472 u127 127),Z992,Z992⟩,⟨(R u119 Z2023 119),(R (R Z6360 u25 25) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2991⟩,⟨⟨Z308,Z4874,Z308,Z308⟩,⟨(R u96 Z1235 96),(R Z5697 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2225,Z6730,Z2225,Z2225⟩,Z3181⟩,⟨⟨Z542,Z5077,Z542,Z542⟩,⟨(R u32 Z1532 32),Z5860,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2387 112),(R (R Z7096 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3436⟩,⟨⟨Z724,Z5265,Z724,Z724⟩,⟨Z1765,(R Z6102 u74 74),Z1765,Z1765⟩,⟨Z2647,Z7417,Z2647,Z2647⟩,Z3670⟩⟩,⟨⟨⟨Z173,(R Z4045 u127 127),Z173,Z173⟩,⟨Z1031,Z5526,Z1031,Z1031⟩,⟨(R u112 Z2071 112),Z6440,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3035⟩,⟨⟨Z343,Z4931,Z343,Z343⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z5742 u127 127),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2253 48),Z6804,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z567,Z5146,Z567,Z567⟩,⟨(R u32 Z1575 32),(R Z5934 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R Z7166 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3489⟩,⟨⟨Z767,Z5305,Z767,Z767⟩,⟨Z1824,Z6160,Z1824,Z1824⟩,⟨Z2680,(R (R Z7515 u25 25) u89 89),Z2680,Z2680⟩,Z3760⟩⟩,⟨⟨⟨Z190,Z4601,Z190,Z190⟩,⟨(R Z1116 u21 21),Z5595,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2130 u97 97),(R (R Z6526 u25 25) u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3078⟩,⟨⟨Z377,(R Z5001 u127 127),Z377,Z377⟩,⟨(R Z1409 u89 89),Z5776,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2301,Z6881,Z2301,Z2301⟩,Z3328⟩,⟨⟨(R Z643 u9 9),(R Z5189 u127 127),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z5985 u25 25) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2480 112),(R (R (R (R Z7243 u25 25) u74 74) u89 89) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3533⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5362 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 Z1875 37),(R Z6224 u74 74),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R u119 (R Z2835 u117 117) 119) u127 127),(R Z7618 u118 118),(R (R u119 (R Z2835 u117 117) 119) u127 127),(R (R u119 (R Z2835 u117 117) 119) u127 127)⟩,Z3816⟩⟩,⟨⟨⟨Z267,Z4763,Z267,Z267⟩,⟨(R u85 Z1186 85),Z5669,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2185 u74 74),Z6648,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3121⟩,⟨⟨Z472,(R Z5055 u127 127),Z472,Z472⟩,⟨(R u96 Z1450 96),(R Z5813 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2345 u101 101),(R (R Z6985 u25 25) u89 89),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3384⟩,⟨⟨Z671,Z5241,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6038,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7344 u25 25) u89 89),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3642⟩,⟨⟨Z941,(R Z5407 u127 127),Z941,Z941⟩,⟨(R u37 Z1932 37),Z6290,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R u113 Z2930 113),(R (R (R Z7718 u25 25) u89 89) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z968,Z5413,Z968,Z968⟩,⟨(R u98 Z1968 98),Z6314,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2959,(R (R (R Z7725 u25 25) u89 89) u118 118),Z2959,Z2959⟩⟩,⟨⟨Z287,Z4787,Z287,Z287⟩,⟨(R u119 Z1193 119),(R Z5679 u127 127),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2199,Z6668,Z2199,Z2199⟩,(R (R Z3152 u117 117) u127 127)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5060,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1491 u21 21) u25 25),(R Z5834 u127 127),(R (R Z1491 u21 21) u25 25),(R (R Z1491 u21 21) u25 25)⟩,⟨(R u48 Z2352 48),(R (R Z6991 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3394⟩,⟨⟨Z680,Z5252,Z680,Z680⟩,⟨(R u98 Z1752 98),Z6048,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2604 113),(R (R Z7351 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R Z5480 u127 127),Z1008,Z1008⟩,⟨(R u48 Z2044 48),Z6394,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2997⟩,⟨⟨Z316,(R Z4893 u127 127),Z316,Z316⟩,⟨(R u96 Z1245 96),Z5705,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2230,Z6747,Z2230,Z2230⟩,(R Z3206 u118 118)⟩,⟨⟨Z550,Z5110,Z550,Z550⟩,⟨(R u96 Z1547 96),(R Z5865 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R (R Z7119 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3446⟩,⟨⟨Z739,(R Z5276 u127 127),Z739,Z739⟩,⟨Z1796,Z6114,Z1796,Z1796⟩,⟨Z2664,(R (R Z7438 u25 25) u89 89),Z2664,Z2664⟩,Z3699⟩⟩,⟨⟨⟨Z179,Z4089,Z179,Z179⟩,⟨Z1040,Z5547,Z1040,Z1040⟩,⟨Z2084,(R (R Z6499 u25 25) u89 89),Z2084,Z2084⟩,(R Z3048 u127 127)⟩,⟨⟨(R Z348 u69 69),Z4946,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1380,Z5747,Z1380,Z1380⟩,⟨(R u48 Z2261 48),(R (R Z6832 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z613 u74 74),(R Z5164 u127 127),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1580 32),Z5956,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7191 u25 25) u74 74) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3500⟩,⟨⟨Z775,Z5318,Z775,Z775⟩,⟨(R u98 Z1846 98),(R Z6170 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2743,(R (R Z7521 u25 25) u89 89),Z2743,Z2743⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4653,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1124 85),(R Z5624 u127 127),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2136,Z6576,Z2136,Z2136⟩,Z3103⟩,⟨⟨Z398,Z5030,Z398,Z398⟩,⟨(R u32 Z1419 32),(R Z5785 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u37 Z2312 37),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3339⟩,⟨⟨Z651,Z5197,Z651,Z651⟩,⟨(R u96 Z1644 96),Z6006,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z7290 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3572⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5376,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u37 Z1886 37),Z6240,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2856,(R (R Z7698 u25 25) u89 89),Z2856,Z2856⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3869,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z984 u81 81),(R Z5417 u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u37 Z1990 37),(R Z6332 u118 118),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7732 u25 25) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z293,Z4843,Z293,Z293⟩,⟨(R u32 Z1215 32),(R Z5686 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,(R Z6684 u118 118),Z2204,Z2204⟩,(R (R Z3157 u117 117) u127 127)⟩,⟨⟨Z522,Z5065,Z522,Z522⟩,⟨(R u85 Z1507 85),(R Z5846 u127 127),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2363 48),(R Z7030 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3412⟩,⟨⟨Z695,Z5258,Z695,Z695⟩,⟨(R u98 Z1756 98),Z6074,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7396,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3658⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨Z1018,(R Z5498 u127 127),Z1018,Z1018⟩,⟨(R u48 Z2050 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3006⟩,⟨⟨(R Z323 u3 3),Z4904,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1329 u25 25),Z5720,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2236,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2236,Z2236⟩,(R Z3232 u55 55)⟩,⟨⟨Z559,Z5132,Z559,Z559⟩,⟨(R u96 Z1557 96),Z5869,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R (R Z7125 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3455⟩,⟨⟨Z743,Z5287,Z743,Z743⟩,⟨Z1809,(R (R Z6128 u25 25) u89 89),Z1809,Z1809⟩,⟨Z2673,(R (R Z7443 u25 25) u89 89),Z2673,Z2673⟩,Z3706⟩⟩,⟨⟨⟨Z183,Z4213,Z183,Z183⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5574,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6510 u25 25) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3052⟩,⟨⟨Z353,Z4979,Z353,Z353⟩,⟨Z1394,(R Z5751 u127 127),Z1394,Z1394⟩,⟨(R u112 Z2275 112),(R (R Z6837 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3321⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨(R u96 Z1600 96),(R Z5964 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R Z7213 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5338,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1854,(R (R (R Z6190 u25 25) u74 74) u89 89),Z1854,Z1854⟩,⟨Z2754,(R (R Z7581 u25 25) u89 89),Z2754,Z2754⟩,Z3773⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4713,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1147 u118 118),(R Z5652 u127 127),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2159,Z6592,Z2159,Z2159⟩,Z3108⟩,⟨⟨Z404,(R Z5046 u127 127),Z404,Z404⟩,⟨(R u32 Z1430 32),Z5805,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2328,(R (R Z6935 u25 25) u89 89),Z2328,Z2328⟩,Z3357⟩,⟨⟨Z660,Z5211,Z660,Z660⟩,⟨(R u96 Z1650 96),Z6024,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2506 113),Z7311,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩,⟨⟨Z927,Z5387,Z927,Z927⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z6252 u25 25) u89 89),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u119 Z2872 119),(R (R Z7703 u25 25) u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3874,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z989,(R Z5453 u127 127),Z989,Z989⟩,⟨(R u119 Z2020 119),Z6350,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2986⟩,⟨⟨(R Z298 u69 69),Z4854,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1221 32),Z5694,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,Z6712,Z2217,Z2217⟩,Z3167⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5071,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),(R Z5856 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),Z7069,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3430⟩,⟨⟨(R Z720 u74 74),Z5262,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6092,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2628,Z7408,Z2628,Z2628⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4001,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1025,(R Z5505 u127 127),Z1025,Z1025⟩,⟨(R u112 Z2065 112),Z6426,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z334,Z4921,Z334,Z334⟩,⟨(R Z1355 u89 89),Z5733,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2243 48),Z6784,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3236 u55 55)⟩,⟨⟨Z563,Z5143,Z563,Z563⟩,⟨(R u96 Z1561 96),Z5874,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),Z7152,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3465⟩,⟨⟨Z748,Z5300,Z748,Z748⟩,⟨(R Z1815 u97 97),Z6148,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2677,(R Z7496 u118 118),Z2677,Z2677⟩,Z3756⟩⟩,⟨⟨⟨Z187,Z4397,Z187,Z187⟩,⟨Z1095,(R Z5585 u127 127),Z1095,Z1095⟩,⟨Z2116,(R (R (R Z6516 u25 25) u89 89) u118 118),Z2116,Z2116⟩,Z3074⟩,⟨⟨Z359,Z4996,Z359,Z359⟩,⟨Z1406,Z5764,Z1406,Z1406⟩,⟨(R u112 Z2285 112),(R Z6869 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3325⟩,⟨⟨Z634,Z5185,Z634,Z634⟩,⟨(R u96 Z1606 96),Z5974,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7239 u25 25) u74 74) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3527⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5357,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1860 98),(R Z6208 u74 74),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u119 Z2823 119),(R (R Z7586 u25 25) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3799⟩⟩,⟨⟨⟨Z261,(R Z4750 u127 127),Z261,Z261⟩,⟨(R u85 Z1175 85),Z5664,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u98 Z2170 98),Z6632,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3115⟩,⟨⟨(R u65 Z450 65),Z5051,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1444 96),(R Z5810 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2342 u101 101),Z6965,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3378⟩,⟨⟨(R Z668 u69 69),Z5230,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1654 96),Z6032,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2550 113),Z7326,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩,⟨⟨(R Z933 u81 81),Z5394,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,⟨(R u113 Z2921 113),(R (R Z7715 u25 25) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5476,Z993,Z993⟩,⟨(R Z2025 u101 101),Z6378,(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z2993⟩,⟨⟨Z309,(R Z4875 u127 127),Z309,Z309⟩,⟨(R u96 Z1236 96),Z5700,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2226,(R Z6731 u74 74),Z2226,Z2226⟩,Z3182⟩,⟨⟨Z544,Z5083,Z544,Z544⟩,⟨(R u32 Z1533 32),(R Z5861 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2388 112),Z7098,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3437⟩,⟨⟨Z735,Z5266,Z735,Z735⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6104 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2648,(R Z7418 u118 118),Z2648,Z2648⟩,Z3672⟩⟩,⟨⟨⟨Z174,Z4049,Z174,Z174⟩,⟨Z1036,Z5529,Z1036,Z1036⟩,⟨(R u112 Z2073 112),Z6444,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3041⟩,⟨⟨Z344,Z4932,Z344,Z344⟩,⟨(R Z1359 u74 74),Z5743,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2254 48),(R (R Z6807 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z588,(R Z5147 u127 127),Z588,Z588⟩,⟨(R u32 Z1576 32),Z5942,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2436 112),(R Z7175 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3493⟩,⟨⟨Z768,(R Z5306 u127 127),Z768,Z768⟩,⟨Z1828,Z6162,Z1828,Z1828⟩,⟨(R u49 Z2686 49),(R (R Z7516 u25 25) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3761⟩⟩,⟨⟨⟨Z191,Z4605,Z191,Z191⟩,⟨(R Z1119 u21 21),Z5596,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2131 u97 97),(R (R Z6528 u25 25) u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3080⟩,⟨⟨Z378,Z5007,Z378,Z378⟩,⟨(R Z1410 u89 89),(R Z5778 u127 127),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u37 Z2303 37),Z6886,(R u37 Z2303 37),(R u37 Z2303 37)⟩,Z3331⟩,⟨⟨(R Z644 u9 9),(R Z5191 u127 127),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1633 32),(R (R Z5986 u25 25) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2481 112),(R (R (R Z7245 u25 25) u74 74) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3539⟩,⟨⟨Z883,Z5368,Z883,Z883⟩,⟨(R u37 Z1879 37),(R Z6226 u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R u119 (R Z2837 u117 117) 119) u127 127),Z7621,(R (R u119 (R Z2837 u117 117) 119) u127 127),(R (R u119 (R Z2837 u117 117) 119) u127 127)⟩,Z3817⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4767 u127 127),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z5671 u127 127),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2189,Z6652,Z2189,Z2189⟩,Z3125⟩,⟨⟨Z475,(R Z5056 u127 127),Z475,Z475⟩,⟨(R u96 Z1451 96),Z5814,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2346 u101 101),(R (R Z6986 u25 25) u89 89),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3385⟩,⟨⟨Z676,Z5242,Z676,Z676⟩,⟨(R u96 Z1658 96),Z6040,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2557 113),(R (R Z7346 u25 25) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5408,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1934 37),Z6294,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R u113 Z2933 113),(R (R Z7720 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27762 ok27762)
