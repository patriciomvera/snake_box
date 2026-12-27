import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28895 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 7379481334988652527632) (lf 1204363) (lf 1204363)) (node (lf 168229171806259) (lf 9298140914424935563348) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605361361107) (lf 137448081276936) (lf 133605361361107) (lf 133605361361107)) (node (lf 2039929) (lf 14093746258) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849055752) (lf 9150422815860589019164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855787295844155546) (lf 141300532297740) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901705) (lf 13153894412) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 6272640667264605274138) (lf 2105597) (lf 2105597))) (node (node (lf 8043618172539877081226) (lf 837761898123837480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5704884293) (lf 882794047985975322) (lf 5704884293) (lf 5704884293)) (node (lf 14967070927) (lf 1126010965704917004) (lf 14967070927) (lf 14967070927)) (node (lf 3506487) (lf 9076743931454231822374) (lf 3506487) (lf 3506487))) (node (node (lf 32438747504683) (lf 9298140897932261146678) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162635) (lf 141300398391364) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 91269800181786) (lf 68727060930605) (lf 68727060930605)) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 8043483061248158040088) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258007) (lf 9298276025712291807322) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262711230546) (lf 9076545756577952743432) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827377979499) (lf 693636809342795798) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1252047977422454807) (lf 6862945487022662680606) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058221) (lf 1157552657113350158) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 1107967979624251404) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 945840589646479386) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076303) (lf 9297996777246626889772) (lf 122606218076303) (lf 122606218076303)) (node (lf 117661167575234) (lf 765703206922960934) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810649) (lf 107761669537806) (lf 1810649) (lf 1810649)) (node (lf 3260743) (lf 8560235099588448108586) (lf 3260743) (lf 3260743))) (node (node (lf 1053944579064422538) (lf 918836587021303866) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 1157540566511796298) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 111061815083046) (lf 62129722695761) (lf 62129722695761)) (lf 3187075))) (node (node (node (lf 3020038157) (lf 6198817663272125448220) (lf 3020038157) (lf 3020038157)) (node (lf 8120639543) (lf 17248092168) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 9076680864566774104072) (lf 65427317907539) (lf 65427317907539)) (node (lf 138004481663163) (lf 765694403380854806) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 963870386419859607) (lf 7527109338470707314718) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325087) (lf 2105394) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 91266713174028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 7231889380094826070054) (lf 3244315) (lf 3244315))) (node (node (lf 1319057) (lf 9297996778346138517550) (lf 1319057) (lf 1319057)) (node (lf 128107132035271) (lf 1157562554328760358) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 765690005334343694) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195219) (lf 1107996566926999602) (lf 3195219) (lf 3195219))) (node (node (lf 11879702695) (lf 1080966173606936634) (lf 11879702695) (lf 11879702695)) (node (lf 13893197967) (lf 141303619682412) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 137450362978346) (lf 68727597867061) (lf 68727597867061)) (lf 3506559))) (node (node (node (lf 113811198713999) (lf 8043537106642709839900) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 1157560353292206088) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 9076897037348888281096) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245789) (lf 1107967979624480790) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50031738724379) (lf 8043735266125826129950) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105533) (lf 17249026170) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 127550328553484) (lf 16980353243) (lf 16980353243)) (node (lf 3522857) (lf 7748515307749944885286) (lf 3522857) (lf 3522857))) (node (node (lf 12215238823) (lf 1135006070600597556) (lf 12215238823) (lf 12215238823)) (node (lf 12175328519692063703115) (lf 141300800766002) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1117024664621220008) (lf 9002956941965119864846) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539297) (lf 9076743951245441122378) (lf 3539297) (lf 3539297))) (node (node (lf 3288670225) (lf 9298122895628379537484) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 639585917232857096) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 135253084520516) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 138551552360572)))) (node (node (node (node (lf 106505) (lf 8043618164838932889616) (lf 106505) (lf 106505)) (node (lf 1387172460931514421) (lf 1135023662786642004) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 133605361344659) (lf 9002686722688942260232) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440295481) (lf 15570141288) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7674638256168252850312) (lf 918820094346887196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126003273486385306) (lf 141301337702412) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564384969) (lf 15570108428) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 7453232287984164061210) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 9298140890235679752232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112163609419970) (lf 891797397272313882) (lf 112163609419970) (lf 112163609419970)) (node (lf 14966972575) (lf 1108000964973576204) (lf 14966972575) (lf 14966972575)) (node (lf 3375425) (lf 9224480013630762303526) (lf 3375425) (lf 3375425))) (node (node (lf 1342130966160048171) (lf 9298276005921082507318) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 59928551710733) (lf 1157536168196784198) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314407980) (lf 108861986488346) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277173))) (node (node (node (lf 109961364504713) (lf 7527091320773662916632) (lf 109961364504713) (lf 109961364504713)) (node (lf 135802102669479) (lf 1117024657439916144) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 7748398197666958622728) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732002875) (lf 9076491721079005593622) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 100615582834835) (lf 8043555122140730982430) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091053) (lf 1157560353694859278) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 84665750994956) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 7305793443383040573466) (lf 3457297) (lf 3457297))) (node (node (lf 8191075032088930599054) (lf 8043699245025388494892) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 40136939708425) (lf 882796795087323174) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 9530343438) (lf 1777873) (lf 1777873)) (node (lf 3424585) (lf 9224480015829785559082) (lf 3424585) (lf 3424585))) (node (node (lf 59926403964941) (lf 8855392020763685584954) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534087) (lf 1157560357721391178) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577380161131920359472) (lf 134151559610406) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375485))) (node (node (node (lf 5167620109) (lf 6862900449926877265948) (lf 5167620109) (lf 5167620109)) (node (lf 3825541145) (lf 141296371384328) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 9002902895471056437256) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135045110511911098) (lf 8560054944608236683286) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 84628054252200188107210760) (lf 8043618172535514284062) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516153) (lf 13557309514) (lf 516153) (lf 516153)) (node (lf 9224362949183415074970) (lf 93461844148236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 9002776811174164250662) (lf 3440925) (lf 3440925))) (node (node (lf 1474728) (lf 918829989951537198) (lf 1474728) (lf 1474728)) (node (lf 114912455598217) (lf 1157532867782803498) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098120) (lf 1107963581577969678) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342675) (lf 1126035154961088562) (lf 3342675) (lf 3342675))) (node (node (lf 105015105904783) (lf 7600977402648716738632) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 1157560360539963508) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768820) (lf 14093533234) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 900827138327379996))) (node (node (node (lf 783713206245908618) (lf 6862972507520915324956) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 32439015923739) (lf 1318924) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 765690004797243404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609204125884) (lf 7453376400973216923670) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 102815008792731) (lf 9298140884738121613342) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450145) (lf 1157518572789252118) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 137447141163020) (lf 16980353229) (lf 16980353229)) (node (lf 3260715) (lf 9224254833649393369126) (lf 3260715) (lf 3260715))) (node (node (lf 11879653543) (lf 7600959378354602573878) (lf 11879653543) (lf 11879653543)) (node (lf 120410416455883) (lf 141303619682354) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 91269531746326) (lf 7315742763) (lf 7315742763)) (lf 3260771)) (node (node (lf 11879702697) (lf 9298140910026889052236) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 84671522357256) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 127556637229126) (lf 66528440148023) (lf 66528440148023)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1677860873) (lf 7600959357463881646096) (lf 1677860873) (lf 1677860873)) (node (lf 1499191) (lf 9150666042126304673878) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 7305604282303086018568) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 113643749955257345633878072) (lf 16375513196) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 8855419025868775440412) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 141303619682316) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 16778215436) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 9076545766473557393434) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 9298275998224501112872) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 945844442769276954) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 137447141638156) (lf 761945) (lf 761945)) (node (lf 3506497) (lf 945849385739501610) (lf 3506497) (lf 3506497))) (node (node (lf 96218878664843) (lf 7600959380553625829434) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912724082885) (lf 1044943976006484038) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174932143) (lf 10335649818) (lf 16174932143) (lf 16174932143)) (lf 3309943))) (node (node (node (lf 10403045515) (lf 8043618169236979400728) (lf 10403045515) (lf 10403045515)) (node (lf 855785096552431766) (lf 141300800765985) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9003002018649834406084) (lf 909801896485994504) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243499579) (lf 7231871356900223533078) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118209782161559) (lf 8043564129339985739806) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 10805788698) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 1107970178647539724) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 9224263834251578359834) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 9150548925446248644652) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 909818394999078950) (lf 57729796874249) (lf 57729796874249)) (node (lf 1712289) (lf 5682272792713718054926) (lf 1712289) (lf 1712289)) (node (lf 3244363) (lf 1126007667169984562) (lf 3244363) (lf 3244363))) (node (node (lf 1433647) (lf 9298122885732774887482) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720590862) (lf 141301337915474) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846332147) (lf 107763548586026) (lf 16846332147) (lf 16846332147)) (lf 3473789))) (node (node (node (lf 43432789811215) (lf 7822131141761518780444) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 1157533965012746248) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 9002920909869565952008) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 9224137731262988501014) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302635278472) (lf 837756400565698590) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564861) (lf 17248878696) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 93465736462348) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 891803990382493734) (lf 3522847) (lf 3522847))) (node (node (lf 161631296618535) (lf 9150404814656219037748) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443769540) (lf 1157540564364312618) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 8560172033800502018062) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391835) (lf 9076689904751377694788) (lf 3391835) (lf 3391835))) (node (node (lf 12819226791) (lf 918844283602698312) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 675614712372756488) (lf 5436448841) (lf 5436448841)) (node (lf 134706483601589) (lf 16509747250) (lf 134706483601589) (lf 134706483601589)) (lf 918844288233209928))) (node (node (node (lf 927837191354310794) (lf 7896026204447548293148) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 94905178124558541550600218) (lf 88521021014028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 1044913185854963724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 9076707893861119770646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102815008776331) (lf 1116979577463177246) (lf 102815008776331) (lf 102815008776331)) (node (lf 1614019) (lf 1157536164975558678) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 909835981346619404) (lf 8523604059) (lf 8523604059)) (node (lf 3195187) (lf 9076689888258703278118) (lf 3195187) (lf 3195187))) (node (node (lf 101716168335497) (lf 7896125297933001785398) (lf 101716168335497) (lf 101716168335497)) (node (lf 129206375243915) (lf 891820489163980868) (lf 129206375243915) (lf 129206375243915)) (node (lf 2056427) (lf 108861718052886) (lf 2056427) (lf 2056427)) (lf 3211625)) (node (node (lf 11879686289) (lf 9298276018015710412876) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 107761266884616) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537855774774) (lf 137452242026566) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6715326490739862650896)))) (node (node (node (node (lf 22541666230281) (lf 1134986279391297552) (lf 22541666230281) (lf 22541666230281)) (node (lf 34638307680279) (lf 1135024762298269782) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327403610195) (lf 7453232278088559411208) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854497302812229816) (lf 137455329034356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47830836387863) (lf 9298239962830412316700) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 1157509776159227918) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 891795194289242124) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 7305676349792728727578) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798358) (lf 7527091331768779194412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179226167328839) (lf 141297579819034) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827033) (lf 84671925010446) (lf 1827033) (lf 1827033)) (node (lf 3293509) (lf 9224254835848416624682) (lf 3293509) (lf 3293509))) (node (node (lf 102816082649227) (lf 8043699252721969889338) (lf 102816082649227) (lf 102816082649227)) (node (lf 114362968260804) (lf 141300532609094) (lf 114362968260804) (lf 114362968260804)) (node (lf 131957100495022) (lf 93469628776486) (lf 131957100495022) (lf 131957100495022)) (lf 3449251))) (node (node (node (lf 13624369291) (lf 7896161310237346398232) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 141296371073032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 1107960283043086344) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13946297033705294348346) (lf 747680008763654166) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 118209782210711) (lf 7527091324072197799966) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 11408850977) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 882796790993436684) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424537) (lf 1125984577426128922) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 9150666019036560490540) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 1157552658723962918) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 9002704740385986658318) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 1126008766681628722) (lf 3391821) (lf 3391821))) (node (node (lf 25841409253391) (lf 9298140900131284402234) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 141302814310504) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 127554758180906) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 1216014783430770703) (lf 9150296715071022415900) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 1044923633363648520) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 9002956938666584981512) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366077) (lf 945838390623223830) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972878685320454280) (lf 8043699237328807100446) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105535) (lf 17248993398) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 107756703334412) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 1098969576328544294) (lf 3326247) (lf 3326247))) (node (node (lf 100067236446375) (lf 918833288486420532) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262142083443769480) (lf 1157560355573907498) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355549880520) (lf 9076689875064563744782) (lf 136355549880520) (lf 136355549880520)) (node (lf 3440993) (lf 9002956971651933814852) (lf 3440993) (lf 3440993))) (node (node (lf 3288719401) (lf 1080973870188331080) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 1044909887320064008) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863572) (lf 115461874925636) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1117024662070427760))) (node (node (node (lf 26939175854089) (lf 7600896313666168111132) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015911211163) (lf 17247387660) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401625) (lf 10334978060) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 9224317875248083648534) (lf 1056895) (lf 1056895))) (node (node (lf 8043492070650799079562) (lf 9150404808059149271080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 747686059164614682) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 1098987168514752524) (lf 8523604047) (lf 8523604047)) (node (lf 3326259) (lf 9224281855247157641254) (lf 3326259) (lf 3326259))) (node (node (lf 15637881001) (lf 918834387998048310) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 945863684692525124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 10067214358) (lf 16846250155) (lf 16846250155)) (lf 3342701)) (node (node (lf 16174686353) (lf 1135020364251758670) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 127552476479496) (lf 185823505596499) (lf 185823505596499)) (node (lf 136356019716278) (lf 134153975529546) (lf 136356019716278) (lf 136356019716278)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 1597579) (lf 7896026197850478526480) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 9150666041026793046100) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 6272568599774962565128) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440393833) (lf 134154512400466) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 792721505079378056) (lf 9297996768450533867548) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1126004373065261226) (lf 111061479538700) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 5973286937) (lf 13288128524) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 747682203894595610) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025421) (lf 7527172394363048755240) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463857270853) (lf 1157532866709061658) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 1044950569250865164) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 9224317884044176670758) (lf 3440955) (lf 3440955))) (node (node (lf 58827831894059) (lf 9150666024534118629430) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710789) (lf 1157559257807093828) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 93468823470106) (lf 62129722466349) (lf 62129722466349)) (lf 3506545))) (node (node (node (lf 110512261177481) (lf 6862900447727854010392) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633159703) (lf 1117012562812010586) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230532) (lf 9224119709167897591816) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827377979483) (lf 8559982887014198624278) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252047979033067543) (lf 8043537107742221467678) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 88520216379406) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195851) (lf 1125982378402168844) (lf 67626341195851) (lf 67626341195851)) (node (lf 3293455) (lf 84669643505690) (lf 3293455) (lf 3293455))) (node (node (lf 105014031999119) (lf 837764097147093036) (lf 105014031999119) (lf 105014031999119)) (node (lf 117661570228418) (lf 1157518573862993958) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810641) (lf 108861181181966) (lf 1810641) (lf 1810641)) (node (lf 3293511) (lf 9002956957358282653738) (lf 3293511) (lf 3293511))) (node (node (lf 1417261) (lf 8043708259921224646714) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 1157552661139882058) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695729) (lf 115459861659686) (lf 62129722695729) (lf 62129722695729)) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 6346391615862070296604) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639465) (lf 1157509775756574728) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 7453376393276635529224) (lf 52232641470487) (lf 52232641470487)) (node (lf 1135045111048913114) (lf 7231889371298733047830) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 963870386419851410) (lf 7600896314765679738910) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 13154656324) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 1098969576328445964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277083) (lf 7453250308979743342630) (lf 3277083) (lf 3277083))) (node (node (lf 12148121769) (lf 837765196658720814) (lf 12148121769) (lf 12148121769)) (node (lf 128107668906183) (lf 93469293297706) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 882783596854001678) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227987) (lf 1126010965704917042) (lf 3227987) (lf 3227987))) (node (node (lf 105015105904807) (lf 9298276008120105762874) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966972615) (lf 141303753916524) (lf 14966972615) (lf 14966972615)) (node (lf 66528305913909) (lf 13153894450) (lf 66528305913909) (lf 66528305913909)) (lf 3539327))) (node (node (node (lf 96217938911371) (lf 7379472334386467536924) (lf 96217938911371) (lf 96217938911371)) (node (lf 1531963) (lf 1125988426656464904) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9224479997138087886856) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664395965) (lf 1125982378402398230) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 50031738740763) (lf 8043744273325080887326) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 1157509776696098838) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 7248166924) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 882796793678037030) (lf 3162411) (lf 3162411))) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649867) (lf 141301337702450) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1925227) (lf 9003056021156922195982) (lf 1925227) (lf 1925227)) (node (lf 3162467) (lf 1126010965705195594) (lf 3162467) (lf 3162467))) (node (node (lf 7583703081) (lf 963882478899740748) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 7231763262812585050120) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 137452107808836) (lf 2023543) (lf 2023543)) (lf 5829855753602429288464)))) (node (node (node (node (lf 565257) (lf 9297996761853464100880) (lf 565257) (lf 565257)) (node (lf 16443187381) (lf 8855419057754612645974) (lf 16443187381) (lf 16443187381)) (node (lf 8929206034056162730178) (lf 9224047651573859532808) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950943288) (lf 134155988795496) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 936845490254913672) (lf 8043708243428550230044) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1126004372998013082) (lf 141302814277644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885015) (lf 884748) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 7748380193164053757978) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020239958028) (lf 981877086199955496) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 116561655931074) (lf 1157533966220705818) (lf 116561655931074) (lf 116561655931074)) (node (lf 778333) (lf 1099005860212703244) (lf 778333) (lf 778333)) (node (lf 3408193) (lf 882798990016790570) (lf 3408193) (lf 3408193))) (node (node (lf 1342130966965354539) (lf 1116992771602710582) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388872717) (lf 945864784204152902) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749316948012) (lf 111061009776666) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3211639))) (node (node (node (lf 109962438246537) (lf 9150404799263056248856) (lf 109962438246537) (lf 109962438246537)) (node (lf 105015642742935) (lf 1135039055949430896) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 9224137723566407106568) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727731871803) (lf 9224065673668950442006) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118207768879251) (lf 774706005782396958) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341815) (lf 1157562552718147598) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 882790193923571724) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490065) (lf 9224254827052323602458) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843104918) (lf 9150503889449974857772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1157532867514368038) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 134149948997646) (lf 2105561) (lf 2105561)) (node (lf 3457353) (lf 891820483057057842) (lf 3457353) (lf 3457353))) (node (node (lf 11879686315) (lf 8043744288718243676218) (lf 11879686315) (lf 11879686315)) (node (lf 43435743043599) (lf 1157562556744679498) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175145169) (lf 135251071254566) (lf 16175145169) (lf 16175145169)) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 7379409283991684235292) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 882794046778015752) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 9076689871766028861448) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298289549712696230074) (lf 765694407273168918) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573028833030774792) (lf 8855274911780210950174) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516145) (lf 17248632906) (lf 516145) (lf 516145)) (node (lf 9224371956382669815962) (lf 882798990016725004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 9076563787469136674854) (lf 3490077) (lf 3490077))) (node (node (lf 1474732) (lf 9298239972726016966702) (lf 1474732) (lf 1474732)) (node (lf 128107668906181) (lf 1157533967294447658) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098088) (lf 7305793436785970806798) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391829) (lf 7748524331441874059332) (lf 3391829) (lf 3391829))) (node (node (lf 12819226795) (lf 8855355999663247949896) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 1157562559563251828) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 15570108466) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 878304192522305566))) (node (node (node (lf 927828394321764490) (lf 8043564128240474112028) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 67623924949035) (lf 2105356) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061571222) (lf 78068681129996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243728991) (lf 8560181045397803286550) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 102814874558603) (lf 981871588641816606) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105521) (lf 141297310908438) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 891820483057057804) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 7748524314949199642662) (lf 3309867) (lf 3309867))) (node (node (lf 12416524455) (lf 8855337975369133785142) (lf 12416524455) (lf 12416524455)) (node (lf 113813212455051) (lf 141303753916466) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266891) (lf 93468555034646) (lf 8255266891) (lf 8255266891)) (lf 3309923)) (node (node (lf 11879702673) (lf 9150666036628746534988) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 91268592222216) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 13288439878) (lf 69826975031351) (lf 69826975031351)) (lf 7379400270195359711248)))) (node (node (node (node (lf 4899086345) (lf 918813497277120528) (lf 4899086345) (lf 4899086345)) (node (lf 31339772796967) (lf 9298239994716249522262) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929206034056095482002) (lf 7748326140072920563720) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554793) (lf 16509747308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 115459056910483) (lf 9150566931048665137180) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094074909) (lf 141303753916428) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 747680004065902604) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 9224119719063502241818) (lf 3416479) (lf 3416479))) (node (node (lf 17044242358287) (lf 1134999473530830888) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 1157540563290570778) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 1108019656671526924) (lf 1056857) (lf 1056857)) (node (lf 3522881) (lf 93465736527914) (lf 3522881) (lf 3522881))) (node (node (lf 129204361732267) (lf 7822320309438543102010) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849541) (lf 1044943973859000390) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772278959) (lf 134150754304026) (lf 15772278959) (lf 15772278959)) (lf 3342711))) (node (node (node (lf 11476787339) (lf 837753102030815256) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974287311014) (lf 141302814277665) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573217476) (lf 945830694041829384) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 67627146502203) (lf 7305658333195195957270) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 100615985488019) (lf 6862999530218191224862) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 17248239642) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 1125984577425457164) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 945840591391571994) (lf 3293463) (lf 3293463))) (node (node (lf 270367) (lf 8855419034664868462636) (lf 270367) (lf 270367)) (node (lf 99135164195684672269221896) (lf 1157536166049300518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9445732885817342951584) (lf 7231799294908138962958) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260747) (lf 909835981346619442) (lf 3260747) (lf 3260747))) (node (node (lf 26941189349415) (lf 963872583295090746) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448523) (lf 1157559258746617938) (lf 14027448523) (lf 14027448523)) (node (lf 16443662547) (lf 108863060230186) (lf 16443662547) (lf 16443662547)) (lf 3506557))) (node (node (node (lf 43433863553039) (lf 7895918118056491204636) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 1157536164036034568) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 9076707886164538376200) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019293) (lf 882787994900512790) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 972865490711134344) (lf 7527172388865490616350) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564857) (lf 2105452) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 1098971775351734284) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 909818389160411174) (lf 3211559) (lf 3211559))) (node (node (lf 161631833489447) (lf 819754096684089396) (lf 161631833489447) (lf 161631833489447)) (node (lf 7969930299079227113608) (lf 1157552658992398378) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 9002893891570336563214) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 9224263857341322543172) (lf 3318163) (lf 3318163))) (node (node (lf 11745419407) (lf 9298140907827865796680) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 693629111150673928) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 16778215474) (lf 139104933028053) (lf 139104933028053)) (lf 981894683016511560))) (node (node (node (lf 1187857) (lf 9150404801462079504412) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 141297579147276) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401685) (lf 1098956382188716044) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893577273406) (lf 9224281846451064619030) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 120407194820747) (lf 1134993975972691998) (lf 120407194820747) (lf 120407194820747)) (node (lf 1630403) (lf 1157540563022135318) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 945864778902454284) (lf 6376087583) (lf 6376087583)) (node (lf 3227955) (lf 9224263840848648126502) (lf 3227955) (lf 3227955))) (node (node (lf 128105521160359) (lf 8855355989767643299894) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314800843) (lf 891820487016497220) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925323) (lf 111060741341206) (lf 1925323) (lf 1925323)) (lf 3309929)) (node (node (lf 16174686381) (lf 1117004866230616140) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 108860778528776) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775308983) (lf 115462277578826) (lf 136905775308983) (lf 136905775308983)) (lf 6862900443329807499280)))) (node (node (node (node (lf 40133852274697) (lf 5829873772398985314328) (lf 40133852274697) (lf 40133852274697)) (node (lf 65425170161715) (lf 9150666044325327929434) (lf 65425170161715) (lf 65425170161715)) (node (lf 51132995625029) (lf 7748380183268449107976) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302006923448) (lf 137455463252086) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 47832447000599) (lf 1080949680932519964) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 1157516373229092878) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1044917583901540364) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 9076563780872066908186) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550765582) (lf 819749698637578284) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 1098962979258638362) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 91268994875406) (lf 1827025) (lf 1827025)) (node (lf 3162439) (lf 9224263843047671382058) (lf 3162439) (lf 3162439))) (node (node (lf 1053944579064430763) (lf 8855355991966666555450) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120960239378634) (lf 1157559257941311558) (lf 120960239378634) (lf 120960239378634)) (node (lf 16107815086) (lf 11140481062) (lf 16107815086) (lf 16107815086)) (lf 3473785))) (node (node (node (lf 13624500363) (lf 9298239960631389061144) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220062870) (lf 9127075848) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269854716100) (lf 1125974681821003784) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13946306040904549089338) (lf 9002758787979561713686) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 819742003801809042) (lf 8043600158137004769310) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341855) (lf 11409825834) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 891803990382395404) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473689) (lf 9224470999834437779482) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 1080958477025542188) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 141298385125414) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 9076491716680959082510) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 945866977925742642) (lf 3359055) (lf 3359055))) (node (node (lf 11142112670088899674126) (lf 981886981804605498) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 113813078204559) (lf 1157559260223012968) (lf 113813078204559) (lf 113813078204559)) (node (lf 1126035163149394130) (lf 11409391658) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3408255))) (node (node (node (lf 96216999387275) (lf 9297870667660967264284) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622837) (lf 1157552656710696968) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164807) (lf 9224416946743304585224) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 1044917583901769750) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 8855355976573503766558) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 16778215457) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 108856349179916) (lf 8389369885) (lf 8389369885)) (node (lf 3424553) (lf 1107976775717503014) (lf 3424553) (lf 3424553))) (node (node (lf 100067236446375) (lf 8855419039062914973748) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262142083443753096) (lf 1157562554597195818) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355549880488) (lf 909805197302775822) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473761) (lf 1126007667170312260) (lf 3473761) (lf 3473761))) (node (node (lf 3288719377) (lf 9298276015816687157320) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 1098953083653816328) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863540) (lf 127556503011396) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1135039060579942512))) (node (node (node (lf 44531361882121) (lf 7822257242551085383708) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001528610987) (lf 107762944606220) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 11140382732) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 1107967979624955926) (lf 1056893) (lf 1056893))) (node (node (lf 8043618172539944263826) (lf 819747499614322728) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 46734412161093) (lf 1157516374034399258) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 1107994367903711244) (lf 6375989279) (lf 6375989279)) (node (lf 3391797) (lf 8560235097389424853030) (lf 3391797) (lf 3391797))) (node (node (lf 15637749897) (lf 7896161326730020814902) (lf 15637749897) (lf 15637749897)) (node (lf 8634058123378647646346) (lf 1157540566109143108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 134150485868566) (lf 15772246187) (lf 15772246187)) (lf 3285391)) (node (node (lf 32439284441139) (lf 8043744303011894837332) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 9127690248) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117028513516011702) (lf 135253487173706) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7379472327789397770256))))) (node (node (node (node (node (lf 1597587) (lf 819734305474789392) (lf 1597587) (lf 1597587)) (node (lf 64325255864371) (lf 9298239993616737894484) (lf 64325255864371) (lf 64325255864371)) (node (lf 133604958691475) (lf 675614714251886600) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528440393817) (lf 135254024044626) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 936836693155233928) (lf 837755301054070812) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126004373065261210) (lf 141300800765964) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 13556596748) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 7231871359099246788634) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069837) (lf 900812292907139112) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 891797393312587802) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 115455969345548) (lf 14967038159) (lf 14967038159)) (node (lf 3506491) (lf 1044926380263669798) (lf 3506491) (lf 3506491))) (node (node (lf 1342104577880981547) (lf 9298239977124063477814) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 42336231399437) (lf 1157560357318737988) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 10335174682) (lf 68726792233005) (lf 68726792233005)) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 7379409281792660979736) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 1135026961321525338) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 7231889363602151653384) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979451) (lf 693636813235109910) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1252047979033116695) (lf 6862963501421172195358) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 141296774512654) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 747682203089190924) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408145) (lf 1098962979258777626) (lf 3408145) (lf 3408145))) (node (node (lf 122606218043535) (lf 7527172396562072010796) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 141298384650278) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 111060204470286) (lf 2105565) (lf 2105565)) (node (lf 3342663) (lf 1107978974741233706) (lf 3342663) (lf 3342663))) (node (node (lf 59926672416811) (lf 927843786276061242) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523139599) (lf 141300801044554) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577380161132188991536) (lf 127554489745446) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3244411))) (node (node (node (lf 42333143965709) (lf 6420178592157042720796) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639449) (lf 1157516372826439688) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 7748524298456525225992) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135045111048913082) (lf 7453250300183650320406) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1253401) (lf 7822257243650597011486) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 13288874054) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 1107976775717404684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293467) (lf 7748398214159633039398) (lf 3293467) (lf 3293467))) (node (node (lf 12081004712) (lf 7600959373956556062766) (lf 12081004712) (lf 12081004712)) (node (lf 128106595147913) (lf 141298653085738) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 891790796242960398) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277139) (lf 1098993765584617522) (lf 3277139) (lf 3277139))) (node (node (lf 96218744414351) (lf 1116994970625966138) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893165199) (lf 137449758998636) (lf 13893165199) (lf 13893165199)) (node (lf 68727329169461) (lf 13288128562) (lf 68727329169461) (lf 68727329169461)) (lf 878288799225069596))) (node (node (node (lf 113811198697611) (lf 7895981168451274506268) (lf 113811198697611) (lf 113811198697611)) (node (lf 33539064487979) (lf 1157562552315494408) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116066455) (lf 9529573388) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975676) (lf 7305793441184017317910) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1270064576834273307) (lf 8855419026968287068190) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515681) (lf 747680004065992726) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 134148203626508) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 9002893904764476096550) (lf 3195179) (lf 3195179))) (node (node (lf 57727112241161) (lf 9150422830154240180278) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246157188956235) (lf 141302814277682) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255283307) (lf 1125977980356362254) (lf 8255283307) (lf 8255283307)) (node (lf 3195235) (lf 9224480033421971603530) (lf 3195235) (lf 3195235))) (node (node (lf 7583703057) (lf 8855419052257054507084) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 7748272096877392019464) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 111063962566726) (lf 69827109511255) (lf 69827109511255)) (lf 7895891089861657165840)))) (node (node (node (node (lf 565261) (lf 837748703984304144) (lf 565261) (lf 565261)) (node (lf 16443220149) (lf 9298140915524447191126) (lf 16443220149) (lf 16443220149)) (node (lf 8043744303020015894674) (lf 693629112761401352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445950812216) (lf 135255500439656) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403111059) (lf 8043735265026314502172) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 17247862796) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 16375513100) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 747682207786909722) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224602) (lf 9298239969427482083368) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 116561924366530) (lf 909815645750247450) (lf 116561924366530) (lf 116561924366530)) (node (lf 778329) (lf 134148204101644) (lf 778329) (lf 778329)) (node (lf 3440961) (lf 891806189405749290) (lf 3440961) (lf 3440961))) (node (node (lf 1342130966965370923) (lf 1135007170112225334) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 59928551661581) (lf 1157540566243360838) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845393964) (lf 115459056353306) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3252619))) (node (node (node (lf 109962438312073) (lf 819738703521300504) (lf 109962438312073) (lf 109962438312073)) (node (lf 135802505322663) (lf 1135043453995942008) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 882780298319118344) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243630683) (lf 6272640665065582018582) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 100615985504407) (lf 6862972508620426952734) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 10805755926) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 891797393312530444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 8560181047596826542106) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104910) (lf 9298077842039919706156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57730333745221) (lf 891803994342080550) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 135249460641806) (lf 1777825) (lf 1777825)) (node (lf 3162443) (lf 1044942872669356082) (lf 3162443) (lf 3162443))) (node (node (lf 12684992683) (lf 8855401027962940342330) (lf 12684992683) (lf 12684992683)) (node (lf 52232104501263) (lf 1044950573076250706) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011328954544) (lf 137450094542886) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3416479))) (node (node (node (lf 1171471) (lf 7526983236581629083676) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 1157532865501102088) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 9224263824355973709832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1130536563082215610) (lf 9002776802378071228438) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 101715094462601) (lf 9150422816960100646942) (lf 101715094462601) (lf 101715094462601)) (node (lf 466993) (lf 14094180434) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 909820588183601164) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 9224137740059081523238) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 1080959576537169966) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 1157536166317735978) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 7453367389375915655182) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424597) (lf 8560181070686570725444) (lf 3424597) (lf 3424597))) (node (node (lf 11745452175) (lf 9150503904843137646664) (lf 11745452175) (lf 11745452175)) (node (lf 7583965263) (lf 1157562559697469558) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 884786) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 900827138461597726))) (node (node (node (lf 927837190414786698) (lf 6862999529118679597084) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 67623924949019) (lf 88520752545804) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076770979996205891734) (lf 882783596853706764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243728959) (lf 7748542320551616135190) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 102815008776339) (lf 9298239963929923944478) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105505) (lf 891801246972297238) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 909834881834975244) (lf 6376087639) (lf 6376087639)) (node (lf 3326251) (lf 891803992932794406) (lf 3326251) (lf 3326251))) (node (node (lf 11342766217) (lf 9150485880549023481910) (lf 11342766217) (lf 11342766217)) (node (lf 129207314784459) (lf 141304022384690) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266859) (lf 10066739222) (lf 8255266859) (lf 8255266859)) (lf 3342691)) (node (node (lf 16174686383) (lf 9298239989218691383372) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 93467615510536) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923154006) (lf 134153707094086) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8043483056850111528976)))) (node (node (node (node (lf 4899151881) (lf 9298239956233342550032) (lf 4899151881) (lf 4899151881)) (node (lf 31339772796951) (lf 1080981566769725526) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 747672308289945608) (lf 1744981) (lf 1744981)) (node (lf 136905775554777) (lf 16778215532) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 9298140883638609985564) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 141304022384652) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 765694402843820044) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 765696602404110362) (lf 3449251) (lf 3449251))) (node (node (lf 52228882915351) (lf 8855220876281263800364) (lf 52228882915351) (lf 52228882915351)) (node (lf 179225630408775) (lf 1157552657918656538) (lf 179225630408775) (lf 179225630408775)) (node (lf 106390194915959185433296928) (lf 1126034055449444364) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 1125993373518676010) (lf 3547567) (lf 3547567))) (node (node (lf 102815948431499) (lf 8043681238323460374586) (lf 102815948431499) (lf 102815948431499)) (node (lf 990906280989769924) (lf 1157552660871446598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16108044494) (lf 135250265948186) (lf 16108044494) (lf 16108044494)) (lf 3408249))) (node (node (node (lf 13624270987) (lf 7600959361861928157208) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287310998) (lf 17247862817) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098999269854716114) (lf 1044909887320375304) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306041455445885018) (lf 7453232285785140805654) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 118208171532435) (lf 8043591150937750011934) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 11141390374) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 765703198936973324) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 9224317877447106904090) (lf 3326231) (lf 3326231))) (node (node (lf 270365) (lf 9298140892434703007788) (lf 270365) (lf 270365)) (node (lf 99135754527527676485877768) (lf 945847192018108454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2900074) (lf 7305604285601620901902) (lf 2900074) (lf 2900074)) (node (lf 3293515) (lf 1044943972181000242) (lf 3293515) (lf 3293515))) (node (node (lf 26941189349391) (lf 8855419042361449857082) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 1157560358258262098) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846348531) (lf 111062083518506) (lf 16846348531) (lf 16846348531)) (lf 3539325))) (node (node (node (lf 43433863667727) (lf 8043492070646436053020) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 945844441561317384) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 9224281838754483224584) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732019261) (lf 891795194289471510) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 972878685320454294) (lf 7600959365160463040542) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564849) (lf 17248977012) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1107978974740693004) (lf 8389369941) (lf 8389369941)) (node (lf 3260711) (lf 945847186716246054) (lf 3260711) (lf 3260711))) (node (node (lf 161631833538599) (lf 8043618184630142189620) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560226109437932765320) (lf 141298653560874) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 9076680867865308987406) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 909834884116725828) (lf 3375457) (lf 3375457))) (node (node (lf 12819226767) (lf 981894678385999944) (lf 12819226767) (lf 12819226767)) (node (lf 5436448785) (lf 747672307484426248) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 108864805060676) (lf 139104933028021) (lf 139104933028021)) (lf 954875284275494988))) (node (node (node (lf 9346855575561) (lf 819740902544556060) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 141298384551948) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401673) (lf 1107963581577674764) (lf 5973401673) (lf 5973401673)) (node (lf 14093889002893308837950) (lf 945838392368316438) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 120409073901723) (lf 7379517376979811090472) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 141297311383574) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 1044943972181000204) (lf 8523604055) (lf 8523604055)) (node (lf 3277107) (lf 7748542329347709157414) (lf 3277107) (lf 3277107))) (node (node (lf 11879653513) (lf 9150503894947532996662) (lf 11879653513) (lf 11879653513)) (node (lf 120410416439435) (lf 1157533969039278148) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925291) (lf 115458787917846) (lf 1925291) (lf 1925291)) (lf 3178861)) (node (node (lf 11879653521) (lf 1135019264740130892) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 111059801817096) (lf 185823237144659) (lf 185823237144659)) (node (lf 135805995245751) (lf 127556905664586) (lf 135805995245751) (lf 135805995245751)) (lf 7379409277394614468624)))) (node (node (node (node (lf 40134926082057) (lf 6862891440528599253016) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239992635415) (lf 9298239996915272777818) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045651) (lf 8560036922513145774088) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854496202495295672) (lf 6125012669280108625942) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47832447049751) (lf 1116978477951549468) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 141296774037518) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278219) (lf 82470620020748) (lf 51133398278219) (lf 51133398278219)) (node (lf 3383707) (lf 882790193923768346) (lf 3383707) (lf 3383707))) (node (node (lf 87421577519247) (lf 7527109346167288709164) (lf 87421577519247) (lf 87421577519247)) (node (lf 963883583378350274) (lf 1157560354500165658) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105567) (lf 93468018163726) (lf 2105567) (lf 2105567)) (node (lf 3211591) (lf 909820590465564714) (lf 3211591) (lf 3211591))) (node (node (lf 1053937981860438154) (lf 9150503897146556252218) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120960038027460) (lf 1157560357452955718) (lf 120960038027460) (lf 120960038027460)) (node (lf 15705161902) (lf 107763280150566) (lf 15705161902) (lf 15705161902)) (lf 3506553))) (node (node (node (lf 909820593553129611) (lf 1080947481909264408) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3825655861) (lf 10805641224) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 9076545764274534137878) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 963857191877664914) (lf 9150404802561591132190) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325111) (lf 17248370730) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 909818389160312844) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490073) (lf 9224480007033692536858) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 1135001672554086444) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 1157559255793827878) (lf 128106595147973) (lf 128106595147973)) (node (lf 16242262210) (lf 747675606824828942) (lf 16242262210) (lf 16242262210)) (node (lf 3457359) (lf 1044946171204288562) (lf 3457359) (lf 3457359))) (node (node (lf 97318524510351) (lf 9150666026733141884986) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966972619) (lf 1157560359734657128) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 134151828045866) (lf 2007157) (lf 2007157)) (lf 3441023))) (node (node (node (lf 113809185431691) (lf 711654511487467548) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416524441) (lf 141296371859464) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 1098953083654602760) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 82470620250134) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 32437673631771) (lf 9298077834343338311710) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 16778535034) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 111055640870924) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 1125991174495420454) (lf 3457321) (lf 3457321))) (node (node (lf 11678318759) (lf 9298140896832749518900) (lf 11678318759) (lf 11678318759)) (node (lf 1663051) (lf 141300398063666) (lf 1663051) (lf 1663051)) (node (lf 131957033337000) (lf 9224281842053018107918) (lf 131957033337000) (lf 131957033337000)) (node (lf 3490145) (lf 9076707920249398837318) (lf 3490145) (lf 3490145))) (node (node (lf 3288702993) (lf 1135017065716875336) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1125974681820692488) (lf 14027448525) (lf 14027448525)) (node (lf 1117027414004367540) (lf 13154222148) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 131954482593904))) (node (node (node (lf 82209907429036952849072140) (lf 8043618171436002656284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001528610971) (lf 141300398063628) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 11408850956) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 9076897045045469675542) (lf 1056889) (lf 1056889))) (node (node (lf 8043618172539944263818) (lf 8043618178033072422952) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5167980613) (lf 1157518573057687578) (lf 5167980613) (lf 5167980613)) (node (lf 8523603999) (lf 945866977925742604) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 945847188461338662) (lf 3424565) (lf 3424565))) (node (node (lf 8560118009301034123400) (lf 954863185017077814) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634058124478159274122) (lf 1044942876494856260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 135249997512726) (lf 68727060930667) (lf 68727060930667)) (lf 3441009)) (node (node (lf 168228903354419) (lf 9150548947436481200212) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605092925651) (lf 134149546344456) (lf 133605092925651) (lf 133605092925651)) (node (lf 136356019486902) (lf 137452510462026) (lf 136356019486902) (lf 136356019486902)) (lf 7527046280379342618640))))) (node (node (node (node (node (lf 13020315786) (lf 7379535378184181071888) (lf 13020315786) (lf 13020315786)) (node (lf 64325524299827) (lf 1080980467258097748) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 675614718144200712) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440295513) (lf 137453047332946) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 936845490254913678) (lf 8043681221830785957916) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9224227824150619963546) (lf 115459526115340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384981) (lf 14093533196) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 7305658335394219212826) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958042) (lf 918826691416653864) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 954875284611965122) (lf 891801247240732698) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 1098993765584617484) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1107976775717978150) (lf 3350935) (lf 3350935))) (node (node (lf 10994736881380318609451) (lf 1080963974583681078) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 59929625469003) (lf 1157562556342026308) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408012) (lf 107762474844186) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178869))) (node (node (node (lf 92369178460297) (lf 8043492068447412797464) (lf 92369178460297) (lf 92369178460297)) (node (lf 101717107859607) (lf 9298276037806919712880) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 7453250292487068925960) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732002907) (lf 9002704744784033169430) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 87421443301523) (lf 7527046288075924013086) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 1157559254183215118) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 765696601867108364) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 1107970178647736346) (lf 3440913) (lf 3440913))) (node (node (lf 122608365592727) (lf 7600977387255553949740) (lf 122608365592727) (lf 122608365592727)) (node (lf 57729259987013) (lf 882796790993436705) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 115458251046926) (lf 1810593) (lf 1810593)) (node (lf 3408201) (lf 1125993373519151146) (lf 3408201) (lf 3408201))) (node (node (lf 59927477723179) (lf 8043735281518988918842) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523106831) (lf 1157559258209747018) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161132188794928) (lf 11140956198) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3277179))) (node (node (node (lf 42334217707533) (lf 6715326497336932417564) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639541) (lf 1157518571849728008) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 891787500258377736) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135045111048782010) (lf 7748398205363540017174) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10330573028833030774806) (lf 7896044219945569435678) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 17248600134) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 1125991174495322124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 765703203366191142) (lf 3391773) (lf 3391773))) (node (node (lf 1409192) (lf 9298077843139431333934) (lf 1409192) (lf 1409192)) (node (lf 128107132035269) (lf 882798996258062378) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 1044913185855258638) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293523) (lf 135247849947186) (lf 3293523) (lf 3293523))) (node (node (lf 11745452199) (lf 1135009369135480890) (lf 11745452199) (lf 11745452199)) (node (lf 8191291231262545068174) (lf 141304022384748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407239156768852) (lf 13556596786) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 878304192388087836))) (node (node (node (lf 113811198828687) (lf 774704906270769180) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638576115755) (lf 88520215609356) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571270) (lf 675618010907656204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606779068) (lf 9076680872263355498518) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1270064576834289691) (lf 9150566932148176764958) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105529) (lf 1157516373765963798) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 135247849472012) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 9076680881059448520742) (lf 3244331) (lf 3244331))) (node (node (lf 10920940896786848227336) (lf 9297996782744185028662) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1486246157188972619) (lf 17247862834) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7315742795) (lf 84672461881366) (lf 7315742795) (lf 7315742795)) (lf 3228003)) (node (node (lf 11879702701) (lf 9150566957436944203852) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 82472499068936) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 115462009143366) (lf 69827109511223) (lf 69827109511223)) (lf 5829873768000938803216)))) (node (node (node (node (lf 1122313) (lf 7527172381168909221904) (lf 1122313) (lf 1122313)) (node (lf 134153036562613) (lf 981902374967394390) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929188018558074372242) (lf 7231817306008113594376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955258445145505848) (lf 137454523727976) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 8855401011470265925660) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 134148203487244) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 16509747212) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 9002758790178584969242) (lf 3318163) (lf 3318163))) (node (node (lf 120958896832669) (lf 1080956278002286632) (lf 120958896832669) (lf 120958896832669)) (node (lf 1630279) (lf 1157536165243994138) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 135247849947148) (lf 778321) (lf 778321)) (node (lf 3473729) (lf 909820588183666730) (lf 3473729) (lf 3473729))) (node (node (lf 102816082665643) (lf 7527172404258653405242) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344237589254090412032012) (lf 1044943972181000225) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175161519) (lf 127553684439066) (lf 16175161519) (lf 16175161519)) (lf 3277175))) (node (node (node (lf 900812294652559497) (lf 7379535382582227583000) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135801968320663) (lf 141300398063649) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 891787497708077064) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827243630651) (lf 747680004871340054) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 118208171548823) (lf 7379481342685233922078) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 17248206870) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 1044919782924828684) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 9002902905366661087258) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843072142) (lf 918828890439909420) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 1157533967026012198) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 137448483930126) (lf 2105553) (lf 2105553)) (node (lf 3195211) (lf 1107993268392067122) (lf 3195211) (lf 3195211))) (node (node (lf 103365905588394) (lf 9150548933142830039098) (lf 103365905588394) (lf 103365905588394)) (node (lf 100948774286038799349235726) (lf 1157552661676752978) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 11408916522) (lf 16577896691) (lf 16577896691)) (lf 3441021))) (node (node (node (lf 25840603766799) (lf 7600770212876601507868) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 891801246032773128) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 8560199052099731406856) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 9076563778673043652630) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507017) (lf 9297996769550045495326) (lf 119307280507017) (lf 119307280507017)) (node (lf 96718788214909369626001440) (lf 17248698450) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 1044928579017981964) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 882796790993535014) (lf 3408159) (lf 3408159))) (node (node (lf 1324087980348211239) (lf 1135002772065714222) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595131529) (lf 945849391041364010) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 7748515294555805351950) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490135) (lf 9002902928456405270596) (lf 3490135) (lf 3490135))) (node (node (lf 105015105872015) (lf 9298077857433082495048) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 9126903816) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320629) (lf 16375513138) (lf 136905641320629) (lf 136905641320629)) (lf 981891933633462330))) (node (node (node (lf 927837191354318991) (lf 8043591149838238384156) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924883483) (lf 141297310679052) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798002144061472918) (lf 945833992576417804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893577470014) (lf 909809595349286934) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 120407194820755) (lf 1080950780444147742) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445588753034933305504) (lf 1157533965952270358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 1098986069003108364) (lf 6376087631) (lf 6376087631)) (node (lf 3457327) (lf 9002902911963730853926) (lf 3457327) (lf 3457327))) (node (node (lf 15637749927) (lf 900819989488533558) (lf 15637749927) (lf 15637749927)) (node (lf 120410282221707) (lf 891820483057057825) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 107762206408726) (lf 7181262891) (lf 7181262891)) (lf 3178857)) (node (node (lf 11879686313) (lf 1080976069211586636) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 9127215112) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 135253218738246) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 702640715162943504)))) (node (node (node (node (lf 4899282953) (lf 1080943083862753296) (lf 4899282953) (lf 4899282953)) (node (lf 65424767508531) (lf 9298276023513268551766) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972369477) (lf 7231871349203642138632) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812360920) (lf 135256305746036) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30238650343447) (lf 981870489130188828) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 17248141326) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 82466727706636) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 7231889373497756303386) (lf 3482023) (lf 3482023))) (node (node (lf 52231030431771) (lf 9297942734051098345516) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167279687) (lf 88521021685786) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827037) (lf 82472901722126) (lf 1827037) (lf 1827037)) (node (lf 3178821) (lf 7453367404769078444074) (lf 3178821) (lf 3178821))) (node (node (lf 129205167038635) (lf 9150485882748046737466) (lf 129205167038635) (lf 129205167038635)) (node (lf 990906280989769924) (lf 108862456561734) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16108044462) (lf 137449289236506) (lf 16108044462) (lf 16108044462)) (lf 3424633))) (node (node (node (lf 11476885643) (lf 918817895323631640) (lf 11476885643) (lf 11476885643)) (node (lf 1107986675685179542) (lf 141304022384673) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1098997070630109380) (lf 1098953083654127624) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13946306041455445753914) (lf 7748380190965030502422) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 118209782145171) (lf 6863008537417445982238) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 17248337958) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 91262820859916) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408153) (lf 9224416956638909235226) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 981879285223211052) (lf 270361) (lf 270361)) (node (lf 99135754527527676485861384) (lf 1157540564095877158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 8559982882616152113166) (lf 1990891) (lf 1990891)) (node (lf 3342667) (lf 1098987168514752562) (lf 3342667) (lf 3342667))) (node (node (lf 34637770743847) (lf 9150566947541339553850) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448519) (lf 1157562557281550418) (lf 14027448519) (lf 14027448519)) (node (lf 16577880275) (lf 115460130095146) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 1216014783430656015) (lf 8855148809891132719132) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622761) (lf 1157540562082611208) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068499) (lf 8560235080896750436360) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329366109) (lf 909809593067388950) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7969822190145161576584) (lf 8043681222930297585694) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564833) (lf 16510099574) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 1125993373518610444) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 91266713272358) (lf 3309863) (lf 3309863))) (node (node (lf 100617059377319) (lf 7527172400960118521908) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262138234951729288) (lf 1157559256062263338) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 8560181040999756775438) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 8560235113882099269700) (lf 3408225) (lf 3408225))) (node (node (lf 7010555477762724118670) (lf 9298239987019668127816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965257) (lf 891787497707765768) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 111063828348996) (lf 136905641074869) (lf 136905641074869)) (lf 981896882039767116))) (node (node (node (lf 26939175854093) (lf 7379535384781250838556) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001394393243) (lf 141298653020172) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 10066509836) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 9076743922658138800150) (lf 2105473) (lf 2105473))) (node (node (lf 6862900449933387776138) (lf 8855256902879259574312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1728707) (lf 1157560354231730198) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 108858899480588) (lf 6376054815) (lf 6376054815)) (node (lf 3309875) (lf 9076707902657212792870) (lf 3309875) (lf 3309875))) (node (node (lf 12416524425) (lf 9298077847537477845046) (lf 12416524425) (lf 12416524425)) (node (lf 8043708269824413548682) (lf 1157536168062566468) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 127553416003606) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 16174686377) (lf 1080977168723214414) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 115457848393736) (lf 185823505580115) (lf 185823505580115)) (node (lf 136356019716310) (lf 13556875338) (lf 136356019716310) (lf 136356019716310)) (lf 7895918111459421437968)))) (node (node (node (node (lf 92919001391241) (lf 7895909108658213191704) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424633258023) (lf 1080983765792981082) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 9002758780282980319240) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 6272586621870053474326) (lf 2056315) (lf 2056315))) (node (node (lf 1252030385236410391) (lf 1134992876461064220) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091067) (lf 1157536164438687758) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 1098960780235292684) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 891797393312727066) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 8043618180232095678508) (lf 105014032031887) (lf 105014032031887)) (node (lf 113263121064130) (lf 1157562553523453978) (lf 113263121064130) (lf 113263121064130)) (node (lf 1826977) (lf 9529868302) (lf 1826977) (lf 1826977)) (node (lf 3227975) (lf 9224281857446180896810) (lf 3227975) (lf 3227975))) (node (node (lf 1053944578930204810) (lf 9298077849736501100602) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120960239378628) (lf 1157562556476244038) (lf 120960239378628) (lf 120960239378628)) (node (lf 1974385) (lf 108862791794726) (lf 1974385) (lf 1974385)) (lf 3539321))) (node (node (node (lf 1946296333) (lf 1134990677437808664) (lf 1946296333) (lf 1946296333)) (node (lf 3825655833) (lf 9127862280) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254355) (lf 7748515291257270468616) (lf 65426915254355) (lf 65426915254355)) (node (lf 138005018534075) (lf 9224119716864478986262) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 963870386017198226) (lf 7379535385880762466334) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325103) (lf 1318962) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 945847186716147724) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522841) (lf 765703199473877030) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 8043618181331607306286) (lf 1319065) (lf 1319065)) (node (lf 110514274869385) (lf 1157560355305472038) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 9002758783581515202574) (lf 1908841) (lf 1908841)) (node (lf 3162451) (lf 111057922768946) (lf 3162451) (lf 3162451))) (node (node (lf 11879702699) (lf 9298239979323086733370) (lf 11879702699) (lf 11879702699)) (node (lf 122609439694991) (lf 1157562558757945448) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867093) (lf 135251339690026) (lf 68727597867093) (lf 68727597867093)) (lf 3473791))) (node (node (node (lf 113810124972175) (lf 6862945485923151052828) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622825) (lf 1157559253780561928) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 1125974681821478920) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792886373586534460) (lf 1098960780235522070) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50029859676187) (lf 8043708244528061857822) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 16778272890) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 115454224252940) (lf 14832853197) (lf 14832853197)) (node (lf 3506473) (lf 7305793449980110340134) (lf 3506473) (lf 3506473))) (node (node (lf 12215189671) (lf 1080962875072053300) (lf 12215189671) (lf 12215189671)) (node (lf 50033081294923) (lf 141300532297778) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355079848104) (lf 8560235084195285319694) (lf 136355079848104) (lf 136355079848104)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))) (node (node (lf 7583703085) (lf 8855401037858544992332) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 78074452492296) (lf 14027448521) (lf 14027448521)) (node (lf 1135041812513849524) (lf 134153572876356) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1135043458626453624))) (node (node (node (lf 82209907429036952849072136) (lf 8855274910680699322396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001260044443) (lf 108862456250380) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973385241) (lf 409612) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 9224480004834669281302) (lf 1056881) (lf 1056881))) (node (node (lf 8043618171440365453450) (lf 9297996775047603634216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5704851525) (lf 141297579343898) (lf 5704851525) (lf 5704851525)) (node (lf 14967070935) (lf 1098989367538040844) (lf 14967070935) (lf 14967070935)) (node (lf 3424567) (lf 9002956955159259398182) (lf 3424567) (lf 3424567))) (node (node (lf 1400875) (lf 9150548930943806783542) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1157552660737228868) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 137449020801046) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 168229171789875) (lf 963886876946251860) (lf 168229171789875) (lf 168229171789875)) (node (lf 118211795902611) (lf 135249057988616) (lf 118211795902611) (lf 118211795902611)) (node (lf 135805928128694) (lf 127557442535506) (lf 135805928128694) (lf 135805928128694)) (lf 774698309201002512))))))
set_option maxRecDepth 524288 in
private def p28895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c4f3857f143542360188100a0bf1a14341905f0b29422e7e181549f5f1b647d78316a10b09ac5b346e788ba0c8a345c1890dce1a2c3b39084a1130244843c031000d42162b78534a107068c7b740f1858203c409650818cfa11dc2768514a0ff11dc33e8241056217a4167860f209a1c32191c2f3064503f61f280fca0b7147482d507d85b21474096507b8a2a19c4823875489cf04f4273810ea09f0b0c82750798b6214f283bc1e7035d03f6182835281f703f400080fa8b5b0bc41ef850120da22bc2998369091e0c321f5c68507d616b283aca7b14fa0bba839c51d0a3e0bba838c5b5046941be34285aca0db137426f830ca0d716d480a506986d20f1a833c5750b2d419638582ce9edf14d47b78188a0bf14dc2fb4945801231e2457c3df20be14ca029c94500a60144457494591aa013c4a2506385e20c2a384c709059d41862d785f8a0bf0cec1e3505d85e6001a82dc3c720b315cc2cb5057843a36aa82ac5b50bed414e1358200a0a31a6c3b0504f82ae08c2826c6950f2d412e28a86c70f5a1d5a3aec6990eba14523dbc5150eaa1a743db8674a09314641e347098e12411e3dc87b6a08b0da426146af8f461aba821c7ad0df541061788006a07f039c3a186c18f1a1b0281ec26d1e1540ee1f78092a073155c30e5037827e035c29582ee8d93042c10486c90dfb1e6437e50358b6a14f2819c5790a79034609f80d0a0630c141ad502f956a2adc1774b4389d219a2591cb4516860bba590cb2116460bba374c77b0dd140b62b78188a05715bc2b38dbaa0532aec55e82eea04f15bc0c54f939f26062a812c5690315035e09f80d6a0470bc429e502190ca1d0a80fc00918fd3f862238fe1062d40762bd853ca03715d429e501985ea15ec1be50178ae614f280ac5710a7919d633c8674a02719ec26d82cf02161c2c808c7ad0d8d403e3a1900d8f1a1e9218ec2f1067a0c72371c6e30eeb1e843ba46e583721b940c4500b9f860542804c7650a69251e36a86b18ef61ac248ac681122a251a4a7c5250a3a0bb416c80ef098a023c09549498d0a1a044a7894d0afe25227dbc4a91fcd18ce29782ed05d6021a313c6810c4e18a43178633144918b62db8fb68c4f1a0431689bb0c4e271a316c62d0c4226e27fccff90629401e3a987229f031d9c3458f80a00b06e40c64ff1889625fa376c6850d063fc2348c6910dd9400e1b38f93031940067c483149feb1a4436c4fe38db20c647d7c6910e4901062b8814d0d0a1a0c34085250a3a01042da86430c8a3edc2ca85f70bf2126c13184c3074210f410883b91f5e08047e086f1171a1a2438e83189f5f2d8c7f28b5e8d3f1e8c34f4fab88ba030a020c5710d0a01042ca473187563f8a347cfaf02a90106020814d05b20b9c11985710d0a1a0417083a11fea19243218263050214ec2d885b90b2e06c40c7868f1f562ed458e8b9d17860ee45d484a70ace0d9c398868b0de63fde0ff8fbb8406052a7d5c21f1f563e92347cffd0d1e087c7d28fbb1fed1a3e2958525177a1a3c18a8325064e3f1c5c2468f8e461a3c36b8fdb02a13ff634286830ab2156c1928163062a05447fcc7230ea61b5a7fac3a100821a14341849b1fea0bd425c83b906d22b1c7fc8bb51ffa1a2438e8315064a3ffc2ac8bbc9fff0c94193830917093ff634186810e820fdc20a830d170a107c5e48ffb8b6217627fcc5710d0a087c2cb81b102aa1b5c3478723063211145674ff78d0a1a0c369871d02a60c6418a8163088a0c947f98561175d3fd62b885250a3a3fbc2614ff38d0a1a0c2a2854713053fc62a28547142101062b8804116c63fbe17b8fe98b7214f2020cb6b1fda01041f785250a3a126c7f484c29fdb15c47f5c6850b293fa61d083b916be3f9e2228fe586323f861fc8a9d8e3a1e8c3a040418ae21a1434082e105b2192414085950b2e0e840d8818f039a2a745b380411fc22d847f1c567122d21963c6873080832bfc1d083ef16d614ac292851d05da0b841dc810d14f22d7c233844506321c7438f86890d161d0435083f900b2015c06f804110c93f865b084a715fd3f7e20f8fcc9fbb0b9c170820e9fb7058c0a34fd9887a0fe27ebc21f088a3f027eac5a10a913f4e2e085bf1fa307fc7df83f69f9f1d4c3a34fcb9f9614d27e6c53507ee3f2e3b48fc98ef61d127e3c43506153f1619e85589f8714d436987a30ec93f061fc82011f7f1d1c3a986f69f7b2f2420f8b849f771e8c3784fb9843e3e7629a8f9d04013ede34182e705b217dc2fc845f04613ed620180069f670e247c74fb18b8a26227d7c6d30d121bc41004fad87123e7a7d5c1551ed21bc27d4c1fd0de21a2436981529f4f087457b4fa5843e08027d1c7690a693e867ce85349f3f159c7c74f6d9eda1cc27cec7691f371dec37a4f999ee2062a7cbc56f1f2b0dfc7c749179f1a0d9a48ac6850d02245c48a4f938dd61cd63a987349f230e0c1b24f8f9f1a0d92372c6e50d121b4c0a84f8d9ef61cc27c5c3191f133e0c397472d8e5a3e1e3d0871692971a0c22d85f6922f1a1434085830b0a252a48ac9170afe24527c2c7651f071e8c38e4f818dce062a7bfc5351ede06327bec78d0dcd3dee3458f798ece14d27bbc6890da605527bac45d08253dce2c1858514393dc629a8f6f8dce3db63c687669ed71b947b4c7a30da53d9e34281c70b2d) (q (ReplayFast.packedGroup 6 0x1a0c2f082ed05ce14ac06c800f0bc61d5c39386851456136c09a8a290cee14743a282f908562b3c861830513b2241400f881707b214541998441061e119c50a50c38d0a1f742be8309008a008440b50c1848e04d424280c6a12f037c84b5099a1322b5205bc0b7064542fe22d8234a0c31a0c83050bd8d061a0421590bb8b66176285cc0b7000d1ae63cc86b88e1b1c3416750b7850a270285ac26d1381419e3429066a1670f142cd505b8d0a14bc82d859aa1631a143418558a15f050c49d50ad826e032c04086b90f321a9a855c4ab143d42a62de85c1041e257a825c2ed05ce14ac06a4a99a09604221cbc6850a5e149417682eb05c20e5c1b7803500720dac50f8087021a41f44fb8817113623bc02880df1531429e126860d2143032c84fc79d21371d7c35e507f806a001a4f7c68503a6165a4acc299021523ee4ac88fb16ea0cac5bf49058d0a24142a089ee920b1a1448289d8a0871b343aa47b98d721e643ac46978d2e1aa2366c7b90d991a26344871d062923ce342868111e615fc477478b8f461e2a7d3c26d1f393e060b681489edb1a0c34085af0bee17e42ed843d0422080c1fa8fbf03f93d9e34182e705b208c411985af08ca17da4e8c6850d0627424acc8fb065e25624bccb99176211145e149078d0a1a04483897914551a1e5b38bc305ce0b6434349f38116205a4f7c547121d278e5c28383175124162a1890493a326842bf8a290bd228524d0c6830d0228b42f48a1892f3160c49e49078d0a241a4acc329172925265b58fa7167d241e2bf8585127520de11785fc86230c44409cf850a691da6322853504c63e023a2c6830d0214ac29285db0bc216cc21946c9826a1b222bec68313e61a044fa868513de0bac17382e10afa14fc2a0854313a2241c3b188130ed204e43a281af0286256414a8837111205f241bc247001e009441b8485019624be10490430d6d22262ba8f668e8b1a0c4f9868513de15f42a089d10a86241c3b188130d0227d429282ed05c21d123b4c68313e61a144f7857d0a8227442a189070ec6204c34089f50a4a0bb417085c112b2050c3a2c92f12f21d123b1c52f05da0bac011808a8e8b043c44447178d0a1a0c2ad457d95a21a0c342852505da0b8408788890ab615f44ac8ad10d0227d434289ef0a5e0bb4175814302f624bc045897910251a36342868302de156a2becad10d0627cc34089f50d0a0b9c16c82030b8215f45e085db16ce16bc2ad8bc302de1a1e84f8b3a8afb1a0c34089f504062b4434289ef0a5e0bb417582e705c20b642c0857d125e06bc84d85db0b5e16cc2ad855902f605bc04582331026169409c81e50a6a0c9410186810d06178420a868513de27d42c0892f052a27cc295851d0ec61da4343868d0e2e1d141818f6d03f626840c7894920fe278c1fa8467067a2dea7b6c41516d63db45b1509f8466087c2d2509b8d0627cc34089f50b822a4456886850ab605ec0048a5e9edb17a41fa4a518ec614d2526c5351eda0d8a4c5c6c70f5a1ada4c3c6970efd25f629782ed05d60b8400381430056021c01981ae92f316040218a8c92df1a14341855b004a15624a9c17b0ac123ee5288a4d064e296a395c7810e5521d6342868310e920160bd81468b4b1a1434185a50ab2201243ac1430ac1201634289870d06262c2d2896f0dbb150456845a58dba25e42d2800f0a5e0bb4175808b10ea201236ec6dd11f61694007852b05da0b9c84f46dd8dba2b4a48dc08d000d20b60058b808dbb14bc292839f0d0226344168683131619dc17c830512fa16fc23e84d50dba14fc30887950d261d2c21146dd8d02263434289870b4a003c2c0891b05d60b9c170817d02c2071c0d745a58d06262c34289870d022634297852b0b4a14fc2a188fb0dba29741ad85810afe246c4bc8143060a254c2f085c114bd1b7634289870d06262c2d2854311f6008c40286dd12f221d634289870d0226342bf8a8d008a21d236ec685130e1a0c4c585a50a8623ec01188050a5e14941cf83050dba426c48d804310eb424c43a509d8072001a84dc685130e1a0c4c5854311f61a0484d909c8dbb1a044c68683131625f42df8685130e2a3454885810bc2050c48d45a58d0a261c340898d0a5e14942d2857f12f220b436e90a7073d20b6341898b0a560bb4173824d215a428236ec683131625f4340898d0b7e1a144c385a50b02246c36e8a5b14be17840a1855a8dbb1a0c4c5897d08fa1a044c685bf0cee18443cd86970dba1a144c385a50afe25e42c0891b0a5e1494854839f069e2eec0b385e1028623ea2d2c68313161a144c38681131a19dc52e90a90b4a1df434a8797215a20b44be85bf08fa1842416c683131629748568685130e42a42d2877d0d2a1b6c8558485105a00940b388faa15b092c12688fb004a20b2855ca5d17720d3c3428987215216943be86950f2e1a0c4c586770a56149430885bd0875169634289870cee1692854c1e303ca23ec0118804a14f1a144c38681131a0c144bc857f14ba0d3c5dc50a589562e82851c7ad0f55427e84f88050032428606c882ca13f14bc17682eb01151c663a98718a13b1a044c68683131625f42df8ad48d7f1a6c35f509b8286178284ccad90c062b4284bc62b163d425629a87170f421d8a849c52505da0b8408750918122001a847c2e105b2010414249e78d0a) (ReplayFast.packedGroup 6 0x1a1405742ab897612fc04a86850fba14ac292851d05da0b9c16c894f01aa10cc477883d012e02642d28a15046a11a42fa853d067e0db418441dd80f21a1403d8a1f097e00e403280950fba14bc17682eb05ce0b8416c808b206e205c41e81dd129e23bc04b80990b4a285411a85f50a7a15ec1b9836d035e27dc035857d120e014455241dd8d0a01e401c80af8fba001a03dc0790072019404a86850fba14ac28e82ed05b201ec27784f309da27dc4778a15025e0eec848846880f701e406d8065012a1a1429582ed05ce0354535807b107901e603280950d0a1a0428e82ed05ce0b6409588ef00f2287c06f8333107a025c2d280af163e15dc8388642815f1a043428a2b05c20b6430f862b216d01ee341868514520934242868114560a6426d81350cee14bc17682eb020e1b1c34986b70eae032c28a800f00f627ca03ccab30d0a0b6428e8065012a0bb409588ef0fba0b8408a80dd1382077403c8a07015e187c15582868667019404a904a80f31a1416c851d00ca0254176812b11de03744e080790a560b9c158c2b10597035441e42b18d0a0b6428e8065012a0bb409588ef0fba14ac04c8097142a16941fd807708d5077634282d90a3a019404a82ed025623bc06e89c105c20a1425c8092815f1a043428a2b0532136c09a8683145219dc29782ed05d616fc23e865b0f561ebc3d986930d2a1a6435b87570e9a1b2c28a842312b20e2c2be836913ee0f3c1e5881713b2022c3b18021001e243c41e824b019501e617082d90af615dc14340778bea14f2032c07900ca1a4c3a586810d0a28ac26d8683145214bc2928077073e0be41828a070b7e11f4211407780ca1a4c29585250afa02bc03b82b103ba10cc0478aae856301dc0328693015e15f434287dd0a56149417582e705c20b645379075151a0e0c4838433150a06bc04782ab8076001a03bc6850d0228ac3418a2905ce0b84854807683bb1a143ee852f05da0bac17080450096205c49d8087035e03c6019800680ef01dc03c834f00ca1a4c057857d001e1eac36386810d0a28ac14c84db026a1f743418a290cee14bc292851d05da0bac170865b0cbe187c48381af01e201141c490c3102e20f424280870066041c85380db0bc64264565842b0af613141bd40f18c3e1a043428a2b0532136c09a82e105b2042406d8285216a29e206bcb0f011a2bc2057c57d0f561a043428a2b0532136c3418a290cee281c2df847d0cbe1d2c36384db026a25641c68422815b0e0c83a40a78a5e149417582e1006e00e40d7839b120e15f203cc0650d261bec340868514560a643418a29014e257c03c85bd1fb901e603b852f05d60bb434286811456136c09a80650d261b1c4ac868314520a6437d80a712be01e440b8087015a21d40a1890515a102b6340868514560a6403286930f56136c33b865f00ee04d4363810701b62564297852505d60b9c17082d91276241c0d4857d073600d40a3816d156e40a42bd908f033d01e63428073008601e449d40a78b82091c1044079828600aa03bc685014e1a1429782eb05da022c40b86811456136c09a80650d261b1c4ac80450afa01e4503852b00ee40c2053c9d90d0a14bc17582ed0116205c29582e701b2290400d883c80f31a1429782eb05da022c40b874b0d8e1a0451584db026a1a0c51485250b7e11f44ac8423008a0be403c40778d1a1a1429782eb05da022c40b80650d261ce4363868114560a6426d81350a4a147403b82f9060a15f402283d5021229d41c780db00820d7454a84c7215501de34686850a5e0bac176808b102e14ac292835300ee011403cc39f0af901de295852505da0b9c53780d9086610ec047845d1ece02fa032c685026a1a0c51486b700ca20f4242824d018d019629582ed05ce03543418685145214bc17682eb00ca205c04590c5003e00840ee40658d061a145148079142a01dc4af80d700ca092c053890e80cb1a1403b895f00f2285438581350d021a1451582990cee1e5406b82cf0eae029c17682e70a56036403986830d0a28a423b87dd0cee0b840158065000e1c9c10785bd0c1901963418685145211dc3408a2b09b604d433b852f0a3a02b447784f7056e14544a683d5079e15f44fb839700ca0dac19f83c6815b1a1428e82ed015a169415582b11382253403180f0814f0bb4173852b01b2003c3418685145211dc3ab86a50d0228ac26d81350fba19dc01289d907b21454840807f09ee287c02688ef014e41f4079800680f31a14385868114560a6409a8683145219dc05780b111de169412082b3059e1a1403b895f0d0628a429582ed05ce036403c80d7102e007c86281dd8ac22b4206bc68503c20774857890e80f31a140108025102e078448740778e161b3c35b86810d0a28ac14c81350d0628a433b852f05da0bac12390c1107a0ccc2868477090228544ec904b015e02c447785a505660b3c08d804d010e205c03c86850a560b9c16581e100ee243c08d802511de02bc06b40798d0a1a0c51483330902276423b8a150a1a1adc860883d048e1c2c367868114560a6409a867714de02bc05888ef0b4a0acc167811b03c201e448780251471431600f802112091c9e34186850e4e28a2199c6830d0a28a412386811456170433b87950c1a184435b90c1107a080c535833315a91c9e05580a9142a17a42d243338d02))) (q (q (ReplayFast.packedGroup 6 0x27742a1891300462064012852f0a5614fc1a881e3001e01941ed86810d0628b441f8485049a04dc010867701961af43af87830b4e424c44f8397008a24f44fa8143060a258450485c315a90326064868109da05ec48944ed82c61c5a064c4ed03c60194340867705da14bc17580c90b520f6c277c0871031032627681e3001e1a043418a2d0efe1e143c087150dc2032441f802512260f36125816681931aec3cd8a33172a1a043418a2d0cee14ac28e824d090a183c06485e3089602541e641e380ca1a040f181e51226008c40c44eda1622b421c7c9610b86282203ec75f0d5501760f283db00f9008601086830d0a0e3c02e84ed09de1d8c2ad44ef82f6009a276c02112de0e3a1e6c46f14310e3e34086770b7a008429f82ed05ce14ac06c883f0d0628b41e68095071d0f3602e86810d0628b42de82ed05ce14ac06c883f049a008429f8677090a18443cb87990efa13bc19e871709da0c6c4fc8065079a1d14010853f0d0219dc0a1893d03be16a2276c68105da0b9c29580d909da20fa277c05d0d020bb4173852b01b220fc2978353217a13ba27bc6830bed13be295851d08d213b6341809b08ef16bc2fb409b8d020b9c16c809a80bb1a0c01086850ab10086176852505c2043c010852f0a5611dc02e835088ef1a043418a2d08ee0192010c6810d0628b4032802108ef1b744ee40218d02227c297852b004201741ac40218d021a0c5168021049609344898025107d008619f800f217a16f43408683145a19dc010883f090a13b43068acf08ee2b1a276c6810d0628b424281352141008619f800f217a04d42de86810d0628b403286770042009440c891303ca0f6c2a18baf172a11dc5de860b0b5e1e5c2ec8799060a1a9c4fa8045010111de340852b0a3a178c22284671431026e11a809b13190e5e03286810b02010c44f419385e60cfc184409b8d02268404d8a1880bb0bcc02e8193000e023404886830d020b9c16c8ac1155e2b3c1cb85a5046a16bc7b684150bb10e5e108822120c22b621c7c137049a1214063909f0c210e2e3af86ca859716bc29e409b81362bda0c9c2e105b2064c142819305e60b8416c85b105960e2c14042cb8b620bcc17082d9071e0b2c140438b8a5e149480e839a8597065c29e42b18596225c44280e310b9064e179805d072e13bc23b81930a6e0ac4297852507360ee480c42cb8596234406f89ba8563149417082ed021a0194340857d06f60ac4569857f0bea041a158c0650d02227c44b88850c5615fc5e34193872e149429786410af60e6c2be838b0a4a14bc1cb86410af60e6c2be86830d02176c277847700ba0bcc03281930286001c0ae84f705623d9c04985a520c202d434389d10afe041c5e684ed14491906179853c8beb289407089c689ef147417682d9055604ac15844ef8d0216c42bc864488ef149428e805d098a16cc17986830d0213ba1cbc52500ba0bcc34186810a3a0e5c23b84c50b6613be7da85d888ef0e5c292805d05e61a0c340851d0b6219142bb85d91f6a130a1cbc397075f1a042d88646872f149417082ed021a14bc1758477014e26ec1d7808720fa203446880df14e6010c0d78396875f029c4dd852505c20bb4086847700ba14ac28e82e705b20ebc58f84ef161e129458982ab01aa04ac571883311a2025c04c85a5217e26ca277c2f30d061a04297852507760ddc1be8537063e1764250c305073d0ebe0268681138e0a6426d89bb0b7a0c3c03286770a3a0bb416c80df11a204ac15584ed176e196c25384a10f522eac34e83bb0e7626941e683ae89db12a456742ab85e6023c2d98f74814f029c155826d04de2d1223bc681113e225c442862b014e0aae5ad826916d9017617582e1055600cc0d7805c884306c42cd43d58d361b42053cafd163e09ac57f405d8556149417082ed014e043402e43978d0224f44558937212e248a02ec033006a0bcc297852505da0bac1cd857d03ba241c045805d174a2a3418f8385067e2e02155c52505c20bb4053810d0a5e0bac04382ab072e00ec0ee836b06e23faa0eec57d120e07721cbc52f0a4a0e6c1c7c57d0717241c56942ab85560644833433380ca1a0c4e2854312010b2e07080dd11d50ac629785251ece0e6c2be82b120c21a1a158c52505c20bb408680650d0215fc08388f3113e03744e342ab85d60b840d740af84de062a053c52f0a4a0bb417582e1014e00c401b8087021e02bc2be81dd85d60b8454681af03ba1fbc02587fe83bb01140238866815f149401c852f073501e659c8bbd043e2d92032c6850a4a0bb41708065021e226a032c6850a5e0bb417580650116205c03c857d008a29aa03cc52f00f201ee292839a80cb1a14007807b140e0ccc41e86811456136c14c80650d0628a424280ae820f2c3c1c48a7280cb01e403280950d0a14ac292851d05da0b9c16c80db025623bc06e80df1382287c2638641056101ee03c8065012a1a043428a2b0532136c3418a290cee149428e82ed05b216fc23e807b01b604ac47780df143e131c261861f07de196c3d786950e9a108203dc6830d0a28a43408a2b00ca025414c84db0a560bb4173810680f3019404a86810d0a28ac14c84db0d0628a429582ed05ce01e406d81dd001e01ec5038107859611f4057c135049a032c4c5810680f7077403c868500f6287c01c80650556) (ReplayFast.packedGroup 6 0xf1c444862d008218cc341852b0efa0c64108871d0e4617f43d1875308d21d0436b8151101a2ebc5df8913162920360b1803b0082059440682f5000e02ac013480d94ae290c4898a648ecb1a0c2fc85f7042210f43be40798a5e1a142ba85950a3a165c0e683c70742222434186810a560b9c16c823300f22cbc59f8b390eca20342dc85b108ce2cdc4798b3d1fce180c24d8a1112fe285c324818f12621604370480d95f62c94341868105c20b641428b4104da3edc59b85b3167a180c4e28965138617ac31189af080e26da3b2c2f50a7901e634285750b2e06c40208079021b2e745cf8b5f10222c2a03cc8890d0a15d42ca83a10b2e06c40e6852f0a3a0f1c847804105ea01e40868bcd101a1d9418a83251ffe0cac305863314c2189c2f4c9010055043644486850aea165c02081cd05b20b9c11982ed20fa1494170893b021a423c02086830d0217a42d285e512ca22f44c488730c4a037458f45e9a11e1a0c10f85eb0bd22bfc44e89c501ba23c23b2c8890eca1c7203ccbbf00f22d9249dc6850aea165c0d88595074222243be8319043e1c745b687658f461d9429a85650dc11a8e3a986a2926f112c18c491389520fe240ccb4b16a60c9c5a44079903201e2487c6030bdd243621e82110bf9242e2978525073d241e34084b90c851e3e3bd878e90eb21d459d47a78ef61e9a482c4bf008123be4778b589203058c80548eb973e23ac5e648f391e62cfa47ccb95177a11145d748f785c20b64020828691eb3dc480248f3965e111459b48ef96a211145a548eb888a2eda344c6890de1234646890a51625234625484a5161d22ae34180651446150c485489f8a4a1474263809109811b4636886cf0d02169436886251301226e342868100ca287431289b4912f126c1fc48858c5214d243ac5650a69219e7fc81548e731a0439c86cf1366188c4d8485d8ad612ac1b347398d021ce44d5463b8c7620fe7bd87a4907b2d7c5cf8fa7161520ce5c68b9f16161f7625487dc903309b458a480d979a2cfc5b5880d1639204610f880d84da1a3a3f7c7ef10222e723f7c80d0fdd205e0d8908a90232e342248aee901b11142258af28fff10cc2ec4421874210823d7c7af15ce25241108b248df71a1434186810df51fbe5da844715ed18be1088f9c8c5318a431780208fc311143eecfcb07f11eae34286830f563fcc4b5854312d91ee62b68f7e8f5f252410f822315d501e659c80790d1e2d923d5c6850d0623dc47c854111e91ea67e181528f3708448454797843a3e723cac11d00e11dfe1d083668efb3f8c0aa474b966e087c5b1473b97922ed485e8b848e7328343128a0e8e4f087c84547178eda14d2385c5eb0c751bee513890d0a8e275a370cb3b1786087c5b346d18d0216944b1862312cd1b3e318862b00411b2e2b78a4c8d8f1a042be899f0c46266235ec38316051aee0dc8f6e8d6f188c490410786ba041c25586a88d5b0dfc5264107820e2c62355c91f0c4a24d2354ca9507122f1a353c4ab0d4b15ac7c7469d93d227942c089288d3714d434ccf8506291a564e789250b02272a343c0531021197609a8249019519060f8808686af3dac0c3435586aa14a41ab460b87ba41a22fac3e509be14ca2d4c67f0b5113de1f6808689db1a0412d85d50c31043e09e810e88fb063c83b440383e206ba1e4c2990cb901ce058825300e50e3e28b851b0735078e244850507be14ca08dc1330792015428a90430235026e12684850a2a1ee40634073891a0352021c5b50c89008634080210a56010c292843b14121a0c51682e705c213b456a40438d0a1a0c0f18043069e254a021c073013629ac0108ad50d02149401882e105da043444f81e30cbe1a0c516852f0a560bac173808b01b2290440c883f0032006c0228043122627744fa893d01fa050c1c7409b8d021f8404d800687a73ebc0a9409b83c600843408683145a0bb429582e705c20f4c56a834f01b220fc30580210a56149421a840507fe023c27b809a87a742c40f1c073009a1a043418a2d00ca14bc29585f507a6282423e84030a82150c4ee891306b2008c012800f03c6206441f813907b601fc126869488071a041e98a090d0628b4010864117750f4e56886870bea01cc02680210d021a0c51687e100ca14bc29585250a82150c4ee891306b20c14011800f03c627d4003881907a604e403f86ad0e2a1d8421a83ff0806286451284cf21011a1e2fa8073009a1a043418a2d00ca0bb4297852b0a4a0b84018810d113e04d434385410a86277448983590046003c0f18025103220fc1ed824d090a01fc34ac6a90f021aec0654693838a0682343cb6500e61a0417082d9006200cc1408b1516a609a44e3465f8d0a1a0c7e244ef954e2a843018aa8872f16dc27b40738d020bb429782eb00e613ba044c20f029501ce0448021072e01cc19f865f15a901ce340839700ca01cc3418a2d13ba00ac2a0817b15a1197e3408683145a0084295852508762824320c2e705c213b2305ca0909db170c27645f580422b543408683145a14ac29282e705c2426410789610b86282421a80c98b6e252a044c68105da14bc17580c901120e5c40c44ed841e25821cbca6b148201d454b40c98d021a0c5168065001e03242a0854313ba244c0f18025004620fc40c824d090a0f6c856868100ca1a0c51680c90a82)) (q (ReplayFast.packedGroup 6 0x111452887610a6a1cd4804876b12be253c768495f9f463e6c7bc8f7d12be25ae0ff818b12cf080c0d1814a92bf098c2b8844514a21d847bc876f0a6a3f3c39a90090ed6253c4af8eef0c062584486849b07e2171c4b2c64f0c9125861c48cba92bf16c44a9849b0c96193c65d895983520e242c6495386ca0fdc1bf8383082a0c3476f494f8ae210f4179907906460c841d0832506ce0d8c1f883891986253630185c70afe15224a5c3a106c525267e783f4927b0eac18b8f8906c523be018891a90330c4c3d6c363064a1e8e1bf83088f4340841b24799867e00a23c6c38906c51cb61b1872d06051dfe24d877e8f13129c1fc478787560c623c0c3f90936193204dc13701351b2614986c88ef70944827462d826a404a176c62d05d91dde03c88188ebf01e4477465d88fe19721e4c67b07911d4e09a89588e9f1a0c81c46118cfa1842307c67d0c1d042609a8108821704d408546718cf219c2339c6790ce519be33c866e8c1b19f4306408182720202065c1370195031e09b80c68cb719ec32d45a78cfe169a383c75f0e9d1be638386f88d6b1c1c35a46c58ea61b12359c7530d651cf63c0873c8ddf1e04377474d8f321d32394c7990e511bfe3cc86fe8ea31eb43a847718ef61e22361c77b0d851dbe3c687768ed71e8c3b847618f421e1a3adc7a10edd14d63b585348a2b1d8428a47598eb614523abc7590a291d563ab85148e231d5428a42cf8e220b3a387c70f059d0466099811880ff04e403f47238af21c8a350c5770d41182e280860a8c83050432044f7828213da23ec29d08f9017609c805c92770bc483640fd891e03f2498c6811685022e0a0808a810b050404240838282020a184c2f10611021e0a0808686f30bd41bc412f827604ba095c13b02550c36178830c881f0bdc207440d85ee1032205c2f7081524362b78364860f0bc4183432185e60c8218fc2f3063d104617b841088270bdc209437d85ea0df206cc13f01b1034e09f80d281ab04fc06a437785ea0dda1bdc2f506f519a634086688c3b1a0c30e461b8d06186a30cc6830c31185e3418616825304ec094412d827604b2333c6810ccd1996340866480e704fc039490580764062479c07916951b6e3cc86da91e30804374818a917b167c1d085988e270b3c28a90510e251e961fc849b0f49227625383668e2b0b3c38a87128deb08040c686e98dd21bd2442c11d00d521d61e2832290e706040aa47a58ae2192432785890ecf167c2cb4747811a0474846442386ca0fe41fb8387070610fc211470b8a6a3e743b587670ea61e343a387a50e160fe2433c56b0ada159478e479580621e5241ec3831f3d20ce2d9853c902300dc48d477d975211145d0469380661a4a3b6cf8906cd1c8e020827f00871a04021471d806601c236cc6d90ab5015e03a80568db305ec522800914e904361f88fbb0b9901e6444810d0c5a01e2350c681097e16d432146999f061bc203cc07911120434176808d0a5e1a142ba85950a3a165c0e686a08b77080c0a242ed8d0614ac28e82e705b208c423485fc821b14bc34285750b2a14742cb81cd078e0bd41d08889021a2cbc17685bb0a7a16e45a086850d06156443a83250d3116ee444810d165e1a142ba8597039a01e429785950a3a0f1c17a83a10d022cdc47983190e3a1e8c378874107f20fd424d84150b7609fc32445bb964a1a0c3408b410d9e07fc10185e10b7614f2176c6850aea165c0e68889021a01e429785950a3a0f1c01d83a116722c9436c809105d91b6659f8b2f0d0214ac28e8467166e23cc18c871d0f461bc43a083f907ea126c36c81ff04c61b3c3248b408db3105434186810406178459e86030da7171450b410d8aea14bc34285950a3a165c0e683c700f21c8c0d8810d173a2e7c5af821f02aa1b6436987070f461db4378877c901b1b44131868e8efb22147d2410d8a5e1a142ba85950a3a165c0e683c700760bd403c909102191c8e340827f120a1922086c07911121a142ba85950742165c0d8810d011a14740e6852f0d430f1c313c03b05db0bd4003410d8f5e1fbc3be40798a5e1a142ba85950a3a165c0e683c700760bd40d883a111121a0c340852505c20b6403c810d0c5a0b2c3138b2515f62cdc59e86a10b6a0a145a084c505d91a8634182e705b217e42fb90b90461189e34186810a4a1474020908f098a3ff45cf8b5f16162e6c5c682ed84da12a44db8fd31371043603c82ed0d0a15d42cb81cd20fa14bc2ca851d078e00ec17a81b107422224341852b05ce0b64119810d15362cbc57d8559064a0c5438f878d0d4201640898ae7000e023c23380c112de0362086c0790d0a15d42cb81b10b2a0e847fe8041021901e629786850aea165428e8597039a0f1c01d88890d061a0403c862d0c4e2c9459b87230b6a17e42fb86430c8a084421e87658936098c7e047238c5a2c9459b8afb16720bd434186810a5e14ac292851d05c20b641428b41098a09b4254837b113626dc4dc85411fa6265459e8351060a16bc2ec4627911201e431686830a4a1474020908f098a1c8c5cf86271066243441e47238d0a15d42cb81cd111201e4316852f0b2a14741e381b107421a0c3b285af0e4610f42fe821110ce0c9401d82f50a3a149402084c506f6242c17a85250a563f1a391c6850aea16541d08597036201e4297851d039a) (ReplayFast.packedGroup 6 0x1dbc7be85350e6a40243b58a730c0625341b2836307e20e842e58967131925361bf830d06121054192894c94e73abc4b78f369467287c2b8898b079629cc1c18365094e0fc45838b0b060628cc1978c1094e73aa44b78f2a8847290c2208449087e111421e857114a21d847bc876f1efa14d47e787350e32108c5228a6f06ca0d8c1f883a1131a068c53986031f76172a539cf4f06060cbc0a3816d189129be1c18dd4948b11142b88a510ec23de43b78f7d0a6a1cd4804876b148a0d941b183f1074226340d181a9029633e41018a6b8c06172a522c37f07120c341848415064a253467c4423943e15c483c80050796108c1b2836309360e847f5874d027e04ec05e8aec8e9b09f451644238ae20f2c4c585bd143e0e1c1c1838116ea2dc45b98b6f04fa1d5c516874d0936108a521c43d14a21d8429a873520121dac2d1832106460c941d0836706c60fc41c4894d191929064a4853494730eac7c5836294673e040b6820d02ba057c16182ee93ef0c24186832513e710540dac317021b2a741fa41018ae2043408081b513e6402429a8f831f9e281c3c481d313ee3ab20dac101021a15c41ae81b50a6a3de47e78f7d140e06c40c481a3066a051c0b68f2d001630d219ac335135f10541fa4101821a15c40808a33088a26bc8048f83140e074c4fb4a339d5a28a67bc8fa31efa3e6c4b74101821a06d4080496d84a208d2080c101021a15c41ae90090a6a25b47c187351f9e068c50383f503a6105419a8a2906c60e0c18c8f4c945328a420f8a331e9928a67af83ab1ac50cd6178830d0616051c1f2816d06b214841cd41b5888a10fc22089f517262e3c19a8a290a6a3de41788f9f0e6a3df43b788ef19ea12741b18d5703520e940c4858b0eb206d44c385a8820304342b8898b020228e422289af1b1d28e67a68ead0706129c7c741018ae2262c0868335020128ce1d58d5084fb09dc13e4a2d8b621cae2b8864c8797082c0b58148820315c483c80050006287c29a8f7912da3f3c7be81a3140e0fe40a3814b0362074424d8ad102d608340c682ef04c604ec0804335888a10fc2208b93171e3d3451485350e321cd41b18365093a0fc418183cb00161d643958334944b0e84526410d944a043250cc3a50e2504364b6843d06460e842d18a19034606a4685853514a21cd43b0836306ce16140864a2b8712293213ec27d05dd28a61c48cf4944b06a46444a1f838205a40ae45bb82da16ea50cc43d06460e8450c873506c60e246444a198dd606240d8815d02da28565fc8009191128461928316941f080c2ee494b86520c5a2a5c54b0b3e160c4a58594940f05742ce859707c2281a506c3a10b3928262f7821102be058c2a7854b064a160c4a5831e940f07dc83747678ece152a4b6c5351ef23f3c7be876f03160624131896c93f308440b049f786320eac69b49f5888a112473549f3888a3cd24eec78906ce276621e83a106452746253831f06420e8421e836720421e224e3c4a70f122706810890c9367074c0ae48bd83120d8c2c581b1117926c61548668935f129c3c482690e863f047be8211031a06c40b049a5864a26861d0831e931b06242c581b10b3e16624c5c2f120f1046e08d8da692df09a44b549658c06253e804878b0bdd168e2b882f320f1046e6d2894f023614d47e785a30f123a0a4b0c29d035d254e20f83f48b4729443b085351f9e1cd4804876b088a258474384a712a5046e4a785351f9e046c3c48d80856f168c0d2858a823729443b08f791efa14d439a86c520121dac222843f089211044b08e87165a129c134836506ce039c0c68387056e046a4b0c43d0ae20bcc83c832106460c941d0836706c6129c1f8894d1d1d257e3ae87c0929f257c4a7896112ca3b4429a8fcf20123e0c1fa8415062e0bfc19290631d9d25964a7895f12c215c429a8fcf0e6a40243b582f320f225bc1bf838307ea10541868ece92c33e8c7cd8f790ede14d47e7873520121e2c3b58f830c3e0fd41fc84150936127c24e896113160d8c4b28603083217bc2f68221043619e43398e3315ca1f041d1875c92cb14d439a90091f063f3c1fc83f5082a1dac3c58f790ede3e8c7cd849b12c2262c1b183a10ae2263471d822112c926367d18f9b1ef23df42d8896b0a6a3f3c4c64999844216c4100898d84c61e024c5c37f07060d7c1868edf126e38c24b0c4150ae20bcc83c896106c60e844b282211c76180c20f89811c620c9418549658ae2080413186490b2a193c2cf858692c30dfc1c1830d1c623b94110890e92bf253c7bc8f7d0a6a1cd4804876b12be25947688961121a0d8c24d83a1075634f43ca87470362098c0c649618a6a3f3c8048f8312c125962b882f320f225944b7c36307420c7c19289810c063b624b2c389196d257e2b8894f1f463e6c7bc8f7d0a6a3f3c8048f8312be25844b2896a8e1f1c5420c85148ddf1bbc38749658a6a1cd41b18fcf07f2126c528876120121e2c131874712de180c2f781fb12ca17224b7c3f90936262c1d5896f1a7d262e1fc849b1dde25be2d8864c92c30fe41af831912c1257e29a8fcf07ea10542b88f791efa1cd4804876b05e641e44af836307420c7c19289810c06330c0d4818b04c625ba4c0c5490b3e16524b7cf790ede3df429a8fcf198606a40c4896d83621e924afc37f07120e0c1868cb8929f)))) (q (q (q (ReplayFast.packedGroup 6 0xd8a11dc9670202046c0dc81b11ef214d47be88650ede401c7e78bbb047621cc5528789195a0c5c657832719552a967bc8865088a10fc2208cad094e0d941b383b1870e0e0c1c08b6f16e60ec2439cf791efa21943b78bbb0a6a1acc8038031154a304418b831910e60e8403887950222291472d83271ca530467bc8f7d10ca1dbc5dd8aa500622b3c52183a100e21e5408885350d6621cc5228e54959f21cc7954aa581b63de4432844508921cf452183a10f2a326239ec449088a1cf46088f2a9423129c7c8423ba0121e2c7b485351f9e401c4b38101023606e40d88a111a460c5c18c83a904760c9c6a1887390e62a9211dc61f1aa22b3c4a9823a942306e42228d2292cf04044b3811a938f271c3c4837f0e820c247c18a10959f087c6a345a185e200c447780710222291464c84450b420c5a522c449159d27d6222831692cf0bc42b881b106ba31c44b383a10b323b64185830909ca0f9c1cd49678a6a127c7e78f7910ca0d8c1bf830d082a27d41fa857105e241e422289671d5927d62b882f120f223bc1fa8a4513e931c60d88c7106120dfc7474c718ae23c724a6c94d18e22acc2b881b11ef23df4432876f1d4a06e46618eaf1a9d3a967bc876f10ca3df45068cc31dc131c6638894c9abf0f8418f4c71836228345598aff037215c45598f791efa21943b78bbb18e2330e1c18a43117a0e840d18599063e15540a34c718ae216741e28c6c95ff168c7bc85351efa21943b787191f9e2eec65c8383198528360b7815c929b31c44a647098e1219ca4a6c1b10ae2168c3b3814d037225347578a0d15fd2536528876120121dac752837f06123b642cc83c51abe25346b047678b4640243b585711e6e1d9c506ca0d14853cde2b88ea506fe0c2478eced90b2d3bbe77f894d1df51d9e7708f570ece3d62638c10118e2046a4eec4a71ef214d44328fcf13b93b661f581f703e6051a638c1b9036231c476c8383148614d41d08719063e0c94181841f0b463abc6954ed983623abc29a8f790e6a3df43b78bbb18d93abe2b883c50b3931c60dc81b10ae231c4752cf791efa21943b78363117a0e840d1831f0b32051c0fb83ea9d1f15c40dc8f791efa21943b78bbb117a31ac0c08fb898e30e241bf830d082a14d48048a511f9e1dac3b083f5087a0c8c1e285a3191a25346384e6b82f2399610581489ac70fa43204d57893e1bac37b896e9987330c65c841f06060fd46a5c325087a0c82565cacb0e6d26864d083668ecf180c3b34d3f8b720bdc80a4649836206321dbc3b70c910a7e3268643053e19a269ec2a50cd1342e12a861899eb0edc1a0831e99df0c8c19083a1064a0d8c2c185488f5b0eac3d6476782ba058c3b34a978316092e37481fe847705540a981b70be217bc240867304962a5a11bc23b05a608da3d6c7ad062931ce1348fa49823098c7dc4bbb8ae206a41c488bc972708847ce4b8f887a0c5a5a5c42b20c52d0e0d8859c965f05940a94b2d884e0c32592c25f0c312c6e1bf830c95670cf418f8f7907422aca58cc33d06112c5619f831f07420d8c1bf8192960f1dd45284b039ef22ace4328ab295ff3b840dc8d4e95ef10ac1864af38b72104a4d2c41f0e7f0fd43a1873f10ca3e1c1b189a5060527064e083f895df15c483c417382e6089c0af4aed840607f2504c60314112bae1b38ae7a0420fda572c57113152b8e44b864695b30d3c8314ad5882a0fda567c22301492b2e348818895830cfc831464986720c7a323c6490a6e191a559c7a306c52aa6111815490e7087c4394aa78446422a552c5351ef23f3c7be876f0f4a098c8134873a0123e747b488729537283418c494992921e4254bc611151f41343de477f8372055239ecea91a9639943a3877f0f290ec61d8873d0eb129e64098a1120c610545204a7590260c5a537ca4306323b7a521c38314990c1e1838534935f418c184848709ca14ca183c7351f9e0d8c1bf89af060d28e61928a33882a418a50cc5ef0a8e054a4c6c1b9031124f64af86728c0f0dfc1af830d082a0fca2e5c32b062d1686192854d935e0c2a24fcfcf0e6a129c486842387ee0ebe1bf841506190cd60d18fdb0b7504060808f791efa14d47e7873520121e2c3b58f830ae2287c2118789140e06c40e881d3031206340d482630a9a263433e86030c0e182419a849f075e3abc2e58d39064e0e0c49e43af83460f2c0a5820d015a0d9424d83af14e20bba24fc98b093e34e219ac571131a180c50381d303a2287c19a85a10b960e0c6f68a391a5526362f7854b0422058c0af45cb9e9e1e1c6a945a1834615c483c8003000a0f2c0a5820d015a0d9424d83af01fe04f43a6433583460d7419a454d9ef23df42b890090f16281c0d8818d0312074c29a87350ed6282433e86030c0e18242a6449f9636069c0d281a3028e058c75285bb04ce0d941b182cf093e12741d2875c8a9b168c0d381a9034a15342d0838306ca0d8c24f849d19ca2a3c6398267143116862d18cee8a9b168c0d381a9034a068c0a381630b760d941b1849f093a0e8418f83250a9a339454785a104ce1c4a2ddc37f0b060c24192854c884715c47d18f9b14a21d847bc876f1efa14d439a8719088a290c2118a3312ce29bc1b28363094e0fc41d08eaf1d520c0c4c68603065e068c2e585bb1821259e22285711f463e6c52887611ef2) (ReplayFast.packedGroup 6 0xe0c1c4830914f92e762b587171ef21a444328b9d08431a140c4842106cd279e1d0859a92fb1d84528492b8a820c9429f86830d0214bc2928ba51a062a1c5bb839505e60cbc5298321125627c41c68a8492572e9430f86830d021604328857f12562e9c2be862313ce227c5a2897d0bc1340e5d283250a5e1494683857f1a060e6c2be4d07974a15942a0861f064a1a0c34085250a3a1c5c7d18a510df21dc43ba9063082a171c5d390bd09822884367830906fe16340d1814b040607fc5b04d03974a15943118651174e42f45d08fa31f922b548314cf384d60632677c56f0d02190c322849b04c6400a523cb49065e291a488c3250d061a0437d85450a82244252dca5b00122a2a661cfc907ed2db617b85b70a792d16292851d07f61302565cbb71eda2db24e1c6830d0216bc2ec841516a23db45a24909a12a0c0a47fc56f11fd16860b185a091ff2b2c1b148ab8c062e9a199c8ff06661b3c45548ff8d0a1a0c34089090d9e188c4df89c30a8623fa484c6811136288c2a189090c4a23f2511c6830d02288431289b6938b1a0c51186cf138932be17082d90505275618a88f293a71a044ca89d50c4a274a3bec77d171123e634282eb05b2075c1e0859480870b8416c80428d431a0c21e905511f1010e02186a1050132b6193869a8bdb180c2f649078b72241a64cc68507721652638c41f1481316620f83f298af02cc09549bb93762a6c4dc4c45a1461d525ddcbbb0be130fe5b08c1f84d63e72608cd4b0a9d2f9625283f897771e3c7d14b9d8d9e062a5b9cfa103f92dbe01b827f03412ca63d786d0964f083c0a44b0988ca17f2582c3a106c12bfe804876b0a9d2bb68008362959f126c559c2630c8d2a960b6815c9537188c48b4a898c062e72543cba317120c9c5bb4759973e2e1c1938bbe8d2f0bac17382e105b22a2c540832720e90b3613588f08273095430d407f82721d643ab86970d7201fc16680ca94f30a9c0d74a73858e04b2012c02504ba0362537c07100d627e60f5808a8c5f06c44fc4181836206043174a0982de28344b3c15f0292093c4a6c2c3046924060a381490346080c54b48bd891a03623d2c1b90f491e060d882110de91d9e0d48f988c5f18bc0b0473d9ef23df40c581a31f463e6c7fb470f83463f6a345c1450b770b74171820e820334fc080454b8442080224ec2f7211110fe2b88fe887470a6c1074267825601c211dc2a103ce0bba0d9c16d028d04064a68101036605fc11d8267074622f450643a39dc23de47be81890346051c0bd843e84cf08ec2b881010366099c7bc8f7d0312368c0b683a3093a290c0058c45140e0eac0e98966893b14d455290071e96281c5b783ab03a6353a1d1d0090f161dac7bc88650b462a9424e8f5900163162133c1b30e7908ee08081b304763de47be81890346051c0b78da2847704040d9826703520e8c6798535200e3de443287ad20121dac0d1814707ce058c0d485711316152c0b68d030b760d8c1d0859903a6358411d8be48a97068c0a381631df63bfc301854a87473de4528876120121e2c3b588650346051c0d485a30ece07a41d18d031a0e12765048603087a33ba1d4ca89150e0bba1d1ceef1201099e0d9868a8477180c195854e842f180c2a7410183661e9411d81b302020994222830f1ef214d47d18f7d200e3f3c7cd8189031a068c0d281a7028e05bc0bd8a6f07520e8c13184450296080c3c08217182a002c767421787ea099c0fe821707f212743748b29164e1c3c77247818ae216c43c0414f843e053a2e6c41f0b99291610f81fc934b180c2e4423b847625360d987a487cf3b640fb830907ce41ba480cf7d10ca06241b181a30742052c18f8257067e05f23d2c9010e7b420c0a3423b82fe04043d2823b0e7a22f60b78149028e0a8483b481983523dba39ecd9f0b460ec439e8a4307420c8c18f843d068a002c4d28c1e8e7b3de47be88650ede2eec65c423b8ae2262c39e816f0476057a3d2ca0d0e7a2bfc6cf473d9566367a374c41f1b510ec61c48383197108ee0a48147049e0a84107411b8292051c10181a303fa1ba40c441018202046a0d9c23b03660ec2303c49301a90ec60d883b08b43080c0a4454d843e31cc13486f111e23da40d18fdb02a50ec61d88f791efa21943b78bbb19be127e7d18f9b20123da4220c21f036f054c0b181b6887f002c60d43b1941a3de47be88650ede2eec65f43879ef214d443290070f590e060bd814884cb111453c41b795da05220d9c1b30a6a401c222857103622a6a0d9c94d047606cc7bc8f7d10ca1dbc5dd85351f9e06c40db826507020e1c65684a70f120d9421f844107610e1e5218367094e3aa21c0c5350d66348c018838107421e540388111148a35c21c0cf7910ca290c56780db0e7909965068d9e836f06c450681b91b3d06ce29a8fcf200e3de43b788651efa15c40d882f10366111440c83a10c0e166445e81a3028e15542a641b38a6a127c2b8898b1ef23df4432876f17763e8c7cd8fcf0d66401c0d88a0d1b3e06dc0dc81b30b422c245828e9f14e6087c7ce81fd04c6060413282050f4a22f4167843f08820e1c1c0875c8b430bc469185a111de0e841b1837f061a10541fa84491ae108ee4a6823b1ef23df4432876f1776321a5b7ca43187e0cac18a4aa59eae002c62b49679a9e002c5f248738756)) (q (ReplayFast.packedGroup 6 0xb8416c811902123e8c5288fc90eea161c2c4837f0612065c09a81a9015a14fc192837f06121a143408a1d150e2ddc17d8a05064210f41fd80e91741042603d8119064a14fc084837f0b0a0c240cb8135065a0f541e88b771f463f24190843d01d210fc5d043d5950e0f4638b85350d221cd4210432d8d0214e429d8768826b01ec0cb853f0eee0bcc09a419797560e0c5c34135832e0e0c5a490330b6216d409a8b82832f2d3481985b10b6a2e9c09ac60313c504662b3856917562d3403c888905e62ccc81987230b6203aa084cf8f00f62eac2a083250a5e1494084839520c6105408c8ba7217a3e8c6618ba08233105434185bd0c0617045d485b50bee10f408c8ba11f960fca08cc68505ce0b841fd820f12b5042603d8bab0a820c9429f86850d061a044f28fa306123f245438b77064210f40748ba10b7203241fd85d901d722ac5d440e98d061a041f98c59082a3fec5d3407b864a1a1434186810a5e149428e861f00f601941968565026a188c32880e901d604241ca89e5098204647c790bb174d0466342852f0a4a0e5428e89e5098201943418401168a17dc4ef85e51f1e2ea2084d063023204247d18fc9082a0be485e8197087a0fcc7c78ba0832f019434286831416179423b83f70e75046630f85250a3a130485e81099f1e2e9a075c6850d0614bc292839b13d503a619681350ca201ec03286230c4a187c19286850d060dfc2c280e9143626f449c83090a4a147426086830d0a1f6417082d901d614f40cb828281d71a1434184010b660f5c50140e9826a0cb42c2807b00ca188c30f86850a4a147417082d901d2036c263889b12660a1c0c7906681d30c9403d837f026a0cb4184856500ca03a427c80eb00ca2a6c5bb40eb865a14fc192807b06fe04d4184806501d219ac4f186510d061a04295852507062a1c5d380c90b5e1ffa074c32d064a0dfc09a83090212046424083d10ca619dc3aa80e9202203aa08cca2f070628c2084c6bd161d03ae292861f0a3a0c9403d832d00ca04d431186530caa03ac26086510a7e1a0c340810907062a1c5d385b30bb22d1419041098a4a147426080650d0a1a0c3408b7717060e242d985d902122d142fb888f0bca278a075c37f0d0a22441848109071a0e245bb40e9865a04d432984810cee0f4438886cd0eba0dfc328807b00ca188c30f83250d0a14ac292851d07aa03ac260889b061203a44f188e50cda179408c8a0b012a11aa075c2f70122128c075800689470dfc19681350ca201ec03286230c4a187c19286850d061a0444d830913c617944d68407168a17644d483d785f62e0a1eac79d0f8201942f1860d059219d209ac32d0aca01ec032861f064a1a1434186810cee149428e8a2709020f5c2608a1d0d9e13c44688a51137e036c3ba85870b120dfc1e884cf06120f542f18135113203a425188ec826b04d414b804b1531128e33b813305761eda1eac6850d02149430f851d0982287426788d101b601942788683144e19dc29589e30cda179c2f28985142611ac04a80b1017220ec476813702320f5428a43d78d021a0c342807b144e1f6c192832d0aca14fc1eb84a30a7a16cc52887750b0e0dfc18489e30c062e9c1c18b82894714dc2ba86810d0a01ec30f82e105b2128c14189be89471a04342807b0fb614f430f853f065a0c943418a2707ae1594292851d05b21b3c5288a1d0eea131c2c3858906fe068c2518321063e2d1422e83c50b2617640978633122a13bc476804f1029128e19286fb093a1a043418685144e019429782eb05b2416c04381d7102a055c02389850bce2a4a1ebc6810d0a159430f83250d0603242db85f707ae26fc3678a51143a1dd45a2858720c62a1c1c4869687af032403c8cae865b01ec19286850d022e942b5832d0df6058c1eb8a1d0d9e26fc30f82e105b2171c14143d78d021a0c342807b065a289c032861f0a4a147426083d71786180c2f28bc1142616cc5a285d887af149428e84c1064a1a0c06485b7173217dc1938b4520c62e02196cba50ad601ec03286250c46077c5aa832d0a8e171a196c079174a15ac30f86850d06149428e82e705b2286c4de87170982227c26380f50df203245e18b670a962bd4444845d0466030a0efc6250ad61a1454d871707421a44324407b92560c942a2807b0fbe27145aa8a350ad60f5c33b85350e6a2ecc1bf84d9173a077c2d387831a062e641848b81065a1d7425189a09a070c941938d02976715ac511c5350e6a1c5c3488d06938b15042c086510afe271431286231766187c17082d90506187c341852f0a4a14744ce8a23072a42f426049c58c3e14bc292851d05c20b642be8395176642f414184c113892ece5ce8b568fbf1f7c2bf856b14fb15d45128fea8fbf15ac2e3d067111206c48058b3a80f724ac2b585410a8a187c19286830d0214bc292851d0fbe29f40d1807b0b0627c41ca9063082a353c2608a21094a1c5c7d18f790d221dc44328d070b8e2d445d985750a7a17440a54d4f882a14bc29286810d0627c41ca856b217a1c5c5288f790ec21a4443285c71a0e2d5c83388890362402c59e4d078ad61a141b1890d07421b3c324c6490b3501ee2a0892b064a1a0c340807a9a070c245c04a7d8d061a0453e807b80f627c45468309070a2e0203dc52f00f529f62b58a7d160f2c1c2c64a7d86fe) (ReplayFast.packedGroup 6 0xd4403c82eb05c22e0c1c18421035e2492188cad300e601e4030853f0d0a1a0c340852f0a56149418883d7099e0e545a483510706272c4e689250a86240c0a185db0b661202267c8f300f21a0c34090bd16a2120426c85d90ebe27ca1ebc3110a7e1a0c340852f0a5614741eb8351217a12042ec830509b2119c3af84cf0b02160c4f044d980f2270a267c6850d061a042fb875f142616144ef448180f214ac292851d05c20b642d785b108ce1d7c5ad84c105061ce21ebc31100e601e4030852f0a4a0fcc2978525072a2d241c184208623018429f86850d0214bc295852506220f5c85e839506a2108423bc5830b0a275a210c6850d02272c2c089ce87af1a0c340806100e60c441eb85d9082a159c21085f7087a204c23b8f6d062e2e3223bc31716bd1086039831107ae1a0c34085d907ae10542b380790d0a149428e82e105b210841d0859b1fd606c42b884c105063de429a8f7d10ca3f3c0c684770d9e341c2c1889a88ef2edc47583f488431a14210857107aa33ba210c51d0a56119c2b380790d0a1a0417082d905063de452688650b0616141b38a13137e1b3c47543d78ace1a14340852b0a3a14dc2d785b10b66119c7bc8f7d10ca16542cb83a1036229341b3818d0b06161436788eb14250c4603985670d0a0c4429b8f791efa06241eac1b10b2d0c46039831105ee42f429e85671ef23df40c481b10ace1a142b88b9d0b36065c51243118d061a042ec841500e6159c03086851ef240245ce8f7d10ca3e0c0c4818b084206c4131849b0b36191c1d08b9f149a0c4c0cb83d511d502b60a1890280e7018403c8b4d174a15a403983a1015a2ea48048fa30ed61dc47f5857117560c445d386510c0617242d0854e865b058c0a4431180c22e240568ba9174a01e45a6856920123e0c3b5807307420c44342859b07ae3fac2b88bab036214d438c8f791efa1a0c34085250a3a176420a832d004215fc2c083030afa061c5bb830504c61b3c85e84c113a50cb60d88ba917120cb403c8b4d174a15a45c486830d0214bc2928317031a06243be86250b0642f41ca89f087af01942a4832d8bca0c5a188c685062102b603983a11712018434280ad060e0c4629b8594860f1a0c5c785f6815b01e45a68ba50ad2204a039c06100e501ee2f2831080e701e45a68ba50ad21a6c5c440618d0a14bc28e832500e601ec03c80ad0ae2165c2ca81b107420f1c4f78061060e2e945c48b4d166615a419585e914a50c1e29f86830a56147417382d9065a16e42da830708ce25e411986e112fd0cb667790230eed0c1e2b380790a56147417582e705c20b642dc85b520120cb42338f690ebe2c8c5ac8b210dda053a056c47700f701ec57083250d0a15c42cb8481064210f47f583a103620f5c05684cf169a2d442b38f79060e290c4328b1516910c1e1928307148d133e2b4832d02122e82240c0eb0b6a0f5c05682f300e60c9417382d9111208cc24087af1022010457d8b371666159c4e844818d0a1a0c340852f0a4a26244c1857f073625d21ebc5b901d70bcc80a40ad864a2e94056831f074222245aa80eb066306c4196c56f0d021c5c29a86910e6a06345678366823308844a741098d021c5c7d186911f92063456783f881d72e94056832511122d542b78321087a1a040b0821116ce03ac5d88f9d1f46098c7e48ae281d70b9c16c80c908ba08d2056c2f300e60c94341868105ce0b6459d8041015640cc2bc872304fe00dc2d885b916de2d9c5e186e10466191c0cf8bc1176206c47f989890f56126c0a781430dae25447e785c507ed02ae342857101d61652039c07b064a0cb4179807301562f1c08483d6815701cc196854100ca02b4278807b064a14fc33b82eb05ce046405583d7146e2d04240817d14ca2444268833089032eac2408a25063d0f5e075831e815701ec08c8073065a0bcc056849b0a8201941eb807b023201cc19680ad0a7e0c9417582e717562d0429a873501560c7c0be83a106c612061bf8193032d02ae5288775146e0bcc2a0806509e20c9433b891109a20cc45328321005a051c05581a3020e162a055c52b05ce00dc00380ab01a90cc638b8ff50902151c198875d2016054c3e082b9099d0f5e34090330c8e16c42da826304fe0f5c0208b3e82132f1c084903281d71a1417582d9078a15c40eb859680e72224039832d064a0c7c1d082f3015a126c03d84ef0362164c29e8587023213645d585a30b6a03aa2c3c109178d13662a080650d02136432385a30b6a098c1eb8f7f16b1136619284d889df0cb40398325063e0e8403d86850b2e158c2b88bab09b329941978a4d0f462e1a267c5e70ce1128e2da846a80e70c94196832101d205b4039815e865b02b424d8681065a11dc17dc5b505f511de29f807b064a14bc292875907e70e6c18443d5a17a2b2a196c54100ca01ec192853f065a2f1c3ac8bcd0232418c30185e5082a3e8c5e58fc9217a0fd45db432d815a126c2a0806500f61a14340864704c60cb429b853b0b62042408c83d507ae2ea47ff859506fe28921ebc6030bce3e745b443d595122e6a196c681015a126c17dc5710c8503a60b6802c815b01ec0568ba5178e04240748079026b0bcc81940e9864a2d542b780e90a6a1cd44d041098b6216d45e08603178503a603c8b9916aa3e5c68140ad8a8201ec19282eb05ce))) (q (q (ReplayFast.packedGroup 6 0xfcc175808b02fe0b840d78313021e0772189c17f05c214bc292839b0d9e187c16c862305061a14340880b137e011c1898a8c87e705fc17086cf0936187c16c82830d8d0e5e055856b0902288a166cbb107062dea083c0ab059a1204083861f00e602ac2b582cd1ef221941b383a106462d1458d4107815615ac0838f8e85db02ac0398f790a6a21947e7836703bf0e847ec8322820f02ac240817f00e602ac297852505d60b84166837f032606bc04582ed04c6041c08781df03b9041e2b5810685db0bac2978073059a0dfc0c9808b02fe0b840d786810a4a226c08781dd09de077a166c6a50155077e05590850ad63de40ef900d0c71041e7bc900d1efa062c2c2863880e702ac03c8073020e2d4c2b78f8d0d0a0b340d8807300f2041c5a9859b074202ac2b785a706c50b360398107015601e45a9856f1ee202ac0398079020e2d4c2b782ed177e0fcc0c64107859a1a14341855b02c60e5c0d88107074216542b1900a8a7309bc0c643978d0a279c083c10701560bb429c83970d0a1a0c2ac83250a7615bc5cf83150e3e21943548362820f02ac16682ed0a720e5c34286830ab20c9429d85250a3a131c083871f0ade01e447b86810b2609bc25589ba8b270c54585410781560bb429c83970d0a1a0c2ac83250a7615bc4328363020e0d9a29dc07911e62d545ad8afd062a159c255876c8a730b340a680790d0a14bc28e82eb05b20f1c0eb859a85db0bb4297851d078e3fb2176c2cd008201cc03c839716a60b340208397006201cc055868105da169c003849d0a7214ec5d786a10c86126c4e042ed815615bc0398bb9059a01040a6808d05da04045de4397859a053434286830a5e14ac2ad855902f6058c192835305e223bc24e82ed0fde1ebc1e98ac6859b0bac17382e105b240bc346839700e62ce42c982cc8b4f2ee4055838915150b36039852f0a3a0f1c4f78571177e02ac03c8b530ade074c16643f384d62d92166c161042201e45a982cd16c90e5e03983971672164c2d383f300e62ee403c80ab0a5e149417582e1072a2dfc1c181af124d169e0398b9501561a141d5859b03a62a821f9c07905d60b841f981af03650fce297852b0a4a0d641f9459380e6068c0d98a5a872f1a3434186850db10cce3418836860f1a440c540ab8d0a0c1c2cb8571175602ac0b08211174a22245a68569187d0c1e0558889169a06c45d285690e2e1a440c481a91509035e2da80ea81570c1c2c980d7078a3fac2b181b116660e5c5d480ab0dce2a9c57840ab860e164c06b81cd01562eac1e28feb0ac60c8c17981b116661a14341852b0a4a1474260846b2016058c2ad8ba3066623bc47b4397860e164c06b83c51fd614dc2b181b116661a0c3cd85f8860f164c0d880d716661a1434185250a3a2e240398ba30ab615647fe8163064a0e840a88feb0dae14dc2b89007062e0c1c21e83970efa2bc404784130ec6131c01888848b272e9434286830b2601e45c48073169a2e8c2b48559064a166c1d0869a8b27035c34290b2872f10f4223844b17420e5c5d440d796662e9454f80d7169a15a42c98bab16c2169613588f48b2715c406b82eb05b2075c342859681af2ccc341868105ce0b6403c82f316c2035c5d5903300821c8c2bc85b10b7209fc5b78ba904662e9c5d086470362087c24d81550b4a1b5c36a8fcf1f360fe41fb81fd0bca3ec206bcb6100f22ccc06b80c91752087c2c940d78b4e1a142ba80d70b2d1706232823281af01e45b08095166606c42e082110d1e01e41368b0f01ae00dc82e45c18a4a187c28e84c10b822ea410f880c8b831a0c58445a796c22ccc578821d0b272e942b286850aea205c2cb45879372037444a45498ca220fc31c454784d61bd22a1c26b1efd1506340857d13d2189436344ef8b061aaa26cc6850d021a72267c1a911fd120617582e705c20b64240838920ea0e0c240cb81070a2a3223bc03303390f5e25383f687ab105448443d18c3e1a0417582e105b20dec01c803b050e06bc35586cf0d6d0d7e01d819e866300ec0d043138b0616044cf43118ace29320cbc6850d0215c407586470b2e16d413181b1031a2d62056c3ab0d3501ce188819715a601cc03c80610d0a14bc292839b015a0e8419888f315020c4c1c481a90ae20f5447f43318ace2bb4342838914ee0d7c54a85710662165a1afc38914ee159c1af40ad8ace01e4342859b0b2a06c42b880ad07121aa453b835fa0122e743b58334815b159c03c853f0a5e14ac056835906be29dc54a8f791f1e3df4367818c86bf159c1af865110322d6a1afc2eb05c206bc34286830d020b9c16c89f1125a27b42a181a90366402c590431380f20bac17081af0d0223cc5408b9f03520e24328892c862301cc569856706220c4c039831115a60e24548431380f22d5c3428f79149a3df443283a11a0e16542b88bca832f01cc56985670622018429f86830a5e14ac292839506a20c4c21e819717060e0c2be89cd0bca2f24512905e832f14bc29283950a5614fc1a88079015a0e0c1af8b490ace1a047bc83d11efa126c0c582630d9e191c0cb431380c22b4c2978525072a14ac29f8351062201cc03c83d7015a0e0c5ba8b4906260d7e342868108ed0c4e2b3900907a23e0c1af8312815b1a1434186811396273c4e684210b82150c49280ad12ad0f5e295852f0a7e) (ReplayFast.packedGroup 6 0x26fc31189b506d2266c2c2818705d61a34166877685d7010408085371fd60e8464c89d485cf040429b86850b2e06c402782e700c10a1e0808537009e1a142cb81b100c20a1c173c7b916a90a1e02081010a6e013c342859711f21a3464c852f0a560a1c0d1858305ce0d444858421036623ea173c041020214dc02786850b2e23e43468feb19320bd4297852b0a4a06cc0a583590612418c1b585d1000e101421a4287809e1a0417582e105b20a1c0d7828312410a1e14380610aca01040808537009e1a142cb88f90d1a06c47f583c1193214bc29582e105b2188c2bf82cd06a20a0c7bc82e71efa182c0c3877713290b9e295852f0082040429b804f0d0a165c47c868d19320d4434182e105b20a0c4c786dd13390b3602081010a6e013c342859711f21a3464c80610a5e14ac29282cd06120c341e88359080205b40a485d108690b3602081010a6e3fac1e08c99009e018434082eb05c20b6430581af05061aaa143c04f05d60b8416c80210b0206bc14189228473126c48241dd8b0e23a20ccc0df1105040602080d785ea405a055c70f030d01e64a089430c4624fa039c3070ef101865e3804f16b615a438b869100821a1454a81a9031206c482c404f808215ec64c807880830b34039804115a602ac2b38fed01ae0e8451580ab15a6159c53b810115250106020807305e61a04292851d0112001c01b8060808301040278aae808302340cc804111122ada0ccc6810a4a147417082d9011e0234176419789fa0aec83d40eb90a6025c40f40898b7240ca027c239012a01cc17980ab0a5e14ac292851d05ce0b641cd804f059a40cc2d885b90b6a11ac11a88890f5e035421a830d090220a445c809912e1013e849804f03ba08e4044889f195e03ec143408985d60b840d782e701d616c404440eb81d601ca064c091097a03e2027d0930472013c0cc83030192126c07d826301562b4c2b380730d0a0bac17382e105b20f547f685710b2e0e840d883630e661cdc7cd8691032e06342a58b22819301cc11c9093009e0c0c17582e1033206bc2978525073602ac5698567019212f41ea83650e663f2406b80eb072e16c41fb83f9082a11241868fbc87ab2b4c03980ab071229dc1d480d715250ea62b3810086070664181439781562b4c2b38bb502022d420ccc07305e61a04292851d006e40cc2dc80618986191c0cc9066809f14bc292839b15a6018405586850d0214740278b1f098e1aa414380331556044c42688d911b62374070858111820654453428780c22a5405586a90a4a14742638b1f0a5e0e6c56982eb05c20b640d78b5b050e03240d4831301c62472189c84311520384452430380e61a04292851d05c20b6407585b905db0a042618646809f2b4c03080ab0a5e149417582e1006e00c45ad81af0736021c3548a95155606a445387fd00a2013c47f4239812a147416c812b025e00c403982f304720b360308ae0855711245204239800e1a0407780ed0c8d077682e8072820f12940ef40c98d0a1a040648929126a15fc49940c983461a143408f7309b10186083807300c21a143418559068a1a340ee80c9055608e4328800b14bd08e6297852500e6018432f839501560e0c2be85e30d0a1a0c2ac8325068a15ac34082e705b227c42f385e50a6a25dc4f087190472002c181845d14be107c52b42ab8d061a14030855b02c61564039865f015615ac3408b8316561944010900920163da40d881530b3617ac2f382ec8193077403081070a5e1494039865f072a1a14341855b0c3e02ac340852b0a3a0aac5c28b8301921944260843116f612944f48a1d144228042c185c3126a050c4ae42ab8156041c0ee8383001614bc292807300c2197c1ca86850d0615641a2861f01561a0428e8a6114be032432884c114ae12944f441dd820e01cc030868d1ece418429785250cbe0e5434286830ab20d14173855b0c3e0bcc05586810a560b8416c81dd0b661d1429e85d901b2050c2ba82830556227c5a280bf0f5e12044b989770b022462155cf6720c20aac59441dd80e601843468f6720c214bc292865f072a187c05586810a3a13040ee84a5059a2ed42be874b0c4625da0eec07300c21a347b390610a5e149432f8395015607742a086d10706278c595821f16b90776297852500e6018432f83950c3e02ac17082d90506419c0c7848109b1041e03080730cbe1a143418559068a20b452e4061815615ac039810703ba03240308b551112419c59d81b120121b847bb406180e607740648ad100c20fbc055856b0d061a0418983970e762f241c185b307aa17621cbc313020e07745688061015615ac341868107522d5c85e85b30bb20e5c5a443a980e60bcc44490670aea06c429e85b3167a1c9c5b44397882a0d861c189088627041c03981dd01922b4403080ab0ad619441898b590c0640247d1876b0ee2153c2d089a4862719440ee8ad1015615ac0308073019202ac34282e705b222248338575036216541d0823306262cfc526900b06fe278c0b2819314c10c4e01086830d02180c4c489db0bd60bb618d8a1683bf3de44328fa31f92077c1b041dd815615ac0ee82ed0ad60bac17382e105b22ec47d983a883bb041c055856b05d60b9c17082d9094a2d445d883a9071229f2083c0ab020e1b3c2b583971ef23df40c581070a5e14941cd80730326)) (q (ReplayFast.packedGroup 6 0x4f443e852705be187c33389b909b60a6409d88c909fa0aec09f88310282202433c81310a620ba423982cf0e2a1f0c3cf86750bc61d7c4da906f0a7e01ec4db8551132a0f64241871280f704f443e852705be187c33389b909b6188409d88c909fa04fc4188141101219e409885e5090a26ac3ae861107b20f3c328899500f6268c18d8b968ebf04c438a8785027e20c40a088090a5a0b941ed84710e2614fc242861b136d11ce09d88c909fa0aec09f88310282202433c852d05ca04c4124823f049a091447e8963136e255431289b507b61d7c30d873b0bc617cc4d38675135611cc4af475f8a7e155c2d489950f06120c3ae46258a620ba42a9906e83bb04ec09e86310c4a07723acc13b027a188c0ccc199119d1d3e5868a7107122c5a32fc7270cbd1d361938a748e9709643a3c49301b102e605c87458a0e04aa1cec57b07391cee12d85d70c3907c60f8808a8e7310b421780608e3315d438c472786420f7c191472389be0e6a38fc1a907121b4a1bac33f0641072626f906307ca17e20dec1c9037a013a14fc577053d0dce1b9836906ea17aa38cc1cd03410c1e1ee85b9050e16e4579830708211c3e21290628df715cc1be46f587ee403c31c46ed8b6240ca370c33d0ab91706172813b05ae04fc05d85c101791b7609d813f011a08bc05d46d9828204ec1dd806a8dab194458346d3921a15bc7c946d18d721c32367c2990cb51b361978327149d1b1e129815e8d7b095c127815e89c700c408e8747011a03dc271810e8d6f0d1418f46ab804e00b41f686408d531fdc04b87e48d4b00b4013848907da0182238c1e507b616a2236c4710a3211b2350c2f105e614c42968350872b0bc417a84e907291a7612881e902ae05f234bc4a907ed1a4e247848706411a3601a83bb06f10c2e179831b0bea0c24272830a87d70fac6af906e86b70c7c191848906b51a162b983c106f11a0e11581608d03111c1fa467782da06cc5528a1f0292074407480208cdb05b45068149036619ae0af82c3049e0082074c0e904b20522074c02709ee03a232fc35b0641195627086668c9306ac3244653833e06840d681ab0386013a0c8c16f028e06445064649835a05bc0c7815b057a0524127804e8c670f842c8819d035641ba314c49509220c2a306c57b05860af4198460b8c8e19342d886688b0700ec2bd857d0296051c0cf829b0b0517f601d857b0bd60e720f6c5950b3a07b483745f989fe01842448487061517d608085050616121c03045eb861a0dec184848f0a0213741ef80608bd315ec1ce89050ba30c7c191849989fe12622e3c50714e5170e2528aea8b5b311432d45a7894a0fda2c9c17b028e00ac67a83c50c8116162ba819c8b0715ec1af819d057e07a402744eb89d6043a2bec14b04ae051a2adc177028d153e0bb81488a8305b4297453b83a60582299cf3506523cb2297c14705420522295c465017d0e7601d837887330e742918398891717e42ff848b0c3905c60b88158872f180c1cb854e804b125c0124481806607142ba84810d251496154804e8a3b068414e819c89df15d40cf44d98aea167224cc489021111de0ae8477034112060ae8477833a0af4128840488630b1405c8507025d1086284859c86bf15ec1af440583de0a7402743f3828204fc0b6802687ab050409d81c500d10f4614180f6872f401c3b94333838e0582183c4870a0a0182181c56d183d0bbe25c837a81eb0b0428180f502550216045808503d611da176c48b0c350bae12f874e85cf15a40c442618552199a025c49904c20362023c047008a012c3fd404790c6011c3f542e1893212342fe42d98912125c05f42cd8cce15c483c86688517119419142898696157a143c4df09ca104211dc69f0d5e01644ec80a48043008411d427d80421d320f1c021135d061e010827c821300842fa41018042078a053c0210b59019601088ae80c30084299404f80420bba021c26b04de3612020c28905a20a2a010c0211fda0e8428e80410aee241c295804f008632642338065020216c434080a717322d9c4bc8bc106323f94390849b15660182053c04f157a15a40278065008200842bb80431ef23df4342859703623fb41d08c99157a1a040c682630c8e126c0538b5f1fce2daa053c04100421a042bb86850b2e06c4027806500863de47be8abd031a098c32384bf193209a40848b1d088a2c2a032c021009e01042bb8907157a1a143408bb116c615a47bc8f7d0b2e06c40c6826304d2191c25f8b1280c31a0c3408f9b1f9207fc1fa85c30da500860208061020214dc0278c991fd60e8403286cf050e23cc0108b590b6e2d447f2804f050e04040108b590b6e2d4429b8041193223cc342859711f210f4223833315d1008602081010a6e3fac0278287193223cc03080650d9e0e842f1802116a21d7c7f24021820214dc0208c99050e23cc7f5804f030e018403286290d9e0e8434186810b662d5c0538651201212ec0108f831442179418c4287809e010408085370d0a165c47c868d00ca018413586290082040429b804f0d0a165c47c81b11fd60e8464c8b6516be40247bc8f831efa0c540c4832b034606cc524418780c20194027908516a9019603082e70aca013c17082d920123de47c18f7d050601841738565050e019402081010a6e013c342859711f206c47f58c990d02) (ReplayFast.packedGroup 6 0xae40ed82990e1101fe02e831b008a11cc2428131027604f403d884909a6037415884f10a2a09340a087f300221afc065404581ba04ec03d805d027a0454022807f00fb13c41584045827601ec09e884900ba0c6c29682e508fe11e424188c5118e22fc15881030aa6011403e861b0c3a1cec2f985d3116622dc0cc8295048a0ad4316407d8206154c09d88cb022a05043f9853f0aae228400c808100fa1e0c2d44045827605043f9813d109214c4293804509422302081c53105d2040a08ac13b02821fcc29882e907b60f6446588bf02071544837407f80ba04ec09e807b1092134c0a087f3063604c429882e90eba14543d986df0d7e01fc465906f0c4a154445088bf04921d7a03fc05d027604f403d884909a605043f9831b00f214b417282df0a62149c2cf81e500fe16f4334861d033214fc1e4857f0b0223041898103118a045445982450ebe128445f41158a62149c1cf8143060a1572081c13b02821fcc2e288b30286228400c824902cd01fe09d81410fe604f442482df0a4e1b3c46786690baa22cc122876880f7050409e805d01be1fa403f887f07b6079409d82b10cf201ec279831b00f214b4172813105be149c33987bf0f82261c2d4853f020a199c0cc84d10eba121423981030c39041616f85270ae2182a081c5bd0f76428c3e08131027a134432d875d052a11fc43685d710f501fe09d813d056219e403d814100ba037c3f487c709e60c6c03c853105d204fc837853f018e19cc0cc86470f7a1f043e184d1178a413403f84730c4a15442f2885e80ff050409e87e90262093424286110eba19641e7871510f2076c2c8886880f704f409d82ba80bb04ec09e807b11920aec09e807b10fa04ec46487cf00ba26d406385870532136c09f883100fe26dc242824d01ba0504404807902620ac427e86730f821f0c3ae8715079e076c4d18591127d031e16f85270599017609f807b106201fc4db8485049a037409e887d0282202409d88c9026207941ed82c900ba0a4c14b810312aa247c8568019028623f202ec11507b6079438982cf020a01f484d805d0226031a08ac1e5022e0454167909b018d01fe06e807b027e20c409e887d0282202409d88c900f214b4172813105be149c147807f0492091447e89550c4a26d415883db09fa08fc334861905d6161c2f1899509b6120c0cb423f827e20c409e887d0276232409885bd0bae17544d3858709ae11fc2d640dd827604f433c82b080ff01ec164828f00fe04fc418813d10fa0504404813b119201e429682e502620b3c832870d2136428c36d823f11fa006432e89a701ba187429f8166847f01ec164828f00fe050440480790c4a08fc1ed89b4859304ec464813d05770aec158428f827a01ec43e813b11920b7c2938293053225542768586847f04fc418813d10fa0504404813b119214b409882cf20ca426c851823f132a0bac06e89a709ae11fc3378712847f426c241875e81bb16f42e9858709b6196a03fc141101207840f288fd0c4a26d203dc079028204ec098813d00f6135406e828f0ff201fc28685130a2211fc241848511c2235c473823f05620b24238871503c20794451876311c911c6296813b0492091445188b50bae0baa164c52d05ca04ec3e187b50ce2178c30c85bd0ba61b4211fc13b027a163a03fc13b09aa037409e807f11460ac403d8249028204ec06e87f9051e04c433c82af0cad01fe09d84d501ba05043fc807b00f204c409e82df0a4e1d6427c82c9047e093412288bb11ce22d431288e507b60ac423885e30be6238c27a86710f821d7403f84ed8baa19a2238c13b01ba05043fc828f0a5a0b94276861b1a1601fc474853f0b7a196c3d8898708e113e609d813d09f2163e15782b089f3135406e8759028204ec3fc8079026204f416f85270d72076c0f288b111ca163c3b1859111ae237c158860b07b213e4333867300fe257a368c65b11d11ae609884d501ba1d64147870d0d7201ec36880ca8ed3004406547638a620ba42aa906e8ebf006c0654759827619fc33e88e50c4a239a368c4d50276037403d814100221fe232bc01903c21b4406544d5827a135444a852705be199c516866889ab04ec09e8855055a01ec327829109aa224c12684850c8e195a337c115018d195e33d813d02821fb409d885500f204c429882e9178a0ac427e86570a7e41bc44881e50e11195e09d813d10aa13f433d81410fda04c4337889103ca0f6c38a87130f3e195c308466f827604f442a84fd0cf605043f681310ce61ef43e087c3209a1c5430881db0cae21ac3ae8591079e222a26ac2910cf6193c09d813d10aa0ab40a087ed00f601e429682e5026214c4174864705621d64837861b0c3a22442f185bd03ca19bc3dd87c321461c5432d824509aa21bc2eb888c8eb301e409e81410fda1d64531801b0032221c2ab88608eb3050409f86210aae009a310c141027e00a22f2c02f0032298a2a9c14102761fcc0f288ca88e704ec09e88cd01be22020ccc13b027a066218dc13b027a04fc40e80df104507762ba82ca80ff037426d88e880f704ec09e813f104e037441040798a4e0b7c30f8667028204ec09e853105d204fc158867903ba1d644648809137221f441884fd09b601ec0f281e103b626d447e807920de154c2aa8591136e26544d1848500360f64028807e80f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166a3a2c1470a5e41dc0ae40b5816a1d123e5c21d16e616840a947bb8bbe176412d82ec83031c5c34881808f6b1ed406387bb0516142453944398ae610e23e3cf7d0df225ba3bbc1490eee057a3e2c26d1f711f0e714821d1d211efe32787be8f8315dc7f447bf8406177a3ddc28b0f6a019c06347b988ca21d211ec0e5047a07fa3dbcf21011e39223dac22f08ca1ed41ea471d8342098c10040b5878a073443a80b50e391ed60af802501811ece1118dd08f0b0fcc51e47458f0a1d123d8c45b10e908ee0af815d042208ea2dfc5bf04011ebe7e1877e8f5711843d1c3c306450dee25f837a8f4315a478747838ace1e0a3cfc00d18c91e760068c828e7f129c41e423b836208ea396c73f087a0c84191832507421cb23cdc4a703bd1e1603d81cd078a03b438e47838ad236d23c0c44904422524487477d8c06112408c4779a07e0fda3bbc21104062dca1adc001077210e429883f306b51dce00083b908720de42938531073d02e6000887503a614ec1e280b900e106360dc868e830309a42a9818103191dc61368f1a8e8b00041e2807b10ea073403882c10e8913e600083c109f103d607a871c8edb04bc07d445388a60c823b4c56707061b523b3ce5f011e3d123b1ce57011e3cea12ac2550c3919ce3398091011e38823afcdc9011e35b23aec3ab0eda1e1a3acc27b03411d5e6b5808f1b6d1d4e6b7808f1bb11cee6b4808f1b451ca66b5808d1b0517462e88d688e3339340478f228e2b036c04947119b4602446c0451381b6144a11ec23d0d911c366c780911bfd1c1e6f9808f1ae51bd619380d48dbf38040478d788cef19dc048808f1c4919be36d866f011e359a36dc0db012219ba36ccd8b011a35ca36ac4a70f421b52164c3ab05911b5620f83d68da3003463c46cf801a33f235fc00d19091ae62b28dfc86633fd437c83308d37098c03d4689801a31fa33fc00d190d19ee0d490248cef39d40468eb28ce739640468ea08cdf35d40468d8c8cdb321c0478c7682571424095465d883e1a0232dcea3011a397232cc0d5153a1a0232bc5690ecd0436223841f021a0352316c00d1b6118a663b800d1add1846645800d1bb9182e648800d1bc517e6254826d0a9315942a445f5804e13dc01645eb843a179636b86f70661174e0f9906e8ba302346c045cd98ee023463c433180020cc22dfc0e70d8a1bda2d6c4bf06f916a6383879c8b2715947d345919e323aac1348f308b1f159429a458782c209440ae44f989f20df22c0c16d136515fe32885cc8abb35b40468d848aa709a40c5455182be1e040ae45159af602346c94513812a40ea288c7250e920f6a287cd91011a35e2286cd77011a363a27ecf8313e913e603d81cd01ea01c2279d00709b513b6195869a820b041401544db888e0c6226cc41f1bd91356163812a81ab111c18b40d181a2035424b802a89a7013c839852d08d1134622e832083830df41bc84ff09be13120adc1c102b5132e7df83f489931a240ff44a1857a013a241c16112da057223fc2bd08fd1206301811888ff0afc0b0443b8a4614a421d4479858e04ba23bc1c70a3911ce253836488e3071c0ae443987720df42e88378886f194437a43db86320e8444b837c860f12e4148830706f90f6635780a287ab119419043cd8872148421b4331866208021e4c211087a09321b1c3630ad615946ad43639aba159c6b24337894a15ac7e6433182aa098c0d881a08637080410885fe86270e8411c42ef898a0062175c26d09523f42173c49906f90b3e2b787a4859b164c35b42c98ace290a074c16d01d1072617881c885770fcc33b42b985e217e215bc2f10be90ac623b8160853317ac1bc42978ace256204dc67d0135070e0e1815c810b07c404242958ad20ada149c4810a750a462bb82ee851f00cc1ea426183520b9a126c5b50bfd09260e384d8848b15bc1b1423f89b61d4a081c57b020502e616280b883cb0a9c27541e189221cea0edc0350db106661f9866c832f0bc4314416789d20982098c57b0661045e17a901c822b27d4222810c820b097406a410380760dea071c4cb0a2e1322070c1c102c103762258316818f08bc0b0408184b2083a03fc39106120f7c1bc407d888a27da03dc0330e3101e62db845b082501761e086fa8033006409d813d01f62ac2022c4a51f1d006e2b286d4803314b41728141027604c409e82df0a4e04fc03c805d008a038c070881b0fce006442b867f03ca0f6c00d82b1020a0abc333867310b61eec3df904709a20a4485189870e22196c2d484850b7a14fc30e88588037017409d813d00f9006602e813b027a01f402e804501c6038403f807b027604f43e2853105d241bc063885b0522134433d853f02821f9c09f881b00f204c43ae87570f661b7c394865b0032212c00d833705f2020442c8625005e191c53140818b7a04ec09e852d0a4e16fc21d8850803304ec09e853105d241bc29f81410fce04fc40d81030ec62164420801903c20f3203fc13b027e04f440d8483090a212c081885880f7011409d805d01c6038409e87c5018e216c148867b02821f9c09f881b00f204c428783cf07b2213c425859102060ac44228859055e076c1268708808b017403c8141027604c409e82df0a4e0c6c03d87cb10921fcc06e804508e6093403f850f07b60f3c46588c30b220b3415888ad0332) (ReplayFast.packedGroup 6 0x1bc43798f691efa02ac0a841378292052c0b181a306ae0542099c2110e39027e0998137013d1a363468daa8dff36941c08bea8d1b282470641c38386013a2dec32501a915466c4808d1ae113e633581e718b5136622286fe816f111410f80b68217042c23bc00d1921106e8038fcf01aa0bfc340431386260fe2159c5730595042e0858688847f15ec27c410b847e042a11ec16f0aa1042e08585650566036c23b8dba8217003408585bd04da12a47e68fa31f3a106c3618f9b0479042e28982b3029a09b4254800d086e107c385810a85670acc26c85651b4d136615984d904da12a438587b51b550ace159856d0d190ace15984a904da3f5c26c868d0aca36ec002877983ba384a26cc4a9086e3f7c2b28206886f003464642b3856608946e242b3886e0acc26c856d030113661128db28567089421b877909b236cc6cf856d0f7a12a411280050b5e37ac29e85731bca28441c187330f860aca26cc2250fb608946d984d90fd11f6e2b68db28f6b16bc3da8fcc8f8710543cd47bf8b5e184c2ec443781b6089423b8dc509520894002826d1bd6367c2b28fb91bde077426c84371bd91ef67dc8dee88ef15d40008477038e06843c081608f6b10547d1879b9f361e9c0ff87bf0c711e0615e82848ef309b41378f0c8ee714ec68e4769888e29048048f8305fe03523a2c4a71f9a0c047c7472d8406058c7d44713800a37f4380c6ed1bf11bfe2658c728da700145774219843235fa0c6c269043e0632364c26911e9061637c869104d208040ff8211040605840a581b103460612360cd9903ce002c5f64697870a330233ac6d9145236d231bc4c30031142e08980e687170bac4338f2685d715b42b78f628567129c5738472847f15b4514422580b2081e17c8610840b00342e6410b84da12a417586970ef2081c10287430e921b0480686f901ca080415982250e021bfc1c587bd021608fc28586750c6d1a7e6d481e717f91a3613684a9001a3de47d18f9d1fbe3f343608f9b0426106c07286c903fd1796002906a8b531b6428a856b094a3f7a177c2d70a4e0b7c14282ee894702343da4443894e3be221ccdad0ad636821d2c2210f850d6e70380911b2d0b9e702808f1af90ac66fc85b11bf908660468d9683b70c7c1738322823719e449e40b787ea3f3c2f240899b2a02346be40778c02283a02cc08903b6016403b80b70235070620f8780834b15dc1be411b80022ad421c40b785f2128c06d83ef02360014000816f02be0ee405b81c082371f7c6e581071b7101de21f811b012a00140d2866b02de0b5c172815f046a0ee42b980770645046e0d28a0d02de057c10881c70362157439485690235069617c835a80b3076c0448059034a1e6c0f3800b042b2f9c0468be8834f16a430741a58112076c0d28059034e17442b38a110e661cdc7cd86911b3625bc6cc41a78112076c02c85d1000a02240ed81a50706159c3b48a110e5a1ccc20d86c31f36366c00682b104da36a43768dac834b01646d086d90ee6371c6da81078ad228a202cc68d0fb6041c3a2816f02d20fac08381e70f82002c0f383830ace2fb451d8a3f0f9e1cb45ef841b083e105c5fe85a31802129413587eb121a27043698211042a086404e872f088606940d381610e261a7c0d883a500b1041e1c18567020e1cb23edc68d0fb6079c00081df001628f2083c41f1b52168c08347db8706159c002872d083e36a43768107820e36b23b9c0011592077a346c68d1b411c561f787148d1b079c0058bf483cf0fcc0f342b1894e08f43f341df838e15d415841db829a077c3468001077215cc21c82d705d2076c0eb859c8d1b0be4251c57b0ee50b9e0ed83bb05ce1a320e0c3b90ae610e4191853d0382147c29684a285570804122c1b104c604c20efc08905561e6c36c85670706077c0468245020e365a122c08d0706159c0028f7910ca1cb420f8d9320f215e439483a9048a36541d0828a83bf0aac3cd80890db20e0c2b3814d0fda107c6bd85a303be12943ed47ed85561e6c04486d90706159c396479b81121e6c35f47e98d2e1f1e3a187c70e910aae04487e90ace0e0c3f687ef0ace001483585a3055637423f7c1071ba50aae1558dce8fdb02243f48567080d1fae252826b0fcd1fa600287e90ac615942b48dc71b6a17ac7e78dfd20d6168c6fd8df90892254a3f4c4071b8d0aae20f82aa8fcf08047e086f7087a1cd458283228f37159c3cd47e58c2617da3cdc3830f351f2e2bc81a08a8f06e42a3434589560d92166c34505991f060058bee83cf1504552816d0366057c0a481e705861af40274783878a1ada3bbc16f04751b3e1358e928cd728340b781490cd6051a196c16f0eed02e6196815280431af4010408985f202e42b18773011202e42b386ce811302e42b2800501121f040008add087102262b385650f0602246fe40b9817219fa203cfc30f9502e620380b88fbf0be429f835b8ae60d6a21fc00d18f5101e0028001077215cc37d8323080e14f211dc15d038e1d1205cc43f012202e46c28777001605b45f440b9a01210fc04880b900161f7c5f78d1f02da1d7c089823a8fbf1ddc0b687d9801a002c5e7443f811e024400287171fea1f641c1843f0cde36143e58710887f3e3c255843f0fb71c5c7fa8dd31b5a1f2c6bf47d98e2e3fd46b98dc70f9636823e7c3c503a6)) (q (ReplayFast.packedGroup 6 0x34534466580320b7c16b82828cbb1b3452c83291721014e029865d100201543fa465d828204ec3434655828204ec0e980688c37139421a45258292052c0b485248c13065c30d460581c20584163804e8be30524202814a8bdf00d403842ed8c360bb4248840e8bd7199432a84290ccd07d60fa808a82530b1405f81288b5b42ec10745a985ea4272256c7550ea212b22bfc7cd000d154e0f5859a8aa307ac0ce4539835605d40a3451383de29e2087c2a3021d10a621481fc8943093c250424b84d2092c2a944ff8f163da47c18445043e28644fa44fd83a21a0a0e5c22f02bd02d601980b5000d06fe0e581be89f300ec2bd86528887110c7818e8b09563bd2221c44309521294744444388863a4a26cc4df06d2131a24cc03b0af60672235cd9d0dd2368a21bc93b0989105e236846b09120c7a198c52108dd0c1e0b48306825701a4095806c860f06ac0a341fd8b66104206ec1fd0de23e0c06e42ff892a185a175c5b30856103a165c4dd090e13fc03042b18562418a15dc789204211ca158c30d093210420dbc6d70dee06da155c6d70dee0aac0aa42a98aee0c1a074c2e301d107260e4830c815f15b405742938ad20baa147c56d0a7108e601c8238843300e410c4245a0d6335211ec14b0e5a051a0fbc6330b2d06fe0df804e833308740cc41db83ee0faa0dac1ef055206ba0ccc7171f3a3fd4122815483070bd42bb907882ff15dc17a903482e700d41dd81da822b0bd483f410787760c8a065c577000a041c50440b7816e032c102410ba0d6374205bc0b70d11041e335816f02e60b7c0a49079041d02de08580b70ac615e42bb87451b6a041c6fb40b7859605fc0c18445016e066408a87890e823e0c3c3823d021600142b78d991a3a26cc83c816f0369045605b818302fe0b2c085861f000a36841498df5022a107c158853c833302dc1658183088a05fc15d873f0f121d047c1894b0f0e042c00281990dda0a3c20f81151c1106665fd81991b4d0aee08580051b420a4c6fa8115083e1c02149cac90cd50a3e6d48d2b051e0a4a05bc2cb030605fc05b80b9057609c428642bb888a1e243a082ff09f909c66da85691bed02de0c1821f059611140bf810b000a02dc198841f0e921e245778df8847b032c3a28674830705fc085800503061cfc0c2d06b1c25060e002906b1bf505fe085800520f205fa08ac327022905fe13882cb030611140bf823d036a105c19382bb1b52061434f87251295105e7058da5083e0fd40c28748836b11146de8db9083e0c9c0da423d84e20b2c0c184450bc605fc20b8269047a15a46d38a090cd605bc0b9841b85be2c9a11ecc71047a36a220bcd99157619aa138c2cb030605fc085800504e202e420f90791b790f6619389f506f71c843928f9b065b3fd422040b9888a02e2138c4d918e60bfc27e86f0838341ac6df417f8216001437682cb030605fc22281c104e20c9c21b82bb883e06d2138c4451b4a382c20f83f50e823e0c0e3894b154a2fe20e0c2cb030611140e0841f07ea1d047c1894b04e219ac0cc8a3c84e30b2c0c1817f087d0706165818302fe002c34f41838216179409b417f888a000410f83310a2104de0068c8e821b15bc51440cb8d12002c08580cb0596111c09b876908361b5c37b81830ac604340bf8dbf0dea07043908fc904e1060e2b7818317ea08260f38da082ff05fc2b7818317ea37d40cc8da0821b0b2c09b841b0dee1da4065800b001a042c30f85eb04120c9c0868c8b0ace1c4a0e1c54107e605b40d981ab0385082604a80010d1a08842a581fd04c6080c3e581c70dfd032e005800d021600042bb82cb01960c9c0868fe10836126c36b86f704120df2138cdbf133236f2104c577000a06dc63d83c1057641e45ed40cb826e0b2c005800d012a1da420d86d70dee032c0bf81830d1a08840fe82030dfe08240a4816d17b108261658095026e1da420d86d70dee032c0bf818300161a3411081fd0406282437f4183843a05540c1820082ff02546dc81b714123662065c2cb012a144c09b841b0f221bdc223810b0aee002c30f817f0bd61a34110854b0be217bc0fe82af051a091c13887050e06426c37e82090cba18143a080cb07b10b2e0068225190508e62bb837a843315dc2d641378bca042a099c00b185d042e08581330472086205cc13707ea1d043a48f690df202e452242398266374c11c844702660b2c2b1874d1c1e101c1968dac859704cc11c8447000a002c20d86d70dee1e440db8dad09f20c9c37a810d0cb21c8470c84170d620b2c70d82210bde152c05181fd0c120a3449780ca89f3079c53184f8847308946f8813382160894099855d1b8a1da42b28dcc826704cc11c85158ada09ac39e4239821608942a887290a1e159428680890aea08e2286c535200e111418b82ff148108e6085800b044a1544287856514a21d8429a90070e520854002857f0a1a0c9c18a83a103ba042c28785650e5214542d482391fbd15fe002817b0596052428a82030afd04ce00582250266158c360413380160894099856d0d831da45f984070997079c6cf4133801a0894641813308361b5c37b86c1036f08740db4133844a003464180010996159420d85eb1b4e1bdc0e381330665132e112800d0ed2320a1abc16f02bd02e610181fb017104de22284cb1f4902ae09b820303fe) (ReplayFast.packedGroup 6 0x10ac00842df894a245a158c29310ce0e2c2b38f1e8023103c00882b08043004401041bf802206fa16bc0110a490b2e00884f88573004416542b780221282154c0110be10a66008860483bf00440ef428380220aa2140c0110e7109f600886528467004435241bd802206f2118c01106e5072600881c88403004418541e3802219220c3c0110809050600882b8827f004415b413d8022160a09dc0110bf9048600885e8822f004414c4109802209f2080c01103c503ae008818681bf004408440cb80220402053c011014d0196008806480c30044030404f8022013a02ec03500b90276018812114dd011e04386410aa100fe05e802f84a6036200cc33f09a1004e2dc840a802300442198117028204fc1a7817b005d004608b80190a5a147c0a0813f002229a40048a3d0f32027401f801308dd00fe04e8009147a04fc08b81410f322b1406f8047007e112c0098ad6807f002451e83f300320b9416b803e813b002451e83f3027e045c0a08799158a037c00c852d0a3e0b9416b8acd08d2111c023803f8462050409e8871007e200a023c0df028204ec09e813f013a03ac01f86a8802716dc08b82f1203614f42b980468023080400886211479004609d813f019600440098824840329a406f852d028204ec09e853100120a04119835907e62afc1008ab48467045c0a0813f04650a0600c82e505ae1e1411842338f3228f2100c21d108e00fc3f841e182c61b920c1c0350d09045e08b800d1585045e3358a7a81f3071c2c240df80322ab204cc82b013225fa065c141027604fc3fa80150fc503262b3878c80332afc21982e50032023c09f813b01760b5c05e845f07e608ca04dc2f720d5025e2dc81168033006404b8005011a060a04bc019027604fc05d822f042202f421e8465156a03242194019812e1194187852d0a3e04ec09f84670b5a030410884d30002023404d8acd016e2b34293852d086a0ba428f80cb0402098c5618019208a0c32065c2df05ae1bdc7e780df093600641408579038e165c50686328137119418785ad0136134c04682e90196119418784d30b5a092434f409b88ca0c3c2d684d3011a0b7c16b809b00320924140409b88ca0c3c09f813b0a5a147c23380c109a602341748001042216b404b80950936026c07c82630f96055c20d409b85be0b94293852d086a18641878141027604f429882d7027e0a041418351005219740f088bf1326264443b8807132e20bc27d83cf09ae026a0f0c1e1016e2c041348b468507149c2968435061e14c483183f306b107865888269169d03e610086f71f9e2b3406fc3f9088a2b5a04bc465061e037c04684d301be16bc046809705060ca408b868c812f04ec09f80df011a02ec05e85f3087a084436e8465061e03e459a81e114aa0bbc04b40f9827604fc04680bb017a10f410884cf01f10bbe178906a830741ac17440df81be0bc417740df85d21194187818309a60ba40bf813b027e0ba40c180bb045e14c42968465061e0d4c1a885b10a3e04f429384c307a215e4376864300060e54312865d0afe1f443e487d301be1d3a1a9c2e9030604ec09f80bb045e04ec09f82e9030602ec10886130b621194187852d0a3e14c429385c1022e130c00c82630c4a0d4c2af816304021bc47b481531569189628f852709860064131813f027602f421e80bb042211940f080c90d823f022e0c2e902fe0f422d6c52d0a3e0b9409d82d7027e119c11980c0830700140c186ed0d3d134e296851f027604fc23380bc899f000c83540f9827604f407b876501f10bbe17782e888cb2b3456284650b820fcc2194465828204fc05b8ac30f3210ce33a8a3c87a70cf4831432985d200dc141c2e9027604f416f82d70c6e0a0c01c80f685df262c376857707a10ba628f82ee83c304ec09f80bb017a0844117843d08ca2cd45c580c9828204fc013802902c60c941e940979716003c296853106a62de419483d302c605942af8bac808f025c02386cd0a5a0b940a0813b027a0b7c29382e9027e032483582f1000a0bdc0a5814708660f4407c80f7041e18f43df817d0d4200a204bc0470d9a147c17282df0a620ba416b80c920d615c417982f70d0e051c32a84d3078e09343bd859c80a70e240dc84ce80a30e240d4801a808f000c835852705be1bcc33385310d9a199401881470296000428f813b05d20b5c09f86370506006402381d700a60f1c04b80bd00a1025e17282df07f616b4312859a80a30b9416b805080a70b9416b85c108b6014611885fe808f06cc0b786dd008e116c20781e10bed011e174853102de41bc293839b0a5a147c0a0813d078e0d64184865d0d2a014c0ab8051008e2a0c5368a7f0756025a028c1410276203c469805113911a560a0813d14ce2a8c02386948de716dc2da8636812f04ec09f88d512d2025c41a465d8de619745b846f38cba2df41958a4a8dd326347b5877e8193199406486368d3f023c34f46cd85be0ba40d746378a3e0b7c29382d70506130400c43d18a3e0b7c29382d70c6d032609d813d05be0b5c04880c907a11b065988b35094e2be234fc51f05be149c16b808d0c6d106e172841a8ccb147c29384c70cc91a3628f813b027a149c07c80f704fe130231bc2810c6d1a1e296851f027604fc179800505ee02ec05e822f08cd19d60048a6880a7050409d80528cd7))) (q (q (ReplayFast.packedGroup 6 0x123e2b38fa2867b0d3419e40298926123c014439f8b720e7c1cd842b053d0f761ee86328d431174047840c820b041401446858a320362321c5d30b2d17de13586a0880b10143d98642899f087c3d743bf8a06131a12ac2690d9d04a609480bc81cb0b1407984ce8093012407242538bee09542ff403f88ba023c01f40d381b2034c12986dc87670ecc34243b5876a0efa37ec309061a079c3bb848f06b11b760478faa8ccf145c28c84348c7b14dc2cc403f807e030a116c0910c7a0f94182833b045a1032261c4e5098518f626f84e508190a960b382a50ccd12462488f0d0ee23a62248c63d092209bc79c463d9d3e09ac75845618b76135615081ae899b10ac2d9840a8747052c2be83a2892309b41348f1a86ef07cc2b04341890e18f20f7c1ef12c10a1e1a08035092201841bb82870122022a256c5b30f7613a457b43498672418a19ec34900c1099e19e8b4a8117135404589f905aa099a23cc39308f10a96152814a87a3133425643b98c6e28e42bf43438e4e0d0c19041218ae60ee418f81210dba076c1e842b98572072237acc950de7002460146e58fb235ba2aac9130e863df42ce81b1051d076e2aa81da87a3051c29783d08dbb0ee42b985948d9b00346594491896612422c8c5910d9a09bc1358e9c8d9b40f474b46c797c6002463646c18fb2310235acc87001a3762357c76b0c062602356cccb001230921a1c34300c10f4683b83d1035d198e0b4816b009d185619e85c0898b15fc6a5896488cb0e0c2c6442fa0c6186c1844229943e0c8419187ab0b5e17fc11485f7041a1854232865f0cc610bc2ef4125806a060c02e83c109be1e54038812509891aa610f82aa89ef11143c344a18aca1ea20f5c3270941016e016802700b607ac27b46a5888a1f72350c56d11e9151e2b6821f0a8d0a0e01c80910505144622285108d3f044c34cc44701490fde0eb907686c3159c1b0425784ae0fda1dfc3bf00c11a5619d844f06411a3613785488d0f3f0c597462188921882342c3bd00c1114e19d84528d07097436345db9c0602446c94491895e018209cc5db0bbe124409c46798c0630444874671800202fa1cac2c518ad0e2e1ca838b199209b466b45ad845e030a1bac375067e0edc2d6831e874b0e94338419d8aea067211ac24f046901162b58044813b146c04e43a5812a0e922e1c56b0b850ace17a82b28ceb16bc3f2451f8b72147a1a8c08d06a117061e2831e89b3137c2e040a18002077a00bc56d19e500563a08f83088e172c00a80090eee322200ac741088e00540048c7a802b3da43578f8300020c5c18c8017002a0e840a98151014208740d8811100aa01c468f436989be14041b484c1012213621f6c48907da01821f9c3f30cea3bc42238f008ceb11242258eea8ce3387410f8e28896b0834027422d896a01820a0c34d20c6124c014413f82760e441c98141027e2412114c22d0452013a335c5b70825181e12c86068ccb09ec027419d839a00cc0ce81f100d9192628d85730c91156619e855909220f4a330c6610735197602e863f00f50c2e19e830a89ab01ac26a806c8cab0004172465385ee187601b80068bab17542e9814a8bab096c2ea861d0a4234f2324c3bd03d9190e2028d6c81bf037c25b838e88f30e4403042ff85fe1c3c30b429b807212cc28d8517073e0dda0fec42b03f9038614d847f01c211e2320c4550c7b109c030463792fa29aa23cc6bd009d0c2e190831f061616b2033c50900ce11e22fdc0d5064a28cc34042df8ad60b7a02fc05f0c81012e05f804b0bf518ce27280608c57096412e81488c4b0e2418846218226186648780a50d6a1e4a307c4ab107918160e88a0681bb088406e45fd893615222f9cbe717d223bc5ef45f18fb22fc40048c80846b08d4168820e8bd30fdc0a545e79cee39b41d48e748b8b0eac356830c89bb14a4824440fa00e1cd43d642bf881e0c8c393850109ba1a4c0304187857e061a15bc29b056d170628083dd00c116b6282810085bb0cf422d832084a30af40a5814904a2061a0ebc2d105ba075a2c1c9370d32152a0bec1e903ae0b4c0be457f8c062bfa090c3b90241154e016860720c515460a5857d03d20fda299c57d037e1612233c31f06420f7410042c780d2119c038422b8d0608ac16380ba8a6307343ca452d87560c42293c5271ce211747ae452788b6117c7344525838e281a28fc4b9082113ee1c4801a89f30a6c3c044d78ae2165a269c679051a18c438442b589e20ad42f38671151e183a219c405086635a21c5cca7071632ca039cd931b16364463c8d971b0619442b381a9008601cc14b429d853a013c13d81ae83f307e42a9434b8696418a267c503025907c61f481f087ef0a6c15f804e85873e6c7e487a703fe0fdc2e2863880430b0c01044c3884a018213fc4bf04fe191a0c5c1a9052e18ac0c544a1902627d2234c1551ed640b2233c3e303e9119624a83df00c110ce1109056883709b41348c2a865f0cbc6168c2f064e30d2197c53306560cbc7954405843a087c6be43f39c6638f42228e36825304a409643d183e616621e7c56f1f410e561c58ce904d232ca1c5c26f04d632a21b9c3230e4e1404030435380064052017c0bd0186124c0174351823a02f21a3c21d02aa251c05243298b6a1caa185c3dd068e0c22174c50506120f7408042e58b66) (ReplayFast.packedGroup 6 0x99c00c849d1ad2134412a8b92855b087c7dc82690db9019600c849d00c9076610e8b430d1d01960438d3f00322ae443a843d02420134158806503b2387c72787c51ca1076610e81291d363ca42c98f24825308747dc894f0f5214d45b990090cfa1acc7b480a502aa0ab40ec812880cb3b347168e811d960194763423d843a0c0a116c23d034611a20b2c37f04ad021e0ed8018807f127400cc121010e0fa401f80191ae5021e00c83e9010e37ec1f48d3f010e099c116837500320d24292845b1e863cf46188ed31e7e059411184a088b70fa469f808704ce08b400c83490a4a0dd422d84070e3a15946fb445b997a002460c43498032371c1f48d3f06ea00641a4822108b5117676183031df1116e7ce8dfd04d636d2229c5b720350fa600c86bf0032375a1a4c3490ada0d8e62a80091a010d26613800919990c860f385f085bb15b42a142538ada18ba0becf17001a3332082d07702fa051a03cc4ab0d19006669f801880b304bc21882d10531006600c845b0b6e0c8c04380790742024402c860b1b861b1c6c3405988b60c8c1d08079001a016463f80910b6e38543638c7881a71f641a440878b6e116c16e84ad08a6094a00cc08701a6041400c868a85b323c40d1823c820b021c1ae803f09a6034e043835d007e0b6418e81051b860c7408282f3011e001c06980370c1615ac6c387c51bc1034e18e8105061e034c30585a509c104160068c7f05e6023c0038321006e31e46488105191d0c866488c8f0a8e31f218ec31d03ce367218ec00d03ce31ea16cc2f3010e023c003845d063a1ddc190865f0d26125c16c86a101ca02f218ec2f3010e023c0038243089e144c2b5831d0d82087c2a386ad006e16fc1a4c6e7001232aa18ec49f0f810a363d485a116e5090e3ec8d9c810f021c68b83e906ea0fa4043831d051a0c2c1a48d4904862f821a4c28d080d0c761f480871a3634b468f8461064a08ec0b1877706920c742b5836287d3021c1f481e71a360a342038c6b001a350a345c79f1a410fa604384d2820b15ac3e2408787d2041404386288b7f09b42558fa50d1e16fc37b80550e6a2172212ce430016300a1f4c10507a72f9c0048c768327087c11e41058e560f4c39680878e020cfc5608193084a04141f480871ac605d4345472d8d12370a395c3d30e4f407c5f747258fb21b02375cc15001232da360cc2d001233621e9c3d30dd61b0410e8725080e159c688800d1eb51c9619f8ac1032610940828d6304791bae375871d98021c260048c908dd71b041e946e7981e00345e946c18ad6101a1e9c3d306ea0f4c360831d8dce1ddc11d84610692058c192831d06c61a1c631431d86ba0c72373cc230012331a360c3d30ad615643bb823b08c20d240b1832506c61a565ff86878012323a1b1c36317f215fc5fe4363801232341b18c888b5730840048cc48ab331ec0048bea87a70f4c28981e71b59144e3ec8de287a717c41e981e709a33b9c0068cc487a708841e982f309a210fc7428091000e00dc1818ec089a305b40748aa5129a057a227c6c1001637821e9c11304da12ac2df43638442131201fc45d0f4600fa146c35d06c5090e6a382230d0d06ee0a48513029504a614682430375034e2b7856b1e3100fe37384d1011e117400c8695007e04a4069870901b10d0e2908519089e0d0a116c55907a608b42d584b0845b15642d5822c88cb194423246c790ba09b43998f9b063519062b7856b1e290c7629282b0856b1bdc375826b12d50abe157831c8483090415a44e987220c32269c7d90d8d12c62128640854b13a415243c387260c321a2c2f71065095e2b5834483d307a412b418b8ad6062a18ec4f109a508b618e8b190786130c1e940658442164a01fc45d00321a54116803f0a120192214c091096210a2032cb2d00c9194e04886528e2700cc3e540b585e602d2387cf3b1cae124c79946ef8ade18ce2538632882f23bc20b46a98062410230ecde7044a37620ddc6ef0375149e69f8df288f700c482e43d190ea149c73687b91ec10eb630e8c7c874f0e9c1d6847b07a119a68358c4a8c8b133c64745d585e2246a27bc81309ed172e8358e048a03001408544e19b6200646d943e18896088c30c43c78ace18ca1cfc1bf0eb2013a17dc64509c219a2148c21102aa06c426b859d07c217541e3850105f506762b385ca819716e425c857700020a441be839f0726102c065906283070f040ce818287b700ec3548fcf200e11141ed470b8ad206a435d470985a604b2382d06b191d0e7e1c884e509720e7a32ec57705ea197210bc325042d1c0e25b89048cbb197429e4585806607342c2470188562b0237fc315064a2c0a370c44b12c918be13583030c5e3dfa133c26706911b767148e2312ca389a0edc5c10f9e076c4d945258aea1492367ceb70c063aea319c6331f990cde25283370c6710547ca830c819f0d3c06743019f922b543cd42bf808a0c0419b407988b616dc15f80788bf701141d783368ab31b847e2855916490d261a484ac8b970e0c43945c7811e08da233c0bb0b8e02fa230c46706110e5e8038fcf0bf5040619f8100819f00b4067842e82030c841db846102010dee1cb89f481730dec05c44d9888a0cac1cb85ca817302e451c89f4895b133457b869509b20c8a1a4c45b08aa113c21584ad06920182249c45d10e9)) (q (ReplayFast.packedGroup 6 0x109e2b782978e2e1a4433d826304c206c42b88f790ede06a41c48f8f0d960a5c2c5849b0742193c2cf863d0c9500d628c80348557087415542d984d20b62212c56704c90a7e2da8517096e0a7a211c4a71f5910860df859c87db15ec0df864309310c4e1c38d4085570aac223831287d3052c0a481bb03de03fa1f0c26b0cf50f6e0bd834f0aa50ebe39a8fcf121a0ebc2d343d184d602921e7c445138d033e0bd80ce878f0e24353423f847e03c21e2c3bd037e166a06ac21d01aa06da1e1c1bf0aea00dc13cc533034206ac13c804e83c3052c0a481a303c10e9e2b2846480d70be40354271a05609c207bc08d01ed05f61ae817c86cf109c1e142918aea0d12126c57107560d7418783670eba1cbc21e8f6920aa093433a829083fb15ac0fe43139f9e401c189831881ab111c80386b31f9e136c06a869f07ea0e9c1fc40298052186a1ddc3bd12090e7e2bc839e876f14a426e81ec876b15bc68043ad84ca34b21bcc57306f20e440f643959b7615946e043659f6e11141d0855483fb0eac0fe4349877a11e21a3c34719a2159466b43478ada15a468843439ba615b46d7432984ee0ca219fc3ab01910cb621384b9053d021e04387a11e7d0c761c4852c863700dc2ea43018ad60e1a16fcce90ada3322166c12100310ab630e80b71ba9085e0508626823b058c10b40f7823a03da143c28702290a6e25383c6851711cc253842283ff111c29a8a41200e0a2a01ac4b7006901be0ff8fd10dee105439a806e851710542de9062850f074c29d805d078215cc2f780ef08420e52032c64100c904ce0998f2a80cb01947874267865629d212acfa31f3609b418d423d8a4614a421a422d841a177a0d2c08f0349012e047804a844708bc111422585ee023c83f42238b5a02fc3418298841312941e342078c460c020fec5c3082a17120fcc57b07b5076625d84110826121c23785050535069622f866a809716dc117845f009500d601a83b50349053e01c85d48253024425d81fc8227044c1f04107894608bc295406f96360d9200cc0191b8e0dd400c806f044a370a037c17d003201bc1798007020e04a40a78031001a0b3c635412985e6001c74e8031059e350a083c06f00320bcc00381070252053a0bec01903ce366a094c0371b5d041e74e80371e1500661ba801902fa006435f806f0032362c1798007006204a40838ced1a9a1c2c7aa4107820e05f61128dd682530064104410785e6001c01b817c80330dd40948019063a0bcc1128007059e041c018868a829f01bc36841298032041c1798225001a0eb2083c06f0da2006618e8107029e04a417980190c1607e447781d883f308f46b741d984d615bc16f8fb9059e0e841458d5482e706e4055414f829e0b346ed414f8252041c18e82f320d6053a0b2c21d0459053e2b782f3059e101c7d190091f361e3c7b4876b029e35544778e66829f0bcc10f8a45040605240b1814f0362059447785a30cf2354a0b2ceaf1a6504a6083831d05e636c401b8007011a18442b384070c51041e0378d86808b0e2402240b5837a1c4a045c2f303b901be1ba808b00de375a052c21d05b1022e35f806f86ea01ba043c56f1b5d01de37c832c80df01bc03b873f040d01de4ee85671bb901be00c80170cfd01b6146821f1a1100666ec80178032124c00b406b87621a5a00bc0190f62005a026c4ab04de1c7a00bc019016a005a01fc22116e601dc08c4017802e00fc185804d0fb21e0c00c404d859a1b0201fc019002e18543c1844f002e00fc00c86150f0601ac0268d3f084a0ac424e8fb904d609a4715404d80d6006400b8615007e34fc158804d003212741f4404d807e34fc158801910ea10f40268ab9025100fe00c8343077605cc083831f0d6e14dc22a8286802f006400b803f1a7e127473183ef00320c3c090870f1c42022c72984ab107a397201fc019093a00fa032c56f0ada3d0a01fc017024234fc045803f1d4e3cbc7a08f49095620f47a3403f810e00640908017007e34fc045806500de3d0c2b6806c80df021c00c8121002e00fc69f808b00ca15bc036c22310ea10f41e28fa30e2e1ac47fa80a5155204440d8806f0b3607e41f540659d9e3a0c7698edd095620f476b403f802e04847878e951a7e3c5404584ab1e1620f4789401780ca34fc00b806b00da00fc00c8875087a04841f7830f02ca0f4473f8e291cfa09b425585491cf5059610f8165060639ca0b2c56f055901b600c849d1a7e0194090806d02ca15bc2b68f6482cb01b4035821d1a7e116c032406d80d6019400c8121078a01b42b1856f03b209a46c5406d80ca01ac69f8017003221d421e806c8117006443a84550b820f141db833f0962022c00080110a6e07b2036c21d1f720c0c4a782690d9d01ae00c849d1a7e005c0328121010e09540358e1d1c6a38ec71f84ab0a9238e2035c121003221d40358e911e123bdc2b684d1076e0ad4258873502ca0c32035c255024208842a583cf08b9005e69f8065003221d422a843d024217041e2808705620d24133803108520fb4036806b036204441a387171fea1a440aa821f002e39fa133c08700ca34fc09082b10692099c00c83ef061e11a47d18f9b092e0f447338e7f1c52183c73d4497843e31cc8298e2a88d3048415883e888b73e7418182691d790fa610e8f9d060609a436685908693) (ReplayFast.packedGroup 6 0x9c402f80eb05e203bc084812b051a087c122412b9b6a36ec1c48407051a3e3c6b5821f093606946df410981de017c6d980eb0212333466b812b194e0e2c7dc8cd50b6e0bf422f8254825712741c38c68821336d46e081091b060f1c6dd4109893a0e1c68e40ef80be36cc07580ef05e236dc05c81c081df017c0758db71b6a0cdc6e040eb8c5a31f206ac30d20c60d3423c40d182f620141c0834f15b2158426a85d706ed02ae0a08478814b05ec40283810a5e009c201825901a1017e02482cd01d60294055832d00be15a406a8deb0172380206ac05f0ad203ac05282f10309017e02480eb014a02ac196805f01aa087c0c981a311e209a46c480b91b19035602480eb014a02ac077805f865a08e410c84bf029e0e441c983a101aa087c0c981a303ca23c413180fb0a12018402f814081ab0bc406a85cb021e13cc0db40d5a0d637ba055c0d501560294075849f01df0bc451480dba0d63652055c0ab01ab15a42b78df68157101c07580a501aa036c24f849d097a02ac1678dfb034a35ca06dc0db0172133c36d86a91a4d036e17882ef1afa37ec477839681ab03542038d7081ab0bc447782f120d610a2055cd2505de34b41d48d28814b036c06a812b01de365c13486c9014a02ac6978d7f036208940b240ef84d60f440b980ab0362042463b80ef18c9042608483ef031a04540ba418d8cae1b7a084ca290211059608a8125012504266b381251a3103be112812481ab04ac075812901aa036e2b685691c2903560a7835d05e2042407780db1c0e2b6c56f8d7f01aa34ba077c26b07a205cc05581b101de195c6bc40ef8072319c1e0805d01de0452095c0eb052604ac0b28dfd1b2e355c134854d05b2381c0528e1b04220d846bf416581d60a4c1e8816514520fbc07580730cde0b920b2ca291b160cdc6c6412b85e204240b281f101b7036c17888ef0d5235fc095835a82cb09ac0b9816518ca05d632b8d2882cb0f4406d86a90cde0cdc36c41099be209ac1e881731ae223bc69140f78ae601743248b6d086d03ae02482cd01d615bc2b1828b03e6092c0b28ddb1bae0bd48358de101ee361c0c68c730d161bc402e84ff0972376207bc283007211546ec40eb9452092c6c381f3049605940dc82bf02ca0a2c1258049029a03ac10180f70346050c54b826309c60fda07bc08d0b52375c2ad8147032603dc10781751bc23484084849b049903ae0a4854f03c205d434580eb09c506e613b81b9057f101c6b742778a5e058c16d8203054208347d4819304220fc46f041b982960784345803104ee06e207bc0310ab6051c0a5817501d6138c15180f683e701240bd852f070220140f9816485173754125c24b0ad21842125c00d0f3a05941458571057e2db4322824a857f19fc64483d90e9a0a341e48c8e851701240bd852f070220140f9c57109aa41dc0f9859683730a9c07b416582ca06e4305856d04d605cc125c68b093a28a463c41b982ca06e464040ef81de01c20dcc67f0c1602dc2b6826b02e61a2c15f81150d7d0596305826b0cae1842024c72701ba2fb40248d3f009203742f88bcf17ee092c5f9816502422fd20b2c24b17e615bc6ab8be905162f9c0b281b103723abc5ef428b85e223bc5ef870b17f5092e178824a809303740248bec825304a407fc09101fd012606e828b179e30042b6826b07a20ad40b983d30d8a1cd45ef849d044a2fa45fa84ab0092095a145c0dd0be20bc45fb8c010ada09ac1e882b502e602ac1e987351f9e2f7c0d888ef024a2fa41458bf4856b15b415a43a58012321a196c0cb05ca0cb206ec727074a048406e43a581ba116c2f883a5001232141678c64874b005c1798009190a321c2b78d5718f2101c47783d281bb0374393432d8b72032c196851e872f0b3c69640dd81ba17c41788009190641ac34380b91a7e321a087d06b1af903fe1b3803909760fa42b0810f074603fa0f8cd2f059e37f206ec72708b603740f88009191a3244645826b0a9217dc24d805d18c907c62f882f101ba0ac40048c85080e0b3c51483d318ca23bc03940dd81ba168c06e872703e2116a16ac08d0b5107c62f8812100120ed400b82f31922321c642826b07a2355c0b983d318f223bc63240dd8e4e03742f881f105e200246418c87049702e4116d06b0d2907c62d8842b05ca2bdc831808f01960e3c1f287230736198426685210bb211bc309835881bb037422d412b872e06da07ec2a501fa176206ec5f1029a11942d9865508560b9457b90630122023c152832507ca177c11685d9040612541ac86130aae408c0a38563034607c426a907704960b541d2812b0dd234ec69880dd1a6911962f8846508d215a40048c9104d60f440b980ab07a631940d88124890f31d405c8c6e88d300246828cf701720acc6874465856200246488c87066e321222ec5190912131c266445b801231f21dac56d07690f8e2b98b6c804f051c2978403004d0d862db845f0bfd09e601b81bf04f102160de804f02460212139c037035a09cc2774085806601c403483e30109081e2d7820685fb101c64a40ad8756293417e80ac816b0a7405a4327864e159c1b0874c84f716d42bc827b05f50fc62da848a86c30d841f8883c85f70bec32643f78292051c26a83f703e6135a22ac0770a21113e623800919ed10d60048cfa88531c5c3d280771ab1)))) (q (q (q (ReplayFast.packedGroup 6 0x62c067814f015e00a202bcc8d027602040b94047808604f40d581ad02760e4c02b83ef0156373405c82ab1c2635e412580cf008e0a7c13d8145009d011e0a783ef072215ec01d802981ee1924023802901a902ae02b83ef008604ec09e81a306fe006c08980cf030602e415580ab05ea02bc0874035827a06ac0d6813b0726045401a8093028a02d2055c13b072200ec2bd8e1b1afe053c07b8649008e02aa0c1c3ef019e374c6e5804302760e4c09e89b104fe361417a80af20d608fc6b684051ba2188468f411380860bd409d837f027a068c02b87270172006c38e870505ea41ac0048bfe80af010c09d805702260204700411380ae060c0898dff019f05ec1c0834f019e096c2af411380ae010c09d837f027a068c00d8183072626c4703827f1b1a0bd4057906b1aea08fc70281131a4d060e021813b010302040a8c3910986035202bc24b008604ec09e81a306fe006c11c832d0e3900ce0198109006638440198ded00ae380c6e781511bf1015e6fc8e1105e2373c0218567080e0e1c6bd8d2b011e03c2019c057006603ac04c861107de0f340218567073214d439a872d080e060c6408d6f07120cfc06484731a420e842988d868307159c05b841f070602b43ea80f10d1500ce02b80331bca37ac2b38dc50086019631984071b120c6c6b8403380ae00cc6fb8dc7017237ec178804320d637f414985f903fe362c18d8d728067010c032815101720bc4019856b030900ce05c804303fe18cc1c38535066e401c01983a10dfd054605c82f10086159c0ff8633070e14d439a815101920cdc076c3a100670bc4019824d20d634ba019c57505e200cc03d81cd01e214740388089058203b4177828482a3173414540659b9a0fbc2b381ff04ee0c6c6b6405780ae320c6f28deb1bce37142b38fad080e126c6b881a5093e37ba02bc05700ca026635f8dd680cb01943084087801a3782032c72d091e3e6c2b385350e6a1c5c7fa84070086110435a857505ee2db46f0819d02a1015e02b80871bee010c6f980651bea15d45b68dfb0c06371c10f82ff029a0a340c98293035a16e400980990329051606681448133171c38383ff1fe1021e02b80870306010c70080651c1215d45b68e13043e0bfc178814d051a064c2b581ad1c2a16e432980131b22026469481130dbe0656820819504890266301857516da14e401980f1073e023c36f85c707fe153c303844b013218620c1c2f10086159c203848f070e3e6c12e80430aea159c38b8ff5070e0bc4220815116da41ac1128e0701e20f1c33741519a5a0b9c07840879b923734021805700ca372c178856708a60bc40218087011e03c41c38d1e80af015c10c85f103e61c9c05c804302a2060c0f84185830a38520c1c2f10ace101c3198387001217ca0a8c2f1191e41ac64881fd0ad612946328fa30d360b0a02bc183028e058c1d180430aea01ec0cd81b100ae37146f3819316da37ba02bc1510dae1a8c1418df717f6322c69483ab00ad0a0e80585670a4e0a4a12ecc650cda03c20c1c1a30306092c11c80430aea2db469f825d05060a4e2b386b885073e8c7cd90091ed20a0a145c0f118c90a0e0048441191d09765fa8bcf09f630020c1cdc71b9a372463f84fb1a7e374a0a2c177067a00b2057c03b027a06ac0d6839f02760e4c06681770d5600b418280ae81df09740a240af81de060a040c4b3077501ce2f8801901d50196402817b07020d3c0d680810059004e2dc801720c60c34008838f07ca1c8c047839b0662004a021c0af00be1cb4039804302423712021cdcd0ad201cc0218c7f065a06a46e486bb04ca140408a8d1e80870c3c6e685691ba61e9468f8f791efa31fc032849d008619ea13bcdc90c663612085c3a902150956135856f0e7902be02f8dae810f374420286e11ad901ce02f8daf00be1cb402f808700e6371c17880af052e3732057cce320d60ea4673407380e6017c39640738092006403983ef00be01946d7407380e6017c788804900320ac402f8f0f1e1a332478a8f1306260f1c24e8e9480e7012400c807300c9014e1d5805280e70344158805f0f4a1c5c80486910ed6347c24e80af1ba6371c6e683c700e502be6748ce119ba338c65486a7066a02ba126c3ad1a45092e0f88c8a819f033c1ed42458ae20bea11cc3a517ed089629a8df3081e349a103c009040e321210ccbf30012320a08fc11f00d1081e3198c7883e706e464241f180122fea0f7c14b03de05220f0c1bb054606320e0c93b098106e60048bf4836f199c1c7830c831b139c275830c831705cc6464051980201445fd4175871229447bc8f8f0eea3df40c5417380122ff20b2c70917b904ae22d8bec80cb017c024872d01a2019409582df19b605943d28c6a82cb337c39681ff04ca325c673814f01ed04ae6e283431ba604ac3d28d1e8257372408a8dcd0cae07fc137855c80cb017c39680651ba6371c19b8dc8821332340068dde81df00d406a40eb990600346ea405f80920b3402f80eb1b6603bc084812b065a0e52095c2f11b6e02e46df812b0aca36ea084c0ef00be03ac08483ef02520cb46c18dc11b7609b47dc87971b7e1d5c6b582e5034a17f46de41099b6603ac1788db7017236fc084812ba0d63702084cdb7017236fc6dd8fa3080e1e9c6b5814f1b0609b425485f90c7618e41038dbc81df) (ReplayFast.packedGroup 6 0x333a032c07700ca36c203bc0771a7e36dc2b1805f05ea40d401b8ae50476058c05a800919a902d6195837b0012334a03bc037065634fc02f801b0c3e2ae42b18ec71d8a0194760898b1d9205fc75f8ecb088a27d4301871b0e421d6c7e4878f1faa0fd41fc890f0bda107420c821b09e2046a039c1d1141a181202fc05f04e10196005803680bf01cc2b1805f00ca006c0558cbc80cb01cc03280768157002401b40658ac6017e05a81c7060e06442c3860500da013c0d6819a806f02ac00d80650872158c02f8065038e02e40c8803708e2181419985870cc606b40cd84f9055102e602f8563016b03e40e381a103c607dc12440ab803602ac03280af9b4e15946d640ab80be158c04cc03b01f2071c09881e3011501ce1498df70ad63852032c07300c9025e183813d012e0a74165409782d608ea034c16d00d2070c0a481c5049e05c2032c06500be025c03d801b06be06b409881bf03562fac0bb854f04b217d204bc06500be158c04c812100360bd430f906b012e08dc1f9846d20f214f45f5863f010214e40c7806d0116153c29f80cf04b609641e6846b13fa20e44ff897b13f61214120409980362fac0578034811700ec0fb859c810f006c6d0406580e6019203bc01b0ace369a039c05f0ac60c1c039807700da09f203bc07700bd01ce02f807300ef05ac238407380be06442b1830700da01cc0cd81ad0c0a013a039c1c700bd01b613a866480d303a40e140658036369c2b38da080bf006c02f8bed0ad22fea02fc1e71b3215a46d3405d87c636aa02bcedd1d7e0a3c741405388fa15440a34049856a12941d74045839a01ec32e83c100ba049407a4035803600ce21f8d9c8053075416080688037006c0908028803700cc17c861100ca017c01982f90052011401a806500be0124014801b010206b429c803b00860e7c032801b0092010c014805f010206b4029838102f6080c2bd82f5202e06fc2e784210262157c1d08263064a1322029c065008a006c02480430052017c2bd8081035a00cc02981bf0b3a0e84656856508ed0116014805700ca017c01982f9003616cc0228097026e087c0068c910b2631e2032c6890065014e01480ab1bfd01263ec80338052006c02b80330af601246e18dd51bc207e41a28dd8809300a400d80530067012402b80290036017c6d78dcd1b8a370c6e8856901a200cc03940498be200a4024801b00a7014c2d8813d035a06ac09d8393072200ec1cf820b1cca097c2ee842d05020ecc3814053827a06b409d839307220194735805280cb04ec152813d035a0e4c1c8803b06f20ef41d98281032e178410583ec80af006c159802880a715ec21083bd07660a041a5404d837a01c2023c13d035a04ec1c88043078a0a0406a404585aa02440ec4033808616cc57b842b065a054415284b30bb2133422b8608805300a46428033003206e2019c0291bca02640148dc700be0bc40148dc700360a440ee8df3017237ea014c033003200a4125804700be005c00d80090472011460085b10269011e2b3801b179e037438b80770116323a019c0330c2200cc02680eb0052014c1c48029008e014e029805f0ace006c6408c870e8a015c63c405380a60e240298047801a017c2b3801b1bb23e3c29685f1094e348402180471b0d014e6408c89064e321a026c03301d600a417b804d00be159c00d81dd093e021a026c05f05ee0fbc2b38c810592101c12e40338052006c17880331bd6017c1488e0101721de2019c04d0ace00a402f803300ca379a019c02900be0134019805301720e2402f8567008a14b418884070c6603b2029c05f0ace0bc400d81dd093e3812026c02900be0a4400d40298e5a01340148dc4809b01b46e88dcd0036013414884251b9101360368dd118fe37342b3801b1b5e014c68f804d00e709946e4404d98fe373424e842b1b0a004c0268dd280db006c17881dd1b9a01cc0368dc480e736bc63f801b00a6347c5728dd3009a01146c2849d1b9101b600c804880af15d4735827304f1011e2c281ad078500ce178801b03ba00ca021c1771cc900ce2b382f100da02e42038633070e328465888ef090d006e00d81210066006c00c824a8067006c1878073003600640f9801b0066011c00c82f30086159c3198407016a0f4c02b8006816b00dc1038be880af18cc10a808d040d011e00d8017003208e2019c01b00530064393401b805237ac02383ef005200cc021801b006b0ab4313401b808600cc02b8081035a068c0148dc5008e0fbc6f682f5029a04ec067837f1262006c6f48df104fe362401a80af20d6348c6b884330c4237ba02bc0290431011e0148deb008600a46f38ded006603ac09d813d065a0dfc0d1801b1be100a60198029021200cc0148043008e015c0558ddc80af010c02b80ab816e189a02bc04300521cb415581f905ea37846b782d51b0e17e48358de2808f00cc0148611006600a402180470e5a02040d18057008600cc01480970d69015e02180ab06fe0e7408183a10936015c6f1838d192102ae00d860a810314e424c835f0ab617a202bc58f0aca19442a490071ef22944804819904c60c5418c876f201a1d847b4813106be11d431a81b1034613d40aa900b0b12087c10981fb0a8a11340d385c8808f00cc2f88029808615ec01d813b0722011c6e780571c0611541558e171af6)) (q (ReplayFast.packedGroup 6 0x17e2f2805f05ce01e4047805f011a363403c80bb00be019405d80790eee000401d81df0da614bc0b181830f6e091438c4065811e02340008c1303be060c614405f8bca01a402f81c30111017e03481bd0bca01e436981c3042a00ec2978163061e1ddc046800100be14ec0598064815305b40d98541004e41dc0548158817717943af806901d23742034c0690133079c392406980d2034c04c80ba80d303bc03485f081df36c4069c18303ce01e404680d281cf1a4437c8124813b08bc254891301ce10f408880ef018101e603c8204813301a43ec4079813208dc04e83ef0026043408f8e571c8219cc3b380791a7e398a08fc2371ad602741f781830cdd043604e83ef046e02647378e5d0cee0434725409d803608dc04c8249041202742f38e46813b092c11b8099013a39140c186d8813b092c11b824d1c960774287406788c20ce407b823b03c207d404e80fb023e019c241424d846e093414d8728849b082412483a9084e3282125c209049208dc04c8e571cba39041d48e608413026410482370132092c723824d1cd9092e11b80990496391428a8e72849308dc04c85e5049238d471b8e2f1c7e012471642498492095c11b80991c8a094c7394257849208dc1258e47049b095473c424b8bf635fa124c0990413395c72e8e590412398a120c1e1036e1db211bc01b014235a210fc5090a0e0c8a07bc46106720cec49d80f68133026400d8e39193a079c10f4099840a15cc04c8001048208dc3bb807303ce08ec0b586630c12092464f8009181109262b9811700fe2b9410682a506f217841de8280848308dc2b9812101321ddc03980a103ce120c11d81b102c635c412081091942393c348826084830424348824119362f44122c32b0329090613086f2847f10cc2c94237803635a210fc009180d02661f1801b040a001483581210566026411b8e2f1cb2325c0f38009043d08de10280010ae6045c1bf823703ce08fc1298ca2847f094c0048c0a846f38fc6d48e391926046e32881a907c21b8c08d40999ad215cc04c81e70de908161028237003638c211bc1e70dc9081610287150ea6003438a866c8417082c0b04191888a0644118c3b11dc5071625381c4844f04846d0422582fa090a10fcc2f021e301210dc01b1b35085e76a80b71d9d027600b82f3013a105c1914213982e00345ea420b825a06c47be8112840f08440a64137874204da0ffc01b1b45073e00d8d9e81db006c2ac40df81be1d6c076419d99ce0654670418f85a20b1414c411f8062073c08f40d5841e3e02065c00d1b39026e225819c80af07646d04013802e10ac02b8af70026006c831848903fe366a009caf70136015c21e8291002616cc215801705ca418c048848920c60c941bf801b03fe36840658e811d0e0c5c80382b4819712ac06a409b8ae60d1202bc42b099a0c3404d842b061a133426f80130c3e0bac0488b4b002e117402b801b03fe368202bc2eb01222d2c009861f085616cc18684cd09be11741bf849b0522005c02b80d5003607fc0658e8081ab095c0c787328197243439a82b480af0bac0488b4b0026187c215830d099a137c22e80170036015c0ff8e8280af004c14882eb011e0244215830d06fe006c266861f09be131c2818b4b08ba126c1b48655002e095c39987370d861a440ff8ebf1c5e015c13781b10a1601c406a401385ca032c215801720c62bdc00981ff87ca1ddc0f38358802710ac831809103fe004c290845c83ff032c00985b308560d9c1a2906315ee0f941b6840b0912018422b82a50eee1eea065c01b002636b204dc36d0689004e04d82e50856032c009418f84da063a0fdcf8301d507e66d08385197d07de2b8859883d7076468d4037806e07aa0f8c037077107b601b8f9883c700dc1334175806e05d20eec0371aad076601b838680df00dc03741d5806e2eea0e2c0370fc1060601b8180838700dc319403f806e00fa0dfc037172506f601b84f6837300dc26241a7806e18da0d2c03710e5068601b86a4833b00dc2404199806e13b20cac0370afd064e01b85c4832300dc15d418f806e1e6a0c4c0371139061601b87c6830700dc514417f806e1b520a8c0370ef9053601b8b72823300dc08c4145806e290209ec0371f1d04de01b8a4c826b00dc4784131806e3e8a096c0371ef1049601b896e823b00dc2c5411b806e1632089c0370311043e01b81fe821300dc38b41038af2262a07ec03714e902b601b80ac81f300dc28640f785720dca07ac037120103be17080d881db118408e823a81d700dc80440e9806e099206fc03714a1037601b853481ab006c68d85b31a7e005c3bb80d50d1610ac57b906307ca0d640cb80fc81ab006c0f38d1a8097079c02540d1806e1d3205dc0b70ead02e6342812c816b41ac6d540af87be1652055c62b01b1022e05d80c3117a0964077403b943e13f402782270075019634e82c680bf34dc69a8d3909b234ea01dc4fd0cc6057a01bc065006e085c02f4037803600dc00782430156017c032803b0ac604f408b81ab035a0e4c1cf808b02f2052412d855f0512037c1d98904811700ec09e81ad15ca045c498839103da022c11880530c8d02ae00d806500be158c04c80ae80cb00dc00480650ad2322a032c06500ef006c6cc40658eee017c03281211b650196032803700120d1a032c0650156) (ReplayFast.packedGroup 6 0x80c7e484150bc2052c1fc81670c620c34774401d800201141f78321003e025400e802b09060b440b082bd058a03dc049818d01f500ae0f385f10002076c000804507de007c04a8093014203dc11d802b03d204840e88663041a0902015c23b00560744331402b808a0fbc11d816b0296061c00f809505a206b415383210126000407b801d03ce007c04a806701f6087c097401d86420284000801d0055005601681e7002a2fe40048015191100b600d80151b4900760908001803a000400a8de8800b007c0228449009a051420a803e8003006c00e8045009a02dc02a802d00d23b7c0028ef304d6016477880011b520acc0248da08003007400d8045016e3b7c0268001009236842b9811700de32ea002c01d0036011405b80691dbe013400f800520d62b9402e4069808a0074026801f000a079c034807100f231343348ae502a2312203cc04500aa01c4016804d003e01ec03c8449044204b408c81d500b205140a680dd0ede091c20a86b31f9e0c3404f83f906fe0a54157407b80d20074002906b1be101e600e843480e301a400e804d008a02dc00f80051ea641ac3698f5102a23d3a034c02d00aa0134135805900d201c4004801d190501c602281e7003a013405b8001187a01246218573022e2f5c037c37f023501a602281e7003a013405b8069001230f46248c4b00920acc6214069808a007405b8ceb008a0134024801d19f233ec1598cf080b301340df801e805b0164050802c80bb36a40a88ef080b300740e740558036007477681e7089d00b66d9801d80aa00b402e801c80ab01740228015016e079c02a8ddb003e011422381e280ab011405b8bf0805b011405b805d1b3900560378015005a01141f7801f012a033c08180a4802b01a4016804507de033c00d877717d60164022801f00e2005402a40718eee006c016830b1b3d01be00d87770ab101a600f801b0eee00b404a8e6b07b6156202cc777003636b202ac01f008a111c016801b0eee00043408be507f210546d0849b061a0d2c1a486fa805b011405b87770036367200ec04d003e087402c815502a603740b181b1003e0114223804d043a02dc00090070d660c5c26d869901460c941d0811100aa031400e8071005a2f8a02ccf6901d50136000804d03be0164034801b008a007c0878ed080b301bc00d822700b201be050804d809a01a602283ef0036026410b405d803e043c022404d808a01346d7805d1b8a04846e3402b808a0fbc015405d808a17ec6e98dcd000a042a02cc01b02fa1baa026c10f003d011600d805900460134048800500ba01140508d8301b6094c1ad404580b2008c022877700ba1c34026801f0122112c04d80d10bb6004c6c3405f8406053202ec04d0046011402c805f00ba02840348db5095636ec2c9873104221dca034c02300b20134129805f830201a202ec05f00ba09a4034c0a11a7e370202fc26d00bb1ddc00f800101ae0f8c2b981e708120df41d0858317fe06647064059809a008c00f87111a7e36b41368059037e017202ccd3f1b5a09b46d084ab18f6032c0098da90a92369a029c06b046101366cd804783ce1c9a022c0171b8a005c6cf8045014236ca022c0170122060c6c44023804607fa015c02b03b608ec0b580f7003e025404981e1008a03ec0c78240808b08ec0b481ef056e0382015c23b02d205ac230833901ee079c3bb801f012a41bc04980a10f56076c114820100b207842cd805301f500a610182068043050c0af802102b9008e0f38238803f006c00f805f0e75007e00d801f00be00ac00c8558803f023400d801f00be366200fc01b00be00ac6d0809700d202dc00f8d1b075606243998fc907ae10540c98d9c803f025c00d805f005636842538089016e01e46ce8585035601ec13185750002073428e806f04060524128801f009e05e41f38596803f15d400081cd0a3a01ec169802902460214011801f009a0ba4060402b80be006c015808d1b3100ae00d80b700be011404e8d9d010206b429c80790152013c306813f0276358c0a08479024e030403f81490056083c1a78ed9008d01fe000857b00fe020403c808f02f600942e98047085d02a606681770be9027602f80ec808b01e40478044812f006c02f85d0811b017c03c808d003636040c180898036017c6cd406980be073a032c19d19c9017e03c805f01420194054821880cb02840348375025601940c1872680bf028403c805f0152019202fc05f00f2022404b80a1015202cc2b9826d011e08e409582b5030a0d94362809d0d2902ce17182db035e15f204bc0a100f202a4393405f814201e4054806500f2017c0548709185630ec20d8c5f0cae2f72044c0a103ce04ac02f8079011a02246cb809700f202340448d8b00d2012405940978aba02260f38727011201e402f806904d2025c15a818501ea1b140b5816d0176077404e8dfa817701e4034805f012e02ce12a8706812f023c70381dd1bf90226044818300be022404b8f4303421d8a04bc069079e060c3af408980f202346c5808f00be01a4044865b1d66012475c408980f202346c5805f011e022475082551d69022603c808d1b161094034405f83ce017c032c2150012173202fc5e50176017c03280891bf601940748068811300042bb80970112116c07385110d29022604b818317d9019603c808f0471))) (q (q (ReplayFast.packedGroup 6 0xf742cc40498422017c0a48f8102de0124027906307ca0d64290804c809f001411e84e5009b01ec0ab816f07ce0e6c025c36b06e21662024c005061a08f437e404585a201c40398080808700b45f7818117d101062a080d4807f18ac02d8170806b0c8401a403b879612d2003c2f3000d00de016801b013232da016c05700ee079c09540258c12065c1e58616804308ec230802502d60ce401080710c12198c106814b05ae007c140821f08c600b2018c23b02d605a423f803301c20aa2017c1e101f5006610f8019025d00ae10c801b0995000e017802b003601a40188da100763b6c001803700d9000e0018ebf00fe1bbc741403b8036367c018c0310b0230ba018c0691b8e00ac017858118720714606803100f600dc616402f805e160410d402f803630543bb8c348057001400d8c33000a160476a402187aa072c0128106802704842d18da1009236b2008c1d1009d003628d838f0df90016006800500b10036002801b1b3a003400d80050022368468d81d9000a024a008c01300ae03fc002801b065a36b400880170042001400d8011004f025c76b4021800a006c008865718f5005e135826f1d0500460028090801b006c00b800d000a015c17b806911de368401080271d0232940ba8010804f001400b805703063662010c00500ae025c7634017800a366a008c4271b590016002804b00850016008816f0009004669f81e7013600ec297801108a20b6c06c80210136009c16a806b02ae01e2008c09b00760b6c00b803f009a08ec00881570e8e0152013c01703a6009c008803e804f074c04d84591366281c00b8537008a00bc2f84017804212cc257802b002e05b4119815f0162019a00bc02b07f6072421e84bb002e144c3ec8253004d005e00b835500ae0104143832f143e020c07e849100a630bc66d8075100d00ae2b9802b140d01ae2b98a068057079c002869d005500160028148805712ec259828714e6035c20081e705ee001c0158095001a1c92010c1e700d6015c095872700a2094c1b140118a6e281a002c017002214ec0f380050a6e010c27e835702c2008435e815f010a01bc16a808901b201541fe832107ce02748314089802e0eda037c0b900f1010e0068046800b079c393806b0406004429d8d3f03ce035c190877702be058c044805702560014028806e8023004429b81e70eee08ec34e8a06802301ac0f3824f041e0a8411a85bb0422080c3bb81470d3a004401f8045087a1164017843b20de166c1d0804303ce005c04f402f87ce0d042cd83df05d1004617b806b046a001c06b81e71a7e0c84008893b0e960fec016802f06a20efa04fc14d0265013e331815b009d025600b9063061a13a41b7809506b100be017803f01ca19c204dc00d0e4d01ce24680aa80df314c62881f1189d009e02b86ac801b00340f3802680cf05b44b38aa4804f003404f80a10146009c03986950316026c50a4027802616cc1e580670be2015c0b68d3f1f0206cc2a080270c0e01bc00f40a3801a079c69f85f10026015c095805107c607ca028c05104aa0592028c00900a205ca050c7770019027e00681e7011102760578358812b12240264089802e0862006c01b0112015c04a8cb5013a36b4196800c813b015c04a8cb5001a015c04a808902523b1c1f1823f1d0100360068ec08133060c652409783063a3204ac0890ae602546d68b6d00e604b41818f7d044233141f08f06812b15cc7f74093802e073a044c0890123015c03b40898036368412a8d3f1b5901ce1e9801b03ce35a2035c06b00260c82036c01b1d9d01ae02c801b0026367202cc00d003631ea02bc01b0005014e00b8d44808707ec18c4033856e094200fc0210bc100160048709190a0c04632400380060c1c2ba81c7066600140a582b70335001600181c70b0e0c1c0d6804f000615d4039400380ae00cc00182730786010c1214003806600146d6857915ca1bb412180030a72010c036839f035a067a002c0590066022400f861f01c6368403584a5000a024426885af20360e6402987d6812303e40c88e8480b301ac002801f1b420bc402c81fd1a3501ae0448da2806704b46d480330112015c770801f03f200146d088650ede069468d81cd0b0a068c77e83a7023a32fc0648dad0b3e0e840fb4033806636a402b8d81003e3684048806b02fd02467718cb9003e108c6d0405785e2015c02c8d1a80af015c002403398f600cc002801f1b42369c18e807f1a35023e8358dac811b03a4662408b8bf636b2002cd9f000a367c1ba85588113022400b8d9e8113007c6d0808b03d636740448d1b01170bdc02c4089803e02b46d04057803e015a000c001210d0216000808a81030004111407f80021aa203dc001208101e6000846680e30004115402f800200ba008c001002101be00085ea80d3000408a406780020bb202ec0010b51016600080f080ab000405f404d80021032022c001082100fe0008412805b000405e402b8002030a003c001000d007e0008626803b002460e401985a6063a00ac1d70209002e000847a800b36740058001000a189c6d0400586ba006410940018036007400082270002007400d822500020014080801d01d90016002801d0036000416685aa800b006c00e8015009a011400f81511b52088422480b7023201640ea8005029a04c40a286010b62) (ReplayFast.packedGroup 5 0x5c05a8dac801700b401a801b0002009a004c02b006a006c000810f1ad1001e00280350056006c0008cbf021e00dc0a78c928007000c0158121006a000c01583750036000400386eb005a00ac00680010036004a003c0350002000c01583750036001c58c8009003a31ea004c01b000236a41848325061a1054004801b00020dd42d54009834e16840ca4007806a01ec1bf80350002021c09b8035000600ac0038537000a0c7c192830b06fe006c0008da9010e03ac09e80091b5a129478086af1df50026016831f064a03ac185801b000236a40438c7b084e3c1c3578f04800f00d4001802b06fe00040438375027a001402b830b0036000418f83531db2110c2cd800b0029000e01a8007001a03a401680010006006c76d800d1a3607640438183021e3a440a78e3c800700b4006800f00360c3c000800300fe01a404381dd1b01001e01a80050002006c00480071835002600d800100120234006c005003600046d1400781d23082000c007001a052c10683cb000200440b0400d805a00040d1820a800f0004003807b02da00fc0204007800a0004006835705e2001c11c818b0e4e28540a8802d04a62ffc8358c00800f0024002802d00020d5c1788c8718fe32246468253000e08b4384400d800a015c016800107a608e43bb807b142a02cc0c580070d2a072c06380450e4e06c433182dd02121a4408981a3010a018c037805d01e60ca4384805118a9001e07480df00550006178800703ce011c0008043005a060c4a24007801a08ec0ab800700320092003c057005a001400687770042007c117800708c20ce419d803103ce08440f0802f029a080c0a581a3005204d401c826b036e018449d80fb08620c8c1d0803318c200246894033805a00cc0048d151a1a0ea467f403398ba2f6c3128c50805f00343bb822f0476058c0f382110d2a06e450a402980ae048401e402580ae1ddc11d816907d6118400380310242166c01e80a7005d007e02b800d024208ec0ab816902c611841928777000e00c401e83eb005200942cd81bb014e03ec00c8021003d00a602b800d0eee08ec0b483eb000e048401e815702c61184192803103ce166c05381e101f60064010822f001230d461b81951871009602b800d0eee08ec0b483eb000e048401e815702c6118419280310b36029c0f080fb058a006401d801f845e0192006c1e70e4e0844006805f02910036006816d00560014186841506120c9411c807d0cb21a5411783d2801b01240b7815700f600a41f3804b001a2b9402b800500f6052c01e8169035e0b440b783e7036a07940198157038203ec097822f004a04e400f8537085a)) (q (ReplayFast.packedGroup 1 0x160028022800f0484003802d000a00d400d800100060bc4005814f00123b5477e865704d6023a005c02d003600d400080030bc60bc400581a903da) (ReplayFast.packedGroup 0 0x5006a0004003808700360bc4001906b0115))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28895 : (runProg 6 (evenMask 217) (s28895,get4 s28895 0) p28895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h67 h70 h74 h82 h89 h114 h115 h118 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s28895 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5845,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2115,(R (R Z6763 u10 10) u74 74),Z2115,Z2115⟩,⟨Z3052,(R (R (R Z7273 u10 10) u74 74) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z379,Z5145,Z379,Z379⟩,⟨(R Z1513 u89 89),(R Z6068 u70 70),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2259 48),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7411,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z670,(R Z5372 u127 127),Z670,Z670⟩,⟨(R u2 Z1730 2),Z6310,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2429 112),(R Z7015 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3578,Z7616,Z3578,Z3578⟩⟩,⟨⟨Z1044,Z5700,Z1044,Z1044⟩,⟨Z1927,(R Z6552 u118 118),Z1927,Z1927⟩,⟨Z2749,(R (R Z7189 u10 10) u74 74),Z2749,Z2749⟩,Z3830⟩⟩,⟨⟨⟨Z185,Z4916,Z185,Z185⟩,⟨Z1376,Z5866,Z1376,Z1376⟩,⟨(R Z2159 u10 10),Z6816,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3107,(R Z7296 u89 89),Z3107,Z3107⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5197,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z6148,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2308,(R Z6930 u70 70),Z2308,Z2308⟩,⟨Z3385,(R Z7437 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z765,Z5462,Z765,Z765⟩,⟨(R (R Z1815 u67 67) u115 115),Z6402,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z7043 u10 10) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3647,Z7667,Z3647,Z3647⟩⟩,⟨⟨(R Z1094 u81 81),(R Z5724 u127 127),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1977,Z6604,Z1977,Z1977⟩,⟨Z2852,(R (R Z7219 u10 10) u74 74),Z2852,Z2852⟩,Z3866⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5057,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u32 Z1420 32),(R (R Z5964 u10 10) u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,Z6846,Z2201,Z2201⟩,⟨Z3151,(R Z7332 u89 89),Z3151,Z3151⟩⟩,⟨⟨(R Z563 u67 67),Z5259,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1601 96),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,(R (R Z6966 u70 70) u118 118),Z2342,Z2342⟩,⟨Z3445,Z7568,Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5540,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1850,Z6448,Z1850,Z1850⟩,⟨Z2645,(R Z7107 u89 89),Z2645,Z2645⟩,⟨Z3699,(R Z7710 u89 89),Z3699,Z3699⟩⟩,⟨⟨(R u119 Z1181 119),(R Z5749 u127 127),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2019 119),(R Z6680 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2959,(R (R Z7237 u10 10) u74 74),Z2959,Z2959⟩,Z3885⟩⟩,⟨⟨⟨Z336,Z5083,Z336,Z336⟩,⟨(R u96 Z1458 96),Z6024,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,Z6881,Z2232,Z2232⟩,⟨Z3190,(R Z7351 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z628,Z5293,Z628,Z628⟩,⟨(R u96 Z1651 96),(R (R Z6232 u10 10) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),(R (R Z6986 u70 70) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3515,Z7590,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z5652 u127 127),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1892 u33 33),(R Z6504 u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2680 u114 114),Z7155,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3764,Z7801,Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1218 32),Z5805,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6737 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2998 u114 114),(R (R Z7255 u10 10) u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4854,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1333 u10 10) u18 18),(R Z5852 u127 127),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2128,Z6776,Z2128,Z2128⟩,⟨Z3061,(R (R (R Z7278 u10 10) u74 74) u118 118),Z3061,Z3061⟩⟩,⟨⟨Z404,(R Z5164 u127 127),Z404,Z404⟩,⟨(R Z1517 u89 89),(R Z6076 u70 70),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z6911 u10 10) u70 70) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3320,Z7415,Z3320,Z3320⟩⟩,⟨⟨Z695,Z5410,Z695,Z695⟩,⟨(R (R Z1761 u66 66) u114 114),Z6315,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2436 112),(R Z7020 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3614,Z7632,Z3614,Z3614⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5705,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1934,Z6572,Z1934,Z1934⟩,⟨(R Z2756 u50 50),(R (R Z7193 u10 10) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4993,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1395,(R Z5870 u127 127),Z1395,Z1395⟩,⟨Z2168,Z6822,Z2168,Z2168⟩,⟨Z3114,Z7305,Z3114,Z3114⟩⟩,⟨⟨Z541,Z5217,Z541,Z541⟩,⟨(R u96 Z1560 96),Z6164,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,(R (R Z6935 u70 70) u89 89),Z2314,Z2314⟩,⟨Z3395,Z7444,Z3395,Z3395⟩⟩,⟨⟨Z772,Z5476,Z772,Z772⟩,⟨Z1822,Z6411,Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R (R (R Z7048 u10 10) u74 74) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3654,Z7687,Z3654,Z3654⟩⟩,⟨⟨Z1105,Z5734,Z1105,Z1105⟩,⟨Z1988,Z6624,Z1988,Z1988⟩,⟨(R Z2865 u55 55),(R (R Z7224 u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3873⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5062,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u32 Z1430 32),(R Z5988 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z6853,Z2205,Z2205⟩,⟨(R Z3155 u127 127),Z7337,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z590,Z5263,Z590,Z590⟩,⟨(R u32 Z1628 32),(R (R Z6202 u10 10) u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2346,(R (R Z6971 u70 70) u89 89),Z2346,Z2346⟩,⟨Z3454,Z7575,Z3454,Z3454⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z5558 u127 127),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1857,Z6456,Z1857,Z1857⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7126 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3706,(R Z7732 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z1188,Z5753,Z1188,Z1188⟩,⟨(R u48 Z2032 48),Z6704,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7241 u10 10) u74 74) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4152⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5104,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1483,(R (R (R Z6034 u10 10) u70 70) u74 74),Z1483,Z1483⟩,⟨Z2237,(R Z6889 u70 70),Z2237,Z2237⟩,⟨(R Z3210 u118 118),Z7362,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z647,Z5305,Z647,Z647⟩,⟨(R u96 Z1655 96),Z6248,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R (R Z6991 u70 70) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3522,Z7596,Z3522,Z3522⟩⟩,⟨⟨(R u82 Z1016 82),Z5664,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1899,(R Z6524 u89 89),Z1899,Z1899⟩,⟨(R u49 Z2688 49),(R (R Z7175 u10 10) u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3771⟩,⟨⟨(R u96 Z1232 96),Z5809,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R (R Z6749 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R (R Z7259 u10 10) u74 74),Z3009,Z3009⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4860,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1360,Z5857,Z1360,Z1360⟩,⟨Z2134,Z6784,Z2134,Z2134⟩,⟨Z3078,(R (R (R Z7284 u10 10) u74 74) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u65 Z450 65),Z5183,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1523 32),(R Z6092 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z6916 u10 10) u70 70) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,Z7421,Z3328,Z3328⟩⟩,⟨⟨Z724,Z5415,Z724,Z724⟩,⟨(R (R Z1786 u33 33) u51 51),Z6322,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z7030 u70 70) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3618,(R Z7636 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1071,Z5709,Z1071,Z1071⟩,⟨Z1951,Z6578,Z1951,Z1951⟩,⟨(R u119 Z2823 119),(R (R (R Z7197 u10 10) u74 74) u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5007,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1407 u89 89),Z5922,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2183,(R Z6831 u89 89),Z2183,Z2183⟩,⟨Z3121,Z7322,Z3121,Z3121⟩⟩,⟨⟨Z548,Z5230,Z548,Z548⟩,⟨(R u32 Z1577 32),(R (R Z6174 u10 10) u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,(R Z6944 u70 70),Z2328,Z2328⟩,⟨Z3427,Z7460,Z3427,Z3427⟩⟩,⟨⟨Z777,Z5496,Z777,Z777⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨(R u112 Z2485 112),Z7053,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3665,(R Z7696 u89 89),Z3665,Z3665⟩⟩,⟨⟨Z1148,Z5741,Z1148,Z1148⟩,⟨(R Z2002 u55 55),(R Z6636 u118 118),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2924 113),(R (R Z7228 u10 10) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3877⟩⟩,⟨⟨⟨Z309,Z5066,Z309,Z309⟩,⟨(R u96 Z1444 96),Z5996,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,Z6860,Z2219,Z2219⟩,⟨Z3163,Z7342,Z3163,Z3163⟩⟩,⟨⟨(R Z612 u74 74),(R Z5267 u127 127),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1643 96),(R (R Z6212 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R (R Z6977 u70 70) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3467,(R Z7579 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5595,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1865,Z6468,Z1865,Z1865⟩,⟨Z2671,Z7131,Z2671,Z2671⟩,⟨Z3735,Z7739,Z3735,Z3735⟩⟩,⟨⟨(R u119 Z1192 119),(R Z5760 u127 127),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2041 48),(R Z6715 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2982,(R (R (R Z7246 u10 10) u74 74) u89 89),Z2982,Z2982⟩,Z4556⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5132,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1490,(R Z6042 u70 70),Z1490,Z1490⟩,⟨Z2241,(R Z6895 u70 70),Z2241,Z2241⟩,⟨Z3234,Z7375,Z3234,Z3234⟩⟩,⟨⟨Z658,(R Z5311 u127 127),Z658,Z658⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6264,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),(R Z7001 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3555,Z7603,Z3555,Z3555⟩⟩,⟨⟨Z1023,Z5674,Z1023,Z1023⟩,⟨Z1907,Z6534,Z1907,Z1907⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7179 u10 10) u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3794⟩,⟨⟨(R u96 Z1241 96),Z5814,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R (R Z6754 u10 10) u74 74),Z2084,Z2084⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7264 u10 10) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4903 u127 127),Z158,Z158⟩,⟨Z1372,(R Z5862 u127 127),Z1372,Z1372⟩,⟨Z2139,Z6810,Z2139,Z2139⟩,⟨Z3101,(R (R Z7291 u10 10) u74 74),Z3101,Z3101⟩⟩,⟨⟨Z519,Z5188,Z519,Z519⟩,⟨(R u32 Z1535 32),Z6112,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R Z6923 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,Z7425,Z3337,Z3337⟩⟩,⟨⟨Z747,Z5445,Z747,Z747⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6332 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z7038 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3639,Z7651,Z3639,Z3639⟩⟩,⟨⟨Z1082,Z5720,Z1082,Z1082⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z6584 u118 118),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7215 u10 10) u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5036,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1411,(R Z5956 u70 70),Z1411,Z1411⟩,⟨(R Z2187 u74 74),(R Z6837 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3130 u57 57),(R Z7327 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z557,Z5249,Z557,Z557⟩,⟨(R u32 Z1581 32),(R (R Z6185 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R Z6961 u70 70),Z2338,Z2338⟩,⟨Z3434,(R Z7482 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5503,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,Z6428,Z1845,Z1845⟩,⟨(R u113 Z2516 113),Z7079,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R Z7704 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1160,Z5745,Z1160,Z1160⟩,⟨(R u119 Z2015 119),(R Z6656 u118 118),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2936 113),(R (R Z7232 u10 10) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5070,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z6006,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2228,Z6866,Z2228,Z2228⟩,⟨Z3176,(R Z7346 u89 89),Z3176,Z3176⟩⟩,⟨⟨(R Z617 u74 74),Z5280,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1647 96),(R (R Z6228 u10 10) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R (R Z6982 u70 70) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3506,(R Z7585 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z5624 u127 127),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1869,Z6488,Z1869,Z1869⟩,⟨(R (R Z2675 u114 114) u115 115),Z7143,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3760,Z7751,Z3760,Z3760⟩⟩,⟨⟨(R u32 Z1206 32),(R Z5785 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),(R Z6725 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2993 u114 114),(R (R Z7250 u10 10) u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4712⟩⟩,⟨⟨⟨Z359,Z5140,Z359,Z359⟩,⟨Z1506,(R (R Z6060 u70 70) u89 89),Z1506,Z1506⟩,⟨(R u48 Z2249 48),(R (R (R Z6902 u10 10) u70 70) u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7382,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z666,Z5360,Z666,Z666⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨(R u48 Z2409 48),(R Z7006 u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3561,Z7611,Z3561,Z3561⟩⟩,⟨⟨(R u82 Z1030 82),(R Z5679 u127 127),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1920,Z6542,Z1920,Z1920⟩,⟨(R u113 Z2725 113),(R (R (R Z7183 u10 10) u74 74) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3817⟩,⟨⟨(R u96 Z1247 96),(R Z5837 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6758 u10 10) u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3047 u115 115) u127 127),(R (R Z7269 u10 10) u74 74),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,Z5847,Z1307,Z1307⟩,⟨Z2116,Z6767,Z2116,Z2116⟩,⟨Z3054,(R (R Z7275 u10 10) u74 74),Z3054,Z3054⟩⟩,⟨⟨(R Z400 u70 70),Z5146,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1514 u89 89),(R Z6070 u70 70),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2260 48),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7412 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z679,Z5373,Z679,Z679⟩,⟨(R (R Z1733 u33 33) u50 50),Z6312,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7016 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3593,Z7617,Z3593,Z3593⟩⟩,⟨⟨Z1057,Z5702,Z1057,Z1057⟩,⟨Z1930,Z6560,Z1930,Z1930⟩,⟨Z2750,(R (R Z7190 u10 10) u74 74),Z2750,Z2750⟩,Z3831⟩⟩,⟨⟨⟨Z186,Z4926,Z186,Z186⟩,⟨Z1380,(R Z5867 u127 127),Z1380,Z1380⟩,⟨(R Z2162 u10 10),Z6817,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3108,Z7301,Z3108,Z3108⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5203,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6150 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2309,(R Z6931 u70 70),Z2309,Z2309⟩,⟨Z3388,(R (R Z7439 u89 89) u118 118),Z3388,Z3388⟩⟩,⟨⟨Z767,(R Z5463 u127 127),Z767,Z767⟩,⟨(R (R Z1817 u67 67) u115 115),Z6404,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z7044 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3649,Z7670,Z3649,Z3649⟩⟩,⟨⟨Z1095,Z5727,Z1095,Z1095⟩,⟨Z1978,Z6608,Z1978,Z1978⟩,⟨Z2853,(R (R Z7220 u10 10) u74 74),Z2853,Z2853⟩,Z3868⟩⟩,⟨⟨⟨Z261,Z5058,Z261,Z261⟩,⟨(R u32 Z1424 32),Z5972,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,Z6848,Z2202,Z2202⟩,⟨(R Z3152 u127 127),Z7333,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R Z564 u67 67),Z5260,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1603 96),(R (R Z6194 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,(R Z6968 u70 70),Z2343,Z2343⟩,⟨Z3446,Z7570,Z3446,Z3446⟩⟩,⟨⟨(R u82 Z920 82),(R Z5541 u127 127),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1852,(R Z6450 u89 89),Z1852,Z1852⟩,⟨Z2646,(R Z7118 u89 89),Z2646,Z2646⟩,⟨Z3701,(R Z7711 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z1185,Z5750,Z1185,Z1185⟩,⟨(R u119 Z2020 119),(R Z6684 u118 118),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2962,(R (R (R Z7238 u10 10) u74 74) u89 89),Z2962,Z2962⟩,Z3886⟩⟩,⟨⟨⟨Z340,Z5092,Z340,Z340⟩,⟨Z1466,Z6026,Z1466,Z1466⟩,⟨Z2233,Z6883,Z2233,Z2233⟩,⟨Z3203,(R Z7352 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z634,Z5298,Z634,Z634⟩,⟨(R u96 Z1652 96),Z6236,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6987 u70 70) u89 89) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3517,(R Z7592 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z989,Z5658,Z989,Z989⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6508 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2681,Z7160,Z2681,Z2681⟩,⟨Z3765,(R Z7811 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u32 Z1219 32),(R Z5806 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6738,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R (R Z7256 u10 10) u74 74),Z2999,Z2999⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4857,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u82 Z1348 82),Z5853,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2130,Z6778,Z2130,Z2130⟩,⟨Z3074,(R (R Z7280 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨(R Z405 u70 70),Z5167,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1518 u89 89),(R Z6080 u70 70),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z6912 u10 10) u70 70) u74 74) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,Z7416,Z3322,Z3322⟩⟩,⟨⟨(R Z697 u10 10),(R Z5411 u127 127),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6316,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2456 48),(R Z7024 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3615,(R Z7633 u89 89),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z5706 u127 127),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1937,Z6574,Z1937,Z1937⟩,⟨(R Z2757 u50 50),(R (R Z7194 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4999,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1403,(R Z5871 u127 127),Z1403,Z1403⟩,⟨Z2170,Z6828,Z2170,Z2170⟩,⟨Z3115,Z7306,Z3115,Z3115⟩⟩,⟨⟨Z542,(R Z5221 u127 127),Z542,Z542⟩,⟨(R u32 Z1573 32),Z6168,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R Z6936 u70 70),Z2315,Z2315⟩,⟨Z3397,Z7452,Z3397,Z3397⟩⟩,⟨⟨Z773,Z5478,Z773,Z773⟩,⟨Z1828,Z6412,Z1828,Z1828⟩,⟨(R u112 Z2482 112),(R (R Z7050 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3656,(R Z7688 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R u82 Z1122 82),Z5738,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1990,Z6628,Z1990,Z1990⟩,⟨(R u119 Z2872 119),(R (R Z7225 u10 10) u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3874⟩⟩,⟨⟨⟨Z267,Z5063,Z267,Z267⟩,⟨(R u32 Z1431 32),Z5990,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,Z6854,Z2209,Z2209⟩,⟨Z3156,(R Z7338 u118 118),Z3156,Z3156⟩⟩,⟨⟨(R Z591 u10 10),Z5264,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1629 32),(R (R Z6204 u10 10) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2347,(R Z6972 u70 70),Z2347,Z2347⟩,⟨Z3456,Z7576,Z3456,Z3456⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5582,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1858,Z6460,Z1858,Z1858⟩,⟨(R (R Z2650 u50 50) u51 51),Z7128,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3708,Z7734,Z3708,Z3708⟩⟩,⟨⟨(R u119 Z1189 119),Z5757,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2035 48),Z6708,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7242 u10 10) u74 74) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4212⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5110,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1484,(R (R (R Z6036 u10 10) u70 70) u74 74),Z1484,Z1484⟩,⟨Z2238,(R (R Z6890 u70 70) u89 89),Z2238,Z2238⟩,⟨Z3223,Z7364,Z3223,Z3223⟩⟩,⟨⟨Z652,(R Z5306 u127 127),Z652,Z652⟩,⟨(R u96 Z1656 96),(R Z6252 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6992 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3524,Z7598,Z3524,Z3524⟩⟩,⟨⟨(R u82 Z1017 82),Z5668,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1901,(R Z6528 u89 89),Z1901,Z1901⟩,⟨(R u49 Z2698 49),(R (R Z7176 u10 10) u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3773⟩,⟨⟨(R u96 Z1235 96),Z5811,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R (R (R Z7260 u10 10) u74 74) u118 118),Z3018,Z3018⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),(R Z4875 u127 127),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1362,Z5858,Z1362,Z1362⟩,⟨Z2135,Z6786,Z2135,Z2135⟩,⟨Z3080,(R (R (R Z7285 u10 10) u74 74) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5184,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1531 32),(R Z6096 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z6919 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,Z7422,Z3331,Z3331⟩⟩,⟨⟨Z735,(R Z5417 u127 127),Z735,Z735⟩,⟨(R (R Z1787 u3 3) u33 33),Z6324,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2466 48),(R Z7034 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3619,(R (R Z7638 u89 89) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z1072,Z5710,Z1072,Z1072⟩,⟨Z1955,Z6579,Z1955,Z1955⟩,⟨(R u119 Z2829 119),(R (R Z7199 u10 10) u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5011 u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1408 u89 89),Z5930,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2184 u74 74),(R Z6832 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3125,Z7323,Z3125,Z3125⟩⟩,⟨⟨Z550,Z5236,Z550,Z550⟩,⟨(R u32 Z1578 32),(R (R Z6176 u10 10) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R Z6945 u70 70),Z2332,Z2332⟩,⟨Z3428,(R Z7469 u118 118),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5499,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1840,Z6420,Z1840,Z1840⟩,⟨(R u112 Z2487 112),Z7058,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3666,(R Z7697 u89 89),Z3666,Z3666⟩⟩,⟨⟨Z1149,(R Z5742 u127 127),Z1149,Z1149⟩,⟨(R u119 Z2006 119),Z6644,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2927 113),(R (R Z7229 u10 10) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3878⟩⟩,⟨⟨⟨Z310,Z5067,Z310,Z310⟩,⟨(R u96 Z1445 96),Z6000,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,Z6861,Z2223,Z2223⟩,⟨Z3166,(R Z7343 u89 89),Z3166,Z3166⟩⟩,⟨⟨(R Z613 u74 74),Z5268,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1644 96),(R (R (R Z6216 u10 10) u74 74) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R Z6979 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3500,(R Z7580 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5597 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1866,Z6472,Z1866,Z1866⟩,⟨Z2672,Z7134,Z2672,Z2672⟩,⟨Z3756,Z7740,Z3756,Z3756⟩⟩,⟨⟨(R u119 Z1193 119),Z5781,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2044 48),(R Z6716 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,(R (R (R Z7247 u10 10) u74 74) u89 89),Z2984,Z2984⟩,Z4572⟩⟩,⟨⟨⟨Z353,Z5135,Z353,Z353⟩,⟨Z1500,(R Z6044 u70 70),Z1500,Z1500⟩,⟨(R u48 Z2243 48),(R Z6898 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3235 u55 55),Z7376,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z659,(R Z5312 u127 127),Z659,Z659⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6268,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),(R Z7002 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3557,Z7604,Z3557,Z3557⟩⟩,⟨⟨Z1024,Z5676,Z1024,Z1024⟩,⟨Z1911,Z6535,Z1911,Z1911⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7180 u10 10) u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3799⟩,⟨⟨(R u96 Z1242 96),(R Z5815 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6755 u10 10) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3035,(R (R Z7265 u10 10) u74 74),Z3035,Z3035⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨Z159,Z4904,Z159,Z159⟩,⟨Z1373,Z5863,Z1373,Z1373⟩,⟨Z2141,Z6811,Z2141,Z2141⟩,⟨Z3103,(R (R Z7292 u10 10) u74 74),Z3103,Z3103⟩⟩,⟨⟨Z522,(R Z5189 u127 127),Z522,Z522⟩,⟨(R u96 Z1546 96),Z6120,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6926 u70 70),Z2295,Z2295⟩,⟨Z3339,Z7432,Z3339,Z3339⟩⟩,⟨⟨Z749,(R Z5453 u127 127),Z749,Z749⟩,⟨Z1796,Z6337,Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R (R Z7040 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3642,Z7659,Z3642,Z3642⟩⟩,⟨⟨(R Z1090 u81 81),Z5721,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1974 u70 70) u118 118),Z6592,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R (R Z7216 u10 10) u74 74) u89 89),(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5052,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1412 u89 89),(R (R Z5961 u10 10) u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2188 u74 74),(R Z6838 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3131 u57 57),Z7329,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z5253,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z6186 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,(R Z6962 u70 70),Z2339,Z2339⟩,⟨Z3436,Z7487,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5505 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,(R Z6432 u118 118),Z1846,Z1846⟩,⟨(R u113 Z2518 113),Z7080,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,(R Z7705 u89 89),Z3680,Z3680⟩⟩,⟨⟨(R Z1172 u55 55),(R Z5746 u127 127),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2016,Z6664,Z2016,Z2016⟩,⟨(R Z2942 u89 89),(R (R (R Z7233 u10 10) u74 74) u118 118),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3882⟩⟩,⟨⟨⟨Z329,Z5071,Z329,Z329⟩,⟨(R u96 Z1452 96),Z6008,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2229,Z6873,Z2229,Z2229⟩,⟨Z3181,(R Z7347 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z618,Z5281,Z618,Z618⟩,⟨(R u96 Z1648 96),(R (R Z6229 u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),(R (R Z6983 u70 70) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3510,(R Z7586 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5643,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1870,Z6492,Z1870,Z1870⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7147 u118 118),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3761,(R Z7762 u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u32 Z1209 32),Z5786,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),(R Z6728 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u114 114),(R (R Z7251 u10 10) u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4716⟩⟩,⟨⟨⟨Z366,Z5141,Z366,Z366⟩,⟨Z1507,(R Z6062 u70 70),Z1507,Z1507⟩,⟨(R u48 Z2253 48),(R (R (R Z6904 u10 10) u70 70) u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7390 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z667,(R Z5362 u127 127),Z667,Z667⟩,⟨Z1723,Z6300,Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R Z7007 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3564,Z7612,Z3564,Z3564⟩⟩,⟨⟨(R u82 Z1031 82),Z5687,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1922,Z6544,Z1922,Z1922⟩,⟨(R u113 Z2726 113),(R (R Z7185 u10 10) u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3823⟩,⟨⟨Z1255,Z5838,Z1255,Z1255⟩,⟨Z2110,(R (R (R Z6759 u10 10) u74 74) u118 118),Z2110,Z2110⟩,⟨(R Z3049 u115 115),(R (R Z7270 u10 10) u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z4848 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1311,Z5848,Z1311,Z1311⟩,⟨Z2119,(R Z6768 u89 89),Z2119,Z2119⟩,⟨Z3055,(R (R Z7276 u10 10) u74 74),Z3055,Z3055⟩⟩,⟨⟨(R Z401 u70 70),(R Z5147 u127 127),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1515 u89 89),(R Z6072 u70 70),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z6909 u10 10) u70 70) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7413,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z680,(R Z5381 u127 127),Z680,Z680⟩,⟨Z1749,Z6313,Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R (R Z7017 u70 70) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3595,(R Z7618 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5703,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1931,Z6564,Z1931,Z1931⟩,⟨Z2754,(R (R (R Z7191 u10 10) u74 74) u89 89),Z2754,Z2754⟩,Z3832⟩⟩,⟨⟨⟨Z187,Z4927,Z187,Z187⟩,⟨Z1385,(R Z5868 u127 127),Z1385,Z1385⟩,⟨Z2164,Z6819,Z2164,Z2164⟩,⟨Z3109,(R Z7302 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5211,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R Z6152 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,(R Z6933 u70 70),Z2312,Z2312⟩,⟨Z3393,(R Z7441 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z768,Z5464,Z768,Z768⟩,⟨Z1818,(R Z6408 u89 89),Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R (R Z7045 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3651,(R Z7680 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z1099,(R Z5731 u127 127),Z1099,Z1099⟩,⟨Z1981,(R Z6612 u118 118),Z1981,Z1981⟩,⟨(R Z2862 u55 55),(R (R Z7221 u10 10) u74 74),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3869⟩⟩,⟨⟨⟨Z262,Z5059,Z262,Z262⟩,⟨(R u32 Z1425 32),Z5980,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z6849,Z2203,Z2203⟩,⟨(R Z3153 u127 127),Z7335,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z565,Z5261,Z565,Z565⟩,⟨(R u96 Z1604 96),(R (R Z6198 u10 10) u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,(R Z6969 u70 70),Z2344,Z2344⟩,⟨Z3447,Z7571,Z3447,Z3447⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5543,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1854,(R Z6452 u89 89),Z1854,Z1854⟩,⟨Z2647,(R Z7119 u89 89),Z2647,Z2647⟩,⟨Z3703,(R Z7715 u89 89),Z3703,Z3703⟩⟩,⟨⟨Z1186,(R Z5751 u127 127),Z1186,Z1186⟩,⟨(R u119 Z2022 119),(R Z6686 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2965,(R (R (R Z7239 u10 10) u74 74) u89 89),Z2965,Z2965⟩,Z4124⟩⟩,⟨⟨⟨Z342,Z5096,Z342,Z342⟩,⟨Z1471,Z6028,Z1471,Z1471⟩,⟨Z2235,(R (R (R Z6884 u10 10) u70 70) u74 74),Z2235,Z2235⟩,⟨(R Z3206 u118 118),Z7353,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5303,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),Z6241,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R (R Z6989 u70 70) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3519,Z7594,Z3519,Z3519⟩⟩,⟨⟨Z999,Z5660,Z999,Z999⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6512 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2686 49),(R Z7166 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3767,Z7817,Z3767,Z3767⟩⟩,⟨⟨(R u32 Z1221 32),Z5807,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6741,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R (R Z7257 u10 10) u74 74),Z3005,Z3005⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4858 u127 127),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u82 Z1351 82),Z5855,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2131,(R Z6782 u89 89),Z2131,Z2131⟩,⟨Z3075,(R (R Z7281 u10 10) u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z443 65),Z5173,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1520 32),(R (R Z6084 u70 70) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,(R Z7418 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z721 u70 70),Z5413,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6318,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z7028 u70 70) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3616,(R Z7634 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z5707 u127 127),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1943,Z6576,Z1943,Z1943⟩,⟨(R Z2759 u50 50),(R (R Z7195 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z5001 u127 127),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1404,(R Z5872 u127 127),Z1404,Z1404⟩,⟨Z2176,(R Z6829 u89 89),Z2176,Z2176⟩,⟨Z3119,Z7320,Z3119,Z3119⟩⟩,⟨⟨Z544,Z5224,Z544,Z544⟩,⟨(R u32 Z1575 32),(R (R Z6170 u10 10) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R Z6937 u70 70),Z2319,Z2319⟩,⟨Z3399,Z7455,Z3399,Z3399⟩⟩,⟨⟨Z774,Z5479,Z774,Z774⟩,⟨Z1832,Z6415,Z1832,Z1832⟩,⟨(R u112 Z2483 112),(R (R Z7051 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3661,(R Z7691 u89 89),Z3661,Z3661⟩⟩,⟨⟨(R u82 Z1126 82),Z5739,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1995,Z6630,Z1995,Z1995⟩,⟨(R Z2892 u118 118),(R (R Z7226 u10 10) u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3875⟩⟩,⟨⟨⟨Z300,Z5064,Z300,Z300⟩,⟨(R u32 Z1432 32),Z5992,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2212,Z6855,Z2212,Z2212⟩,⟨(R Z3157 u127 127),Z7340,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z599,Z5265,Z599,Z599⟩,⟨(R u32 Z1636 32),(R (R Z6206 u10 10) u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),(R Z6974 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,Z7577,Z3460,Z3460⟩⟩,⟨⟨Z936,(R Z5583 u127 127),Z936,Z936⟩,⟨Z1859,Z6464,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),Z7129,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3710,Z7735,Z3710,Z3710⟩⟩,⟨⟨(R u119 Z1190 119),Z5758,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2038 48),Z6712,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R (R Z7243 u10 10) u74 74) u89 89) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4216⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5116,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1485,(R Z6038 u70 70),Z1485,Z1485⟩,⟨Z2239,(R Z6891 u70 70),Z2239,Z2239⟩,⟨Z3224,Z7370,Z3224,Z3224⟩⟩,⟨⟨Z656,Z5308,Z656,Z656⟩,⟨(R u96 Z1657 96),Z6258,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z6993 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3525,(R Z7600 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u82 Z1018 82),Z5669,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1905,(R Z6532 u89 89),Z1905,Z1905⟩,⟨(R u49 Z2699 49),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3774⟩,⟨⟨(R u96 Z1236 96),Z5812,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R (R Z6752 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7262 u10 10) u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z4899,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨Z1363,(R Z5859 u127 127),Z1363,Z1363⟩,⟨Z2136,(R Z6807 u89 89),Z2136,Z2136⟩,⟨Z3081,(R (R (R Z7286 u10 10) u74 74) u118 118),Z3081,Z3081⟩⟩,⟨⟨Z512,Z5185,Z512,Z512⟩,⟨(R u32 Z1532 32),(R Z6100 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R Z6920 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,(R Z7423 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z737,Z5427,Z737,Z737⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6328,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R Z7035 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3620,(R Z7642 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z1076,Z5712,Z1076,Z1076⟩,⟨(R Z1971 u118 118),Z6580,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R Z7200 u10 10) u74 74),(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5013,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1409 u89 89),(R Z5934 u118 118),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2185 u74 74),(R Z6833 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3126 u57 57),Z7324,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z551,Z5242,Z551,Z551⟩,⟨(R u32 Z1579 32),(R (R Z6182 u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,(R Z6959 u70 70),Z2334,Z2334⟩,⟨Z3430,Z7473,Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5501,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1843,Z6422,Z1843,Z1843⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7073,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3668,(R Z7699 u89 89),Z3668,Z3668⟩⟩,⟨⟨Z1151,Z5743,Z1151,Z1151⟩,⟨Z2007,Z6648,Z2007,Z2007⟩,⟨(R u113 Z2930 113),(R (R Z7230 u10 10) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3879⟩⟩,⟨⟨⟨Z320,Z5068,Z320,Z320⟩,⟨(R u96 Z1446 96),Z6002,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,Z6862,Z2226,Z2226⟩,⟨Z3167,(R Z7344 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R Z614 u74 74),Z5269,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1645 96),(R (R Z6224 u10 10) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6980 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3503,(R Z7581 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5603,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1867,(R Z6476 u118 118),Z1867,Z1867⟩,⟨Z2673,Z7135,Z2673,Z2673⟩,⟨Z3758,(R Z7743 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u119 Z1194 119),(R Z5782 u127 127),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2045 48),(R Z6718 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R (R Z7248 u10 10) u74 74),Z2985,Z2985⟩,Z4596⟩⟩,⟨⟨⟨Z354,(R Z5137 u127 127),Z354,Z354⟩,⟨Z1501,(R Z6052 u70 70),Z1501,Z1501⟩,⟨(R u48 Z2247 48),(R Z6899 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3236 u55 55),(R Z7378 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z660,Z5353,Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6276 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7003 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3559,Z7605,Z3559,Z3559⟩⟩,⟨⟨(R u82 Z1027 82),Z5677,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1912,Z6536,Z1912,Z1912⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7181 u10 10) u74 74),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3810⟩,⟨⟨(R u96 Z1244 96),(R Z5816 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6756 u10 10) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3041,(R (R Z7266 u10 10) u74 74),Z3041,Z3041⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨Z161,Z4910,Z161,Z161⟩,⟨Z1374,Z5864,Z1374,Z1374⟩,⟨Z2142,Z6812,Z2142,Z2142⟩,⟨Z3104,Z7294,Z3104,Z3104⟩⟩,⟨⟨Z531,(R Z5191 u127 127),Z531,Z531⟩,⟨(R u96 Z1547 96),(R Z6128 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2300,(R (R Z6927 u70 70) u118 118),Z2300,Z2300⟩,⟨Z3341,(R Z7434 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z761,Z5455,Z761,Z761⟩,⟨(R Z1812 u115 115),Z6344,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z7041 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3644,(R Z7662 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R Z1091 u81 81),Z5722,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6596,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R Z7217 u10 10) u74 74),(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩,Z3863⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5053 u127 127),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 Z1414 32),(R (R Z5962 u10 10) u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,⟨Z3141,Z7330,Z3141,Z3141⟩⟩,⟨⟨(R Z560 u67 67),Z5255,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1599 96),(R (R Z6188 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R Z6963 u70 70),Z2340,Z2340⟩,⟨Z3437,Z7488,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5508 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1847,Z6440,Z1847,Z1847⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7096 u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3684,(R Z7706 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z1177,Z5747,Z1177,Z1177⟩,⟨(R u119 Z2017 119),Z6668,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2946,(R (R Z7235 u10 10) u74 74),Z2946,Z2946⟩,Z3883⟩⟩,⟨⟨⟨Z330,(R Z5072 u127 127),Z330,Z330⟩,⟨(R u96 Z1456 96),(R Z6012 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2230,(R Z6875 u118 118),Z2230,Z2230⟩,⟨Z3182,(R (R Z7348 u89 89) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z621,Z5283,Z621,Z621⟩,⟨(R u96 Z1649 96),(R (R Z6230 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R (R Z6984 u70 70) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3512,(R Z7587 u89 89),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5645,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1871,(R Z6496 u89 89),Z1871,Z1871⟩,⟨(R (R Z2677 u114 114) u115 115),Z7151,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3762,Z7774,Z3762,Z3762⟩⟩,⟨⟨(R u32 Z1215 32),(R Z5788 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R Z6730 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2996 u114 114),(R (R (R Z7252 u10 10) u74 74) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨Z377,Z5143,Z377,Z377⟩,⟨Z1508,(R Z6064 u70 70),Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R (R (R Z6905 u10 10) u70 70) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7395,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z668,Z5368,Z668,Z668⟩,⟨(R u2 Z1725 2),Z6304,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2411 48),(R Z7009 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3566,(R Z7613 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z1040,(R Z5692 u127 127),Z1040,Z1040⟩,⟨Z1923,Z6546,Z1923,Z1923⟩,⟨Z2736,(R (R Z7186 u10 10) u74 74),Z2736,Z2736⟩,Z3828⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5840,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2112,(R (R Z6761 u10 10) u74 74),Z2112,Z2112⟩,⟨(R (R Z3050 u115 115) u127 127),(R (R Z7271 u10 10) u74 74),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩,Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4849,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1314,(R Z5849 u127 127),Z1314,Z1314⟩,⟨Z2121,(R Z6774 u118 118),Z2121,Z2121⟩,⟨Z3060,(R (R Z7277 u10 10) u74 74),Z3060,Z3060⟩⟩,⟨⟨(R Z403 u70 70),Z5152,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1516,(R Z6074 u70 70),Z1516,Z1516⟩,⟨(R u112 Z2269 112),(R (R (R Z6910 u10 10) u70 70) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,Z7414,Z3318,Z3318⟩⟩,⟨⟨(R Z694 u10 10),(R Z5389 u127 127),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1759 u114 114),Z6314,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2434 112),(R Z7019 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3613,(R Z7625 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R Z1064 u17 17),(R Z5704 u127 127),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1932,Z6568,Z1932,Z1932⟩,⟨(R Z2755 u50 50),(R (R Z7192 u10 10) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4932,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1394,Z5869,Z1394,Z1394⟩,⟨Z2167,Z6821,Z2167,Z2167⟩,⟨Z3113,Z7304,Z3113,Z3113⟩⟩,⟨⟨Z539,Z5213,Z539,Z539⟩,⟨(R u96 Z1559 96),Z6160,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,(R Z6934 u70 70),Z2313,Z2313⟩,⟨Z3394,(R Z7442 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z769,Z5473,Z769,Z769⟩,⟨Z1821,Z6409,Z1821,Z1821⟩,⟨(R u112 Z2480 112),(R (R Z7046 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3653,(R Z7681 u118 118),Z3653,Z3653⟩⟩,⟨⟨Z1104,Z5733,Z1104,Z1104⟩,⟨Z1984,Z6620,Z1984,Z1984⟩,⟨(R Z2864 u55 55),(R (R (R Z7222 u10 10) u74 74) u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3870⟩⟩,⟨⟨⟨Z263,Z5061,Z263,Z263⟩,⟨(R u32 Z1426 32),Z5984,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,(R Z6851 u118 118),Z2204,Z2204⟩,⟨(R Z3154 u127 127),Z7336,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R Z588 u10 10),Z5262,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1606 96),(R (R Z6200 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,(R Z6970 u70 70),Z2345,Z2345⟩,⟨Z3452,(R Z7573 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5557,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1856,Z6454,Z1856,Z1856⟩,⟨Z2648,(R Z7122 u89 89),Z2648,Z2648⟩,⟨Z3704,(R (R Z7725 u89 89) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u119 Z1187 119),(R Z5752 u127 127),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2025,(R Z6688 u118 118),Z2025,Z2025⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7240 u10 10) u74 74) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4148⟩⟩,⟨⟨⟨Z346,(R Z5101 u127 127),Z346,Z346⟩,⟨Z1477,(R Z6030 u70 70),Z1477,Z1477⟩,⟨Z2236,(R Z6885 u70 70),Z2236,Z2236⟩,⟨(R Z3208 u118 118),Z7360,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5304,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1654 96),Z6244,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R (R Z6990 u70 70) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3521,Z7595,Z3521,Z3521⟩⟩,⟨⟨(R Z1015 u18 18),Z5661,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6516 u89 89) u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2687 49),(R (R Z7173 u10 10) u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3769⟩,⟨⟨(R u96 Z1229 96),Z5808,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R (R Z6748 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R (R Z7258 u10 10) u74 74),Z3006,Z3006⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨Z141,Z4859,Z141,Z141⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5856 u127 127),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2133,Z6783,Z2133,Z2133⟩,⟨Z3077,(R (R Z7282 u10 10) u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u65 Z447 65),Z5179,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1522 32),(R Z6089 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z5414 u127 127),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1765,Z6320,Z1765,Z1765⟩,⟨(R u48 Z2458 48),(R (R Z7029 u70 70) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3617,(R Z7635 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z1070,Z5708,Z1070,Z1070⟩,⟨Z1946,Z6577,Z1946,Z1946⟩,⟨(R u119 Z2817 119),(R (R Z7196 u10 10) u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3855⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5002,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1406,Z5914,Z1406,Z1406⟩,⟨Z2179,(R Z6830 u89 89),Z2179,Z2179⟩,⟨Z3120,(R Z7321 u89 89),Z3120,Z3120⟩⟩,⟨⟨Z545,Z5225,Z545,Z545⟩,⟨(R u32 Z1576 32),(R (R Z6172 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R Z6940 u70 70),Z2326,Z2326⟩,⟨Z3424,Z7458,Z3424,Z3424⟩⟩,⟨⟨Z775,(R Z5480 u127 127),Z775,Z775⟩,⟨Z1834,Z6416,Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R (R Z7052 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3663,(R Z7695 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R (R Z1145 u70 70) u118 118),Z5740,(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1999,Z6632,Z1999,Z1999⟩,⟨(R u113 Z2921 113),(R (R (R Z7227 u10 10) u74 74) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩⟩,⟨⟨⟨Z308,Z5065,Z308,Z308⟩,⟨(R u96 Z1440 96),Z5994,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z6857,Z2217,Z2217⟩,⟨Z3158,Z7341,Z3158,Z3158⟩⟩,⟨⟨Z600,Z5266,Z600,Z600⟩,⟨(R u32 Z1642 32),(R (R Z6208 u10 10) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),(R Z6976 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R Z7578 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z5586 u127 127),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1860,Z6466,Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),Z7130,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3722,Z7738,Z3722,Z3722⟩⟩,⟨⟨Z1191,Z5759,Z1191,Z1191⟩,⟨(R u48 Z2039 48),(R (R (R Z6714 u10 10) u70 70) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2976,(R (R (R Z7245 u10 10) u74 74) u89 89),Z2976,Z2976⟩,Z4536⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5122,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1486,(R Z6040 u70 70),Z1486,Z1486⟩,⟨Z2240,(R Z6894 u70 70),Z2240,Z2240⟩,⟨(R Z3233 u55 55),(R Z7372 u118 118),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z657,(R Z5309 u127 127),Z657,Z657⟩,⟨(R u96 Z1658 96),Z6260,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z6998 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3540,Z7602,Z3540,Z3540⟩⟩,⟨⟨(R u82 Z1019 82),(R Z5671 u127 127),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1906,Z6533,Z1906,Z1906⟩,⟨(R u49 Z2700 49),(R (R Z7178 u10 10) u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3793⟩,⟨⟨(R u96 Z1238 96),(R Z5813 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R (R (R Z6753 u10 10) u74 74) u89 89),Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7263 u10 10) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,(R Z4767 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 Z157 2),(R Z4900 u127 127),(R u2 Z157 2),(R u2 Z157 2)⟩,⟨Z1364,Z5860,Z1364,Z1364⟩,⟨Z2138,Z6808,Z2138,Z2138⟩,⟨Z3099,(R (R Z7290 u10 10) u74 74),Z3099,Z3099⟩⟩,⟨⟨Z518,(R Z5186 u127 127),Z518,Z518⟩,⟨(R u32 Z1533 32),(R (R Z6104 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R (R Z6921 u70 70) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,Z7424,Z3335,Z3335⟩⟩,⟨⟨Z740,Z5429,Z740,Z740⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6330 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z7037 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3632,Z7644,Z3632,Z3632⟩⟩,⟨⟨Z1077,Z5714,Z1077,Z1077⟩,⟨(R Z1972 u70 70),(R Z6582 u118 118),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R Z7201 u10 10) u74 74),(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5028 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1410 u89 89),Z5950,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2186 u74 74),(R Z6836 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3128 u57 57),Z7325,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z554,Z5247,Z554,Z554⟩,⟨(R u32 Z1580 32),(R (R Z6184 u10 10) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,(R (R Z6960 u70 70) u89 89),Z2335,Z2335⟩,⟨Z3433,Z7478,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5502 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1844,Z6424,Z1844,Z1844⟩,⟨(R u113 Z2515 113),Z7076,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3670,(R Z7702 u89 89),Z3670,Z3670⟩⟩,⟨⟨Z1159,Z5744,Z1159,Z1159⟩,⟨(R u119 Z2009 119),Z6652,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2933 113),(R (R Z7231 u10 10) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5069,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z6004,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2227,Z6863,Z2227,Z2227⟩,⟨Z3175,(R Z7345 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z616,Z5272,Z616,Z616⟩,⟨(R u96 Z1646 96),(R (R Z6226 u10 10) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6981 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3505,(R (R Z7583 u89 89) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z967,Z5608,Z967,Z967⟩,⟨Z1868,Z6484,Z1868,Z1868⟩,⟨Z2674,Z7139,Z2674,Z2674⟩,⟨Z3759,Z7748,Z3759,Z3759⟩⟩,⟨⟨Z1195,Z5784,Z1195,Z1195⟩,⟨(R u48 Z2047 48),(R Z6722 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R (R Z7249 u10 10) u74 74),Z2988,Z2988⟩,Z4604⟩⟩,⟨⟨⟨Z356,Z5138,Z356,Z356⟩,⟨Z1502,(R Z6056 u70 70),Z1502,Z1502⟩,⟨(R u48 Z2248 48),(R (R (R Z6901 u10 10) u70 70) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,Z7381,Z3264,Z3264⟩⟩,⟨⟨Z665,Z5359,Z665,Z665⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6288,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R (R Z7004 u70 70) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3560,Z7610,Z3560,Z3560⟩⟩,⟨⟨(R u82 Z1029 82),Z5678,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1919,Z6540,Z1919,Z1919⟩,⟨(R u113 Z2724 113),(R (R Z7182 u10 10) u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3813⟩,⟨⟨(R u96 Z1245 96),(R Z5834 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6757 u10 10) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3046 u115 115) u127 127),(R (R (R Z7267 u10 10) u74 74) u118 118),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨Z184,Z4915,Z184,Z184⟩,⟨Z1375,(R Z5865 u127 127),Z1375,Z1375⟩,⟨Z2144,Z6815,Z2144,Z2144⟩,⟨Z3105,Z7295,Z3105,Z3105⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z5192 u127 127),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z6140,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,(R Z6929 u70 70),Z2306,Z2306⟩,⟨Z3384,(R Z7435 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z764,Z5459,Z764,Z764⟩,⟨(R (R Z1814 u67 67) u115 115),Z6348,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),(R (R (R Z7042 u10 10) u74 74) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3645,Z7666,Z3645,Z3645⟩⟩,⟨⟨(R Z1093 u81 81),Z5723,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1976 u70 70) u118 118),Z6600,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2840,(R (R Z7218 u10 10) u74 74),Z2840,Z2840⟩,Z3864⟩⟩,⟨⟨⟨(R u2 Z258 2),(R Z5056 u127 127),(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u32 Z1419 32),(R (R Z5963 u10 10) u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2192,Z6841,Z2192,Z2192⟩,⟨Z3150,Z7331,Z3150,Z3150⟩⟩,⟨⟨(R Z562 u67 67),Z5258,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1600 96),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,(R Z6964 u70 70),Z2341,Z2341⟩,⟨Z3439,(R Z7567 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5537,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1848,Z6444,Z1848,Z1848⟩,⟨Z2628,Z7104,Z2628,Z2628⟩,⟨Z3697,(R (R Z7707 u89 89) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u119 Z1178 119),Z5748,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2018,Z6672,Z2018,Z2018⟩,⟨Z2958,(R (R Z7236 u10 10) u74 74),Z2958,Z2958⟩,Z3884⟩⟩,⟨⟨⟨Z335,Z5077,Z335,Z335⟩,⟨(R u96 Z1457 96),Z6020,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2231,(R Z6877 u118 118),Z2231,Z2231⟩,⟨Z3184,(R Z7350 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z622,Z5287,Z622,Z622⟩,⟨(R u96 Z1650 96),(R (R Z6231 u10 10) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),(R (R Z6985 u70 70) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3514,Z7588,Z3514,Z3514⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z5649 u127 127),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1873,(R Z6500 u89 89),Z1873,Z1873⟩,⟨(R (R Z2678 u114 114) u115 115),Z7152,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3763,Z7784,Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1216 32),Z5803,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6731 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2997 u114 114),(R (R Z7254 u10 10) u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4724⟩⟩,⟨⟨⟨Z378,Z5144,Z378,Z378⟩,⟨Z1512,(R Z6066 u70 70),Z1512,Z1512⟩,⟨(R u48 Z2255 48),(R (R (R (R Z6906 u10 10) u70 70) u74 74) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7397,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z669,Z5371,Z669,Z669⟩,⟨(R u2 Z1727 2),(R Z6308 u89 89),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2428 112),(R Z7013 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3575,Z7615,Z3575,Z3575⟩⟩,⟨⟨Z1042,Z5695,Z1042,Z1042⟩,⟨Z1924,Z6548,Z1924,Z1924⟩,⟨Z2748,(R (R Z7187 u10 10) u74 74),Z2748,Z2748⟩,Z3829⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5842 u127 127),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2113,(R (R Z6762 u10 10) u74 74),Z2113,Z2113⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z7272 u10 10) u74 74),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,(R Z4812 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28895 ok28895)
