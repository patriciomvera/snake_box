import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36273 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3162443) (lf 7748515301152875118618) (lf 286731)) (node (lf 128104447385737) (lf 9371927859933582409756) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 1044923633363648520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621357445551554600) (lf 891787497708077064) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 25839664226315) (lf 3539321) (lf 1044926379994791974) (lf 25839664226315)) (node (lf 29140480991253) (lf 9150512894450206359592) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211795902611) (lf 108860308766740) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537923153974) (lf 9002749775282748817420) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 972878685320454280) (lf 1144026468625399884) (lf 9076897071433748742214) (lf 972878685320454280)) (node (lf 138001528610971) (lf 9372080995515052818484) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 17248337958) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 90169483231246) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319065) (lf 8043591147639215128600) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9372081008709192351820) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 1108019659557224564) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 1107976775717404692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 127553684439066) (lf 40134926016521)) (node (lf 33538124849165) (lf 8043600158137004769310) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052440094493409292) (lf 1157532865769537548) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8523751503) (lf 115457848393736) (lf 8523751503) (lf 8523751503))) (node (node (lf 9346855575561) (lf 107212047671312) (lf 9076843010646034153510) (lf 9346855575561)) (node (lf 1499191) (lf 9371900847131911159852) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 747686059164614682) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968232630) (lf 1098955282677383180) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 102814874558611) (lf 6862891436130552741904) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 8855419040162426601526) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978131) (lf 891820483057057825) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105585) (lf 1107963581577969678) (lf 2105585) (lf 2105585))) (node (node (lf 125906229469349) (lf 6862900449926877265948) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 9298140914424935563348) (lf 117111747289221) (lf 117111747289221)) (node (lf 729169) (lf 5682236760618164142088) (lf 729169) (lf 729169)) (node (lf 3309863) (lf 1044943972181000212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900803498022609028) (lf 3260771) (lf 9002758795676143108132) (lf 900803498022609028)) (node (lf 97318524477583) (lf 9298140884738121613342) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059751022790) (lf 1157509776159227918) (lf 122059751022790) (lf 122059751022790)) (node (lf 16443662547) (lf 78074720927756) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 819740897712562204) (lf 1107994367903711282) (lf 1269907)) (node (lf 1107989974287311014) (lf 9298086850338686091310) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269653364932) (lf 1157552657918656538) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641107641) (lf 9224317869750525509644) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663781805736280084) (lf 7822320286348798918672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 8043744288718243676218) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 945864784204152902) (lf 138003407855771) (lf 138003407855771)) (node (lf 3514795) (lf 9224416950041839468558) (lf 3514795) (lf 3514795))) (node (node (lf 100617059377319) (lf 8043555121041219354652) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 9372026973210245202010) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 891787497707831304) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 16778215444) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9887797121270329483274) (lf 3482023) (lf 9224254832549881741348) (lf 9887797121270329483274)) (node (lf 11879702673) (lf 7379535391378320605224) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 1107974028549603342) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 6051225687487578062860) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282224787) (lf 981891932828155950) (lf 127556503011396) (lf 12282224787)) (node (lf 16711622837) (lf 7822338320538517733428) (lf 16711622837) (lf 16711622837)) (node (lf 16577667287) (lf 1157552658589745188) (lf 16577667287) (lf 16577667287)) (node (lf 1144052860663513274) (lf 1098956382188765198) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 86441664369572614550798350) (lf 7379400274593406222360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 8855401035659521736776) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 1098993768604794962) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 1125984577425457172) (lf 3178773) (lf 3178773))) (node (node (lf 57728185999397) (lf 8855256896282189807644) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 141296371138568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 9076491713382424199176) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 7305658335394219212826) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 9076680874462378754074) (lf 1597587)) (node (lf 8560118009301034123428) (lf 6641584558137745408030) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231051) (lf 1107974028146950152) (lf 5302231051) (lf 5302231051)) (node (lf 136904835915945) (lf 1098953083654127624) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863667727) (lf 3277179) (lf 1125991174495420454) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 9150548923247225389096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929206034056162730178) (lf 127554154201108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672183) (lf 7231871351402665394188) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029859676187) (lf 1144027568137027662) (lf 137453047332946) (lf 50029859676187)) (node (lf 4094124085) (lf 8855337975369133785142) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 107762944606258) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 7231871352502177021966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 417827) (lf 7379535382582227583000) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1157562559697469558) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 115454224252948) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188989886728962057) (lf 3539287) (lf 134150754304026) (lf 1188989886728962057)) (node (lf 11068316686594672459788) (lf 9297996769550045495326) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 990906280989720716) (lf 1157552656979132428) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 201219084517454) (lf 9076842994153359736840) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 26939175837705) (lf 756683904920084496) (lf 9224480013630762303526) (lf 26939175837705)) (node (lf 34638307680295) (lf 7379508373079091216430) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400518164) (lf 84671052791834) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 8560172032700990390284) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 7379409277394614468624) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091061) (lf 9150666024534118629430) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 945863684692525124) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 107761669537806) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565637) (lf 8043492070646436053020) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 9372026969911710318676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827037) (lf 7305550239107557474312) (lf 1827037) (lf 1827037)) (node (lf 3457321) (lf 1126008766681628692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006739467) (lf 3211625) (lf 945846087204618276) (lf 1006739467)) (node (lf 105015105872015) (lf 6715398561528040243240) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378695822) (lf 88520215904270) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007157) (lf 693631310173995020) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1080949679992365084) (lf 1098993765584617522) (lf 46731190542357)) (node (lf 8120639543) (lf 8855419035764380090414) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 1157559254988521498) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 135249326424076) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 9371846788543219826704) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051418) (lf 13288874054) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3211529) (lf 9076897040647423164430) (lf 3211529) (lf 3211529))) (node (node (lf 100067236446375) (lf 7379481341585722294300) (lf 100067236446375) (lf 100067236446375)) (node (lf 1035941177416278210) (lf 9372063014101892137072) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892581) (lf 1098953083653881864) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 6125057707475405668378) (lf 3506487) (lf 3506487)))) (node (node (node (lf 95118293082253) (lf 3342709) (lf 8560235096289913225252) (lf 95118293082253)) (node (lf 16174686381) (lf 7600959370658021179432) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 90170758299668) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 7305604284502109274124) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100066162573458) (lf 981891933230809140) (lf 137452107808836) (lf 100066162573458)) (node (lf 9150418326558640242840) (lf 8855364995867386429492) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14430134471) (lf 1157560355171254308) (lf 14430134471) (lf 14430134471)) (node (lf 1144052310303523002) (lf 6125012664882062114830) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 14966579355) (lf 7379409281792660979736) (lf 14966579355) (lf 14966579355)) (node (lf 1564833) (lf 9150566955237920948296) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 1157562557281550418) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 945846087204503572) (lf 3408153) (lf 3408153))) (node (node (lf 89464347826477860678565896) (lf 8855274910680699322396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 738678858701897736) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 7748371176069194350600) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 9002758790178584969242) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 13221568645) (lf 3490125) (lf 108861986488346) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 8043555122140730982430) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 181424653697034) (lf 141296639574028) (lf 181424653697034) (lf 181424653697034)) (node (lf 132506789159081) (lf 107761266884616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938927759) (lf 3416479) (lf 9076680881059448520742) (lf 96217938927759)) (node (lf 134702591025317) (lf 9372026945722454507560) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929206034056095482002) (lf 134151224066068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204310421719) (lf 9002758782482003574796) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 32437673615371) (lf 1117024657037197347) (lf 137455463252086) (lf 32437673615371)) (node (lf 4094074925) (lf 7896134305132256542774) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 141301337702450) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 9076545759876487626766) (lf 2105473) (lf 2105473))) (node (node (lf 1315075283132653602) (lf 8043681219631762702360) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 178126521434181) (lf 9150566958536455831630) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 6124949611188743929864) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 891820483057057812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92919001325701) (lf 3440993) (lf 9224470999834437779482) (lf 92919001325701)) (node (lf 11611185293) (lf 9371864810638310735902) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 1098966829160628236) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 9224479997138087886856) (lf 7584161841) (lf 7584161841))) (node (node (lf 79724190736521) (lf 819734300642795536) (lf 13153894450) (lf 79724190736521)) (node (lf 11437512784544570728486) (lf 8043618181331607306286) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134705007206611) (lf 882790198017556506) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 9224254819355742208012) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983818403986) (lf 7600842263873569800208) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341815) (lf 9372080996614564446262) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 13153894433) (lf 67626072694811) (lf 67626072694811)) (node (lf 3285391) (lf 9002902898769591320590) (lf 3285391) (lf 3285391))) (node (node (lf 1026919682362613892) (lf 9371657643955939688476) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 47834058006599) (lf 9298140915524447191126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 9002650693891923230728) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 1108000964973576212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122891) (lf 3244399) (lf 1107975676205875236) (lf 122891)) (node (lf 3288703017) (lf 9150368779262130241576) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 891801246435426318) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 882782497342128140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132481045) (lf 981891931754414110) (lf 1099005860212703282) (lf 1243039680132481045)) (node (lf 8120639529) (lf 9372062977818008420398) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907527) (lf 1157560354500165658) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243499579) (lf 738668406630416398) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224588) (lf 9150512881256066826256) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 9372026955618059157562) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 1107994370789785670) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 84665750994964) (lf 3211535) (lf 3211535))) (node (node (lf 1384489) (lf 7527082315773431414812) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 10805583892) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 6125012661583527231496) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 7748371185964799000602) (lf 3506491) (lf 3506491)))) (node (node (node (lf 774704907479523460) (lf 3309943) (lf 9224317882944665042980) (lf 774704907479523460)) (node (lf 32439284441139) (lf 8855337967672552390696) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 10804936724) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 9076491715581447454732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117659959279762) (lf 927851479636181027) (lf 9002956972751445442630) (lf 117659959279762)) (node (lf 67624193450035) (lf 9150548929844295155764) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577716439) (lf 882796797234806822) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792889672658288700) (lf 84671925010446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104910) (lf 6641602569237720039448) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9372081006510169096264) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 1157560359734657128) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 1107975676205760532) (lf 3522841) (lf 3522841))) (node (node (lf 128104447402149) (lf 8043681221830785957916) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 88519813251080) (lf 128107668906183) (lf 128107668906183)) (node (lf 1108013067185733798) (lf 9224110701968642834440) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3260743) (lf 891797393312727066) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 882795696314450053) (lf 3277139) (lf 8560235090792355086362) (lf 882795696314450053)) (node (lf 1523884) (lf 6862999530218191224862) (lf 1523884) (lf 1523884)) (node (lf 5436448837) (lf 747686058225090572) (lf 5436448837) (lf 5436448837)) (node (lf 8855486620552901755048) (lf 8560181037701221892104) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113260302041231) (lf 3359103) (lf 115459861659686) (lf 113260302041231)) (node (lf 134153036562613) (lf 9371765739143089799212) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327672045651) (lf 135248588226580) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310192311) (lf 891789696731332620) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404369013426501148682) (lf 1144052856904466556) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 9371873831031705026614) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 2105394) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 945833992576712718) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 9298239990318203011150) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 76974940848136) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 1098986069003108372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 7305658340891777351716) (lf 110511187435657)) (node (lf 3154436111) (lf 8043735266125826129950) (lf 3154436111) (lf 3154436111)) (node (lf 647183) (lf 88520215658510) (lf 647183) (lf 647183)) (node (lf 140753663295664) (lf 6124958620587021942796) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 6493974569610265067656) (lf 981891930814890000) (lf 945864778902454322) (lf 6493974569610265067656)) (node (lf 12819292327) (lf 7896134300734210031662) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 945844442769276954) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554777) (lf 9076689873965052117004) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537051025429) (lf 7379517363785671557136) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309039) (lf 8043708259921224646714) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 1157559257807093828) (lf 138003542139035) (lf 138003542139035)) (node (lf 3350935) (lf 9002956941965119864846) (lf 3350935) (lf 3350935))) (node (node (lf 10846928735012546469922) (lf 8043537106642709839900) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 179226167279687) (lf 9372026971011221946454) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 738665108095533064) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 1108013059601661972) (lf 3227955) (lf 3227955)))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 8560172045895129923620) (lf 24740957921293)) (node (lf 7583703081) (lf 8043600163634562908200) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1044923633766301710) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 9395404812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429659283) (lf 927836086473162787) (lf 7748524331441874059332) (lf 14429659283)) (node (lf 12416639129) (lf 9371765743541136310324) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 882795697723179044) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140411) (lf 891790796242714638) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52231030431771) (lf 9372080975723843518480) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 9150512912042392404040) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1044950573076250706) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 1044919782924828692) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241189) (lf 8855247889082935050268) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 1157502079175065608) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 7748326140072920563720) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 9076536759274302636058) (lf 3440961) (lf 3440961)))) (node (node (node (lf 918828892453707908) (lf 3424633) (lf 137449960325156) (lf 918828892453707908)) (node (lf 1378133375436873762) (lf 9371864816135868874792) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 185823505580115) (lf 107760797122580) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 7231862344203410636812) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107194376) (lf 1135017065582231587) (lf 9076843028238220197958) (lf 84628054252200188107194376)) (node (lf 16845873339) (lf 9371927873127721943092) (lf 16845873339) (lf 16845873339)) (node (lf 5973401673) (lf 1157540564095877158) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245757) (lf 738668407570071566) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 9298239989218691383372) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 16510099574) (lf 8523604059) (lf 8523604059)) (node (lf 3326235) (lf 945847186716147732) (lf 3326235) (lf 3326235))) (node (node (lf 128105521160359) (lf 9371900838335818137628) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 1157532865501102088) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 91268592222216) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424585) (lf 1098962979258777626) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 17314365450) (lf 3195211) (lf 8560172040397571784730) (lf 17314365450)) (node (lf 128104984289417) (lf 9372026939125384740892) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 1157552656710696968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361843598065704) (lf 945830694041829384) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25840603766799) (lf 3187075) (lf 11140481062) (lf 25840603766799)) (node (lf 64324987412517) (lf 9371873823335123632168) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410819158163) (lf 141300532297748) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684412239320891446) (lf 9076536751577721241612) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1269787) (lf 981897981551394894) (lf 127557442535506) (lf 1269787)) (node (lf 16845856923) (lf 8043618185729653817398) (lf 16845856923) (lf 16845856923)) (node (lf 8120901705) (lf 1157559255793827878) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 9002749776382260445198) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 9150395792063801491480) (lf 1319057) (lf 1319057)) (node (lf 1614019) (lf 9150539936938691559502) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 1157560360539963508) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 1125991174495322132) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 9003056027753991962650) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 9371765731446508404766) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793800333) (lf 891801246301208588) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751471) (lf 9002956938666584981512) (lf 8523751471) (lf 8523751471))) (node (node (lf 26939175854093) (lf 684626310546522128) (lf 9224416963235979001894) (lf 26939175854093)) (node (lf 31339772796967) (lf 9371927868729675431980) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 1157516374034399258) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150697582724241866934) (lf 1107962482066341900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 120407060603027) (lf 7379400270195359711248) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091067) (lf 9150566945342316298294) (lf 16980091067) (lf 16980091067)) (node (lf 8255152219) (lf 891820489163980868) (lf 8255152219) (lf 8255152219)) (node (lf 3162371) (lf 1125977980355887118) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130181) (lf 7379409283991684235292) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377182341) (lf 9371927890719907987540) (lf 125908377182341) (lf 125908377182341)) (node (lf 1056857) (lf 6051171642093026263048) (lf 1056857) (lf 1056857)) (node (lf 3326247) (lf 13288128532) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812294115631236) (lf 3309923) (lf 9076545771971115532324) (lf 900812294115631236)) (node (lf 12819226791) (lf 9371927861033094037534) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378695822) (lf 738678859104550926) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846348531) (lf 9002650696090946486284) (lf 16846348531) (lf 16846348531))) (node (node (lf 1728659) (lf 878304192388087836) (lf 1126008766681628722) (lf 1728659)) (node (lf 3825655861) (lf 9371873826633658515502) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716100) (lf 10805788698) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812229816) (lf 127552744914956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 8043681215233716191248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 9298122885732774887482) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051474) (lf 945864782056669254) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3547567) (lf 134149948997646) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 9371720694350722990108) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 9372063002007264231514) (lf 127008023109831) (lf 127008023109831)) (node (lf 1712289) (lf 945830694041583624) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 1108019656671526932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9887797121271134789642) (lf 3178869) (lf 7748524313849688014884) (lf 9887797121271134789642)) (node (lf 16174686383) (lf 8043618178033072422952) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 1157560353694859278) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 6125012663782550487052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429708435) (lf 1116988373152940067) (lf 9224416979728653418564) (lf 14429708435)) (node (lf 12416524441) (lf 8855355988668131672116) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 17248321572) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501002938) (lf 1107963581577723918) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10551960982613844549646) (lf 8043483061248158040088) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564861) (lf 9150548940839411433544) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 1108000967859552338) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 747687700647411732) (lf 3277077) (lf 3277077))) (node (node (lf 57727112224777) (lf 9371765730346996776988) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 693629111620550664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1099005867796758692) (lf 9224065665972369047560) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195205) (lf 7748380193164053757978) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13020315780) (lf 3342667) (lf 9224254827052323602458) (lf 13020315780)) (node (lf 8560081976655523119240) (lf 7379454321087469649950) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6107537419) (lf 1157560353292206088) (lf 6107537419) (lf 6107537419)) (node (lf 128108608430249) (lf 1107960283043086344) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593097067841052682) (lf 3309947) (lf 8560172046994641551398) (lf 9961593097067841052682)) (node (lf 93091568025198314593337380) (lf 9150566937645734903848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8043744303020015894674) (lf 141302814277652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775440087) (lf 7748380185467472363532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 32437539397643) (lf 1080980466318344227) (lf 134155988795496) (lf 32437539397643)) (node (lf 4094124077) (lf 9150485880549023481910) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 141300532297778) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 8560036925811680657422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 8043618169236979400728) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9298122896727891165262) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 630578715964833800) (lf 17114587355) (lf 17114587355)) (node (lf 3490079) (lf 127550328553492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 135250265948186) (lf 84122371432581)) (node (lf 11879686309) (lf 9371783745845017919518) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 9395511308) (lf 1695823) (lf 1695823)) (node (lf 201218144714798) (lf 134149546344456) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 82209907429036952849072140) (lf 774698303698001936) (lf 891820483057057842) (lf 82209907429036952849072140)) (node (lf 65425170161715) (lf 7600878309163263246382) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311307530437) (lf 141297579343898) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 107761535320076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 837756402579759250) (lf 8043492064049366286352) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12684992669) (lf 9372026953419035902006) (lf 12684992669) (lf 12684992669)) (node (lf 6376087579) (lf 1157540566109143108) (lf 6376087579) (lf 6376087579)) (node (lf 3227907) (lf 9002893891570336563214) (lf 3227907) (lf 3227907))) (node (node (lf 810742502202318980) (lf 8855148809891132719132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412670170696942895236) (lf 9372062998708729348180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827033) (lf 7748272096877392019464) (lf 1827033) (lf 1827033)) (node (lf 3375405) (lf 1044950569250865172) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1812045835) (lf 3309929) (lf 1044925280483164196) (lf 1812045835)) (node (lf 855780697969049742) (lf 7379481348182792060968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059683840142) (lf 141296774037518) (lf 122059683840142) (lf 122059683840142)) (node (lf 68727597867093) (lf 738667307118788620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 783713199668355102) (lf 1108000964973576242) (lf 46732801155093)) (node (lf 3825639449) (lf 9371927869829187059758) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 1107970178647597082) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979483) (lf 137448349712396) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 846764701413228684) (lf 9371864802941729341456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 1126020867820241050) (lf 17248600134) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293449) (lf 9224470993237368012814) (lf 3293449) (lf 3293449))) (node (node (lf 126455515512999) (lf 6715425576528734748700) (lf 126455515512999) (lf 126455515512999)) (node (lf 1035945575462789314) (lf 9372081028500401651824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 1107960283042840584) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 738675004639838234) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112711552868493) (lf 3211639) (lf 115459727441956) (lf 112711552868493)) (node (lf 11879653521) (lf 7822320299542938452008) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 141298250317844) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 8559982881516640485388) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117658348617874) (lf 1144014369366392867) (lf 9076897070334237114436) (lf 117658348617874)) (node (lf 1531963) (lf 9371873829932193398836) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 91270270042150) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 7305604285601620901902) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 8043492068447412797464) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 9298239987019668127816) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 17248878696) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 1044925280483049492) (lf 3424537) (lf 3424537))) (node (node (lf 97318121824421) (lf 9150422815860589019164) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 747686057956655112) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 90169080578056) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 9076545766473557393434) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 11074117765) (lf 3162451) (lf 9002902905366661087258) (lf 11074117765)) (node (lf 12550791341) (lf 7379481342685233922078) (lf 12550791341) (lf 12550791341)) (node (lf 181425459003402) (lf 725164211797442572) (lf 181425459003402) (lf 181425459003402)) (node (lf 136904835670185) (lf 9076680864566774104072) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 3473789) (lf 9224254833649393369126) (lf 113811198713999)) (node (lf 134702859460773) (lf 9372062974519473537064) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 141303619682324) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 9076545758776975998988) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50029859659787) (lf 1144046255204073507) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094074909) (lf 8043708257722201391158) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 127554154201138) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 9224119712466432475150) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681179164706) (lf 9298059816646293913624) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 178126521466949) (lf 9298140911126400680014) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 630578717978099720) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 945863679390810132) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110511187370117) (lf 3473761) (lf 9224480007033692536858) (lf 110511187370117)) (node (lf 12684992653) (lf 8855364983772758523934) (lf 12684992653) (lf 12684992653)) (node (lf 647239) (lf 1157559254048997388) (lf 647239) (lf 647239)) (node (lf 13577380161131920359472) (lf 639588114242846732) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 114908697059465) (lf 900799095143424016) (lf 1098986069003108402) (lf 114908697059465)) (node (lf 12416639143) (lf 7600959373956556062766) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319301) (lf 891797393312587802) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 7748524300655548481548) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983952621714) (lf 7379508356586416799760) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341807) (lf 8043681238323460374586) (lf 4228341807) (lf 4228341807)) (node (lf 8255135771) (lf 13154656324) (lf 8255135771) (lf 8255135771)) (node (lf 3293443) (lf 9076689875064563744782) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682631049348) (lf 6641584557038233780252) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468220762757857351) (lf 9371927891819419615318) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 9076437670186895654920) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 1126015363751493652) (lf 3506477) (lf 3506477)))) (node (node (node (lf 221195) (lf 3260783) (lf 1125990074983792676) (lf 221195)) (node (lf 3288702993) (lf 7379508369780556333096) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 1157533965415399438) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768820) (lf 891789696731086860) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1243039680132513813) (lf 954855485616750627) (lf 16375513138) (lf 1243039680132513813)) (node (lf 8120639513) (lf 9372080992216517935150) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897094) (lf 1157562553523453978) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1702429936701104218) (lf 747675606019375118) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1302559) (lf 9371873810140984098832) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 9372080998813587701818) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 1157560357452955718) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 882790193923571732) (lf 3244303) (lf 3244303))) (node (node (lf 26940786663461) (lf 7600869292068403839004) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 141301337702433) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 693629112761401352) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 8560027925209495666714) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918820095555379332) (lf 3342711) (lf 127554355527716) (lf 918820095555379332)) (node (lf 11289668611578937106466) (lf 9371846801737359360040) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 50033618231379) (lf 17247387668) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040562678857908) (lf 9224065668171392303116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 981894683016511560) (lf 9076743949046417866822) (lf 1253401)) (node (lf 67623924949019) (lf 8855419039062914973748) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577650887) (lf 882796795087323174) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227422780) (lf 9076491716680959082510) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1318945) (lf 7379472332187444281368) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 8043735291414593568844) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 1157562558757945448) (lf 16980353181) (lf 16980353181)) (node (lf 3244315) (lf 1125990074983677972) (lf 3244315) (lf 3244315))) (node (node (lf 97318121824393) (lf 9371846795140289593372) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125705) (lf 74775448141832) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 747672308289945608) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 945840589646479386) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1122313) (lf 3293523) (lf 115459056353306) (lf 1122313)) (node (lf 1523886) (lf 7379508364282998194206) (lf 1523886) (lf 1523886)) (node (lf 5436448781) (lf 1157516373094875148) (lf 5436448781) (lf 5436448781)) (node (lf 9150634525732254580904) (lf 9002902895471056437256) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113261375783055) (lf 3383707) (lf 9002956955159259398182) (lf 113261375783055)) (node (lf 134152768102564) (lf 8043618180232095678508) (lf 134152768102564) (lf 134152768102564)) (node (lf 51132995624981) (lf 141303753916436) (lf 51132995624981) (lf 51132995624981)) (node (lf 135805189939383) (lf 945832893065084940) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 87421711769747) (lf 7379382255796850196496) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107741) (lf 9371900852629469298742) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 141303619682354) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 1044913185855258638) (lf 2105599) (lf 2105599))) (node (node (lf 95119098552453) (lf 6346391615862070296604) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 9372062995410194464846) (lf 125908377215173) (lf 125908377215173)) (node (lf 778333) (lf 9076428662987640897544) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 1107993268392067092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261177481) (lf 3162467) (lf 7748380198661611896868) (lf 110512261177481)) (node (lf 4228243471) (lf 8043744273325080887326) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 141296773791758) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011328954544) (lf 639588116256112652) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252850316) (lf 1080943082922598416) (lf 1044943972181000242) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 8043708253324154880046) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 1157540563290570778) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 8560235083095773691916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069845) (lf 9371765723749927010320) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309023) (lf 9298086856935755857978) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 1107993271278157892) (lf 138003676356819) (lf 138003676356819)) (node (lf 3416479) (lf 127552879132686) (lf 3416479) (lf 3416479))) (node (node (lf 1324083581899038754) (lf 9371702679952213475356) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 179226167328839) (lf 9372081014206750490710) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 747672307484491784) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 1126027458379579412) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42333143965709) (lf 3408241) (lf 107763145932836) (lf 42333143965709)) (node (lf 7583703057) (lf 8855256902879259574312) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 1157552657113350158) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 1098955282677137420) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282224793) (lf 981891932693938220) (lf 108864805060676) (lf 12282224793)) (node (lf 16711622839) (lf 8043618184630142189620) (lf 16711622839) (lf 16711622839)) (node (lf 14564384979) (lf 945846087204503585) (lf 14564384979) (lf 14564384979)) (node (lf 139105067032763) (lf 945833992576466958) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10551816850933027127310) (lf 5829873772398985314328) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 499769) (lf 9371873840927309676616) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 1157552661676752978) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 10334978068) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241161) (lf 9150395794262824747036) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 725157614459142152) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 8559982879317617229832) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 9224110711864247484442) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7527046286980976582788) (lf 3449251) (lf 9224480012531250675748) (lf 7527046286980976582788)) (node (lf 1482805) (lf 7896134297435675148328) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 141300398063636) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 7748371178268217606156) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416393353) (lf 927853678659469347) (lf 134153707094086) (lf 12416393353)) (node (lf 138001394393243) (lf 9298239976024551850036) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 1044926383820439590) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 7231862345302922264590) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270353) (lf 6715425574329711493144) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9372026965513663807564) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 17248993398) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 1044926379994693652) (lf 3375389) (lf 3375389))) (node (node (lf 128104447402121) (lf 8855419025868775440412) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 891801246032773128) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 9076545756577952743432) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457353) (lf 1107970178647736346) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1204357) (lf 3244363) (lf 107762474844186) (lf 1204357)) (node (lf 128105521160329) (lf 9372062967922403770396) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 17248092168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 1044909887320375304) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789811215) (lf 3219847) (lf 1098969576328544294) (lf 43432789811215)) (node (lf 64324987412501) (lf 9150539916047970631720) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361377491) (lf 115459526115348) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 9224110704167666089996) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 17044376608779) (lf 1135020368882270286) (lf 134154512400466) (lf 17044376608779)) (node (lf 1126004373065261210) (lf 9297996782744185028662) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 1157560355305472038) (lf 5973286937) (lf 5973286937)) (node (lf 8523833463) (lf 9076536752677232869390) (lf 8523833463) (lf 8523833463))) (node (node (lf 303139) (lf 7379517368183718068248) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 8043744299713359953998) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 1157562559563251828) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 107756703334420) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188972293469110281) (lf 3359063) (lf 9076843004048964386842) (lf 1188972293469110281)) (node (lf 1351112876781576228) (lf 8043618172535514284062) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 120960239378628) (lf 945844441829752844) (lf 120960239378628) (lf 120960239378628)) (node (lf 7583948847) (lf 9076743914961557405704) (lf 7583948847) (lf 7583948847))) (node (node (lf 44531361898509) (lf 702640709056036880) (lf 134151559610406) (lf 44531361898509)) (node (lf 65424767508531) (lf 9372026947921477763116) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 84665751052314) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957162926262) (lf 1125976880844259340) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102815008776339) (lf 8043483056850111528976) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 9298140897932261146678) (lf 12685058221) (lf 12685058221)) (node (lf 6241869851) (lf 891820487016497220) (lf 6241869851) (lf 6241869851)) (node (lf 3187075) (lf 7748515294555805351950) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499013) (lf 7822131141761518780444) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 9150666041026793046100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 729121) (lf 639585917232857096) (lf 729121) (lf 729121)) (node (lf 3408169) (lf 1098987168514752532) (lf 3408169) (lf 3408169)))) (node (node (node (lf 900812294652502148) (lf 3342691) (lf 9224119724561060380708) (lf 900812294652502148)) (node (lf 11745419407) (lf 9372026940224896368670) (lf 11745419407) (lf 11745419407)) (node (lf 114363102445710) (lf 747686058359308302) (lf 114363102445710) (lf 114363102445710)) (node (lf 16577880275) (lf 9076437672385918910476) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 900827138327379996) (lf 1044950569250865202) (lf 14161240211)) (node (lf 3825655849) (lf 9150548926545760272430) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 17248239642) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 9076842996352382992396) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736230924) (lf 9150485859658302554128) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 9371909862027747311674) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867162) (lf 1044943976006484038) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 135249460641806) (lf 3383707) (lf 3383707))) (node (node (lf 127005875314855) (lf 6641611578635998052380) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489772093634) (lf 9372081016405773746266) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9445732885817342951584) (lf 1044909887320129544) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359031) (lf 1126034055449444372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 86321394720901) (lf 3277173) (lf 108862657576996) (lf 86321394720901)) (node (lf 11879686313) (lf 8855274917277769089064) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 1157562552718147598) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 693631311784656908) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429905043) (lf 900818886352863267) (lf 134153572876356) (lf 14429905043)) (node (lf 16711622825) (lf 9371864822732938641460) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 1098968479837356068) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 1125977980355641358) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10671579279) (lf 6641539518842936737816) (lf 10671579279) (lf 10671579279)) (node (lf 1564857) (lf 9371909869724328706120) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 1157560358258262098) (lf 16980353243) (lf 16980353243)) (node (lf 3293461) (lf 90163309215764) (lf 3293461) (lf 3293461))) (node (node (lf 57727649128457) (lf 7822257242551085383708) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 725164211529007112) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 738665109035188232) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 8560036932408750424090) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 9463472261) (lf 3391821) (lf 7748524308352129875994) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 8043537107742221467678) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 181425459019852) (lf 725157614727577612) (lf 181425459019852) (lf 181425459019852)) (node (lf 128108474212521) (lf 1125974681821003784) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593105863934074890) (lf 3375485) (lf 107763280150566) (lf 9961593105863934074890)) (node (lf 93091568025198314593337364) (lf 9371927866530652176424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 1318932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775440055) (lf 8560036924712169029644) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 50029725442059) (lf 1117009263874179107) (lf 135255500439656) (lf 50029725442059)) (node (lf 4094124061) (lf 9371846809433940754486) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 115454224252961) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118423230) (lf 91268994875406) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078370853) (lf 7527172385566955733016) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 9371909873022863589454) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 5682227753418909384712) (lf 14967070879) (lf 14967070879)) (node (lf 3522847) (lf 409620) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 137449289236506) (lf 92918464454789)) (node (lf 11879686285) (lf 7600959365160463040542) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 10805673996) (lf 5436465223) (lf 5436465223)) (node (lf 201219084238894) (lf 135249057988616) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 82209907429036952849072136) (lf 783705503086960656) (lf 945863679390810162) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 7896026214343152943150) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 882790193923629082) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943320) (lf 9002893890470824935436) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 981871590655615122) (lf 9371720687753653223440) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091053) (lf 9298276005921082507318) (lf 16980091053) (lf 16980091053)) (node (lf 8255135827) (lf 1044942876494856260) (lf 8255135827) (lf 8255135827)) (node (lf 3252619) (lf 9076680867865308987406) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682631073957) (lf 9150296715071022415900) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412670172895966150788) (lf 9372081013107238862932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827025) (lf 8559928836122088685576) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 14093533204) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106507) (lf 3342697) (lf 11006263332) (lf 106507)) (node (lf 3288719405) (lf 7600842277067709333544) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 882794047180668942) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 747674506507747340) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 1126015363751493682) (lf 46732801187861)) (node (lf 8120639541) (lf 9150666020136072118318) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 1107974029354909722) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 9224479999337111142412) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990895282853224602) (lf 8043708236831480463376) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967331868826) (lf 1098987171535028294) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 738675003700232212) (lf 3178765) (lf 3178765))) (node (node (lf 126456052383911) (lf 6862999529118679597084) (lf 126456052383911) (lf 126456052383911)) (node (lf 1035945575865442498) (lf 9372081032898448162936) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876163) (lf 1125974681820758024) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 7231862351899992031258) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95118293049477) (lf 3252619) (lf 9002956954059747770404) (lf 95118293049477)) (node (lf 16174686377) (lf 7896107275837910876200) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 91270269943828) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 84671790792716) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117659959230610) (lf 1144021519950659638) (lf 9224480030123436720196) (lf 117659959230610)) (node (lf 33539064487963) (lf 8855392017465150701620) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804653068487) (lf 141298384650278) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020102025499227619420) (lf 7748326143371455447054) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12819095695) (lf 6641584554839210524696) (lf 12819095695) (lf 12819095695)) (node (lf 1548473) (lf 9372026963314640552008) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 1157559260223012968) (lf 14832803997) (lf 14832803997)) (node (lf 3473689) (lf 11006148628) (lf 3473689) (lf 3473689))) (node (node (lf 101716168335525) (lf 9297996768450533867548) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 747672313591545864) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 9002749773083725561864) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 9224119719063502241818) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 13221601413) (lf 3195219) (lf 9076689881661633511450) (lf 13221601413)) (node (lf 12483674284) (lf 7600842271570151194654) (lf 12483674284) (lf 12483674284)) (node (lf 181425459019786) (lf 738678858970333196) (lf 181425459019786) (lf 181425459019786)) (node (lf 9150666052579048063176) (lf 9224254817156718952456) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198828687) (lf 3506557) (lf 108862791794726) (lf 113811198828687)) (node (lf 103366442524836) (lf 9372080988917983051816) (lf 103366442524836) (lf 103366442524836)) (node (lf 48933972369477) (lf 135247849332756) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310323415) (lf 9224119711366920847372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50031738740763) (lf 1144046259834699888) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 8855364996966898057270) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 141302814277682) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 882783596854001678) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681447600162) (lf 9371864807339775852568) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 117111747322053) (lf 9371927887421373104206) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 7231754255613330292744) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 1044942872669356052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261111941) (lf 3490145) (lf 747687701452734500) (lf 110512261111941)) (node (lf 846773498580074636) (lf 9150512888952648220702) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302181903) (lf 1157560353560641548) (lf 5302181903) (lf 5302181903)) (node (lf 140753663492304) (lf 5682236762817187397644) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 97316510998665) (lf 927820693310300176) (lf 1107993268392067122) (lf 97316510998665)) (node (lf 135802102669479) (lf 8855337970971087274030) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 891801247240732698) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 8560181039900245147660) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 7527082309176361648144) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 8855337977568157040698) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 17248583748) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 8560235084195285319694) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 6862945485923151052828) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 9150666042126304673878) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 9224011622776840503304) (lf 1810641) (lf 1810641)) (node (lf 3162419) (lf 15570108436) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1155085) (lf 3285391) (lf 7305793448880598712356) (lf 1155085)) (node (lf 7583703085) (lf 7822230227550390878248) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 945844441963970574) (lf 5436448785) (lf 5436448785)) (node (lf 1675405039931916340) (lf 945832893064839180) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10671562899) (lf 981891932425502760) (lf 16509747250) (lf 10671562899)) (node (lf 12416639157) (lf 7822239241346715402292) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822162) (lf 90170758414372) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1702429936701104186) (lf 78068681179150) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 34636696870927) (lf 9372026932528314974224) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 9371864833728054919240) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 1126008769299300422) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 891797393312530452) (lf 3293455) (lf 3293455))) (node (node (lf 31338833174565) (lf 7822230220953321111580) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 2105377) (lf 57729259987013) (lf 57729259987013)) (node (lf 133056343867586) (lf 7231817306008113594376) (lf 133056343867586) (lf 133056343867586)) (node (lf 3375425) (lf 90170288537626) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828891648401540) (lf 3375481) (lf 134151425392676) (lf 918828891648401540)) (node (lf 1378131176279400482) (lf 8855355982071061905448) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522266157846528083) (lf 107756703195156) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 6125057699778824273932) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028833030774804) (lf 1080973869248479267) (lf 9224317901636362715206) (lf 10330573028833030774804)) (node (lf 11585104751533025091610) (lf 9150566944242804670516) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061571270) (lf 1157533967026012198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025498824769596) (lf 9224065669270903930894) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270367) (lf 7822194189957278826520) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9371900864724097204300) (lf 1515697) (lf 1515697)) (node (lf 9298154428528259072156) (lf 16375881844) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277083) (lf 91262820859924) (lf 3277083) (lf 3277083))) (node (node (lf 128104984289447) (lf 9371864809538799108124) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 141296371384328) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 7231871349203642138632) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 1044919782925025306) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 22541666230281) (lf 3342675) (lf 9002956948562189631514) (lf 22541666230281)) (node (lf 1417261) (lf 7822230222052832739358) (lf 1417261) (lf 1417261)) (node (lf 6241755205) (lf 88520081686540) (lf 6241755205) (lf 6241755205)) (node (lf 9150666052579047833768) (lf 9076689871766028861448) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113261375897743) (lf 3506559) (lf 9224317884044176670758) (lf 113261375897743)) (node (lf 134153036538020) (lf 9371864818334892130348) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327135158341) (lf 141304022384660) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372063017957968363734) (lf 1044912086343630860) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 102815008792731) (lf 5829873768000938803216) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 141303753916466) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 9529868302) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 6641539521041959993372) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 9372081009808703979598) (lf 117111478853765) (lf 117111478853765)) (node (lf 778329) (lf 9224002615577585745928) (lf 778329) (lf 778329)) (node (lf 3227943) (lf 1126007667169984532) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110512261243017) (lf 3195235) (lf 8560036937906308562980) (lf 110512261243017)) (node (lf 11879702695) (lf 8855419026968287068190) (lf 11879702695) (lf 11879702695)) (node (lf 114912858267791) (lf 725164211931660302) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 7231763265011608305676) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850312) (lf 1116971880478433296) (lf 13288128562) (lf 7674638256168252850312)) (node (lf 16577454263) (lf 8855364992568851546158) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 1044919782924886042) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775325369) (lf 115458116829196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537051025421) (lf 8043618164838932889616) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 9371873833230728282170) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 1157560357318737988) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 9003056021156922195982) (lf 3449251) (lf 3449251))) (node (node (lf 1324087979945549858) (lf 6641602571436743295004) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393167559) (lf 9150666044325327929434) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 74770146295816) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 16375513108) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42334217707533) (lf 3441009) (lf 9002893903664964468772) (lf 42334217707533)) (node (lf 11879702701) (lf 9150404808059149271080) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 17248141326) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 1107962482066096140) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429708441) (lf 1080958476085461027) (lf 115461874925636) (lf 14429708441)) (node (lf 12416622761) (lf 7822320306140008218676) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 945846092506480676) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578660539) (lf 1044913185855012878) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960966121102983182) (lf 6346382606463792283672) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 499761) (lf 8855392028460266979400) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 14094180434) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 1098962979258581012) (lf 3490065) (lf 3490065))) (node (node (lf 26940786647049) (lf 9371756723147742019612) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 1157503178686709768) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 84671522357256) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 747682203894595610) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1171471) (lf 3473785) (lf 882796790993535014) (lf 1171471)) (node (lf 31339638579237) (lf 8043708250025619996712) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 108856349040660) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 8560027917512914272268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14563877001) (lf 1080976068271767587) (lf 135253218738246) (lf 14563877001)) (node (lf 12819325083) (lf 9372026952319524274228) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 1157552658723962918) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 7748371179367729233934) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 7379508360984463310872) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9298276018015710412876) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 16778535034) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 11140382740) (lf 3391773) (lf 3391773))) (node (node (lf 128104984289445) (lf 9150566931048665137180) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 1157533965012746248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098120) (lf 9224119709167897591816) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490121) (lf 1125984577425653786) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1597573) (lf 3260747) (lf 9002893898167406329882) (lf 1597573)) (node (lf 6789194545579406164104) (lf 9372080982320913285148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 1157559253780561928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 9127215112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863553039) (lf 3244411) (lf 1107976775717503014) (lf 43433863553039)) (node (lf 64324987297813) (lf 8855401018067335692328) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953375891) (lf 141301337702420) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672215) (lf 747674507313201164) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 32437673631771) (lf 1144027563506122787) (lf 135254024044626) (lf 32437673631771)) (node (lf 1548349) (lf 8043681236124437119030) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 1157562554328760358) (lf 8120901657) (lf 8120901657)) (node (lf 8523800671) (lf 9224110705267177717774) (lf 8523800671) (lf 8523800671))) (node (node (lf 319523) (lf 9371765728147973521432) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 8855401038958056620110) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 1126035157578367094) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 108856349179924) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188989886728896521) (lf 3424599) (lf 9224416956638909235226) (lf 1188989886728896521)) (node (lf 1351112876781576204) (lf 9150422816960100646942) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 120960239378572) (lf 1157540562351046668) (lf 120960239378572) (lf 120960239378572)) (node (lf 8523472943) (lf 127552476479496) (lf 8523472943) (lf 8523472943))) (node (node (lf 26939175854089) (lf 711647908310794256) (lf 137450094542886) (lf 26939175854089)) (node (lf 65424767508519) (lf 9372080991117006307372) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 88521021210650) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372058511608756486326) (lf 7748515293456293724172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120409073901723) (lf 9371648630159615164432) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 9371927874227233570870) (lf 12685058205) (lf 12685058205)) (node (lf 6376087635) (lf 1157533969039278148) (lf 6376087635) (lf 6376087635)) (node (lf 3195139) (lf 8560172033800502018062) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 9298239993616737894484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106390194915959185433296928) (lf 7231763262812585050120) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424553) (lf 1107994367903711252) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294652559497) (lf 3178857) (lf 882795691481907236) (lf 900812294652559497)) (node (lf 12819226767) (lf 9372080983420424912926) (lf 12819226767) (lf 12819226767)) (node (lf 122059751022734) (lf 1157516373229092878) (lf 122059751022734) (lf 122059751022734)) (node (lf 16846315731) (lf 9224011624975863758860) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 981891931620196380) (lf 14093533234) (lf 29139004497941)) (node (lf 3825655833) (lf 9371909855430677545006) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 1098966830100152346) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 134149814779916) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230797) (lf 9298059812248247402512) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 1157552660871446598) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 137448483930126) (lf 3178761) (lf 3178761))) (node (node (lf 127005875364007) (lf 6862972507520915324956) (lf 127005875364007) (lf 127005875364007)) (node (lf 963883583378350274) (lf 9298276037806919712880) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2900002) (lf 9126969352) (lf 2900002) (lf 2900002)) (node (lf 3473719) (lf 1126035154961088532) (lf 3473719) (lf 3473719)))) (node (node (node (lf 95117487743109) (lf 3309941) (lf 9076689887159191650340) (lf 95117487743109)) (node (lf 11879686289) (lf 9150422822457658785832) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 88521021014036) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 7231817308207136849932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429905055) (lf 954870335466537012) (lf 135253084520516) (lf 14429905055)) (node (lf 16711622809) (lf 8043708256622689763380) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164807) (lf 1157559255659610148) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135045111048782010) (lf 6051225688587089690638) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12819095707) (lf 6862900447727854010392) (lf 12819095707) (lf 12819095707)) (node (lf 1564849) (lf 8855419050058031251528) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 1126015366369067090) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 882795691481792532) (lf 3326229) (lf 3326229))) (node (node (lf 89464347826477860678582280) (lf 8043618171436002656284) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125765) (lf 693629118063001608) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 7231862342004387381256) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 91269800181786) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 11074084997) (lf 3457357) (lf 8560181047596826542106) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 6862963501421172195358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486237360290627594) (lf 88520081440780) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 136905372803241) (lf 8560172030501967134728) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105864873598986) (lf 3391869) (lf 9002893904764476096550) (lf 9961593105864873598986)) (node (lf 93091568025198314593222676) (lf 9298239969427482083368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206032956583854226) (lf 2105364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775308983) (lf 91268860657676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 1080983764853276707) (lf 137455329034356) (lf 50031738724379)) (node (lf 8389107771) (lf 9371864823832450269238) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 115457378631730) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 9002758783581515202574) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10773132750418941878306) (lf 7822320290746845429784) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178125984563269) (lf 8855419053356566134862) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 6051162634893771505672) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 134148203626516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499205) (lf 3408225) (lf 9076897047244492931098) (lf 110510650499205)) (node (lf 12684992677) (lf 8043681222930297585694) (lf 12684992677) (lf 12684992677)) (node (lf 663631) (lf 17248124940) (lf 663631) (lf 663631)) (node (lf 1974385) (lf 137448081276936) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 810727101253836816) (lf 1044942872669356082) (lf 82209907429036952849055752)) (node (lf 65425170161703) (lf 9150404811357684154414) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785989) (lf 882794047985975322) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950943288) (lf 9076680866765797359628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983952629915) (lf 7379481334988652527632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 9372062982216054931510) (lf 16980091037) (lf 16980091037)) (node (lf 6107586587) (lf 1157552660737228868) (lf 6107586587) (lf 6107586587)) (node (lf 3260675) (lf 9224254820455253835790) (lf 3260675) (lf 3260675))) (node (node (lf 1026915284316102788) (lf 9297870667660967264284) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630279) (lf 9150566962934502342742) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 78074452492296) (lf 2105567) (lf 2105567)) (node (lf 3440941) (lf 1098993765584617492) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1812062219) (lf 3211631) (lf 1098968476816916516) (lf 1812062219)) (node (lf 7583703087) (lf 8855220874082240544808) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1157532865903755278) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 76969169551372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243022086335823893) (lf 927828389891694622) (lf 15570108466) (lf 1243022086335823893)) (node (lf 3825541145) (lf 9372026949020989390894) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 1107970179386490906) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 693632409685622798) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939724) (lf 8855364976076177129488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 9150666026733141884986) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 1157559257941311558) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 747682203089190932) (lf 3244301) (lf 3244301))) (node (node (lf 126456052433063) (lf 7379508363183486566428) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646665) (lf 141296773898254) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 6051225685288554807304) (lf 1990887) (lf 1990887)) (node (lf 3473723) (lf 7305649328194964455450) (lf 3473723) (lf 3473723)))) (node (node (node (lf 112711552835717) (lf 3277175) (lf 9076743930354720194596) (lf 112711552835717)) (node (lf 8855234388183685070992) (lf 8043681228427855724584) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 141298384551956) (lf 16174948497) (lf 16174948497)) (node (lf 9150688575524852891828) (lf 9002704739286475030540) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117659959279768) (lf 981891933633462330) (lf 115462009143366) (lf 117659959279768)) (node (lf 67624059232307) (lf 9371900851529957670964) (lf 67624059232307) (lf 67624059232307)) (node (lf 14967038151) (lf 882796790993436705) (lf 14967038151) (lf 14967038151)) (node (lf 14020102025499227619388) (lf 8559982882616152113166) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14966579343) (lf 7379454317788934766616) (lf 14966579343) (lf 14966579343)) (node (lf 1548465) (lf 9372062992111659581512) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 1108013062487457896) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 1098968476816801812) (lf 3490073) (lf 3490073))) (node (node (lf 92919941079177) (lf 9371783744745506291740) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 74770146402312) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 9076536749378697986056) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 882790193923768346) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 13221798021) (lf 3227987) (lf 9224263834251578359834) (lf 13221798021)) (node (lf 1425580) (lf 8043564129339985739806) (lf 1425580) (lf 1425580)) (node (lf 1679437) (lf 1157515273583230988) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 7748524298456525225992) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 95668115996815) (lf 3539325) (lf 8560235097389424853030) (lf 95668115996815)) (node (lf 1098981675520925860) (lf 7822230229749414133804) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48933972369429) (lf 135250735710228) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310323383) (lf 882782497342373900) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10404369013426366930954) (lf 1144050653250650147) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 9150512902146787754038) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 1318962) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 891790796242960398) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447624741) (lf 9372026936926361485336) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125907840344261) (lf 9150666037728258162766) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 8559919828922833928200) (lf 14966972575) (lf 14966972575)) (node (lf 3326245) (lf 13153894420) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 7231871364596804927524) (lf 92919001391241)) (node (lf 1433647) (lf 9371873817837565493278) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 1157562552583929868) (lf 778319) (lf 778319)) (node (lf 140753663492272) (lf 6051171644292049518604) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 114908697043081) (lf 954842291477176336) (lf 1126007667169984562) (lf 114908697043081)) (node (lf 16577405111) (lf 9150485876150976970798) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206597) (lf 891797397272313882) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 108861046964236) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 7822230214356251344912) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 9150485882748046737466) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439131) (lf 1098986072023400516) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 115458251046926) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 7379454319987958022172) (lf 30239724216359) (lf 30239724216359)) (node (lf 179225630408775) (lf 9298239994716249522262) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 693629111150739464) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 1099005860212703252) (lf 3195187) (lf 3195187)))) (node (node (node (lf 24740957888523) (lf 3309935) (lf 7748515306650433257508) (lf 24740957888523)) (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1157540562485264398) (lf 7583965257) (lf 7583965257)) (node (lf 1675407238955171892) (lf 1044912086343385100) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12282175635) (lf 1080956277062172707) (lf 16778215474) (lf 12282175635)) (node (lf 12416639145) (lf 9150404814656219037748) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822150) (lf 141298250432548) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1702429936633724986) (lf 882783596853755918) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52228882915343) (lf 9372062961325334003728) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 8855365006862502707272) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 1157562556476244038) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 945840589646282772) (lf 3375377) (lf 3375377))) (node (node (lf 22542605918217) (lf 8043591149838238384156) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 725156514947497992) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 7305604282303086018568) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 9002749782979330211866) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 135250937036836) (lf 918828892453732493)) (node (lf 1378133375302656034) (lf 9298077839840896450600) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 185823237144659) (lf 107762944606228) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 738667308058443788) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330573028833030774792) (lf 1117002666804314147) (lf 127556637229126) (lf 10330573028833030774792)) (node (lf 12685107355) (lf 9298140896832749518900) (lf 12685107355) (lf 12685107355)) (node (lf 5973401685) (lf 945847192018108454) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245789) (lf 6125057700878335901710) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 9150666036628746534988) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 17248977012) (lf 6376087639) (lf 6376087639)) (node (lf 3293467) (lf 882796790993436692) (lf 3293467) (lf 3293467))) (node (node (lf 101716168335497) (lf 8043735265026314502172) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 882794046778015752) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 7748380183268449107976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375433) (lf 10335174682) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 40133852274697) (lf 3391829) (lf 9076743924857162055706) (lf 40133852274697)) (node (lf 26941055082509) (lf 8043591150937750011934) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 882794047046451212) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052578913616040) (lf 8560235080896750436360) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1187857) (lf 3539327) (lf 127554489745446) (lf 1187857)) (node (lf 1098981675520925860) (lf 8043735273822407524396) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 738678859909857306) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372063017957968363702) (lf 9395650572) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 120407194837147) (lf 6641530507245635469328) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 9371909859828724056118) (lf 12685107373) (lf 12685107373)) (node (lf 6241869907) (lf 141304022384690) (lf 6241869907) (lf 6241869907)) (node (lf 2105593) (lf 1098956382189010958) (lf 2105593) (lf 2105593))) (node (node (lf 99517145063557) (lf 6715326497336932417564) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907571875973) (lf 8855419056655101018196) (lf 125907571875973) (lf 125907571875973)) (node (lf 761945) (lf 639585915219591176) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 945864778902454292) (lf 3260711) (lf 3260711)))) (node (node (node (lf 756688309946753156) (lf 3228003) (lf 91270471270436) (lf 756688309946753156)) (node (lf 11879702671) (lf 9150566932148176764958) (lf 11879702671) (lf 11879702671)) (node (lf 122609439662223) (lf 693632416597884942) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 7748272099076415275020) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252833928) (lf 878288799225069596) (lf 1098987168514752562) (lf 7674638256168252833928)) (node (lf 16577388711) (lf 9150512897748741242926) (lf 16577388711) (lf 16577388711)) (node (lf 1098997070630109380) (lf 1044919784603189274) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238713) (lf 9002956940865608237068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127537679366701088780) (lf 7600959357463881646096) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341855) (lf 8043735281518988918842) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 945864778902454305) (lf 138003676356763) (lf 138003676356763)) (node (lf 3482023) (lf 9076842997451894620174) (lf 3482023) (lf 3482023))) (node (node (lf 1324087980348203042) (lf 7822194192156302082076) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486189767) (lf 9298239996915272777818) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 882780298318872584) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 16509747220) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 9076680879959936892964) (lf 42334217805837)) (node (lf 11879702697) (lf 9371765736944066543656) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1157559254183215118) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205973) (lf 1125976880844013580) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905049) (lf 927837185984806947) (lf 9224317900536851087428) (lf 14429905049)) (node (lf 12416622745) (lf 8855337974269622157364) (lf 12416622745) (lf 12416622745)) (node (lf 14564384967) (lf 945846090358997028) (lf 14564384967) (lf 14564384967)) (node (lf 1144052860663513306) (lf 9529622542) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10551960982613844549658) (lf 6862891440528599253016) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 466993) (lf 9150539933640156676168) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 17248698450) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 1107970178647539732) (lf 3522833) (lf 3522833))) (node (node (lf 57727649128485) (lf 6863008536317934354460) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 88519813005320) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 9002704737087451774984) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 7231871359099246788634) (lf 3547567) (lf 3547567)))) (node (node (node (lf 17043571204107) (lf 3506553) (lf 945847186716246054) (lf 17043571204107)) (node (lf 33538661834789) (lf 8855364989270316662824) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092925651) (lf 108862456250388) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537923154006) (lf 90169349013516) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14564139161) (lf 1117004865827602467) (lf 137452242026566) (lf 14564139161)) (node (lf 16845889723) (lf 9372062981116543303732) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 11141390374) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606779068) (lf 8560027918612425900046) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319069) (lf 7822230218754297856024) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9372062994310682837068) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 17249026170) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1098969576328445972) (lf 3440925) (lf 3440925))) (node (node (lf 128105521160357) (lf 9298140883638609985564) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 945844441561317384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098088) (lf 882780298319118344) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3539273) (lf 7305793443383040573466) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p36273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1122927c25904b6297c01d893aa49b16f41bf83790201492e12d845b0c65492618a86f4a48f21dc922c891111d490e0808986a4831e543f3c82b0fcd48f691e8ad8a47f1934915cd1b2456339a664c71d0e362cc438f8b2f1636192c664523d83320a7a3b8c7430ee148ee0cc8294a47300d40054a2399361aac64545839632160c5115237a39621da91ac38f2463171c3f0922f910620ea664c71b11da16dc1bf837906e633240058c9302a2278c9178ce7053e48c2664cc330e3648cc66489e2a46716dc1bf837302a133260608cc9026e324a918cad90502346a917c71b0b7a0dfc1bc916d001e2c6c08080c9130d48b61b9836b0e6a0c12915c2811925486e323921aa453014420852278866355a40cc47b0e5f000c40c88550e5d48960b2812ca44717042de8015001a101a910c7990e8f220c3a3521fa30206fa90ec06502a1486e38e871b0dbe150439a51af8f4646bc1dc521989d20f3290bc0c5001548561438194a4271c6c2ca85c4a42309940cc8206a41f1c5c27d85770b4d0f361c283cca41b0dac2d7817082430484005520b82fe05328f5c5a723d612a244cc5a70e1222644165209864e05fc091814ca40f47e42a252058c7e1752901c511097948061c1858923fe47ca610cc1f18420e0231dc7210c7547fe2b08563075947f66358c69070147ee3eb8360a3e7117c8f985c4a3f3122c24686470a91284e8fc8087010a284a8fcca2d01062aca8fbc383075547d60cc8210a3e70f9c22151f1870a002a350c6a10b9e1a928f7c743107147b639e887884470d8411187d711221eb28f5c82f106b224440f47418e8220d42d348118ab608a421087b3106e20428f4c7b110c2224a44cc89b1131479e2979070a3cb22443e051e386c21f0444887d68ee721b43b951e18bb20eaa60bc6130d8d305660b8c150701477e3098668a3bb0514147877f0f8721ec3e151db8c8617528ecc19923af0c9414b51d58bd217528e9c5e1084931be1ca840698db31b46378380a3a3201440b51cf8eee4736415888a8ea721b43a947cd91361f321e2c3850789472e448877ca393224442d51c7902e47164368886a38708c403851c18bbe1752412c89b104946fe8c081baa37b20f42e34a678b8216dc0058011001a10a2532c37d06e6005c00a823494c31c8438f8a6714c217d453251758c8a45d28ddc82b0fe546e64ec8798a36f054c08c51a38e421c7c8d151b5882a46ce89f83b68e731ce43d151b18f460eec8d7c7390fe91d464428750a35b13a40784729830e1ca40df5169830e0ab48b49160a357061c390871f0c2a185c1e781d1076e06ec8d4c7f310561e823ddc3cf07aa0f6c69e8c0b00220ea2398c7bb0e62469e3978002a34b00440054b298e421c7c2fc85fb1651468e2fc85fb17694686061800aa33f133c8cec3bb08f627163f688851029201643688048e6b1c7438d89c50dca1b7c31f86430c8e1cd28ccc39310371f8439287238e46000a39acd5f05d6466440d87350f7a35ec68c9161830e45828ccd19922ff45fc68c519985d60dac0da83790582061c6bd919908ee35dc250915918e5466e2978caaa3330bac8cc91791955466638f91990a5e2c8a8ccc71b0cee14bc59347978e721e5a8cbd13b102546561bc8373053144be001912f03291d864418760938b16dc2d789c50a89045e0258137022d2c563138623162944de0c39136a3270ab4267917ca32319343258277231f451423c518d9056206a8c5c2991601210642085c6a313171c23c88419082461e42a8818a30b1c8438f871b165e2ca43108b16a3070fa430a51818b8e1e6c442883ca2ff0ab46bd517d88f609e48a2c81b10561ef289bc239037d271628e81b50e3a1c6c1bc836b070e191c37082eb138a45d41608d19226e45128bdc1d9037945168a2917919a145160299145082a45e42198d52a2f3061c15691598b8e456413c5177802a002a8bac71f0e3645ce275869c938b3464323871d0e36271437047298f361ca43db8278a2e3032c649516f8b921c8438f85c10b7a179c1ff861ea2db16f42db80170985271628e89c4a2d704dc0695169837e459e88c87b6a2c30ab413c515f9082171a8a9c7b513b3220c3c749c58b920bac1c381870e421c6c2db837f06f20dcc8b0915f082e33148b39153029e30bc20f8d35002e0eb42598d77191e0a6409b8285036627644ee82130c4627128a9c5b706fe0dcc009823122a5459e2e48ce322c635dc8b2d15d22b2171a8b1c71f0e3a0de41b982950cd545860298cc4a2bf061c396515d850609da3a6c8830e99456e2e3827722b321048abc8550f754556058809aa2a7053403c4ad18cfa2b428a8c67d229f19ec5cd514b80a6452a8a6d1430829452e2e384331086452620a914790562022396c413100a1cb4395c72b000545160c39143a24220128a0c3bb227f448c401513d900244ee44187e0a2731c7c38d84e70d3944de2de837f06f2030c27483cb226b03b4005913380660402894c1bf22521e6a898c5c710862b2e39a873300052b26390871b15922b2c3108414a25f1e3c4418722a25b0eec895c7ed22531ca4393c7270005449e2e383bb224b20f4891c8850fd94486396883f907e171a88fcb950c462e3a88ec4e90921446e436883ea23322143cd5117830e06fa139c18904e544560c48274a22717042de83bd07f9) (ReplayFast.packedGroup 6 0xc540a889f517f204044ca91e5818e323a5fcc2cd003600f44ca8507018e03e414791e50ed121f638d871f16fe1c845bd87a50bea2d542fb8a7916ea252c2db837f06e62a74617805910f9299638d871f16fe1c845bd87a50bea2d542fb8a7916ea252c38e8b810b6e0dfc1b9864d15ca06640cf8a9d14ca21f25bac5c106fe0df401d80be8f4b1c6c2db837f06e61e945fc887d82a227d23d2c87d1ad61c6c38f8b7f0e3a2e0439085c10b7a16dc1bf837d06f229e430e87a50c962dd426183f9017e04044a58995003a30128b7c71d0e360ab46c48ce78dc22c3e18187348f4b35ac390871f0e362dfc53c82d10c3a062c3d2487d9ad61c6c0c5871f16fe1c842db837f06e619240a889f517f229e430e82d10f4b1c6c38e8b8106e616dc1bf815113ea0c6c2af85bd06f221f44a587a500362c3a3d2c7210e362dec12c871d17021c440f487a50e76223c37a487d8e421c6c5bd82590e3e2dfc38885c106fe0df405f801b007207a44ca87a90a0e1cfc43e86b497f31c6c5fc8ae51ad617041bf837d0332067c1008a9d017e29944a54cc98bb61c8438f85e903e2185a5fccd6b0bb61c7c38d8b7f0e3a2e04390837906d609ec3268d770cd634642e7863d0c2e35ec0f88b2b96563402597c37906d617a42f28d031b062cae1608b27855a024258fc83b0b8d2c6e27d86b4961f007456c4b0d818a12f2448c77d11221da256cc10113292a661bc83730c920a7a0d2c37d06e6002c0d28a67801a08d2532c135043a01644f1c07b185d2776390871f0c2e00f430a461f8e421c7c6b68ce70402187630f85c90c39261e5fe8bf907aa300a3fdc6b507c621f4339c8610ff519b633985cb0cd924ee06580c913b923b6009800a901f0044108460b86fa0de4104820f089f003c00540918e421c7c38d87110b7a16dc5958b2f01222c3422b85030bea113c30588ed15320954319885d0e7a1fe440789e307c5203e53280550e36203c4c38091161a17041bf837d0036007c05f893a94cb1c6c3908b2b01222c3422b871f165e17d438e8b3111da2a6438882550c66216c39d87ad0c1635dc3268ad906320de41b9822914bf062c14f48ed8e36182c47649e38712130a407c71b0c16203c476c44f11da16f42db84c3097a29948d0480f8c16113c38d872116561c7c5978091161a17d438e8b310b7a16dc1bf837906e635ac6bb864d15b2130c14f81010bb2004410081ae8c171c6c3908b2b0e3e2cbc0488b0d0bea140c22b871d166223b438885b70c92182c2eb86150b9e19ac4078a9904aa0c64319885b10ba1cec39e888f10f21bd435a855f0aaa156c16989e3164e2c3c4c3920914cd203e30585d70e3e1c7439080910c2a173c335861f06f20dcc91d444f8e3a1c6c598871f165e2c6c32580910c16113c6bb460b8e361c845958091161a1c7c59785f51ad5113e390871f0e3a175c33485cf0c29024638d871f165e1c7459888ed0b8216f4227801b0c16024458d864b1aee0d742038d350bae19a43208d5f0e4b127c647435d8e3e1c741bc83730bba19cc1d68017052902462e0844f003616f404884050be61c941c4871b0e422cac3058b0f08a61c74598855b0e3e2cbc388837906e62c7c02a8421101a203c39d873f10b6224c319835d04aa096437a8a9914be1924326923c81231c941ce83890e361c84595871d1662182c5878bd508a6156c227801b0e3e2cbc388837d06f20fa46b585f714be084410785ef039e2c7c02a84211992203439d882f0b4e02442c1c23100e9024638d85c106fe0df405e80930122160a58fc71b0c162c3c227801b0b820dfc1be80bf24ae24ea392c44f003616f42e083ff0b6e0dfc1bc81010976030c27480ec8c17113c00d87210e3e17042de85b70c161c941ca840722de185c2eb84c28e4b1c7438d8b310e3e2cbc58d864b0e422cac3058a5f0bee105c6b58d770bae1c92305c44f00361c6c47685c10b7a16dc1bf837906e6182c2f98407072a0e6458d8c8f0202261c06489e311d705343f0c0c10015182e9218d77082e35ac306860b0e4b0f3c38d88eb0e3e1c742de85af0ce619a413d863d0c8235ec6af8d1904ea1ed439287e1071e34d41f48d4b09ea133c58f460b9ad6183430592431aee1c6c47685bd0b6e0e5425d924d8c821752921c71b0e3e2cbc38e8b310b7a16dc324864b16360e542614cc9889e006c38d871f165e16f41bf83790a0e490a227cc050e361c84595871f165e113c2fb8a5f249e494401e803b130e24ec0bc850708b63324587924d24af1c6c617805b24b1332638d872116561c7c597844f0bee297c01d893b007a261c928924f0b8216dc92b8429072a0e5c6178cc91532016492cd23313c5332638d872116561c7c59785f714be1c741be8373046a33240cc8672a4af1c6c3908b2b08b61c7c597850702f2493602a8b19815e1d6439e876b01ed299e533924c889f1c6c38f8b2f0e422cac38e8b310e2230146b583f507f2493c227885d0e7a21e49288b191636192c27f86b496331c6c38f8b2f180a49446b583f507f234d46a583cf09262c6427d83b924ab0e44929d13b0fd5494616882d314be00f44c34b19980a35ac1fa83f90e361c84595924f089e217439e88790e3e2cbc38885bd0b6e1ad432484c2889f1c6c3908b2b0e2217042db85af0c66114c227845b161e2c6449d84290162)) (q (ReplayFast.packedGroup 6 0x1f1411187d9039e03a4060814d00e2091405e48938e3e1c7425986410cd11f6608e87cb03ca1c7c38e85bd0b5e173c2f785ed0cd212cc27a80ee84471c7438d872117960c6408e8a4503ca1c7c5e487cb132e0b4c0bc80550e220704567833d049a088a3e2c71b0e422a9439e81e5122a17042de840716da261c2f783c907961f14072800a8f8b1c7438d872117960c6408e8a4503ca1c7c5e487cb132e0b4c28381790e2202440e7833b0f8a2554129801f06c203dc3ec876b90f61daa3e2c5c106fe0df404980bc8e7b1c6c39087cb132e0df41bc83730026003400a87c50e7a08442eb82950b351f1638e871b0e422f2c38f8bc90b7a16dc1bc837324ad1cf600a800d0f961c8438f85c10b7a265491183ff0bce175c30b411d8f961c8438d871d1796245438f8bc906fa0de41b9811d01c2002c009800d002a0a5457e864d2456166c2eb922304222652371cd391a9d04760f2871b0e421f2c4cb871f023a17b434f863d0c8a1c7438d872117961c7c5e485bd0b6e0de41b98299097a224a08ec0910e361c7c3908bc90f96265c169850702f2015438e8bcb122a16dc1bf837906e61f140058013052a2bf408e814d08ff280c2af80c71a4e224407a411d8e3a1c6c3908bcb06e624543e2800b06f2004c14a8afd062a24ec006871f17921f2c4cb82d30a0e05e438885c106fe0df40b280bd12aa047407a8c7318762f843b582ab014e1cf408fc7d906c10476390871b0e3e2f2448a87c5001624ec33d8bb906e60de4009829515fa00543e589970e3a2f2c2de85b7018e032c5018ba9023a047c25d847f16a22f0437186cf04e2435a3e2c71b0e3e1c845e487c50cf6038c5dc47c581821f1208dc5b706fe0dcc08d814c92773474390871b06f20dcc009829519d2326c1408afc8f8b07940da871b0e3e1c845e487cb132e0b4c283871d17961c442db837f06e60dac49d814d0c92280c358855f063621d443b87450e761f1444782b10de20cc4364830516a10796390871b122a1c7c5e49259001603040f28a4501c2038c0488bb90d4219ec6688d051a3a1cd49168d8905e62d420f2c71d0e361c845e5837324b2245400580c10b6e0dfc0a68a0306361f2c4cb893b0c921c7c5e482d30a0e05e4388837d06f20dac92d873b0ed21f5c43b80f70d6a1ac400d85f30cea083c1608a91012207948ee525b8e3a1c6c3908bcb06e6496448a800b018216dc1bf814d14060c6c2af87cb132e24ec32480c302f2015438885af0efa223c0a186f102121b242a38bc092771c7438d872117961c7c5e485bd0b6e0dfc1bc83730186030414c84bd029a2bf45d4893b0c9a324a92cc71b0e421f2c4cb871d17961c7c5e485c10b7a16dc1be837906e6004c0068015040e265491183ff0bce185c2eb925789860a7c449cba911262bf2928c5d90c29493e0bc80f9015e48f63b5887b0eb1244e2998bc08f97493c3a1c7210e36244c38e8bcb0e3e2f2438880d5247a036406b80c3018229145018bb901221a8427d867b05920cec6688d651a3a0424083919116a21ac4916888105621d0c3e5524fa4864926390871b122a002a921c5bd06fe0de40068100a47b16dc1bf837301820532904c87f1a7b20dc3b74d2b87aa34f42678d2a9a73301c1eb8d38946317e451851f58866351a8eec33b06c1349e18d8144953b193492449f5859a1ad24c3c9f5130e349c1ed8d2e94cb1c8438d8a650bea2a72532c7210e3629945b651c986fa0de48fa47ad8bee1eb28b8cbd5105944963b5887b10611cfe39f875a97f310cc5cd4bd591361e12435c88510d52dfe179915896f706140c48cd684eb062438f871d0e3618f434e869f0cd61314150827b08ee451413a4b558e3e1c6c2f5869e965f1c7c38d837906d60b0431e85eb09e61a72595c37d06e601cc11a49f5930e0f7c4fa4ae59a96357c2678d7a95b334646bd837906d62caa54ec5fb152129e62ef81b094e717042de840714e626524a5ca950bea252a539c5c10b7a101c38f871b1ad634d460283df16de29962fb8a729463008460149f587ae351a4cac7210e3e187438d8bc9132e2a445b685fb1297008c60149018e421c7c2e085bd06fa0de410383ff0bd21852449c64d22e11e96390871f0bd207ec30b428b8e360dcc1458ce306f2323c3d28d1890fb1d0c3af47ad803a300a3d2c29505022b92145c71b0e3e2dfc3908b7b0f4a004c1458a790bee1eb40d785db1ad51eb611887a48f570ecc2c1d1250b8d0a2e3d2801300aa062c38d89010e3e2dfc38e8b810e422dec388858316aa140c22b85f504522a740cc819d15ca0ea43268315059a1ad443b873b0f820a2c2cd8d6d165e18522cdc71f0e3a16f42db866b0cda190425d422984aa0c64114863323921eb22c1c71b0b3600ec2c1894a8b371c6c38f8b7f0e3a2e041bc83730b361924326829915c9166e3d2801300aa062c38f871b16fe1c745c085bd06fe0de42c1894b0b3627d403c855f0636066457282cd0f56031c56c47ab82ee47722cdc5c106fa0dfc05e807d0f4a01540c5871b0e3a2e043908b7b0e2216dc1b98069153a095418c8bd504521eac3d887450e7e1e14449814d0dea040c2cd815d02ca28c22c1c09f0f4a004c2c147a583161c7c38d8b7f0e3a2e043908b7b0b7a16dc1bf837906e61e942fa85f716aa29e45ba894b14ca05ec43e819915ca) (ReplayFast.packedGroup 6 0x11fc0a783850e3617042db837f06fa0dcc0a880c1111e0a2c6178421017602fc0b2800b0e361084008802b101a224e27480ea911f10a4446c71f0e3a0de41b9800b0742005c42dc2950cd920461c2801107d60ea2406cd5f191e1c6c2de85b7097634d424f89f900be2a82214c5c10b6e10a23c1c5dd11251df60bc82d30a0e03d490486b48e8720dc3c1473b8bce101a2adc7210e3e156a23fc47f165e1d0c56c455b8bce185a23fc14f08fe0e14664855b0fc11bb631e85d48ab716f41bf8379001e005c0cd810114e50c560b2824a829f0dcc1b58811060a0e1439a863f029e22342f78d00829f18fc3648649070a2034052828b08a616dc1b9837f029e1c7c38e871b0e221df46178a05140e270c18a855b0dda0954493888f0e76216c31985f70bea26ec5ba89f2911b17042db842910ef17742ea481f8fb217523a2c745140227bc08a89b090231f5c3e588108e8b1d145158109169920462db837306fe053c3be871d0e36281c50089ef0d9e35fa406c7d90baa17ac2f78ad88fb30df41b985df04691f5e38e871b0c7e1b823e5c5b70b5e15223e2cc29198204dc64547c1870a030c320911c8efb33146178137191d1d16087810714851d0e31e8b5488ff0df41b9823488430c54493805f12590c5602d805d1385047667e8d71055a3452052c7210e3616dc1bf8373023a02940a88a0283cb0fac02040a788fa12ea052c71b0e42029c052873b111e1c745e5831b0abe1c7c5e48711153a1bd454c8afc82b7468425d40d58bc20eaa053c0a7001e1c6c390891501aa056c57e80c7132e1d0c00540d58316029439d87c10e3a1c6c3908bcb06361c7c5e480d515fa056e18a86492329035632682cd051d029e052873b0e361c8418a864903ca056c08e871b0e4217041be837f017e255438e8bcb0abe05dc052873b0efa0c5432481e51a4e016c14580d5175216f40538c6e83cb1c8438d80d5175217041be837f023a02fc4aa880d0e3a2f2c2af85bd0b6e07942618389072a0a2c02d845508410c56390871b014a1cec447871d17960c6c2af87110de9079638d872106fe0de42de8101132e031c57e85c106fa047405f895516da26540f2819900b22a920adcb6d0e361c842e0837d06fe047405f89550b7a0de40808be1003e265a06ac71b0e4217041be837f023a02fc4aa881f0efa1c745e5855f02ee1c7c5e485b70c9613fc0ad8d270952016c1c480d482b71c8438d85bd06fe0de4064815a83cb1c6c39085c106fa0dfc08e80bf12aa16f41bc8bd9003e056e0808996814f332438d87210b820df41bf811d017e2554052873b0efa1c745e5831b0abe05dc2db85af014e0e54145805b0286306c0818735186e152448940a7999217042de80a707fd0356214828a814f16f42db837f06f2040425d84c3018613a459780ec814b1c7438d872117960c6c0bb811d0e3e2f2438885c10b7a16dc1bf837d0ed221dc0538afd014a265c28382d301ee03d400d80c9017e2ea44aa801d003e2a445b6815b03160664552805903ca101c06a84c283cb094c1c4839505161154408415b8e220df41bc8373053e084406ac6490be61ad2052c877023a1c6c38f872117921c442e0837f06fa056c5dc84fb01aa255405f8745006e00e4548861d05a230a464586b3026e029206ac71b0e3e1c845e4815b1772079416880d51521079638d8721014e2bf40ad8bb90e361c8438888770e3e2f2427d85bd06fe0de41b9810103ca003c18a829f0c921ad20f2c3790e361c7c3908bc909f624543888373001611fc14c86490d6103561bf83790b7a040438d871f0e422f2427d882f0e3a2f2c2af8177122a1c4401e803116da11642d38581148a0354005415b8e361c843eb871d17960c6c0bb871f17921c4406e80d901be291404882c906760d8438d87210f0e05dc08e871f179217042de837f06fa0de408081e50f8a255401b80bb0e8a187403e8c8b185204dc0ad47c58e421c6c48a825715221cf6018800a83cb1c8438d8039007a255412b8a90814f1f5c3c387690e3a1c6c3908bcb063605dc08e871f17921c442e0837f06fa0b340f289970e7a167427d8bb901ba037c522809106760d840b1807d0176255405387210e360d64051816301ba2912053c71b0e421c7c5e4873d0a062db427d8bb90b3a1da40f28997059a1f5c3c3871d17960c6c0bb811d0e22037406f8a4501220cec1b0816304ae029c548803d17b11d1601b803914c9029641787870e3a1c6c3908bcb0abe05dc08e871f17921c442e0837f06fa19ec04880db148a16042d3815d00fa029405d895488ff1c6c38f872108fe2f2239ec71b0e3e1c845e482cd0e3a2f2c326871110ee1ac435a876903ca265c2de837f06f2040418a924908ff036406b8bb90cf6024218ac033006229920f2c2cd02ee141c06380f4823b1c7438d872117961c7c5e480550f96265c0bc850705a6079457e847f0e7a1c6c390811d148a1f2c4cb8179122a16dc1bf8373029a040c090831500162d444468123066a1d145e087850af6057a18ac71d0e361c845e5871f1792079457e864d062a1cf448a87110242002c5a881231782155436786f08f53288c649422390c21ea20f2c1e50e7a0de41b99195052a177c11881ae83cb1cf438d8721023a07943e585c10b6e0dfc1be837906e60a5414c818b1992177c0f78199154a))) (q (q (ReplayFast.packedGroup 6 0x26644ac817905a6141c22d8399163101ee01b871d0e360de41b98a070192031c5d68b01072a0a7c0cc807a87331c6c38e80a50e3e2f343b785f7152a1fe40f783988ff30154052871b0e3a1c7c5e6876f0bea2dc42fb8a95007a26643fc87fb806e1c7438d837906e6324c14f8c6b16020a0c63947f9806e1c7438d837f0b6e0de41b98151053e1df650380c716011dbe3b7877d07f21fde01b8d770fb334d43198c8e8f5b322c14f828716010966052871d0e36096412d8a95007625623b7c76f0efb316c6a386af8e3a1c6c2e085af08761aba319c0370e3a1c6c2de85b707121294319476f8e3e1c8430e81fb073317042d7837d06d60e623aec0370e3a1c6c38f8bcd0b7a16dc1bc8373053e130c580864f17591cf66bb8ce3050e323a357c449173918ce2618bac87331124125871d0e362e741cc80a48b3720dc3ae442984b6116c05543998c4a2b4a0d2c87f02b720dc3b780f782f203da01bc037073218cc1fc81a508521c7438d871f123216f42db859b133227742e7815b0cd1166e38e871b0e3e2f3428382d30732006c0bc8649006e17cc49341a58732006c01b85f30852192438e871b0e3e2f3448c80a50e421c441bf85b706e60014008800d0b36054450381770d5e2dc430e84570a0600c4016899912b20b4c12d86b510f221ec3ac80af00b2069455346af8e3a1c6c1b985b706fe00340a88a0702ee003c00d80370be6192438f8bcd014a1c441be8033005e26644ac82d30a0e096c22d86b510f221ec3ac80af00b208d45534399806e17cc21486490e3a1c6c38f8bcd0e220dfc2e085bd06f20dcc08089990c661df41cc859b07fe053c2958013052914ae38d871d133224641bf85bd0b6e0dcc3f0814d140e03240ad8bac87331c7438d871f179a0dfc1bc85bd0202266428382d30c9200dc2f987110d6a05e4319887910f620c448c878307321abc1ca8b81014a114c38e871b12321c441bf85b70b5e0dcc3f0814d140e15742d38545178a149c2958cba8d5f1c7438d89190c660e643888649006e17cc1bf83790b7a04044cc871f179a1df421485b706e62eb41d680c9140e0534060888c87330e641ce835c8d5b1c7c38d85e50d3918ce38f803708521c8430a85e50bd22b6201bc71d0e361c7c5e68919014a0dfc2de85b706f20dcc01b814d02a218cc08089990d5a2dc42fa8c03003e256403287e08d5b1c7438d837f06e616dc01b8151029a246491187e08c670dcc2db837f006e05440a6871d0e3624641afc00d0fc100e63d68a94806f1c6c38e87d916021c7c5e68919014a0dfc2e085bd06fa0de401b80390202101c4cc8b710bea0d7c6018023152a0844061819f001500e601b871b0e3a1f64580871f179a02942e085bd007217d42fb8b71152a0ff401a803b029e0de41b9923b00e100e638e871b0e3e2f3401c850705a6006c4968a068a5300340054039803600dc38e871b140e05dc324871f179a029438885c10b7a266429483fd007200f40a78959152a015412d845b0bee0b44057835f0eba13a441b8bbb10fe2c6a294c71b0e3a00dc324871f179a02943888b7108ae17d4281835f018614a454a825905a21ad443c887b10ba18ca294c71b0e3a266448c873c86bf1c7438d85bd0b6e12ec4898bac806f1c6c38e8a0702ee192438f8bcd014a1c441c487830a522dc422b85f50a06322c6ad86af00361fec1f1835706be0b2416882d30fee1ff43fc8b31152a266444d883710f600dc3c2887f0eb2256406f80db0d5a02bc5dd8a47026e13340af46af814a1c7438d871f179a17d46ad891906fe17042de85b70b5e0df41bc81011806266400f8959017e45dc0608545198214bc5e245298f061c6c38e87d91602281c0bb86490e3e2f3448c80a50e220dfc2e085bd0b6e16bc1bc86af020210144cc814f05a6141c00a8915170201e4229855d23922a542fb8d5b0d6a21e443d800b106203042d38cc10a5215145e249158f0610a438f871d0e3616dc2d78395175a19a4064863f190e32742a1852d17891abe38e871b0e3e2f3435782d105a62a5401e89988d5f0fac00d87830c921c7438d871f179a029438886af1332141c49d85f7152a00ec4ac825b08b6252c358895517020e545d680c9190e2454641495582ee016c58c494b814a116c12d871d0e361c7c5e6850702ee21e443f887b106e1d643b780af01f2016c0648b81072a2eb249dc71d0e361c7c5e686af1332141c00d892d82ee1924493c7110d6a21fc41b876f01ed1abe1f5801b0f0605dc21486490e3a1c6c38f8bcd014a1c4401c803d12b22a5412d845b0bee356c6a389151ae21abc31e88790cd221ec1ca87591702016c05749158e3a1c6c2de85af0cea133c27a8bba8fb31c7438d8a070852192438f8bcd014a1c441bf85bd06f209ec166859b071247944cc810100361fec3ec8b708ff7115c2fa85030ff51f66214859b06fe0de42de810100221c7438f866d0e36281c1ca8039007a2e044ac8a7900b62cac4f144298e3a1c6c48c85df0bae24542148927234110a62ee871d0e360dfc2db83730fb210a40a88aa7170230bc02f8a06924f1c7438d871f179a02941be83792446490c0068b71133208444a549158bbe177438e871f0b7a16dc1bc837310b712ec42d4913991634bc24f8d5a911f19048b1480d8c7a175c23fc5e50ba910865188b70829f) (ReplayFast.packedGroup 6 0x100a295c32f0dfd13fe23285630b89120e23680ba88ff1c74170865d0d8505460bf815087c30c6c379439d8c8611fa12cc5a90b5a109a0a6c50b0b1e117c2e241238b4e45c40b1412182f6016c2ae814480730b4c28385a7224a03d201bc71b0e3a0f843fb803900fa1c7438d8919014a0dfc2db8373006e006c058800b12b20e740bd825b08b602b45038757029a048408d81231136040c5a98a47178a1e1419a857b02c100de01b837906e61c6c38e85bd04b216dc2618bad0e3e2f34357871b0e3a0dfc1bc85bd0202266401b82590b6e130c5d687f712320dcc64980c911d6281a1f0d233073a281a1d5c6430dc10e7612c80370e3a1c6c2de85b706f20dcc2618bad073a03348c5439d8e3a1c6c01b85bd04b216dc2618bad0e3e2f341bc83730d5e324a12cc259006e1c7438d871f179a0dfc2e085bd0b6e0df41bc83730022005400b8151017e0a7c0808a0712b22c044cc80c719262f84327801f175a0e745b842598e3a1c6c48c825900150e668d781bc84b3096401b871d0e361c7c5e6837906e6324c1cc86e284b3096438e871b06fe16f41bc83ab07f204044cc8399175a03243b78a06873300dc2de85b707310eae12c85d9006e1c7438d89190b7a16dc1d58399818612f212cc03900fa00dc38e871b0e3e2f3405285c10b7a0de41b9839907c22eb427f84830bea17dc5b88a95080a00ec01e801b04b225644cc817b08b602b4169875b10c21db407c80cb2315120e38d871d07c22eb438f8bcd006e1ea46b643e187c20e6401c807d006e1c7438d871f179a246405285c10b7a16dc2fa85f716e22a542028395073a00ec00d82591702002c4ac845302f602b43af87df107212f4240848317762f142a9920e88af109c1d34399814a1c7438d871f179a0e645b885f5006e24642de85b708ae005c06a800b161a029438e871b0e3e2f345b885f500722464295922d19fa17bc12283cb01ca073a295ccc11a2a00e438e871b16a60bcc6b9873519fa1086122821a87331c7438d891907d60e6400b800b018200dc38e871b06fe16f42db837906e60404319814d05321df44cc43e1806e35b438e871b06f20dcc64582991a2a0a1458043998e3a1c6c38f8bcd014a0df41bc8211152a17dc22b40398e3a1c6c38f8bcd014a0df41bc839900720f84210850318b617d42fb8b71152a0fac10845038e421c7c2f383e924a101ee2f5807a884300dc1f08c5f00721d721f0c03907320f8428183f507d200dc38e871b06fe16f42db837906e60a7c080875d09862c044cc84211925140e1f08039073200dc38e871b0e3e2f3405285bd0b6e0df41bc8373053e115c58085f7152a08441f5803d0ff6130c4cc842181962eb21f0c0390e3a1c6c38f8bcd014a2dc42fa842107c2115e01b8d6d19c21c7438d837906e61eb21f0c0a50e3a1c6c5b884570e3e2f342818399075e17d41f087fd106e21fc01c80370e421c441bc83730bce18542ec829f0eba27d458044218e3a1c6c5b8837f0b820df400d80bd12b202842ad42d18c8a1ab20f4c2d103d100e60c58399006e1c7438d871f179a2464052837f0b820df41bc83730072256405e80bb001e10845b885f50c3e1f642f083a900d60a640d94421806e1c7438d871f179a02941f583f500761f6454a85f71ad900e61cc80370e3a1c6c38f8bcd014a0dfc2de85b706e600e4007842102a2281c29583eb07ea130c3ec8bad1ada324c61980cd0bee01645808a9503322a9a295c71d0e360dcc2db837f0072003c2108151140e029404f871f179a24645b880430bea08043f087c48843006c052845b04b605ec1cc83af0e3a1c6c38f8bcd00aa02bc3af87df0ffe10845b885f50a060f82210c399006e1c7438d871f179a02942de85b707d60fd42618bad08421f646b685f7152a00f429547a986f20dcc3574421992631ec3d4849d0bd601ec6434039873200dc38e871b0e3e2f342de85b706f20dcc21080550026156c5b88039192618cc1f484c30dc72eb4357c64f231518ce01b8c930e3a1c6c38f8bcd0b7a16dc1bc83730f5217ac14c8b010c9e2eb425e807b8c8a44e201cc71d0e3601542ad8b7106fe0de42de81011332027c1cc80370e3e2f3405285b70ede281c0648bad09860fa403d80388ab71c6c38e837f06f216f40808999006e1c7c5e680a5003e2234603863317c1108638d871d06fe0de42de810113320e6401b80a50b6e0dcc0a886e3140e03240638bad1602130c2f08c2f00b2016c5538b8103320e5454a855b08410e6601b871d0e360dfc2e085bd0b6e0df41bc8373073202f44ac86af020205444cc8a070dc6031c8c546e398222f840508c3a8d5f1c7438d885d140e01542e0837d06fe0e6405e89590e3e2f3405285bd06f204044cc86e310f20e244468b710d5e007454a807b0ff11abe1cc8bdd0d5e2ff2446c50708b6096c0bd85f5003e02bc1f1875f0fbe1ffa43cc71b0e3a0dfc1bc85bd0202266401b85c10b6e0ffc2618b71175a007c0648be08dc700dc38e871b0b8216f400a801307fe1d743718b7090bb1c7438d891910ba002c3fbc0150fed2176002871d0e3624641bf85b706e623aa3fccc3b0d5e320a3b7c0370e3a1c6c48c837f0b7a16dc1bc8373020205344cc800b018a480c14c8bad01962c021ccc71d0e361c7c5e680a500361dbc2fa85f716e22a5412c803d0076)) (q (ReplayFast.packedGroup 6 0x32ea52cc7210e3e2c8c59085f714b12a3638f871b014a2f0c2fb8a8c95131c8438f867d0cf22ebc5de8a8b078217e45b44a7f82ba29fc543c5b70b5e1524062854294ff030c53f47858f0a1b3c5404a7f818217ac38d837306d60c1453f8d0719da328c6828cf905e61c142988b4c94ff0dcc1b583050bd60de416085e70e421c7c53f8d731b12334c6b48d1f0a5e0ab40488b23164218842fa8b13077e2c1a53fc5eb06d60de41608a7f0f5a2a0638e80910f0a1b345924a7f8d9e1e1453f82ad0a66334253fd19b1a2129ce390871d014a2efc3668b4682bb173c38e871b02ba29963708a6186061cd46804a5d802e06ba52dc5c10b5e0df41b984410136291e0338234948b46c488b4a438e421c6c3574a078e3a1c6c5c58b8d0d962e122c0c71d0e3616043678b450d962d0a4fcc86d10a127be2978b8493c3220c3c781908e531c8438d8d65086614b43944995a44e36246b48cd30a5e467a443c7050dad1ff62fd8b968e53447c55d45818e3a1c6c3fe8b4087671b5c890888682bb05742c08d4b0ba21c7c38d83b30182059400589950d4203ac15087290fe604ac04b82eb046e27846768997831245624cac5d10182002c0b284c50d3603a43f980990856249c68047f3a4860dfc2e0837d13291ca6921923287671fcc2f287210e3e1c6c2db85af06e60dac18285470e520a8435084c51afe265c67e8ced19f2328c29882f308f62d1c5a48b4d102a17d431088850fda0eca4cbc433124f061c893472986e60dac182821b046e35fc4f08ced0e52328a3f9c71f0e361fcc4938a4492b31c8438f89f8832f07640cb4927818a17042d7869b02ca11044cb47f38bca17442e7871f0e360dcc1b583050432086c11b84eb0d420a84061848d124e25644f08cfd19da1fcc65149e1830e487a4ddc2f3198125666838cd3186e061c0259128924f17442e485bd0b6e08c48bb89268fe70bcc2e8871f0c161f145308a070bf217dc59b472983122dfa2c0c15d0b7a16bc1bc836b0582160427a89e30b7a16bc27a87330e3616dc2a387290fe626ec1568d0719f2256465149bb8b5e16dc2a3871b1a3e32ac68889598e0a133c2988bb28fe716bc2db854706e60dac18287210e3617046c48d1d1aca334429882f3168e2d3431084410ebd1ca61b9836b060a086c11b837905821fcc39445818be20dac1bc82c10b0203142e8837f0b7a0de40b2800b01d22564018810092b31c8438f837f0b7a0de4899861c8b031ccc1b58379058217442e785c906fe16f42db8581018603b4005848d0202003c0088927911e130a3f9c0910f531c146bf473386d60de41608d571aa633d44f78d0a8b0317442d780c3001613141b9836b060a08642c082370b8206fc39984410f511f2e15683bb1a3e1fbc382886d10a218b23d4c37306d60c1438d87a91a0e33b4651870505e610cc59e47338ba2030c00584c506e60dac1828379058236246828d1d19a2061c17987330856025489680e90096490c61a47339b121f2c219875e837f0dac1bc82c10e42024439487051a0e334c0c381bf12b21e8441587f30e660eec00186210096042c61b806d13c11ca66c48d051a3a334417987288b030dac1bc82c106e6086c18280c5124d057638f871b0b8216bc1be837306d631946238c531896061c4f9824b0892086c175830502ba315c2968581098a1e364dd86a08b03061c4cc44fb8e42290a0aec103043619d45e785d10b9e1c8438f871b08e20314523869b0922049c2198757111a16040ae878d0fbe20a426a84fb17362afc527c623172d2236390871b111a2ae2523c71f0e36291627586a094871ca458a809093e727cc6324a2b846e1ca2511cb110cf22e2250ac7210e3e2ed433c8b1c940b1c845024a0792261c8438f87d90d9a29845a785fb16691f66390871f0e3a1f62502ca8723462d82489c71f0e36029453289130bf22dba501c6d7238e11ea500c5f70bf22ada4fccacd149e17ec55a49f58d964672493c165124e025a4f9c36b06f20b046238c63189627be3828b2693c703040b280f093bb03040b281329387456468e49bb854245624d8c7ed0fed2666420847a932f17441bf85c106fa03ac00580992486265601580be92771c8438f893b16522c242fb8b0a930f261c1568cd7001e2fd24c3cce9001e302a4accd8922d2347a4aaccfd023a252e3948d1492771c8438f8a5b14ba17d452b492da30206f2493c5d1001624661bf85bd06f203a40158100922b29fc54085f514d1244e38f871b14ca2a4a483d1f511d71c1431644038e3e1c6c201489b8e421c7c55f8abd0bea2aca446cb8d0c462e1a201c403111a19e433b8aac911b1c6c38f8403012219ec563487982ca0272427c885109d21761bc836b0582047404848458bea2a223ffc2ad1a211ff65d886cd17651fee42285c68ff319f436b47f7898a0eea3eccbc7151e17ec5b547c58ba217042de83fd234a10123d6d17f1a011ea61568d188f0b1c740488b030d962c12367c6d10d9e00da3bec75f172a1b345c9476f8866352a3afc71d0e362ce459e86cb16751d762e085af0bde1102313c6270c4a02923adc187237d1d5e390871b146e28cc3118a148dc7241c2e346af95662d6c3118b568d5b284c49f465982ee032416780f88c67196433185d48c3f0cac0a8455b8b161c3a201caaf15a22b12200c4010b76) (q (ReplayFast.packedGroup 6 0x17b422489bb1a8e35c452d8d1514a21d5c11b81c71462241c6b983030dc1241e6a3870512b2241a518c189023a01f41bf920d1982013c89684c501e11d5e2c185e90bde16bc2e0811d00fa11244dd85ed1ae2296c52887c50ba21c6c10b821b148629841818d730e0a02945418ac30016072454a8953010628c43ab80db008d29862f485ef023a296c68a81890b9e1c7438d837306d63304182804f0dbe14748a64a518186252a4ddc5830bde16bc2e0811d00fa11244dd84390eb926ee2c1894b01861f124acc09110ae46ec4ac47c58bde17a43e24583823a01f41be836b0496160a4aac9bb12a91ff63fe8a4492b31c7c38d91510775245635586828ebb1c8448a875d0bf617dc5ab475d8e421c7c5cb85f916b1160e08e875d0b06179c2f58d051ae208e44ac83bf087229822c1c75d023a01f42e085af0b062a8468285e5089229445308cfc9543160c3ae894b023a01f4390871f0e3a1c6c2e085af2436112421c8ac314c22b0455085e50c3a354c6c483cf0d9601448da4aa1823a10e44a5921b0e3e1c6c2f88d471ae61b2c0288415100622143f6879b077644dc545c4c505421a822c1c75d023a2a8467a8d050bca294454583cf0b051d763ae8aab155a19d41bc836b05812ab64a584e908052aae3ae8675023a01f42e085af06f20dac160844908722a9e555871f0e362b0c33c8abe8ebb0474390871f0eba179c30e83cf154233d4528858399da0edc0c48582953304742e7871d0e360dcc1b5830519461b7c027851d08291ff633b8b168ebb19d410d894b023a01f41bf837906d62a641608aa119fa189c3ae8aad0ffa0c0c1e0920d018603c23aec3bf154e1d72550c23902392a6633a85f090df21544374195830a0652444c85511112a561bf85c106fa019c05d4a618e421c7c5268abf0bee2af24a5ca95098a047403e894b0bde0dac1be824b0bd6179c2e88379042e2a645308209041e066c00583c7154200f4548c2c101dd298608e807d129617bc1b5837d0496086c530894b0bd60dac2f7837905822a4408e807d06fa092c10d8a95098a17441bf85bd06e60c140609134955b1c7c38d8627047233f46828d070e0a02945cd85f715052a6608e807d129617bc1b5837d0496086c10b85e70ba20de41df8a910412066c54c800a9523047403e894b0bde0dac1be824b152a13142f585e706f22a9c11c8959152235c2553c37906d633f468289130cfa0b0449d4aa186fe16bc1b580c102e12a5654a843902392a564a58aa115292a9606c80409543047403e837d0bde0dac12585e706f208242e8820f001e002c10d8a99818227d254ac11d00fa252c2f7836b06fa092c10d85eb0bce1c6c3ae888d07821ff467e8d7104722b0c3828b0f1ae51ff652187210e3e1ff4489475d823a01f42f7836b06fa092c2f585e706f20efc1e1875d19fa35c411c8a918582100a547c37906e60a54390871f0e3a2e5c5cc923f15d11ff648a87fd1135296e21d8d469447288c5c6494b929617b45728a5a94e700c41084a5b8b7a16bc4a585ed09ea170408e807d0892296c0e384390e3e1c6c5c68b89162219e46bd4a5b8b7a16bc4a585ed09ea170408e807d089210e4446494b823a01f41b5837d0496086c530894a93eb48b4680494b8e361c7c52d89f5098a1a84150811d00fa0dac1be824b04360bac2f28373060a03043e28a73151e25644a58cfc951f296c2f28a730f8a2a3c08e49f5823a01f41b5837d0496086c2e7871d0e3627d436f83030a3a48b467a8cf914a246724fac11d00fa0dac1be8a5b0496086c2d785c10892179438e871b06e60c1406087c514e62a444ac8d471ae6356c21d8ac313ea2b024acc71f12b12a4608e85e5151f08e4545c07d06d60df412585af0b821124390871f19fa29445218913122a1ff631187fc922b1c8438f891494b7047403e836b06fa092c2d785c108921c7438d85b714b61ccc5448a59108a10ec11c8ac315821b2c2a18aba94b7047403e836b06fa092c10d830314b648b45284a8980fa0dac1be824b0b5e170422485bd09ea1ccc21d888c908b355c4228d8894b329646824a81a2de347a539c5d10c1529be6a38d71099e356a52dc5cf0e3a1c6c36f83030a3a48b467a8a5b1a09294621d8cf492b325645008a510bea292a536ca8b0bea29ba52cccf5099e33e23aec71f0eba296252dd19f19f128162fb8d6a908b133c6b4475d8e3e28148d18844823b173c38e871b023a17bc53686e10dbe0c0c28e875d18a6312c620818922951d7608e85ef0ba20dfc2e0837d048a085c539800b0eba296c04d800f046202fa539c0c314e529fe0c4827894e71c6c2e7871d14da1b8418186df0b5e16dc2a24a6d823a17bc2e085af06e60dac62e824504360c14220887894cf066c533821094cb03041824a59940a2d8c2fb8a6c8f1f06540aec5c7245e1e3a08ec5cf0e3a1c6c532815d0bd617442e785b70b5e0de41b58a7f058227cc08e84e90922278c2a4491982ca246208ec5d10016179c30585eb06d60de4160811d13c605941e189199232026208ec5b70b5e150c2f585e70e3e0dcc1b58305023a36246b88d1d19a22a3c53982f3169217dc531411d86e60dac18285b70b5e150c2f583790582179c08e8d071ae6334c6b48d1f0a5e0ab452c411d8bd60dac1bc82c10bce2a3c540811d15122a32547c52d0a66) (ReplayFast.packedGroup 6 0x255468a8c5b132b0624028914c929f047412284fb013a03844a74959862a24fc2e085af08821e0c1c386c906e60dac18280c5124e10cc4ac84c5132a345462d81891363014489649958f1a1c1468e89878312449a4acc315127e17042d784410f061b241b9836b060a249c21980c505d60e1c00589551ae2316c028870512b2147420a88098dae473440449598e361c7c5cd8037070e0de41b98491091619048b682971ada19345754955870e1e344a8c7051af51e3638f871b0b8216f40528b9b0bee17d4541878d16b51e0e38f871b0b8216f467e8d050e0a10cc0528b9b0d5617d46818b5b0f060ff24a7c11d06fe17041be8245013608540e580678016019c01680be927f16f42d784f50d920c542e085b706e60dac22085431212189c537877d060a0304493893f099e357a49fc5b70b5e1b242a18d6518c610cc29680510f7624fc4a5d13f0829189e2e085af0882189a493c24510f124262db85af0d92150c2de84f514b2189e2198a0689f709140e743158e3a1c6c18a85cb09f6189c6738d568c4f189c27d89051afd189e27d83150b9606d41bc836b0582189c90d8d8915021ff604887210e3e17042d78441162a489c3fe46278b7a16bc27a81b506d60de416084fb0f1e189c4f1879b10bb0c0c10d479b908a2a244f9478f8e6a26521d9c705076513ee6a58315023a13ec8ba877d0f0b172c38f871b023a1a7434f917501ce03942db85af0d92150c26282a10b8211042e6818706fe0dcc175922d025a002c3c2843910ba487404c4785823a172c38f871b0f1d13ee36485b70b5e13ec2a4922d0f0913ee27d81870b8e20f444287ed036a0dac1bc82c10b8216bc22086c906fa1e6c1dd83b7098a241c1e789e31ae2092c4f9823911351e6e2e085af088206d421c91f513e61e6c3f9c23710f113ee27d877c8f1b48e42024693801602643f9858181d21a4c07543158f1a160418a8d57120b1cd418183aa862b1e342e085af0882160408e81b522ea16dc48283ab1ad2150c18a8d7319a614bc9138908862b0df41b580c102660c5410d49098e421c7c38d8b9517222e3c2fb86230eb50eae38e871b075524163c68581023a061c38f871b05d648b41818d1f244e253a3c6c78d1a95217662b8c4b0a5a45f23c6c581023a45d43c6877d8b6e16bc36485430b8211043afc4330d9f1d7c367877c8f1b16bc2e0844108661b241b9836b060a0bac0c3871f0e36171c41e88850fda252c1dd82370472131443c878d18951eee38e871b1206241436589088f1f1a7426289268efb1c7438d877c8b0306d41b583790b0204741c385d50582190490d871f0b8216bc220878f1a3e36246b98d85244e0ab43558b168f1f17042d78441036a160490d811d070e175439986410f1e06d41b583790582061c42e8d710866171c41e8843110a20ac3f6880907760edc26287bb13c6105c91489f290bb06d41b5837905821c7c38d870510ba02441568d1b0d562fe23c2c1b506d60de416087ad0f091e3e91681b50e6a160410d82370f1e1e6e1c381870b8e1d6c41e81d903b622143cd91170186261c00547ff8e0a0292313c1b506d60de416085bd0b5e13d41be86268b0316f42d784f5036a0df41bc836b09f60b042c087298c4e086a2c0c1b50b7a16bc27a87350e66086c11b878f132a16bc2db87350a8e06d41b5837905821c8438f85810f0a1ffc6688d651a3a0bcc2988b49168e17dc3ad44fb8b7a16bc27a81b506fa0de41b582c1245a13ec313c9e3049513ee916830305d606d42de85af09ea1ccc1b583790582170422084031a3e362415684fa880716dc2d78543036a0dac1bc82c10e521c1420180910c4e1ffc44647c583121f124a7d1590b8e0a8441e86a5110a26c24a5c71f0e361fb43cd83bb1516445a49fc3bb076e34ac1ed91a518151ffe26787fe8f4704748d585cb0f45223e89583b68f8b0a0c0c747a3823a1c7c38d869f0d3a0a842628a448f1f35cc4aa8d148eab20ac3aa4583830a1e3a100c5c10b7a0e6c1fe411d9296174410083790bde160c1be85e7041e0824007800b018a0dac08e807d049627d410d42018402160c0e185e9129617441be837906e6085c10d87a3018a299c00547a38b5e170408e807d040211242c181c30ba21c8438f837f241a298421c8a5100161f143ab889b127e2542100c11d0872047403e836b06fa092c10d82170b5e17042248583129617442e785c90b7a16dc1bc894f145a031418187a30402049c247800b0336223c4ac47a38bca047403e836b06fa092c2c181d10e3a1c6c68e8a311a0a36240c48ac3158206ec02886cb0cf31e8c20a87d31015080608e836b06f21794160807d06fa092c2c187210e3e1c6c1bf85c1154e28cc10080bd0cf128ce1b583790bca0b0408e807d06fa092c55385830e421c7c38d8207146619e64dd89510cf22c52519c5830ba200b40054a2d86d60de44a785e50582047403e837d0496086c2d785c1089248b467a8d051532241c8a0494f823a01f41b5837d0496086c10b8583129617441bc82090336340490b922c927f28b4041893f0bea253a516ca330bea28b2518c2391a0926ee51b808312a5254651a808312a1256610380110985241e38f871b120e453c04849078cee19f458b475786fe17041be80bd001a02ea2c1c11d00fa173c38e871b0b8216bc2c185e90bde))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c1be83730c2e1e9448081c1002a13421bfc11d012208040e681fb0dc633245bd837f098a1c46219912686ff0dfc2de8379020203b2371c0c300cd1b3e261848c812302443994403846e086a048c5c10b5e11040338387040204741be836b0122092c4f9843908061b3c37184c5090a0eec2ea87ed0bb622145bd91bc8dc717042d7844106d60de404882c113e610e4201820100ce0df412586cf0b6e152410d8127150e03c2367c36b06f20b0438e871b06e61b3c18280c50e2213141dd87ed110a200c41e86e3146201445618ac90d962b02371c71b0e0a1b8a388c387023a12444ac85cb1a0a28c48d5440386d60de416087fc812317042d7844100ce0e1c2db837906d60b040488549150e100a048c36b06f20b042e085af0882019c1c38091018a100a0dfc2c113c502462e085af088202441b583790582019c1c38373060a086c10c82370e521c4426280c3001606fc156875f1a0d1ca63af8d888e2310cc4ac409186d60de416083731a3e33b468e87050866024448386cf0f961fcc18244039232002a033c11d0e3e1c6c20180670c86241434f82bf1a01019e0338d4a8c4f07ec0e640678402189c66485bd0b5e13d4201811d0e421c7c38e871b0b8216dc220843300ce151418186e10fae086c10c85cb043a185430b83cf03a207044ac8d1d1b0633a43e286a5876e1a4e891879080cf189c20186c900ce10cc2e085af088208046648b7b0b7a13d408e87210e3e1c7438d837f06d61b9436f82eb0606172c0b886170f4a1a4c15081c1111a1a948ac8d108d4b2dec26789c28d270dfc2de8379020203ba313c5bd0b5e13d42e0837906d60b043138d0b1aa633d41568091088225648c286210cee2852313c40306d60de416085bd0b5e13d4364837d13ea1e3c18187288807100c6a54399830e0e62268c235042d100e08e871f04021c84201871b09a20afc34f85cb0c2a0f3c66486a5098a2dec21987aa89a3100c10084d10c4e341c63284330d25189e1b5837d09a2092c2db85af0a861704220840304020474390871f0e3616f41bc8373043610cc17583050f76030431382170b96185430b83cf2472081c1ff82310336346421383ad09260edc3f688850f6e205413c86a5098a11dc67c8c570d2708e43d1427983120a8413c44d18b8216bc220840304020dcc1b584d11a0e489c3d18237043621e418244d1880617042d7844104020474390871f0b7a0dcc1b5877d060a059404c84d10c4e17341c186150c2e00ec1ff4627823a34043c285d489a3059406085d30d25100e44d8403040233245bd843309a221144d88c6489a310cc2db85af0a8608046648b7b0b8211242de84f50be60dcc1b586270d9e1eec17583050182002c3ab879b0542270c38d87110e0a133c26884c9014a2e544a98bd30a46116c2d3883310c2217c925479b8eae04744ac81cd01da359463181fb248614b46058c3501422532201c5af0b82226c22485bd09ea0df41b5824b0f3627cc544840314b1226e2e085af06e60dac220889b0842249c182489b8b6e16bc2a185c108820de41b582c111361ff66838d1f1b120ab43fe489b86d60de41608909086616f42d784f50d9e278c916481f85d60c5610e82188403352c18a820107571c7c38d811d0c8a45ca1cfc24501390c561008315023a1c7c38e871b073e190c1d586df0d3e1a74175851d0542131415f8ced19f21e0e0c4917c873f0e7c26287828f1b10ec89347838866261c68c439f873e080438f871b057e1a82305c52d23390e7e2db85af0a86170422083150e421c7c1b9836b19fa341c67c852d0efa10cc4818b8f17220c142fb80c10c1629f2100c783062a047438e871b06fe17042d7836b088227d44f78387129e10cc6bf86470baa1b7c370851d0a820bac0b889950402121c49f82a1140a04742ea85c10b7a002c3c681c10eba0e7c1fe478d823a072c08e85d506fa0de4005878d042e068c1088035001a226c40f8623151d24fe08e837d06f22552100c3870b6e16bc4ac82a1018647e4100893f140b265c68a493f92b21c8438f875d127e0704446889b0cee293a4a7c387023a0dcc1b58927129e0c143238a070ba927be18a878313ea17042d784410e3a1c6c2de84f500ce10cc4f78a0506061b84372821b0ba614745118959132b34744ca8c62944716f42d784f50b820704060800b144629bc3ae83fd00221012511c7210e3e2e245c38a7b0bee46746ad4a058f060c544fa80670866281468e8d6518c633440c480510a5e4532502c7830b8216bc220831513ea10cc4f7871b0e3a16dc2a286e505d616f427a89590542281426789971a212816390871f171222345c381c1140a29ea4f7c5bd0b5e13d4390871f1b1235cc4228959171222345c385f7038229ea033c5c10b5e110408e871d0e360dfc2db837d048a13ec04e809b124e072c070854513de1b7c10b85d300cd27be2e085af0882489c2d785b70a8a16f427a8d69108a27bc6694a07823a0df41bc824509f6027404d8217039603840ce800b005a08424fac5c10b5e110438e871b0b7a0de41b58d051a0e10cc1608ced0312256427a86470dbe14742a085c71946210c029914892b3241c38f871b1445255600581cd01d2068c539493f8e3e1c6c0528b9b0bea2d6a3c1c6c90b5e25642e08441127e0e1c18a8783129e10cc3678a870a3a) (ReplayFast.packedGroup 6 0x2e361ea923482370df41bc8211001a02c4039800b0236025a5c5c5b30b5614542879206971315842a44b87802e0ea2131c2630c712e161a78170807b00f41718100970300548fb4b7f989a313c2e24b7b8c8e1504062848e96eb0f3c30c4b71813a026413080be96df463423d4b6d886610425b1c6f1248a47ea5adc4930a3a123a5acc2a103992d5e15681bc96ab0a844cb4b53898a2d46249848c969f15040628ab6969b06ac1b7837505312d16215921896870e1c90b4b3d864a09741c04aeb8dd21b842b28aea9677309c6128380966f32ec65c8380966b1aac3014b31855a06e2597c49d0cad2c9e15691148ca71aac3294b25893a3dfa591c2690c712c8613d81b0962f17a458b4b1d81d2143c27a4b1b899e0ee258cc46107912c5e0f881ca962b226c4154b1383fe0a4453c4b1188ee2c3e1e78b0d898a0f2a585c41707592c262f383c8960f131452d4a6787f2299a582c4e924320f2c22f83cb156e0fc45614b018e562ad440287ba8ab71b9c370834d0ab52bf637486df06461c02575c3290e012ba616d86c295cb0e3c569d241032120de21a8837076d2b461ea838e959f19ec3014acd846e445a564c5fb0d052b1e0ed81bc907b177425983ac8f770f3c41e46738a3a131455b43e387c619cc3dd4ac59572123a561c5350a761712560c5dd07512afe4ec8a6e957712cc2468ab9800a0eb255bc64709212ace2f48ab2956b206c1c74ab383f22abe15981cc955b450c2084aab88c218e2553c49310752a8620a8a9da3a211e254cd1bb07712a568ab8a7e951f28c43724a8b894211da544c63f0bae1752541c01107d647da540c3e5079129ee2f383e9079129ce231844094df075c0c84a6780221df2530c45d075128de2f38a3694b710cc1dd4a5988660ed2528c51d13b9293e1e78a4e904321bc4104a4f89261df2521c2af054e1cca51bc3e9079528d620b8493075928ce28686c29463147423d4a2d85d604aa511c3830bb2175250ac2832229281e1e7849323ed28160eb875a93eb1a0c2fd81bc93e70f541dc49ef8162010a4f0c2a103a207324e2c1ef0355270e3558654907720ec2e349b187520eb41e7899589260ee44c3c9c508ed256656589558f7a4452180c165012d0bee17d830092a70a440f68a78929f0a1488a48398bc220e24a6c46901790c061808380927f1f2c3da442388460eb248cc27b035524261e783b8907b20f41e44907893a12847b34903a0ba127c7b7490183c6064244dc4c508560f32446c52f07920f2c21584c5082a4744415424f849e047a442d18d0f29220e196870090f70a04431486d89420a14432c477228a4452419c49f10651d3e050872b0e9e0182431d11510c3454c0ca485fa27a0e3a42ac38310a318fc43b484990d61a0a423c49d08ed211617588209087178400b83ac907b10ac208483ba31a11da41cc017036520de20883cf082e0ea2419c477232e0e4a418c63f238120be1c287e0905b29fc3df880a905714bc23d4827886a0eea410c68508f61c0c28e86e888af0e0c22b403982f200e23fec38723f11fce0c491908fdb061c8c942298e2a08a232cc5010cb10f8638a83e08fbf1c5c54e47d38e3e305a35ac7170d691ace38b86b2828705dc0a1414182ee050209fc177027d05160bb81448e131c4c38446b18e2e1ac2377c7150ddd06460c28190832706140c9418f830a063a057c17b015d02ae0bd80aa81f305e407c40f582f203d2378c7150de11bd638a86f48de71c54379478b906e1e2a001c7d300051efe3e987be8ef31f4c3bc47678fa61d9a3bbc82b0eed1d9641587648e9720ac3a547b190c21ec23eec87b104d1f6e43d88208faf2154432477590aa1dd23b1c8550ec51d3e436874e8fab22144244749910a1d223e5c88310c51f1644188468b8f210c2e345a79072169a3ddc8330b4d1eae41885a68f4f20bc2d34737905a169a1b0c7db06c1000e39b800282eb0e0c8bb415f82ea057a0b0c17502c102b60bd80ac8f4b06248ae4277831209da0dec187037906e60c381b88377061c0dd416382ea058a30fc06d0c3d156e38d855a8a571c7429544838306120a06ac01701a910a60bd84288f47061490a435d87060d723cdc38323fd1e3e16e92108f0b004c8e1477d870647823afc2dd23b102fe0c180be8173060c05c40bd830602f21d4c383075102ee0c180ba829705fc0a546398e4218e231bc7210c6d18d63908634874f0e0c1d343ad87060eb2246c3870919122e1c3848a89130e1c24443a587060e921e5c38507950f1e1c283c687930e141e4448f870e123a248c387092104060c081008e031c7438046c78e3e1b1a387c71b0e1d1b1638f86c48d871c7c361417182fa05c2386c71b0e191c2e38d870a8dff1c7437f46fd8e3a1bf237dc71d0df51d5e43d87a68e670d842d391ef0fb91ca62b884248dc7171c4f0883a8d9f1f541b0460b86c21f7c3ee444b82ca0262222c0b100e90dfe0c3917a85a3133c30542018b8e446c4284091889616b422240678402019c04884eb05a102466a580910402047403383870c8e17542ed8b7b086646f444287ed0fee019c32380c3040204741c385d50bae17642de85b70d9d02466a58201012233245bd837f08661b8c26291268dc7019c0618201070e16f42db86e30b9617642eb86ce8dc7019c1c380c300160804664811d0e42)) (q (ReplayFast.packedGroup 6 0xe340e88ce3030a19fc10e86e28cff0e342e081d1023a16bc03383c9088e085c11b82450c971d6c680415d830a05722fac9d903250576326815c82370e342e085b706fa0de42fa85dd0bbe1094104890d071a17042d7811b00ce111c5fc411b86e60df411a837904121734122811a8bff06140aec15d032517d66b58d77071a29d40d085c10b6e474c0d1819d0bc2074438f8d350bfe19fc1ea85f50c96352c6178b81009a107c47f8aac8cff172c08e871f0e3a1c6c33f86ab1af61a7426288e50b8e46ec52c8d4b00f62ee46af48e591ca193447c467f8c0623dc33f464b8b8216bc1ea83df1a9630145fc8445088d17fe390871f0c96244433f85fe8c972a1c69a87210b7a16dc355864b0c9a35ec56f8aed07aa2a12543cd350e421c7c38e85bd0b6e2bec5e38b6b0c9e1aac1ea8ba71af62a166a5807b097129de390871f0e3a2de45bb864d15c529d61c6837d06f2082410885e306e6019c4868235002204742e085af17f20f2c22380b1154a05d2486c06717f2238c10b490b8a5e11e247ec5c10b6e0e5c212472580a610522fed1430819121e2e6800a8253172c38e871b0b6e16bc2438a870a8a04a437045f9a3da1eaa1c6c38d00cd080610088ea871b0e3467181850bf235fc392883e8bf30e3467185fd1af617e42e5871b0b7a16dc2d786c90e0a00dc47e890b121a150c5468d6b0bb2175c25c8d770c962e8a486cce30bfa35ec382890c93330f3c1c8490d823a2b6490c88e30395242e28e852d0a66357c66280c5092123f61c68ce3030a242c29688fc9217457c262918708f623f62748d5e8bfb06142e5811d0e3e1c6c34e869f00f613141508d5f0bfa26646bf47a9893a0e422fecd5f0b961c7438d86df0dc21474175917d1a3117e61c68ce3030a172c08e871f0e3a1c6c2fc85d91ad6457c41f91870bfa1ea46bd869d00f613146af847b0a3a14b436f8d7e8f531c943d445fd8e3e1c6c549891303c60fac60245f9871a338c0c2811d0e3e1c6c2fe85d71ad617e46bd915f107e21bc3928d7f0e0a1a0454982a103b207346804725900a172c08e871d0e3616dc2d786df0dc214741818545198a014c5a284148bf3175c2e5811d0e3e1c6c34e807b098a357c5538d6b1a6a1c942fc48d3a2be1d768ab91148bf31c8438f871b174a2eac54286210bf22e0c8898af68bfb0e346718d35030a1c8438f85e31aee18741e78b1f227617f41c8438d8bc2177c69a8d77071a17f62528c8e871b17842ef85bd0b6e130c2f085df0bb635ac3ae838d0bfa34d438f890d150a171c2fc876f8fce0e422fecd771a6a172c08e871f0e3616f42db85f70d5635ec34e807b098a12e46af849d11a620ea1c6c5df1aee17842ed875d1ad634d42e5811d0e421c7c38d85bd0b6e0e343558d7b0d3a01ec26284b91abe1274485883a871b178469a85c10b6e474c2ef8d770bb635ac1c6841f185e004c3ae87210e3e16bc4888b1f0f8a17f41e783df17f230144f784468ebb35ac2e085bd0b5e11041fe876f0eb90e36390871f14ee2ddc53a88fd0c9617ec918838c94ef1c8438f871d16f229dc2fb8b7c95a72b4c1c84ad7846e085a501c27b092619b24a8c1891a3124ee3928d34921f1c14501467f8faa46f21d5c067075619fc6bf49058462004c0d74677870a19da3ecc11d0fb119fe1e7811d0cfe0f243afc11d0b8216bc4718447084234640e782eb16a919fe1c2867f079e047438f871d0e360de41b58d010e6a175448283030c7e191c42e8d191af61eb416086e5043235dc6af823716522cb449d851d16621d7c3d08ad7231a194423c467f8756019c1c2811d1afe19fc2ea48e38b8216bc12284468fff003c0f780448fe7003c5f047d9870a175233fc63f0c8635dc3558d7a8cef047422bc6470ba90eae33f87210e3a1fcc22b8bbf0a5a357c3ff83aa88af1c7438f87210cfe1fcc5e383cf0fb2029436485b70b5e150c22b8d7b0d5619dc6bb8bb70c822f7433444578b6e16bc2a183cf0be6047438f871b00f619146a5869d07aa2f7422b8d348fe719fc05286c90e4216dc2d786cb00ce238c3828d7b00f6357c2a1890f0ff61efc3f98d18922f131423d47f38d961b3438f871d0fe609dc6bb827b0c7a19aa471c067014a1b24390871f0b6e16bc5de854300f6254233fc3cf0bea019c08e85c10b5e2fe422383cb098a238c8de915f10d6461c33f8d7b00f62e6c6af467f8e0a19fa471c18711c6091468048e38e3e1c6c4718623122d2fe608e83c89703047421583c887570eac6bd445787062e0422b4a45855a29125fac1d903752f860f781ae96bf0a1c0c94b5d8fde0eda57bc7210e3e2d7c53585f716b92bd638f871d0e362bd457b87f315f12f762db85af08fa150a5ecd18f04ed2f4e0ec8191237206ea590c1d116412f3e0c28bac979b124c1c64987930e0eea5e5c2a114292f260a8812c978b49040ca4bc1a3760eda5ddc21d03212ee624e883a976b222436b4bb3847206ea5d8c04f15952ebe5878390975b48c41c8402f805e02fa3d3d2450f4d2ea60958065012d2e7620b8493108509d6334849304e92e6e296847a933314b44cc4b998e3e1c6c35587050d02245c437915e901f061c41f44578b8216dc1be837901aa203c22b474f80921d3a3f9c6cd0fe52e5e3c8911903792e564ec8190972746cc2084b9183de072a5c7d253076d) (q (ReplayFast.packedGroup 6 0xdbc0c4818704320c8417b831d21063fdc1228f1d013e215c74f88c91c0e02e405088a5115e04dc4558225830a062412a82250f5e1f0c45882c30511232600789c490af1e140098079035611a40f780bc813f2784000818911ba232431588570eaa023404f80590f0a3a7a460c69f0d4e143436348b19182016445845958b2a1c3a56fc1f703912b662f781ce958714b453b403d8a3200f255fc61304212a9e1ea8390954b086c18f8216954708f41348216953f16543864a9385ee04ac547c32b04312a360fd81ca950f1c1434244ff8a1613fa542c439082929de20a8a75a3a211ea536c2f9043129562f78a5494cb085c1a082d7140529560e582d704360d04507ca0f0435291e2cb8091088e17bc22f80e7079528461198218941f085c501c265063e0a724f0c189030a41324cdc5330dad25b6252839092af07c42f4861a92a3062478e493b839223e61a0821a916f08ac10b48a18312061c0bf817d030633ac47c8785122e30745f888a10142243462448a19276062447c8c710b7e060c0be817f0b72060445288a31142032445b80c1001603ac0968017014d24ee0c4818719d623e448b8bf102fe060c3c28c1d18e2329c09b8913114a02846244917830606040078916925b04dc05088a4922f07bc01f4913830605f448648ff91fe0e4a486c245012d1c762f5871c91ff465c23c48fd83ae06ec55f879891f306240c28cd491cb17bc1e4489988d618d2448c533082921b61338a4690b7446489183b90cf606f23ecc32b24151f4e05f8261042d1f263478ae88f5b143436245a58b3e168c2d286cd066e2d8a3c5c0c309d61914246475f85ca1f4a39ec32d0dfd1cd628d82e702011c86285851901d9181631d86ff0c0a2a24380471f801a054238ec4f307991c6e44880f48dc7146c363468392da295406489b28cef176c0d6464b842e0d0c10c462d8ac615a424745c583f20ad40e64037806e2cf22e0c037160916de01b8ac285f700dc17d44ff806e13fa0a6c037029916be01b92008a0700dc8f94381806e171214ec03707010a6e14e836d05350ed600680fd02350eae26783b486fb206c1c843798f161f221b9c1d103710dae175821a852f188c520428b821227b213ac049159508a6371862c837f1efc13b41a3872249040c9415d843a085a0a7c585067e2262094c8e5072504764cd8a11021e283a08dc0b1008101ee181821880cf1cfc3c04037823600dc6bf806700f619dc6af407b806e35fc4a8871d0e3601ec2e3918d105633141818a8e80f7019c01b8d7f070a046c08e92051aee01ec033811d098a0f3401b8d7f0b8216bc1bc836b088e04a468081bf0e6904a60948ce312a2457c8ab85c100ce047426283cd0b5e111c27d8bcb1a3104a601b8d7f00ce0e1408d811d025248146bb412980ce047409484c5079a1d7c08e8067098a0f3403d80371afe17042d7837906d63404160873513c6111a094cd1900f604a43d6886d191d04a603d8d7b12a2046c08e8cc91ad60eac35591bd0faa21ac30189e10d0501ee01b8d7f0fb2019a01bc067023a17042db814f0a06109401b828b0e0a35ec03d81a31abe338c296818510b500de033814f0a0634d408d8721023a1c7c30a83cf0c2e0744364871d0b6e16bc32580370a92150c5a1801319c606142e38b1f0fce27641c88193092609ec336873c806f019c0a785030c9600dc2968533081604a40098ce3014b0614898403780ce053c2818d3502361c8408e871f0c2a0f3c30b81d106f20dcc0528cc919c600dc6bd807b1abe346413a82971aed00de4a8871f0e3a1c6c38285c7163e00dc5e187e713b205741c88193140635da052c067029e140c3258d350832107c08d8721023a1c7c30a83f50c2e17cc38d837d06f2081c0c581a31af61c140528037045208c455141a380ce01ec6af81a304ea346214bc29705062bd2472c185246116f60c3892c86bb0bac3c141a38316357c29685b70d9216bc2a18067029e140c69a85c1084a1c842f9871d0b7a35dc25c849d16e62e845cf841f0832192c1148231153d053e033835d00f635ec6b5811b0756047438f871b0b8216dc1be87050186068c213814f185e0a2c6bb864b0d562e644088951054202fc60291bd12ae1f54050860318ba076c27d8d008347019c1c2800b0026068a471c1db03750d761ae8d6a90b720fc402915f230e238c20642758236047438f871d0c7a09d21aec8e51abe046c1d5835d0b6e1b242d7854310b62544033811d22be20fc8c49187100a11ec26283cd0856103420b849302360eb449d435d91ca357c4a88c2f009a17042db84270e5a4624325849306ba35dc2508c8e91cb14b46af48e38856245c1e6485b8e421c7c1be8379244600340098b6916ce08442fb8a6c8fb3046c32187d88dc727e4407467f89e60b02311cb4b020e27fa306c4e909210e363a8808c83470df41bc800d244608444894129998a2d0c6af411b823623f41c68129033a068c2de860d0b821784203803b00ea07bc0d085df03a235dc311864b9a6a107c6174623851629dc311864a8253046c1bc838d06fa1834108806707d619fc01a82090b9a172c08e871d0e360dcc1b582170432002c47183cd02521b7c532467f871a046c30685e306f20df4108803b006a23f438f871d0b7a16dc1b98b2b24162d0c42d4445801a111208dc11b0bb6) (ReplayFast.packedGroup 6 0x141bb818302fa05fc1bd8181002e004400a8bd71222248c4d18961003a26dc0748207038224b604b895113912446008801517ae24b40e88910925b004400a8c0f002e00141bb818302fa0dc41bd8181125a031c07482951266286c52982070382025c554895181063032496c011002a2f5c00b88a106ee060c0be837b0302246c4b78969040e00a43a4872700fe24346064911802a005c488892d181e0da41bd837706e230540c08295183a0a044be492d981e0ddc0c18371018e007414a89329223303c1bb83710302244247bc37702fe0dc41bd8369030223dc00b8015182a081c6078bd71832075c4db891192de031c14a8a5291ef00142df837702fa05fc1b885b906f60da40c08c2119e22fdc0098cd9040e31dc0eb89b7141625bc08280c9195e29ac09680a701d523d61ef83d517f523c616c81cc8177118c05d48ad85ba22b2241c3df0d560e44241860291bf05944ee80c111af04ac2b38150919f0fd41e448c98ba61734334866f06520b7414e40ad85a6141c07b923d015922f61c183850b6616d41fe48bb870e0e1428584f4916b020c19e81629167174c00385cd052619ac19681b29153106420e87aa91470b5c12f81c1041d215e16986b0909714c423c47538a2214241e546778b5216d4223463788ee17ee8cb839089071f9c425414d870a0ef40a68b870ad2035216fc5ed23b50ae63a3802681730ae40e7409f8ece1fa2046c1cd06920b5401b40878bc206c2010caf510ae08f412289e1010e0864118809f11422d1419380b90cee18dc0c48483011a0b7c16c87350362073400b85ef08021d4c46b8021122223d42fd8e048ea7278457a8857047a091404f88a1010e2d1410c8231064e0624703818913c2021c10c82311d3e2bd442b82451e3a02844f08af510ae08f4122809f1142021c5a2821904620c9c04682d9039a17bc33b848305be06c400b84010e6a02e40c488a9117a22cc2fb8af6811b2bd404f88b5039a17bc4f08af510ae08f4122809f1142021c5a2821904620c9c11b80010312228c78e8e9f1c0e42f4050843b07b61d4c04648a395ea215c11e824513c2021c10c8231013e22845a28327017208dc33b800103123a7478d8e0521760284451843b011a0f3c3a9c75316b922d657a89e1010e22841598b4489072bd44f08087114223dc5a24327801e120c16f82d9064e06c23ffc2310431120e01f84830ffd22c620383ca813f2bd442b8243047a278445081ed0382027c14e48a588722cb242bc087043508962b286fe8357118c05f408795ea27844508087047a090c122821303560a7418e832105ee232442b80b9119e062478e8e9f1f1a24b47fb41ab8cee2bd44f081890356229405e846d08c6239411290cf217a381c1ed88f0914b232416a88b08357278457a88df03da06ac007803e8357278457a81ed114a004c48281ab0b9222b616a81cc914b19dc4f088ad11ee2292456c9e115ea237c0f68189002e23dc0d682d505c20a440e685ef0bda10044568e051d3a228c78d48ad831222d445d8e011bfe382c70483d5115922ee0c488a3117522d60c48d931d323a8c45a8ea091ef2bd44f081ed0b922aba46fc1ed05be0b6419381ac919f062470348bb9e2e3c8478f88b587b622b635588f6810f278457a808703da229e15981c8804322ec46b802111e9228e05088a31166008c4544087842e2bd44f088a1045e08ac14e8341039222844f0822f04560a741a0834504622bd40f7808712a2243405f8463073d021e03e80b915ea2b6403e8091115a233c04388a6915b237c45680891169237e041808711bd23ee37f86708cef2bd44f088a10bb607c42f48aa30c2e2a845a2867711f6085a33bc23d042619da5a2c219043608bc1158b3d84860a72596c4331e2d2a8e4f08af511422a8c2ed8677045e23ec10d8243053a2a84131846b12ad2a862f481f105b6073247dc213162d19de0f88217043223ec33b824305aa2a82457c231115d18d623086349657176c1ce46ed8bbe1bb2457c2170432192c457446f8ade11ba05dc261012602ea594c49d11fd1b762c586dd0e152c161a88347043523e61a488f895f71b94571c6e90c7e1c02237c73d08de1bfa0a6c14d0b1e0354284838089ff161c27f48cb883e0e3a2c9c5931709021e0438085119522be0098231120a068445781b295430c7414e48dd8a5a2a823d3c7a70de123662968478915f0c7412f829c915715c40a848a583660b740d7477987be0e3a0d0c2310026241416e81b2813f027c4f0822f034200040c48187114a0bac17b831d05f23f740d990890a66004c00b8e871eea41f420f811708261de440548a591b2278204fc9e10342229445584fb013e062411248ab83862372452c22f04aa06b2183c00f03de2b8a112c4391e3906864f085c915ea07340d085db06de18dc11788b109f60c1c0c4821906420bdc42b80b91fee3c747038e9f014222ac45288af117604dc1124af7a1760f5c8574af58312061c8414aed8ad20e02571c1af064a06c24e2c4f301d923ee0f885e903992366117821888df0c8c10c4255863a086204fc9e1045e0dbc0c4809f155618e431b88d908ce11bc2ed88fb04aa22d402e8e9e813f027c55248dd845e085a3e7c7b10f9d22c63f981ef064f17240e6428988ba111a12ac22f0f0a004c19381b2813f08dc4f0822f060e)))) (q (q (ReplayFast.packedGroup 6 0x1dac0a2835b01e9067e34c86dc810b0d541ab871b028902060c1817d125205fc491812d12860424633407f82fa06040754067800a0444009800d00ce020403f8bdf003a0ddc0be817f06f606044db8207132205fc0be89a30306025c04289c880ff0444006806717be020400e837106ee004c1bd836923fa244463b800502fa01fc5058207027e060c0be805102c3243461c407f98ee0dc41bb837b06d247f40c1817d02fe170c2dc813f00fe041461c8c67012e04ac0b08ae5043a109403b4161830605fc20b821300ed04fe450818302fe1c8c55a89d9082e09cc0c840818222019c4888c77030205fc4b0817d12d202040828107131204fc4508183042601dc20b8ab4827f06040be89690306025c4bb8085810630e2040c18102fe25841b8811106ee004c1bd836900ce47f40068bdf122202142ac8080810b06040be896918ee22841bb837106f60da41c887e322761d24391802900fe075c61c891318d902060be817f000a04440338c67025a02042a0801306ee0dc42dc8181010a192414f86fd12fa19444c9408580ce06040bf8961027e1e0439f877f0fb61dec5ea808108e2319c0be8969000a129c2ce85a1010a05841ac80aa810b05f40bf812d0a3a06044b488a100fe02148a64081800a05fc0be806718ce04ac096818112c2244463b85bf0b6216e464284bb131e156424e813f0e8622542a186c90db6264c18d86f080cf044400689110b7e16c40c1817d0b8616e40c0808112d2067c03f806711ee24345bf4067830205f4040896902fe25844888111033e0414009800500ce327c4ac812c80cf0204088800d0026019c1be83910fd21d9c068828117e10df60c0817f06fa2582033c18102fa02044b4817f12c22444088819f020a01fc009837706e225441c887e30fd21d243b3802901a2095c189818d12e601bc4c6855d08aa050c03380aa86fb0ddc1b88950833f0014009800d033e06040bf8961114224b4066837c925b0ddc1b881811259273e450872313b2060c0bf8ab5032a105c139c21d00ed067e4508bf719b2067c1758acb0f7a1c8c3a3802903a2075c0f18cf11a5a17a40e682a11a120a041394959830205fc4b0837702fa0dc407580a7131e2546066892d852a25f20cfc18102fa25a40bf8961025626240838cae810304440068013122200140cf8081125a25441408d0892a306040be80e9054222844ac8d08925b00140c0817d01022444088800d17ee03a400e8013033e16fc2d8837703060dc42e185b911ee342414a82811436294c03f81c1012e2dfa040c0050222004c006819f02fa06044a8801d125a032406383910fc6446407482a1139e02044f0911717d527860c1817d13c20ddc0be837100fe0a5450d4081830605f411b8081012e2f6a54ac5d70d6e186a496c0050222004c0068951003a24b40cf4a57a3da1d62496c37702fe0dc44968bf093c324345ed49cf9142060c0bf80030e462ad43f489d9082e0e4403b80cb043a06524a8c19f06ee05f40bf837b03022abc4db820712a226460e080e892a305fc0be89a3033e0ddc0c18371012e27240418c49125b0a5414089ce833f0ddc0c1817d02fe0dec0c08be9003a03a40cf89a3136e081c0e08097125a27220cfc18102fa2fa4074801d06ee060c1bd80c7033e294c50d82070382025c554892d8106310a0cfc37706e20a52088c91106ee060c0be817f06e20dec1b48c1f1322044449489a3152a282c60780c7155e286c0cf8c14822326444888c1f000a22841bb818302fa05fc1b8837b06d2303c49682eb15ea04ac49189e118262a545eb8111001e2b74391492d981e26444888c1f030605fc49689231546032460e8af70edf1dbc3de492d981e26444888c1f06ee0dc41bd836915422a544968c1914ae25444f082a117ae06e4007879915bb2cb460a492d93222a546078911183e0ddc0c1837106f60da40c08add17ae245c0238c15155e24b40e0895095bb303c4c888a113c22a8c5aa8add0f792d5657b8c1c965b44ec4ec83910196064a57bc0c704e52a560c1818103a200740238bd6932306040bf896102fa25a457a8aa3183a264428e800501d613143c18c2509d2308c1dc8a950fe12bd6002817d02fe0bac083812b18252b76565807f12263032557c0c9018e068a52bca57181d2a860c1817d155d295e52b89911542060c0c0804717ae24445518939183e00141bb817d06d203ac053898f093e30943c582c0814f16fc2dc80a6932306040be8969000a05fc09689910212304a52bcaa1030606040238bd7183224445518939000a16fc0be85b9019203ac2628a57003a29ac1cc84bb09d2308a52bc5bf06ee060c2dc8369128212ec4c2c4eb058124e60c1818114ae261400e8938954700140be818115452a8660c800502fa06046078aa115470a840744aa183a2060c0be81811542246c4b48aa3155f08dc041809718192a8e4888c1f06ee0dc41bd836915462f5c0078c1503721e843cc87e713b20e440668192954700a491081b8954307444888c1f000a16fc1bb817d06e216e41bd83690302032406381a3182a067c56e84bb01d6131427483991845278600d8911183e0ddc0c1817f06f606044918961003a26dc496823712a20a840e082071832067c0dc8c0f139e1e84065876e92a306040be800501d124b60bf817d1346060c49689229223) (ReplayFast.packedGroup 6 0x41c0c1892b0bf2048c0b9817f06e216e4147811f06ae0b1c16982cb144228fc50f828b147a116c199874508fe19d43478a3b0afe1c2444e87410c1e184632e870088ff05f40bf810706661d140c1892b08b60c342df817308fe2ba43078a410dca19246c386f1112a1c1c3a043338b620da4344870e823f070c083817d11a205fc08f833306620cdc50b8a210e8a181630284598b620da422c4605838216c41bb83710b720dec1b486ff0e021bbc104870f0d2e20c222cc70f13921c3208fc1c3020e060c0be892b0b860dec08f825b04a718e451e41218de2290208fc1c3020e05f41298a1f0bf2060c4958173051e0c3408f876b06c2166c17687430c16208c44b810b11420dc42dc84590e0219243338a390ab20482129c1730386041c147830d023e1dac2fc80c704a603e2090c0c902422ad425444598386041c091817d0c1e0f8452043358b860dec308863a85db007c22c80f9053f04dc057428f82fa1c6438b8a3d051628fa129c17d0386041c0c1892b11a217e41b885c30b720dec00f8a2f04a61c6438a8a3d0c0a2902129c1c30bf2031c1868173053d070e2fc8377030605f40b9817f06e216e41bd89a9124a0cd412989ff0e0219240e1865d0cb6275c4fb83090596032c2808bd104e626e414589fb04b6047c3b587c301f20a3c00d801f03162afc4f84273803a095c13980f8838716e41b8817f04a627fc37f87010c7e05f44d48335118e17e42e1837b13fa1ba431d89fb13222204185830905da27044eb86650baa070c4dc85f71a25070e1bb837b033208240e1821a910305fc0c1892504b6141c16987170c9216c40b983690c1622044d1499182fe094c4ff85b906e21eae57186fe8dd305fc2dc83710dfe1c0431f88c70dd21bbe2d88369101a1c3a129c17d02fe26a419a8183124a17e42e1830f0f5627f437785f304a6141c169871502fe0ddc0b983710c16220435a86490c9a0a644eb46ef8dd60b4c28389910dca1c540bf8183124a16c40b985c306f60da431d89fb04b6182c44086ef13261aca377c8970dd6048c37786ab1af2272632186e69347215c4c9c6750e1d26460918d7c931b170c1bd863884a7094c12d89c1164627ea3d5c6eb02461eac3eec6e51af91eae37585bf0b620ddc1b487ab0e161b0c31f86e68f5705f40c086890d0e03ba091c5b106d21b24386812289ab1eac3ee84d492cf05f40bf8a27021227aa4afc17d02fe06044af810912cd25ae214813701e9183e083855f148117e60be817f030225ac0838962852f1c5c16985070bf21aca145c5c306f6183c31d41238b720dc436486ff02fa05fc3a282970516279c5a5855f144a161419f81811316060c49e87130b6205cc2e1837b0c722d1c22d862116721104223807d131a048a4c7cbd502c5263627e850516820ef459946cb89e60afc077429782fa05fc36886cd052d0a2e0be817f0d960a2c5144989899e2a2a404c05305e614cc4488705101125f64ac87f5076d25de1a8824b0bda1c3a4b9c25d0469241e1e483cd079e131431b4903920e240a3ecc5670fb11cbe39784789163254445849698a2a04024b0c2450395099e13380be896f013c00144b5896a12dc1c04959830e000a4a1c051128525461e5845f07990c96192829492931f543c84947a34e1d8c8ab80d3021e09da4a2c3eb0795250e21c914c9283001491247e587221f948c3878892671664385492d893a270a491c247047e0a72211c0150845246e33482e10ce11cee2d585ad079a1cec1e349118fd2207424f878908160e4a47bc28111270654430c81f04ed200617582188fb70f9c8fb4789893e11e206ac38301a91e1e2f28a228f0300543f043558bce0fa42ec8618800316e42d8800108e215142a1817f02fa0c0c1aa477f82fa060400280ea8ef7005c3f0467f86ee05f41b4818101d219fc075473f8e7e01240278c128e7f30340258c3c8e37445c53f86fd846e0daa36ec0470082003c104465185d609da2d0c1830302129e006804088ab1314075437d893e23fa1adc17d0302030415f80e886ab030409541dd854203ba0cfc3cf028b074430d413f97fe0f6c6ac4111a3520eda053c5bf0306170c0c0803f008e00441fe4085830605f404c4081879e0102037c86104ed0006037817d02fe014c0288c3d18aa031409582eb189201440268c0d030605fc3c28c43000230e4140915a80df16c40c1817d0b8601bc03bc441013101be0378377030605f41b8837b06d2025c02680530102060c0be817f00ee01cc10980050256330a037c18302fa026421585b10b86244c2208053010a01fc0c1817f0f0a105c2d885c30b72060428e8cb90a8633dc66e807b043a01bc2068425100207944ec8a6f17fd0216026837706e20dec1b48081967601fe0be81810186224a033c5bf030605f40bf85b9030200144888111002600340338923123624a404080c9018e250449984c30cc2199c3248945128e0b4c283831b0abe01fc053812d128604240a18caf17ca327c3bf8aaf23da078c35a4081830605f403389290302246c0bf8923022200340098911000a0ddc1b8837b06d22f7c5e88c7723fa01fc04080a71282156428080e9010a051409f815f18ce1614095819f129104fe0c1817d1252060448d817f124605cc082813f139e0b3c0ee8313053f03d4139c76b023d05163c387892396)) (q (ReplayFast.packedGroup 6 0x29bc0dd8661843a2b5a32ec5610701196e29791888cb327643da87a48c9f0fd41e546338726102c23c44c189e60f2a25fc4c10b6612fa311c1930c9e180a30fc1d90506064a308c9590ff5183e29691888c1b07641ea81a28c0b1bf488b45f993b2455c44945f78caa131415086a90d4517161eb81d70345170610e887a8b4f08cc53645478a8e02b22d2c4a51db5168e24e849f1dc1167e02888368b3b0624469459580a622322bdc189103115e60c291648aab179c2e0429782f20a5a25bc189096d0c9e0f78326829b17840a6454d830a2b2a01cc7170071095e22e825684a71904129454b848624ea133c2670fa514ae52a8ad88a0308f445b411b801a046a106c5dd1575055e2838156823f179408f411d8bca0472105c20d06ea082a27ec50710ad12a6061860c88ff17942e2445b80a6224222cc5db12ad0f862f783cc86b3179c467435786a624ca19ec5ef07950cde17386e2866b14343e443338ade1cf2186c5e1170d0bb62b6861e859f15cc29542cb87aa216c30142c78a3a1314248429f87be0e42147c1cd039e07b40f58b3c85170cb42b586fe84e70e142f785d484b7064c14182811dc1095e2da85bb08be0ea41d385dd0979094e259848d000a47da0f4c54d0b52152a0e1c4a1231106664fc879c82e717b415f81ce82b3162c386415785a61aca0aac4a9106a1da20a7d167037904f608389d6827717b42ea41398dce1b943218594824710ac8a64121807e2f9208fc5d70d6e185208ec5d70d6e185a07cca75082502b60be817f025e02b466140af899e2912056c17d030216c41b480ad015e1c3c34a869701dd02be09183710b722bec6be40ad82460dc42dc80ad0e021f742dc83710e021162056c0f902fe02bc0568115030605f4087891d131a26ac22d825b0e3206044ad812302e6192408f89af0aaa0c3c37888950e82140427e8507134a269c4d68661023a26743a282cb0b49047e0bf80af015a04540be810f117e0dc42dc86ff0c7e047c33285d4823f02bc0568115021e05fc0be899d117e06044ad8633134a032c64640f9815e02b408a817f02fa043c45f818112b616c41b885b906d215dc2bc89a70e8a1c3c38686990d221a544cf85d50dce1c043318665134a2674065827118e102b6057817d02fe02b44d0810d114244c2056c0ad0b720dc43d580ad02461f72056c17f015e04242e1837b015a18e44f440ad815e04240bf80ad138e060c490857b12be16c41b885b906d21c3c386811f0cea190c4b38507024215544f687010c92215c43a8bd5116902b605680af0af604244af85b102fe0dc42dc837b06d21c3c38686750c86047c4b38507024215544f687010c9203e442b897710ea01f44c74121815e257c28382d3030605fc084892108b61c642bd817306e216e43a0887f0d62192438086e6823f05f40c08333023a03ba07cc17f11860dc42dc85550aa227b44f286330e0102b60c1817f015e042449088c312be05f41ac833f02aa0cf419d8745138e277c4c6833313d2259c22d80ad003a18144da40af815e170c1bd811f030202bc4c580f91692141c169812111de05fc4f38183127a05f4512837702e60dc42dc837b04b6116c0a786230dfe1c0431f815702760c4c18b8139027a2b6c54d924f0cca006c00e8a6303321e3c8ea821082af23bc0c0898b030624f40be8a2502fe0cfc0aa833d06761d140568ab116061bbc00d801d1146298a09dc15708b6096c3998361027634f407a415784b6055a0a7c25b0a0e0b4c18d814f02af05640ab83610b3634f44b5414f8636157c22d825b0a0e0b4c39985a702aa21f42148137007103e609080af0302262c0bf89e7030624f40be8a25024616fc1bb817306e216e40e180f9059e0b1c1658a6316062b6c1458333168e1d1422d858503d21c04361875f0c4619d4599855f0a0a053a0f4c181131605fc4f3817d144a05cc32486610cba2cfc31185590a021e9a090c0af0b860dec38c811f8c722d1a07cc0af03d2070c07c8181131605fc4f38183127a05f4512812302e60dc42dc836123f634f4922812114c6007432c8b3f023e1c0431182238abe0f82090c0af03d2070c07c8123024107a60be8a2502fe0cfc19d874506662c0a0e1c17f015e279c0be8a2506e216e4189831b15b6184431141218302262c0bf89e7030624f40be8a250b7e05cc1b091fb1a7a49140908b330ebe047c59f8501019203d2090cd3d0b361414176411f8c92196c311855f0de103e60c1893d04ae096c531828b168d02be091818302fa05cc0bf85f90386041c186892b015e16742d1859f0a0213f42828507147228ec5178a3f01f204743a2811f0242182c12b825b141a0cd451e41218b7e05f416782cb141a287c330875e823f16fc1bb817d113e225c38486750d86192432d8120823b16c41b486870e1d03e60be817f06620cdc51083330e8902be0be81c3020e060c495830d0bf20ddc0b9817f06e2047c506801d04ae0b3c1298745131a28f438c845b04e60cc45108333147e17dc07c924f015e031c3ac8a1f23da1d5c35a81e90c92297a07cc2cf04ae00740be817f06e20dec02a8059026e047407c82350eda062c11181e884e70b3c12b801d06c209cc2cd829e84a717e4167818302fa041c4958257003a0c340b985c306f61c4c19b827306c204dc2cd80af08b6094a08fc17d0386) (q (ReplayFast.packedGroup 6 0x6425a0c49f1ed92cfe10e823717a528ae10b82eb145521c68c68870967b1724599c81d0fd22c42591c49f0b922c7e3f3918d16232c441c8466d8dd619b2572c6a30eb30d3454f472f87e213741e541a5834a1cbc2f090b1034a2abc0108758957f0084898473d80a61cf2397c72f034a4132397c72f034a2abe06190c68e5f061455f81a51f1a2abc060872f1fed2afe0c28759957e127c0d280c11fee14bc3978759151d2afe0d28f8c94cb128423c4a2185b61b1a4a5c0c11fdd24460618abe90eb03047fa4297886a252c41341a5834a178414b891110ea17e20d2c297034a244483580c510ea29924ffc0c320ad24460d28297031227fc2f08ae512223db24ffc18920b6177c87280c114c61cbc53249a181823f320d2ca1f052e06942ec8f96834b3ed414b89a900a606940c48a2113fe2ec44d04aa383122a8a0d2c1a51f2d17e686e80c5200906962ee8fbc82f306242fc41778312127c5d640cf82ee05e40674157834a055a222ce6d1bba1114778431b81863eb214bcb1f052e0c6c5918b3310ea2cf256ec0c315b92cf656e80c507a62ce62ef902896670f540c484a5175921d60c488749577030c55d4b23963e287e0c4894686370a5c18d88a90bb6273606191029153030c835476ba206031481043d3a0d603147ea43d1939a0f4218dc297163e287c252828114421bc43b287e7228e21a406980d112420e441c986570caa05dc2af831b07a6107c38a82d301ee1da43b59245239622a411181430862116a50fc0c31535206684f85d72149042e069810b04ed0a5e58f8189093e21fc58f881903120a5c50f85db01821cbc8104a1f83122446060872f1fa9206658f89cd07a2062437889e112222b2a1e8ca1f20e90a5e142849f0de21c1c40c89e10fd221a44c4878908ee0f443b283930caa15dc2a9829701a12ac60618ab095372a6c8814b1f831221d44d4499393263ef2581c49d12152bee4058b6c813f027c8b54af78ca21ffa40cc49f0de2206257ace7f0bc23aaa532ca651fa92ba62ef85dd1f992b9682d85dd20e92b8e010919895bb44142ef906a95b717747554abf81823fca55dc0c120352ac60608f5694eb0a040c28a748dfb286c3c887932232455c5fa86fd0f492abe8588aa98bba434a553c5d9219d2a8e5658a209127224c1408f968fef10ac3fb49df93be17742ec910a954344142ee90dc9537175c8824a8fa1a6175c8674a759596224a536c237012d29962f0900494c73db42f08f9694bf3f5c2f0900694ab0a1c8694a4581823fda0a5c14b06422a3a38dc7a10f7a1c6a520c0c1204128fe2ef8e7e947b03047a74a3b8502396a51cc49d154d26864d08ede945f1d440454a298f7a09da3b7c4a50edd289e0c49130944b2e5c50d476f850a1dba510c2831125218e14188628bf30a0c2fc4a1f8bae41ca50dc281032528665cb8192942f013c89848938f2a1ef44494a0d8502218a505c6a90c0527fe56589f093fb07640c949fb8042171a4f8c1d90f2a1e844f6c1910cc22fd24f5d11713d308dc42e47178b921c5a4f3c3170285279669685d71a6d27863de879511ed24663df81d1123209da4efd0e10bae43924e7c9cf1f3217647db49cf8bae17747ca49cd8bbe176c88549c9816201c24e3c0c11ea127060e88b56937303047a649b58a3a1e0a4d7c0c11eb926b613d8192935703047e949a981823d6a4d3c0f301a126960608f58934710ec1db49a19efa267e48985c9048a13ec4b08a650841264e2eb8fb493231e5c3df8892931f09140b9498d818643724c5c1cb039e0b5c1084977a096076c81a496b83b22d7a311c1e30c45259e122821692bf0afc351495b893e12747de46f18f2e1bc24abc2bf039917e68af85f9163d25360618f36928f457c58f893f93b2455c47b493d8502167249dc28501a124ce0018947103a11e2495c1e30d2f153434b4925910a2d7a490c3d712d924768918a5a91df0f5c1db48d3894a4412397c52f00a6128439748cf8b5216d4220409f813e0e4a463c4a50251230e24e849f1f4922fe2978433233922de28484ba916b01c403a85712415228e2c48b88914313141f0489f89d20f2a44ec1d903ae36b244bc071129a01e244ac7970f4522460bf818300e122363e5888180422c7a349c693077121fe1ea8bac90c7445443187b7043a4464566821690fb2c9c8a2847690f72f141c9487580a644c242bc3510d3d04f62e585c910ad043e43a813d133a043c50f413d822a04f243ac9cd15b6042450c485b8642482a42bc4d90ea6123241bc1cf04be08423b7c76f04ed20d62d485ab0985208e0fb81cc90331fa41c847318e6209da3eec3d50866199a3e9c073065601d23d5c48d0f5612423e4c43310111a5634a8ee105023c7a12dc19304b61a5478f47ab8ac2130a3d3c1930ebb1d743c9479d86a21c3209ac13500f11e3e3eb86548edb1e5c3df87088ebf0a0c38440d781ae002a3acc78907aa17ea3a2c93f0cad1cf629784128e2f1e543de8709832607445ac91148e0f204c40e89d90de31efc47b46ef85ca1b1a372c1850ff61e5c37246e983ae00a2372c1d714de19843ad46e38b8e1fec3f391890726102c00144df87e2137c1e546978f2a064a34ac2831e391a4602980028b4b16942d18f388b4b12742d2468985062c9a343c0f30051199e5c783908ccb1734294466383ae) (ReplayFast.packedGroup 6 0x25361568a0c928f05dc84c8177013e17bc330818915761fec4a384b7054213ec4a649478012265c5bb8946935f07445ba494785e6441490291088cc30c6c0bbc661128e17ec0bb8281135e26e6156859c935f0a041d789af1322207455749af8502127c4c8881d0fd21e2423b8393072213e42bb855308a230120bbc1770cc2127c0c4865a82ef05dc5f446058c0a4582330c947137226bc2f38b830cc207647da46618cc2458417582190436087411b819123722cc2330c7b70f6a44644ec866116612e3e1a9870e935f251c4d78aef855a06248bc8b8f0ff526be2fd818902462eba4a3caef0312251c4d78177207d2bbe4d78f7c807300e401449b982ee3db24d7cbfb02ee26bc5c189b903122bbc7e049b98bde26e45a3809f0012175431f8fbc970717ec7df49b98bf605dc4d785ef1ee226e47b982f317f926e60bb8b39135e17bc04f8c0b1ede12745c18ed0935f17bc0c4809f13722d1c4d78b3918162efc5de85c7231a01445f84c0d8c5e18aa605c0092409301e0608fc897d303047ea4b47893a2fe45994871855a44da293c0c11985147e24e848287bb14b4543887108f50dce20f8e8e82ef0dcc24f8be90bf606241d78b470bce301c32d8a41093e062404f8005231205dc41d89330a4e147c27c83dd1809301e24f81890cb61dba5a3cb4706e5301626b88250182333c6658736980703048124bfd8a5e243e404889b121d0dce2fd8be906e5048e2e3918d02450dce1d7809f17fa06243fd87390b8e46348a3800500a614bc39e882b229a462420e84190afa12547be837309ae209464c8c950e6d2ff60c487fb0e7200145d7837314792fa65fd85fb0bde062400489a91f7e2bbc5f48fc110623ef2091c82b0a5e014c0914bfb8bde2d1a514cbfb14512e6631e8b988eaf0a0488a87bf172d079e3ab81e68007000c5cb4bfb83122b2a54ec52f153a1cf25fcc2830ed92fc6296812308f5282e13d8a0b0cdd2c4624e8b108eb317ac3ac4bc783122f1a425c99110391f96140876d172d048e262812307991dbe0608fe68bf717ac04f800909820f3c2fd85d50c8618f455d910905e63eb43b791048bf717ac26083cf0e3a10ac04f80090baa190c31e80c112b61f942fd884b102e201422d45fb8bf6443a3f2d02d135214b43f24be98bf60f3c2ca4be5893a4622581c56d097517ee24e85fb1605151e1b485b906e20c142a346cd8bd603043664be18fce0a7a5eec5eb0012476a5ebc6eb0cd127b639c879713d92f4e2c8870c97772eec10a4bd18de22e5a5e5c81f03292e6635b8b990cd615ac25d475d8502258427d81d105421d7450d4bc78eda1fea5e2c0c31f612dbe28e8b6e97870bac18ac31503212efe0608ece8d0b1b443424bbd81823d82572cae50d392ee635b811f0c3609b45554bb781823fea5d7c0c11ebd2bbe2988aee975b457c5d5c86f150d2e9e0608db6974b254445885ab088d2e8e0268e6283e3245c0f84ba180a2013471c4b4783122d1a5cfc63d17331adc33741b9846e06e25cbc49f16652e4611881b2971f1ce43024b878d6e1a725a3c49f168e171a5c1c4b716650a2e337828b0cd51bde337866b0dee12ea5c0c3ed0c712de614e892305fa08525acc2f7046608525aac009151107c61838b9103de1fcc0e681b104ba0d24456829c811b2c5c0f881b1011a06ba5a5c8ad006d1d66351869d0eb20f3259ec3470e1d22be457823111212ce648982450a552c8e156871a8f5b19c433482e10f59285e0c38a1692671fec39c83728d9b24cc0b986cd0e3a165c5c24373a2f20ab4175859d043609ec11b837303612bbe17983b2826b17ac8ed409f834a027c09a8fa295bb030c7cf4135813e04d40d2873181824042383c0c10186403209ac1a5026a027c85e4135818604d43988707155f14bc3c44731813e2d6209ac1a5013e030c877849f02060e2455785df21f612fc14281351d6e052c09b804b13aa1cc40d38800955f027c5bc49078f6a1f2c4e1481b843a01ea3e8c28713851b3638e8933012a05ca2afc49f10360a7a04fc09f1f1a027c522809f00422abc24f865a815344ec440409f813e26a40548b5515b902a604f85c907122b74238849f167a2c8c48387670f7e219c59c8649050a253c59784bf01a6034406782770caa0b4c198850701510c3e2e585c909e61a8a054c2eb0abe0c3c38a821b04322d2c05482f50d921b34577814386a22a7a054c7d10f9a34f43a186cf01ee050c0548055017624da5a5c1a705352ce604f80c116723f5256ecabb013f027c029818916960c6a085c1d91435027e50f8add094a0a1404f810b115204d40618ebc826b001411887ff05d609dc3de87650fce034c09a839295bb014c0c48b4b15b9208e15988228e63062414287308217127c0c48285021524ce15f84f3126613025bfc2eb14fd24ce0e6803d01dd042e4998b23167a1ef43b3810a967b127c59e4b7d80a62afa515c23114561ffa55ac3df15692de60d2906496ef0a142ce4b73894a3e7a04fc41f013d2dae252829e96d30a044c94b679e76175c7a1432583c6286a12ac295064a095209ac41702692d8e87b85d721f52d7621f843d07011eee3f391470f760e3a5acc1a521dd2d5659189e0969714bc2e48b4a8c671f9c8c686329697171c8c68b1522992d260108002968f20ec3f38bae93db07644f646618cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed43e5893901ca28dc6ac86ab1386276c0648982927305fc0c08938912316fc1bb817d02fe0dc42dc8369030219fc67b8005018205dc65c8c851a52316c6b182c1055a03bc64a88911ac212f414c828512732b544bd80c91395224667b82ad0302060c0f28bff070a0ddc1bd85dd23ee124c44881d1040e083c0de85e70f3e455c53f82f31062359a448c939112244543db87bd22321d940de802301a1224613d82811121325667b8181030607945ff817d07d20ef46ac8099158e31545d887a098b706040c1867f02ee34a40f28bff190a001467b837702fa0dec26084f307d2316c0778d5905422b1c3cf9157129e44546b0827b05021774448c1b119b91a3e2df837702fa0dc40c080e901d60a8415f868f098a13cc67b8d41010234a41cc800f19ba0a5460886f70bae35621ccc183030200fc02081d1079e0e62040c1830302004401f804107f202020eec0c11972002400281a505be060c0be8cf7192a31540428097085608dc0ee87270002012c0568c250426224264ac239009e10ec0ee87268d9705f40c086ca8d5b32543568d229933250c6284c958d5a34b41ed8bf681030ddc0c1837b0302074410780810731324e48a8c8f90de317a0eec17d0302448c88c83bb222e13140ee4c7b876e2d243fa497d87520f3c4be497999ee14bc6504931830606044bc8931003a2932139c5bf0b8609cc63d4c8b886610e46284c878b6205f40bf85b9025a04ac1818542990716fc2d8817d03020e14004838701d203ac15f84f498f717a42024c7391ea1e52037cd17018208740378c6f05023232037c001015a0bac037828100a6319a638c4a515c509d63d184a524820e4a010c02104e9223e010888e8e23008438846e380421b8a5d6c021175918460108610824700840914ab580422ad25f2c02117c92e360108b8c98df00848974bb180422ec2348c0210d21070e01081c28f1b00843c649438042250a635c02123113196010914c84030084100472d80421cb21d9c02107652c060108b00955b0084556472780421c9a391c0210e451cae010872a98c700848d347fb80421fea62fc02122bd20fe010883e959700848de4a13804244b23a7c0210e9d24be2d8836905be1c3a044c18302fa0222494c1891ab923d60108aca8d5b23d460083d71a89022650986ad125e022449446ad830605f435640778b62060c0be85c300ed317617580ac8bfb00842fe4c5b87d60fa41074c578ad212f2629c5d90c3502ee05d8046989f073412f81ce989b1bec11284b10dfd143e28785150919312e13580be98930d2c07642c3858609c41464ac189762b0425e4c47988e43d4299900c988f14bc2969016919b23340054c418bc206ba35ad2470d6915ce2b98700987b08c410a46578ada12f22e3c5ef03e112c62588c20830b06142e3422389422d7c3d1916b01a6195c1288319044e47a411149f590d6446489184cf055a27d458d485391d61c144294c3b8bce175261bc5d907ee186261acc350a5e14cc86f4c35a01614b48004c33985e3f6c2968fd0985f14cc8f34a478122291c2cb8b8515b1021e00b8086985330a484e85331fc530a6296852f1fd9309e23082629847158c2a448538dae22244294b259006213c47547418e822c947bc4741894a127c84d44978936125c3a04b2d8e8e075c596802898431904247487f830a21fa60fc64109661232447c3db111d077e0ef8192983330648fb4c1d809a107c20946c18d82146c07680eb06960b0260dc52d0da530661d684ff091d305e2c48380981b163c2234aeda3ee0ea42848aec96330fb458c8614978304ac2c68130977309744e349ad83ae26b2376c5eb0dd92ea61eb81d70731157e2f28bb8830f061c2af429780a20a5a574c0051751297e5748a5e864f0dd41934b318bae2cc222bc38708ad1cbe2f3872e84a7177412941e580220792106c6410419137e2f384de8c9f179c32744c18bd613024f7c00d13dd271e099834f0495262e28e8132805b00b44c549a9802622ba499c2eb042902362ed808c8c4f17a431347f38bd21fca3eec385101906265be8189138e127c4998bfd13521f7443a49a99352305c5be8189138e127c4998bfd176e2476267873188ee247440a41898e620624606473197821cc40c48b7d175e133c3884bc196fa06243988c191782303624f86e29783269421985c78b8e0f545e04b15981a2c5260cc9a9182f027c004839c8e632df4499873097e30bac2104b15a24644641db89af0375244e4ec82a1162a06423f9c913048a10844b0821705fe07e45014307860e245c0f787f304562fc241dc02110752ef610282e893532afc5be89a9177a127c01086330b8d30563e682f498230f540ec8398980b1aa430d4bfd81823fc25fdc0c11f9d26a64d48715893e183e010860e84db119c13646d58e261c5436a49a996fa26a25f8c54b053909b61368638977f03047aa4b83899e11da5bac0530a5e15ea420c021108102362f4808c966318f435b8668962b07440e4413b8c7a04ea45fc4cf117d2abe21982d0926711c449949478e0a1b4a499c933128e283624f865b8042196a4a3c1771f1924ce0bb8a448007008400147258a5e1c923acc63d0d6e1d62330c52f103a202c58a87248bf714b43c441778cc224cc4a3894d02ee17ec8834933813e05dc2fd9107128e0624002893320d5) (ReplayFast.packedGroup 6 0x29345008abc80df019c2ee83830a8e18fc00e83af0b7e16c40c1817d0b860dec0c084f502c21dfc0778115130604140e2892f038e029c31d809704e647dc249806f027e047c6048bdb099e0cd621d8986823f0f6c6b78c590113133c3c6406f8b860ebc2d884490b7e13d40448c5518c2133c3578b610c422d92033c547003a0ebc0378067022904260448c4517b631640ed8a711496189453440678b8616fc00e83af023e0ff42a3806f06ee060c0be837b030203a415f81090b9a177c10480470d5a002c0c18181008e019c02a8018821305f40c0854700de03a4075869b057e170c2df801d075e047c1fe85b102fe16e42a29205000e0cd435688cd118a23cc0848cc2823f151c037817d030203a415f854700de17942eb801d075e16fc2e1837b240a001c19a83ff0c72047a19ac5b10b72151405682eb030205f407584c501d20a842a3863f003a1a3c1cc89790f0501be00e83af034a01bc08281610bca302a0b0c5bf0b620ddc0be8369030213d45484105801217a4902406f8b7e00740d280050c7e0ebc2d88377030605f42e1818107fa0104356806f09ea1b1407786f7054209ec88a87b7224624a46948b1b1a7501be1d78183000a06042e185bf07fa010435685b9097606941bb817f06f6302c0ee85ed0312083c63b8d2d17ee33c40ed89b712de0324535401d80de00740828009018206242a38d49066a17ac0b043359a9201bc08281890182002400e8377030605f41b8837b06d206041ae82c101de0cd464b8c7718da07944c182ad17be0f0c2f380991912083c1258c3903b608e4524433583120d7425384c5001200141bb818302fa0dec1b48181066a07944c183c10786179c8fb8099041e124c1258477103a1efc25b84b986d609da25bc27b050229e464f84b718850cd60c4835d094e0ddc2a3863f000a16fc2dc84bb1a7632bc67884b904f60cd433781b10d8a18245aa44b9964e1ef48c6882a894f0ddc1b482c10b7e0dc42dc85dd0bbe12ec69d8c7719e20a5419a82ad12710d762a380090bde05864288d32822b16fc2d8817d030213d40754105822a0a84082411582fa06040744105820a01bc0be818108aa16c42dc805b196a1514297835d0159041600e806f02fa060433f80e901d60a842628105054217bc1c2800b00b6151c0b08114866b31dc1408cd882c30a8432485bf0b860bac53f8783106248143de87b50bae1f9c8c689d908ee058402a800d080e019c19a8c7719b22fdc19289e4866b127c5ef83df191105860c1837106f6060400c8235042e070402383cf0242127c1c7841f181d04862978cae80b705f40bf805a820b17bc1c2817d02fe260c02dc12b025a0bac4da401d80de16fc1bb818302fa0dc42dc84bd0532007463f8c9100b6319c08281210cfe17bc19a8c77093a2ccc25b8160866b0e14089412186ee060c0be817f06f60604002818918ee079442185e1010e05145ef84170366083c10e8785121a303c3a78c38820b32441b883770532060c0be817f06f606046348283020e127463b81e517be04840028145191208440f18a091366064c0828c72828b0fa43be41218302060c0f28bdf19220a0c0be867f01d203ac2f782a1066a1e9c0e881e319120fa4629405b992205f40c080c10cfe03a407585ef0d960a842628335192e016c6348283168e445463b87b710d6245464487a707d217640a2405b870a016c23b849d18ee044e00b800a80b705f40bf881d0f7e28b453f401d80de05f40c0801d0182016c140828519ca35341c280e901d60a84262811308ee20743df8a7f05d60456056851d000215ea089c49f0ef634da02dc0c100de05f40bf818101d203ac15084c5222a1ef48c6847b0a3a04b200ec37106ee0a642dc85bf097a01bc2d881830302044c6638285094224dc4bf805b193e151405682eb04ee1ef43da918d13b211dc0c984c503a200743bf812080b7060c49b817f13aa170c2dc87851826016c2138ae0822701bc0c1817f02260a041428ce5022a04dc3c28c30822b16e42df84bd022a14bc0bf89f708f2000422ccb49103904562dc85b102fe0604065852f0a8a258a089c37106ee0a642dc85bf097a05f40bf810708b226742538115022628a2253c5b102fe16e42a289d688b316c40be85b9030203244b281090a8a2602083c17d02fe275450e8109020e2f62037c377030605f40bf837106f606046a0889108b20a840748005018205dc65c8547190a34a44e581e51ac20a645ff8285121a31542538c25112e1e140378cdc894f060c0bf80a1026e247a22ccc8508b234a40bb801f112217bc1c2818302fa129c3de84b9121a315225cc37702fa05fc1b8837b06d223d4000804f025a2cda253c17d02fe445453f828105d6337409588310a8d007e69485bf06ee060c0bf83710b7206046b084b9190a0a644a78285094a1ef44ea893712fe1f9c1c9839100b60f3c00f8c25094e2ffa22ccc850302060c44886cb06ee05f40bf837106f60da44bd80eb098a11644e5854702ea2cec4868c550256012417589db94fe23d43de49cb8bba17bc1c2920488b3358c2f785bf06ee3584361894f0f6e1ed443589d9122a35641f485d908b2186c66e81d116bd25ee44885ef070a03044bd89838bba48142a3c5b10a8d25ee44886cb1ac616fc1bb817f06e216e40c08d61097a0a64361894f050a)) (q (ReplayFast.packedGroup 6 0xa722adc5551bca37b41428db88aab155470482871b79155614182811b91151e22e83f7075114ae2c783a908ba12da293c48d11461242289c64109660002281c3f5008513fe2968c64800312340008c1889a300045a544b780022bb2046c001011912d60008b78894f00045ae4485800212d2147c001051d115600088c8889300045a244438002248a202c00109fd0536000814c87ff000450743c38002280a1e0c0010a5500de0008036877f00042aa43ab800216da17dc00105f50e8600085ae8733000490943818002140a1bec00107010a76000829c86f701445a4413d800217241e6858912a2123409e865c86ef197c28983370d8e0adc07640f98a5a03e21b8c16b16e10da6054839286bb14bc396435b82ca278c19ac0eb05970b6408042738002030c00883eb09d20f1c1e585c90b9e09cc8fb84a90c5a11742558c1682770e0c09d4279886a48a209dc5dd027509ce2e483bf0751083e2f08a5c83bb179c51141c58866116a0c1c52d0825029e00280a6830314b41be417f885631920bec439155905860ec82ca82431e5c3fd411f8a3a250a084c6430d45041647a89f08197013447a40ad893e18da040c1d7032500060008d1680ff14bc0334077a2462b2a033c45908f5016e4de895d019626fa00ec1170ee61caa000c001003a01fc061817d0302016c07482bf054205f40bf806700ee32d451682a100ee32d403e8d510b62060c0be85c306d2047c28e8541088635543858c8b0e0a26ec4294077809e276c03e82eb015a147464c4067830605f44868c5080b70074061837702fa0da40c0810501d500062e185bf00ee007403f805b07fa019c08486ad0242000406180808213060c0c08040810305f40c0808080cf060c0be8109121a0074090877f098a000403f806680b70074061812100b604240be818101d21dfc2758485070e0a842f480010b6205f40bf83710b7223d43de8a7f05d604ac2a48a890e02156a09fc8f512a9048603b801d01860dc41b480ad027e0c143238ab7091e13ac090801d01860e1c2df837702fa16e41b4818101d20b042f48a890985048600e80c306e201dc03f85bf030605f42e1837b03020ff40b080e90242011c48b85a1038213420b0c01d00fe01dc35680c306d20dc4056813f060a2adc26282eb07721fc48ab801d018605f40c0827901d104fe00e80c3023f05f40bf812c81032d243fa8455077101de040807682130074061837702fa0da40c0877f020b26140744077803a01fc061838702fa060407480eb00160a842628017002a01da053c3a1091d01de03b873f169223d43fa87bd222a209c61c82811885020600e817d02fe030c096800100fe0ddc0c183690302016c3bf80e9098a13ac160890d00cf322c509405b803a007e06183870015007600e805b020a042467b80671ac216fc1bb818302fa05fc1b885b906f60da40c084bd05323214142801f010232e43c28b3b009623d409b89590f7a27543fa894f094a0a8469480ef01aa1314484408180ce016c6b08c85050a05f40bf80c1025604b417580011451007e033805b1ac23214142837106ee0a642dc85bf097a0074082810919ee05f40c0811f014e030407580e9098a0a84040801e814f016c00e8105021233dc2dc80670b7e12f41b88377053232146b08285023e33741d7818302fa06042a38cb90c8604fc0e880a7007e1e1c00280e90542007a09fc18302fa2d7c3c8879522322ec409f411f99ba047c5ff410986b604242a3411f86ee05fc1bd8181036a075c1038682820f075c34b405b823e019c2df837706e216e402d84bd053232342508285020e149a02dc10502fa0604074805b0a8e03ac34c82a1098a160403385b902c2000457e405b82fa060402d41618af623d428e87bd16fe02b2090c37703060dec0c086dc823f019c6ba411588662e4a084c17d0302320c15f80e9034a0b7a082c01d075e058408283af0b62060c0be85c3121a1122082c0670b7e00741d7818102fa16c427a80ef022a030415081830132041465c8c551ac232144a78bb10f79041600e83af030205f42df85b109ea03bc08a8189030602642dc8067097a03040d282a10efe151405682eb14fe1edc3de9123231a041409091f7079e04242978ccc82130ebc64583aa820b11ec23c84cf1b02128464b408583ae06ea033c0670182321a037c3832409016e07480eb098a0a8402d4067803a151c033806f030205f404280ef098a03a408285dd18161a2c2f680050c7e060c084803f008207441dc811f0fea33dc39c8bb3027f06ec5368c54823f17741dc89b10fe20e548ab91870cde11ec13d851d18ba09da084c5dd1816179400283af0b7e170c0ee8405132a47da082c5dd000a0f3c8fb81dd09261cc2042c06f057e0a84033838306ee060c0bf837b03020214008803f00820fe4104800b0f0a33fc2938c2d0e36012c47a40858b860dec042863b00de04240334085803a041404283af0b62170c220410580ce01bc08281098706151c2f28850820b0ddc03782bf06f6083c2df801d075e170c20285b106d2092c2248109003a04145ed83db18b1041600e813f0b860ebc2d8844906f60da403782bf0496019c2ee83830a8e21441bb82bf06f6083c2df83af0b861014346869b0efe47dc2498335076204141ed8931047233ea082c37706f6083c6008beb0472) (ReplayFast.packedGroup 6 0x6fa534c05302092636534809f131929a65368a689523048450d4a6d94c229b2546c12116bd24964928a64950b213c31549ed93da1fea538c52f14c929b6060809f2009216e42d85b5017929ae27f8f9c829f053c50a4a69813e069486d4a618b92048a52ec05311e92956296858484db186c1368614949b062455d4a4b86ea0db411a805d80ba08621a6cb57055a074434086a90c39056635b88a30d460d340ac4a498bde2c0251dc283141128be2b182590a9128b610d85a70885287615f80f08b4315843a985a0941f095c5404a0983c6064a501c5650e0128062eb8b98936319244d848af802622ba448c4a1112107de02881f686e303041ad433f8b5a0dc201ac6cd0069058e19f816282131b34084491f8b9a247a176c00505d9228e31e88a280b712cc02d48c58bae23122e3c00f0b8d0d4e060835283e3003c0f849f78bae2e7a1dfc0c3077d0f0e16b83c2844b0c8c11248cd8ac623323bec0c30ef927962f48a8c93b716645c746f78c7e1bda4ebc6b70c7a175c3348329173d164635185910d3d210600285478bce151a337c2950cdd1616420847a82c716140b149d588c2111a26ec4dd06f926c64b884a1094a42b236dc49f1239055e15681568c4b26c436d86251ced274620f8e409397305436749c387562ada093c58d068a049c0b8467f8b222cf2184c309130219fa4dfc0d5052926f64ba8e0f03b237d24ddc07707751d163a28276936f2a644fd49b58a7a0df215dc52f1285042626084f30bce0afc0b9895701e2184c1a78108856b0aec15a829c936700348f849b18db60a141418e4a933b1f9c8c68b10932b1914248435d882e014c1ae498787ae10cc63d4985883e2ca24c1c04d083e2ab2350c5ef039509a6134811c82131c7427985eb02122a7c350454787d2151a289c5dd0a2526060eb81e31ef525fe8368285209125ee0f185be92f303bc07680c102e125de0048bc092eb379c82c81db206d0c266e283091b7125c67c48f8f093a3e124b7cf691f5e0a0c7c446db9d0228ec75042258db608924b6c04d0e5925960268abe92c710f41f283c692bb0f544b640ad87aa02b24adc5890b1a02724aac4b318412506351869f068e2f4a446c4af06f9012e44689c2803b012c00e47d980e61f6403a493988ca109a49bd25513e524d62e485cf0cdd24c627084f106f924be04f85cb11930f542a089f28a8f17641e583c90a8e176446441cf8186073a053c5dd096619041d280a723ed24a606184db01fa03b20a8c6cb13ba0c840a8492383a2021a48fc1a50015245e21a84fe838f127430741af8b9e172c0e681b10396071c0d742978a3a0a5a124c249017124562c385488cbf0f5432f4909898a1c42457c8af0b9a027c00547f790f21fdc4f1490780a223d2481c051150923ce02480a1145e1c9a469c5eb09ce1244412c48d079a25442c485610ea60df2269c737104a134a466c58908ba0df228bc5170d85185e2f3861b1702185a1ffc25f06ea0d9c1ff48c98b1e12da284c5d90022193c533881106b214242b4858f0a8e0df22afc6b70bae18f42f28ae5077a157a462c6b70c7a2e7c2b5866a91570e1461d48a38bca2e1a384c2810e1122461428907164d090612081c890a704cc09683211155134621c841f2451071e0e384d090a317bc0e64831855a2b1a352c3db0d4a2402413c07b167e21720a6c8e5067a11740a647df857e05cc5c280f08e431c84458468d812e1a3404e43fd808a00fc23683fc8f0b172c2e484eb0d4515062628b5107210bb65bd854100f60c0c17681308f07086410b82fd05ee1dea3bfc4330cbd1df6274813c8ef708f414e4399911a195209ec5cb027a12420afc3cd12a20e62063cbd502bd017e2c4844680bb0c141a1821680b717743208ac480b3016c063805f00b224d202dc05b123e01744e8477380a614cc6324743855a289239fc4af0e7e1d0c1de88ce8e870e9c1d280050b96123a39fc4890916172c55c43558bb2460c1aa82e5146628da285c50b06f90f0e1a083c28e770a1c25288e68e630e1c2c585428e5700242cb858f01d51c2e18f80cd85fe0a72064c58d02e1031e063897101922a5a063c0cd018e25d236ec10106fa0b642c780f08d9725043f046b588ca0df228dc51b05ce1b0a127c719049d1abe27180c30f82163407546ad863a0d0c14e469b8a5a1cb234cc0170bde072c0e68087188213461a484d08d1f01dc58d468d88c6312a0b6c16d02ca025410d8aa506091a2e5da8c5e8d0725dc0eb81e3210119fe7b181db1ed50c260ec8dba85870c24161465f80ee0eda32ecacb2246184420483b68c9b0ea420b8aac8c7731240b846399206415c83684a51ed118961438e4e8c133d741408ff88b7318242dc895b11a5182686e90e509423e5a2e1c4a51cb116fe2df8281050e43422dfcfb705063e2a166c2cd0fbe193435a45b99f2e256c7d645b78b6e0a0452a45b79f1a0a0c7de45b1883e42c20a0c3610e8605022d7c5890e7516862f783e112a216241be43a18b12158425584a706fa0e8453042cb81d603c428a82ca86a7059407541cf8bce486425484e9077e137c2c4852712a214dc1be4035857e13cc01a41438b320d4c4c7870e806b17ac1c283e1067a073c0e6800b006a168445886130212050c35045a18b56145c08485818f3a1a820fbc439164a10520f9c1f303ee))) (q (q (ReplayFast.packedGroup 6 0x1ef443386550d521a8c1508a151d3d0c3e24e87e7231a23d41c9840b14c9093e0568ec706363af424e81c1077a17240eb830f1d6e0f2c1e7824f03450c5e0568ec706363af40e083bd098a396407bc49d050e20cc0398637108e07540eb88130ec227643e580d301a21e8c597855d062e141407b8769248a183c379431b85a60c6c6cc8e9f03820ef40568ec710c602b41c4803d0b960a8415689291d9213ac3d5431b83820ef401e85cb061e124c246878b098a3b245d482ad1d3d0c3e0e083bd015a3b1c2e2824f85063a7a0e6c4350ccd070605683890be6178c0ce8d99034f003c01e8486833b02b4763803d0b96076c1ef819d0f421e648dd87e70f8a0a7c3d4860309263af4355848d125e3b242738eb6833b3a7c05683890be6178c0ce81a7039a2b1c15088e303b6006c7638b571d92093c0e08eb6849f00f4127419d958e0a840ed85f3015a00f474f8b571d920674127c9c5066e0c3a0cec0ad1d8e3a7c0e688e307be076c00d83890be6178c75b840114a606740e0c24f23761f9c49781c0849f08dc3de893304ed07360568ec71d3e04f61428e58815b39641278e9f015a3adc32481bf147e0a0409e81cd1d1e076415681a31d920f3c26041cd827a0a8474f80ad1d6e28fc2e481cd05a6074418d8ebc827b3a7c51f8281049e02b475b8649037e00f42e487a70eae445475e87b70f7a04f443587e7098a139c1c88ac91d91093e0568e59093e0b4c75e40ad947e19240df803d0b960f540568ebd049e131424684931cb20e443f187e922461e5c3df84731d1e3a7c2e48708849f19240df83d5049e124c49b424f947e093c74f82811cb1093e32480ad1d7a093c7478339037e28fc2e4819303a2073415089f30fe2455c88a8e9e867319240df83d50d25093e32481bf147e304474f82ad0f163b22056c649037e02b42408e8f098e133c127849f1cb1093e32481bf147e07641ea8c2b0c1a0e4456987e3062244643ea8e9f17ea06f4301860104fa0ce412791ed0d61120632481bf147e0f542e48e9f0902133c764895703a2396424f82810345120632481bf015b02b472c4473947e19240df8e9f03b224bc3f487971436396218ccadb1d8d0b4e3be8eb683cf3b0c2ec8eab037e12941408195043a286c1288219042e0bac11b87a50e8a1ef43da83190eca1f9c3e5822712760e448b486550f5e0b4c01181e682b73b0c0df85d91d5612941408195043a286c128818b0032086400d82eb0f4a1d143de87b506321d943f387cb044e24ec1c886550f660b4c282815a87a30e1c40643c1898a278a14bcc1f12aa131414b43bd9d860a262ed8e7e83ef3a3c4cf8e408383366475e83d70f5106fe01e832f03ee06fc3328288837f277c0e08b67037e2d8c028843507ae31ea1cdc03d0cc90cbe4ef841f03822d9c028803d0b960cba1cbc473081d07064ef803d0b9a172c0e082890a5207dc20f804d065f2d2457189931016124c24f8a9b091e147460e431b94361e5c5cb41c183821fea171cc7314dd06fe4c981bf13be17243be8b9715350a2671585d71c4d06fe1e88797037e08740ca8b69151d06fe1e8821905d62a3c0df899283ef3b1c2eb8ec283831ce43cb83d1133e198c40c41a5893e14bc47f419785ba1ab20afc57d076213e426941278cb228ea086c6ab191e1a02077c2ad0c09035e0c4905a817b0f9c26c83ca813f172c2e4828509422ddc2fb8a8a807b26342f0803d034a41945f48a61115100f60d2809f007a42f2039cb5f110a2a2a01ec31b007a07640398573032e0ef42508287124a2d7c3ca876501a60434082403d807a027c8414073813e26342ec90cf013e431c01e809f2106031404f8a691fed016617188f0807b267c2e4803d067a0a241e4403d931a17240618005141e267c1e0823d0ae6040c24080bd0d9a090c2f085dd0536176404f839707ce0e6c06b81d10382084401e836d00e6052c52589730432016429780ee80b301647c440ef8b9218d42db815f024e03bc262847b0bea204a0afc15f0db21c0433b8af915e61884573415f8b96172436f85750cfe057a039c36d020608dc04f898d0bba172c00288b500e61f6410e8213065e482c37385a912f2131407281f708f62e5440941f79e3243340fb90ca81cb14bc29990cc81af26341cb85c901860014507899f078208f424080bd04860734159829d0fa6267c4c685c90186001450785730206073407283cd00be038400480d707360e5c1e0823d090202f42f085dd0536027c0a585b7021e084c02c8a611f1112064c685c907d612041e440598b6e016474f4573813e29121bdc37b0ff50ef604f8f8c8637027c553898c832f027c554898c813f15cc4c685dd013e42940cb898d0bba1764534910a832f26342ee80c12051027e04f83bd050604840cb821d100209dc3db911915ae2fd204fc283013e26342ec8fb51482212c538409f931a17641de89cd013e076437e831a877b15cc54c4289877a0a22240c98d0b920fac4a282898902163c1444573931a17742db881e890326342e48005074e0f2419e8753090219dc560432f865e15ca31ac8990c6a0f2254ccf7d131a17742ec85c91532429484f80c321321284548883b03c613144a28df89533069484a4a97818240120a7c2ad029d027e04f80c3154129b63568218903f17245e3418f84ee207c0c741bf8502) (ReplayFast.packedGroup 6 0xa9e816852d18be461c3c4895d0dca36da146c1d70f3202045378b570eb60a9c1578311051a09346548ca523c52576327894f898a2e6a4a4c13d114224ee2388c3318be461c3c48f4c91432284815493987aa19745c649378186407a499c38710c624be2948e7092533fec490c1d9123f1fec3cb88f194363d7a450c8a11fcd235e1ea877e918f231c7fe48cd85023d62463c7431ec1226644c8fd691433f5445088c39fe60ab449e8f56915310ac4c148a19faa030c1c388a10c8222a2450c0c315964464461838710c620d415688a10b3a0a04005800d1c91230e0eb88ab96ae3fda454c7fb0f2e2b2c88c866311520ab456687bf0f2e085c10d821d05d606543d2860891533fe46e985291cca3d4420f88c6914316741408db691332ddc7a6488d898a324a0b0c7d51fea05847f846e789d21b9a43ed021205207640a78ff690c7107c4b68b5b0251215e6eb85291cd10dfe1bf90208fa71274371413da0561f4c7f3813d2022211e2678710904b0a0c43e413d827a40122bec7b51fdd04f64238fd5027a178c22b857c827b3f543248825240a404480d81bf07aa04f44f8457da01a406480e8ff303b20f54141857c8c3f403c809861f1fe1212e50a9006908f3f544128a891fee1f64814481f855a207a41acdd30a523992412c3872035207e88b823706d645e23e9c7d320563f9c7ea90211fee07643a18f5a903313a425480c310491f8e0ec85bc8fb30ab443147d3a0561f643e987e3200e3f347ef8c5f22ae1a247f747e39faa200424e87e31fd1200658f89fa8fc7317c8ab8ff90c122c9a3ecc3bf20351f4e1c28a888f6b0ab42de479983ae16f22c9c0e90b2603b23c9c6cd00151a3e1ed868e829b0534186468781da0744343478f8bda1a7c2c8879d02e5100e26784028ef72eac3f842b58bda0ad414e885715b11da63fd8881179e1e5c3e284931416064a350c6a110a208dc1508201175a13b621588a0896f00442f583eb096d091e008804501fa091a25bc3cb141e13b425b4757870620323a2c3e9098119ee140886480e712841438b5f00e628643c9867b0f1d1c5e156813f11ea09ec3d089c114f1067e354819e8e130e1437647018e5e2802379c645018626541e886f307f61eaa37fc0a912411bf60eb8a908de70e1c0228b8b0f5515f659a89490325139e3228786833f448c88c83b9033e06f2106c57d041a02f446683cc89b3139c27184d90bba12cc28284d306f91b9e32080c3104a1f0236cc5650a911b162ef89a88abb175c45541cb892614742ae411d8396098c08e43b593f61f9c32484711e9a25747e6877f079e0f6c6e788f5120e00440268ee7123e39841da8246822b12cc41e8483082e0f3c08a46c19136019a28ac5150a2201022aec4e90ab9038e04c80e30015142e2c3850a8d6b16ac08046b18866260a286c50d0d721b02356cd99083e3842349c8d7026519fe29685331fe518ee31d80ea82230f6c08888e28ccb06240bb90c68b1b111c02f857287cb1a7451086a6877b030c2749219078e0ef42e783e50b1a2234246465989d2030c19a463782020b6430246359bee387c0ec8de8868f0d1c386462185e609da16bc2d701d9183606184e502de0b2a302c0c3235912f62d485ab09790ea6002803d07510cd619a80f08ac717844d44395818a158c232839507ce26d424545f781860b2a170c5cf0b421b141b682e111f516862e789350b4219a22b1c5630ad2122a2fac0111685171628884ba8b870ccc37f83291071168619486fe8afb12cc32084888ae71244245864110691576061848a8aab477c3d645418aca19a2282c5dd0c821eb42b7856500b5108e00a85dd096620f421186b523ed108e257842289bb16d42dd84bd09a70f941d2845d1501121e27684dc8907001401e91f6890325cc10d447380b624e4053440f8bce2a22130c1d90e8500be3f0887901320984017440794f6137c25344039076281c3474401870646921d5c64706fa0eac2728490877b12a427485cf07990ce642e8a930ef50c6e2f7848d0b421242127c5e712a2093c1e54289937a25d414481e321150c662b484ba862f02a41c7430f894a0da2169c97b0aa90a260eb8974849f0fc41be41eb83d607b414e4247a3ee315c1d441f78066146420341e7815a107c026840e839b436c4618b7321e100de11f8247006e29b20e0c05300a238d20cecaa50539056e3e289d907be078c3118482827b00f42e591bb0fce15041dc40ad815a3a7a07bc051086a31ea056c15b1b32070474780ad077a067457a40ad82b636640e08e8f027a0bac056828303ae064c3c880f722323aac2ec8ec308062fd20e0c1b5015a07041418717049e23d20e0c1b5039a07da0adc03d0b9a4694056864902b6069c2f1415b815a39640ad85c90be60a240fd862712ae0a84764894f0f6a27640f3415b807a173474780f7234a3aaa09ec13d0f6a2764056803d0b9a056c57a8eab050617640c98ec303c646946cc415b827a1ed44ec87bd007a173447a824f03820ef4005815b1cb104f6056813d04ed02b618c80ad1d8d07361de8af5147e3b1c1878ebd05a60f542e181cc861f2bd41de8a3f1d8e0c3c75b80a914710c3e57a8a3f1d8e17244ce89fa849f01440fb40f7815a3b1c18d8ebd093a070476183bd0b96172418b824f1b32193c72c8eb7050e03dc2678ec9061e)) (q (ReplayFast.packedGroup 6 0xed48148a3b1bb90ed63318dd286ff04f41c180450c7a21da178cfcf076a3f5a161cacb13f62afc3a487d5120e013401480270c02180c27e8a570851091e80d81bf027a01141788247018619143c584eb095e12ac24882c30a910dde44089d90a350bbe7f890131bae048451d4247808a06fc09e83831faa091c81081d90c8a0e0c3c584eb0baa0ddc177878485e30114322813d070621da177c2a10b790b0e2c583e4848f00f48ed41bf848e04f42ec8045037e0b0c3ab874506fe0f4429684750c1e317c2499157230e2e6c27b9029050615e40e18499142a0bbc17882a31eaa132c1fc8417074a0f3c32e43f99102276429685fd085a064c0eb81d317ce2f8c39943d18e8a17641e8901686ff11c47fe867f06fd0f467fe8f6105022a442198acb092e16721bfcff903863d42161c247008a04f40df847118661d5c44c4247827a011416184e71fe61d5c44089d91eae40742ec8b5f0dfa07446ec83f9048d0b462838de28587139c7e841bf8bb20e0c8ed41458bb20e0c1ce413d808a04f41e8861f058619ec32a837f05a222043fd81bf227625640a2865e8587187c161867b92923f32161c04507a204f430f893b205a14b44408c5f13b2461c3c4902103b227f40c88b9b098a0c440ec89fb228e307456591190c7a19245fa85bd049a0a8411386a70f5e1c0c3e182c30d150dfe565911903121c74260845f23e207dc4e282a106fd19562388c3317ca3f5a30fc13d07a211c4022861f186a19ec32a90068cf719ec805465583863d4a30fc13d07a20114344861f0a5a27ec8c687890ca91a26816867b93f620fc8c691c50c1e2e6c24984c51662228c3758703183519565f28f5c8c3f1f4c81845ff80a2245a1e8d00507a217fc7e8861ba03207647f9888113b2286c7ab45ff87a2011432290211272206480843d1a03601141e88fd48af7256457d43d18c8a3fdc44089d907a240a427580c30506218c0c980811cda07446ee800d0de5141e2948e72892f06dc039413d827a4012222c283179615e21b0c07315950b463e99022827b04f41538f5a827b04f480d414588122b4209ed005027a3f540a29021202206162198184837f048430f4145808a190c40c413da03617cc7ea8457037e05e47fb4073909e2c52022c0451fcd01be0618c1e808b04f403780451fb23fec0398921204901ce8198ffb00e6407c29681451bc2299c2498c6a828b3fec0eb891e80e717cc039902f050605146f08a6709263d7c1cc87fb16ee0b243b380d102af141c0ab414583ae17fa039c4b314ce3d7c37e8de0808b01bc09e857b008a01cc0a2887c837b0f3c15741458ff61efc0a28475051905167fe8689206101ce2ee814500e606f430d82d118be461c222801106c110c61408f5486c3100c33d42d18a5a07640ea81d3197a32fc7fa8f59201e0ab43f6828105a2133c17782f110ca10b4218849706c1186e7fe9017204e27d456541bd83ae06f4347867a80e71774039861b1bb613646e9461b83ae231c0de888118be1e643e29187055e2e6c1e78ace837b3fd43a18f58828b051430d8a55099e06f423a8dd6837b14b40eb867b099e195400a8c5f230e06f232ac52d0caa2e6a33dcff10e863d5230dcffd202e0ab426788c71bc6299c249867b1ec1051628483e90c3605146e98db705022c9c3de918d055d051629681d7102a00544a78144902b28dc262847b0cab019c40a804d22322d5c732461b918e378a295c3eb055d11162228dd688eb253c53341bd899e26dc5278474808b15ec09e8045037a21f228dcff51ff225ac7a841bd827a15ec02281bd20323fcc26cc1d90f6906f6295813c808b136402283f90519011662f87d70ff61ce43cb85d9051a004453384930caa0ab40de81d10c36146c02246559ff23d441438b5f0caa074460244d989b2230a129c4b3014e094c1d285871845231e0eb88c6851b0a346e98ddf1b6e22361568b76851b075c44687fb0f321e5c156828c911b075c7ae87431ff1209624980008af701bc09e83891fb620942bd8fd31f960ab44508dcf122a3f3c0398945111a297a48ac4cf13ea20545cd48a1855a076c2de457b9fb614b47e5857b155e3f3a2bdc3e9108215ec02681751cc115ee586857a91333f5c425c1c31e99209609e8fcb055a22647e8852b8706177492645058966307c4aa8505122913663208a2280df40ac0378fd5027a215443e428d96be3d42039c011128a0fac29583c880df40ac09e8fd5051a1364037807314ce124c81490111fee133c412407380e601be2ec806e89b31764284806f00e740a46ee81d700e6053c7a8428d851a406a106c4d904190a362ec8456827b04f41468fcd1fbe212c4508949a00622044ec8fef03b2286c7a948a1a01640243fd8c5f0e72461c4508dd512ba11147ff48a183ae2d5c7f7484b851a40247ef8fcd1096400c0ec857c90973f7c800838720123f347f782ad0ff61efc42588a10ba9212e2eb884a914319048038b771ea50a36815813d114211c41468c2918be461c3c48f4e851b04f4450828d129240b24a7c4930c1d25262968c5f230e1e245578f54888b133c5cd42a7893e1b8a146c949027a2284153902d0a5a22043fd8c5f13f6276489d8739230e451c3c48c1d20420a340ec8191043a0abc1e7838f082e241c222428d93b2075c1468b5702b63fd2157c94f0795) (q (ReplayFast.packedGroup 6 0x1efc2f788f71e9d0ed617780450bd60ed40ec87fb0f2e1ce436781d9115512e680f8ff30e863d5a1dac2ef008a17ac0ae8ff5204a0ab4466859c85df01142f785eb02c205742e88fd11fa63f247e58fd91142373c294800b1cc200447a68fcd051b127c123c41f06d1077e2e791871041058602281610bda0ca43a48fc882c31ba402285c91faa058462f883f1596455c4029123051a077c80a8feb1ff61dfc6f088d7201200447af859f050209dc5f88ef283bf030c022815d03be1ba47ea8161048e0a3444087cb076a141417789650a810bbe00d877f05dd0ed68058fff1fde10cc10082371ea6317c8ab82810971091e14680c3048d0a362f78fdd076a1702123c8810b9e1724146867307be078c0ad860682c31ba47ea847102ba011412381610e8a05740ef86e91faa091c0b0854910f905860b09015127240220b0c1d90afa13640b046cf91e23fea123c6e91faa0114494815d048e030c0ec8acb22322d5c381451b98be1ccc2c141df808a3f5419481df0bda1d220efc04502ba3f5437483290a361da42e085f11fee11c43fd81df03c31bc455841df8efe27ec3fd87bf0f2e1d9c36487850f1e0a040678a1b0b06077c2ce890704ee0784175833106160bd421087cd187e1b3a3c7c78f1b6d1dfe1ed877e8f1f17448d24785996232b48048f530502286c2c181df0b3a09dc0f082ab0e351da62e086c9196e32cc80a8f551fe20a043fd85830b3a1e5c3df82ab054a077c13b871b8616272a2e0c5ef1fbe3f743fd87971e9e286c0f182731ba1146e28d85c111ae287c7aa45c188e23fc4488828c8a3717bc7ee83b58b82374406185d10b9e218c2948e6286531ba44f68fd482c33fec0b08aca848f06d42f881d90b92091c2de82ad201209cc19442479fde1fec3cb8739076a091c28d47038b9e1fec43187970e7239944d983b48dd305747ea868f9eb21fec3788ff48cd3105c1e783a88c1317b42f58fe08757030c1d546078ed2404a2e0c88113b2173c2e48a3b07be078c3b48fe88a83173c2e485d10a8200440008493125e14a472487d11cdd15062e785c91bbe37846db8d8d050e0054412804a851b0f542e789fb10fe46ec249848d098a2962123c4b31505057602285e90bca179c0ae82471fd63f844238fe2848f01142e785e90bca179c0ae828d048d0ca63728de0851b17941468ffb1102317c4ec915711ee3d7a146c5e50bce0a344fd8acb2376446452d84cf1fe60ab488b8237042e17047ab42d183ae2d5a146c6e92029091e7e48fd91fa23f3c30484cf14b61fc48ab918710de3f2c156884522c1057602285e70bca17a4347871b048e3fac7f08fed08661fec4fd82010f2e46ec11b80c3051a3f7c2a08f4f1fd205743d1428d8ba2260c4778e630a523742123c71b008a1a3c23885e50ba2091c19487450186469414642478bca17cc303902b01862b2c88c89fb228e46ec44089d908e217442e7843314b6131426484910a3a105402686630e060b44156824685a3260c62f888910de11c42e885cf091a1244249851d0252107438182d1055a1c144a3859d059b0b3434046078bce179480a8fff1fe20ab43cc80c30ce50cce11c88ea8653173c2e484b304a615043038005126a19a441e83290666017238dc68f08e201142f385e50bd2173c7e48fdb1fb23f3c21989fb040246ec11b823914b63b9c1e984c50a4e1234248809d02de2e22347c0450bd21a3c38d87499e9e287c7ee4733a2ae218238dc0450d1e11c42f2871b0e661d167af8ffb0ba21bf449b91a51bc11cce2f290090bce179480a843308e2173c49b89fb237623bc4998de08e3b0f5c4778b2d0fd51c6e022868f08e217444408acb13b24464052804d0cc6207c381c91110691bce0268e668dd33d544a68ff088633fc421889908d1f17442f285e91f92179c7e7868f1f9a3f642388fcb055a1ba40268e6107a605d2374c8f50e351a3e4fd843308e246ec8a388ef14b60f4c6e784c5156e147460e85291cc11a2620f804d0af515062e785c90966094c4aa8c1f07ee181c2a0850a80ef01dc477467f886609aa33dc7f514b519ce2e885cf10c6215a2c5c63d0b15195632a8eea8c1318247ec465d817a48641398a470cb1195677a8aaf1dd9187e816901b155e4042304cfdb1f9e2abc7e845d580b20842277d1bb228e167a230c85506aa28dc53d846109de111a2c5c6b70f1d152606185048a570134561450783c62a4227ec051086a3192276c49313ad0f0e27d824512c210841e18216808b01147ea44e7883e25b2257c05100cf31942768066893307442164497887213fa216c3b311020bac4ec8bba8853107c58043f98a5a250a022c0451fee2f1c1408f5a87a30a045e3437f886a1e3463284c50a3a2652135ca130ce63192016c90d048a2584135802d00150bc65fc87fa848f16741408f52837f2124565413d886613fa054c0a9072101167f38247037e0dfc1e8804501e604f4178437794363d8209ec9ed01e7408c813852d03863d62022c24707a20dfc0df813d008a0fe4079837709e625121bbc1d906ee2a446db888113b2282451d860887f3091c1bf83d108e23f5c619884a81e73f4c81190271fea0a0c29688810b3a317c0e187470542461c4d2852b138a13046ed80f3079e1ba21e8c045027a0e0c0df837f20423f548ed803d234a22044ec8acb2232) (ReplayFast.packedGroup 6 0xbb442e830313ba115c29c88b6849f0a9c863412d86a201ec10e885d046e0084181847b09760e14005801900da04b4098812b0a7202541278b0907da142a25dc8fd1c0111ee1a880210606217405190bc88af05941a98a9301f6110a051c35913660254051440782ea0fee365856d02a105ae0ba83e907060594203853910a61b2c2b68622805f0594017412d8a7e05ac09641d38502220462f859d13b2455c15482a31436065413b81d30e350f16442847a872f385c2948eb286a32df40f042d180a617641c1865b16ea23d424984c50f42299c51b8aa3073a0b42111c5e704450cbe1c180530bb223d43d087bd081e0e7407790fc85eb014c05242e396921982134c0150a8d088e1f4859483bf127c63541bf840609a20a2cf8521561b241c2840f028a29c414388130ec227643e58222828b014c30490b2827f075c49240558b4e0334516402196fa07840608b7d03c2008402a813f104e0e0c372859f1b5904fe0a2805500420d445be81e1027e0e0c2ec81bf073a3d120dfc5d9033f133c15691791596317c0df82eb03be067a0a2c14516fa078441380551e7505161a8802100aa2df40f082e3028a179c1f485d9070621748ed920506aa309c1e44145828a3cca171c2e307060bd476c81d7081e053c77042f59b3e142476c42e3855a0a0488a87b7223227aa02acb7d03c201440da8959101619cc3d7402180423ca45be81e100aa04fe1768f3680ab0a9c76f402186a20084483889280432df40f0802106a20b8c02880550d92241c3de813f0502209c7da42e396fa078403d821d05da00840288351120e31bc3d087bd050203bc7d6805118de0a04171832f00c20bd2197c38513663efc406855a85eb0a047d1413f98de1a5c09f827703a60aa418582270f9e0bd20a0c2ed21b100865be81e100420d4448381408627054c4c541418f2a03de140806390360652030c43500a21b8c5a480f70f1a202c1c5839680430084028835116fa078403d8827043a395c47a82e318de1e543d087bd1b1609ec312819101de175c0e88e5d0bca19544fb88c508ae0fec25d402196fa078401080491692202c41384d11f2900861a88b7d03c2012401087270f421ef43a8806300c210d4181885d046e023c0a980a395261a4a031c5f3070a103c55180ef065e0e747e1406180921c8c3a680210f422d243f48f9118fa320442e807b083e08dc10e806300c20e4c0dd911718de0c4c2ac80a303aa0aa40a0435196fa07844138351219d0dde1c1859e86a32df40f081b506a20ebc45287af1e3a14740288c6486a32df40f081b50606217403d83770f5e0974119824b06ca0d4485e83850bce26cc2078a03040e1b842e586430c2e145c5198619184e0f123d7c30310ba2ee403d478f8606217403d825d0f0a14744e342ed870e0bb40054785886631923a1c05312b21d0a3b4c03d17b91d26029874596921d0e405872588661c92399c43924511c0e25583aa8193191c25484e90a76123431d82cb12d20d9406446e98bce115a367c7390f7e03ba347c803120519ce28e890289df13bc4fd46558bca2a5231ac0530c21188e2ec83a48c3f10ec11c80728a0700341ac864f0a06163c05b84468c3706d40eb86348c13116441584c5146d0b4685f910105a2386a303c385081d0ae615c87228b8306244d0459f818246922a4c49f050221ea1bbc21b06ee08622a0c36502e11416705880d1c111366156813e89732e0c5038b1a86ef09741bb4483824206421bbc24b06c61202177c8f5164503ce0f0815d008a172425c80f308660ca4177852d155e15044fd91bb228e46341db840d11b2197c1e7841709260e942a442ef9fda17b442390328587013463240f383c205840ae804501e6141433a82c3202e311c2f883b312860bac21086548587011407982c30bde1362161cfcf0bde3f22079c4b903c205740228fd501e617ac80840f3836a17242f880f320660bbc29681d9159622043ea89d906ee062430790090926120c54183cf1bc2188c161437791022764565911913f6451c2e886630016378400680111ce2307480440f38b9e172407981d9110227641bb852d17860eca1bbc3771ff903ce7ac90270e0a14b47fa80f3055a0a0459387b70f7a1ee4435918d238a1a0423c89470d52124c5eb44b983c205840ae80451fa212e41d7861b1fc617b430f901e897305848068fd102ba4064022860703b217ac25c45419fca17b481245058c1240542f78fea85df403c2f5902483c30bbc00286c902c201142a0859f0ce607840c485050ff61e5c3df85c108061a3c47b8a3d0bda2eba347cfdd0bda3fea2e0cfdf0b823fba201c5c9080507867f981e10ff519ce2cf82ef0ff61e5c3df86731fe223dc5df4673808a15042cf87fb0f7e1e5c17785ef1fba23dc51e46079fc617bc806459f8a820bbc0028161008a17247e88fc9031217bc2f68fcd1f9e100c7ec45419faa27b4282cfd505de05747fa84319102317c49f89a4876b013473842ef8d92058402282ef076a150428287fb0f2e1efc218877f0b3e235c30388f70f1d181e7ef85c18bda1e122cfcff31fba17b42bec8471ff510c621887fa8a933f7c2f690088a830ed44f68505876a057434743b5808a17440ae8fd305de3f3c46b8fcd086605d40058e61002201344478dce85df01142f782ef076a13667ee87fb0f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x124c28e8c65110210ac89d8999078d0ef620f8a4887430e8425583bd06690bb63fd810705d9134e26985848b2b36944d98e3a8b1b1c1408644d38bde486427489510186111c02f85730bde134a1c8c0131685072e4fd87e7113e48641e7842b0722072c632458586f63c322aed07d04e637ca1abc0c309d20a0c50a82a10c0a03b41ab833715fe19f4578444d870a113a0afc44d02bd05662f281588ab7062c30d4559870a1e4a129c5dd04a514de2e485a08a4b17041e943558bce0d5228bc5e71631142e2b785c28a0b293454b44f98b0e16ba183c1a7060d138e32288d2838301340e0419784be065a164c5ed12ad00860c5802082af0b240ab44d389d20f341e583810cb90e56179882d08b50d762ec85e706b90e062748273017a0e5432c8597070112c627485e712a2486451b80c30b1910c6062853709610e061c085370e7d0d7651b8a7b0966138c269844686a322a41ac4033870a1f8427984c106a600cc28c8370828b0084824814515de41ba0a2c02106a200840a2832f92ca39ea0a2c32f01ae47c42f585f302ea2afc02984f3098207844a8814486a30dec77e432f8042418c19788d720ad0cbe010906300420e0c06b832f234a37a2197c43307b604441db82370fea2174176c69103c104b621e8a8081af035c01082ed03120cbc82d8009025a167c0f0412d807a04b2197c2ed03120024010832f06a2014c0f0859f13410d46010895910160d4439285c0865f062401e800500422fec0e9905485db0084835412d86ba204206bc03d000a008406b8de90312379c06081d303c1035e010812d065e035c176432f825a0bb4214832e85db008466d83d300a623d43d0883120de0fb43b49062825b0084826410582ca2a4c46f40218042041c010810503c2014c096867e85a313ac3c580ed0926269a096c0c3004104160108105020f031417641058042191c1c3810505a204b40f0805311ea1c8c3ca87a10f7a1d8427c828109b2030c08384a909d2234c29a853b240e124c8b580810861041e14080c309b21c8c3b0838721f21e2c249916b1d6a14a40838e1889f3191c7d080ef1f721da44694021820a00840969102897714a46e044038806395a23dce990a52380222bc647095214d427489630e0510c671485291d890086010812d08ae11ec0f0885d046e10c40ec875a88f7115c010812d020a014c53a81891f2a10a629780530851115e010812d020a21d42978053031242bc214c03d000a31ac51a872c8043041401082d1025a10a20c7c7950f7a063a214c40102ea1b946e28d9701962782010c10500420b440968a1f1f2900860828021054e04b4214863503c2217403d8237043a23f422b8dc488530a9c0968fa112ca395c4d986e51b890b461688105820a209c02981e0881f3a742948e04880714a46e242f5899e1612168c12d219d05160fb8352825b04b40a282d105ea0cbc01e8009073a014c39388f50e4644643de876101de2f1414080cf07db014c4ac88590fea10cc2bd8a5b18ca31ec22885770a4a13e426a87190e2618a217ac2d1025a051417a884115ba0a040618841007a00241ce89b921e50bd61688145025a0bd42fc8707007a1ba40bb42d1825a0b443a1832f81820782168c145143e04b41f68841177e0fb40a2832f05a10fb60a2812d0312287c7cb435192b20d421cbcb4906a31fd44058350828b051409682f512210d462198b6d0cd20eda0a2c12d007a00241ce8189000a05141a881e112962edc42e82370806093a1a8c749028b06240a28bfd1082252a0a2c145108242f20a2c189028909d6297805318c9074e32d849306ba0eb20cfc04d085105064ed86e0825b0d4403d821d10ba08dc176812d0282067c1c185d9073a09d40cf85d907060e74010835100f6217411f812d02820e5c1f6821d046e074a1f6c5e714f62aac1aa43978bb20e0c1ce807b043a217411b82ed081e074c13ac27511fa2534712427591fa370a0e9c1d3143e23f44238dca83a7287c7d1419f828204b41a8807b043a217411b82ed033e074c47e81791c45074e03d821d10ba08dc50f81d311fa36fa0e9c6e311fa12746e4419f80f6087442e823705da18fc2ae81d3033e23f4710419f833e21720a0c12d06a201ec10e802106060bb442e801b0802028c1f6829b097e12ec282847b028243c439d8275083e0e5a282c96f0b0512ee010885d143e100425d84579212115a25dcfa50fa63e421f6c30310ba028c200807b043a0bb40e983ed1f5a11ee14081950f22448c52d84c508ad0fb617683030802217405181d3033f08dc50f85d7033e0d862f2824f88660d820cfc19f1f7d074e08186c9049e3e7c6a18d3f03a5093e7d182a71a4234940e9412d86a20bb40968401049e100403d821d10ba08dc1f686e50ff6225470443ed940a36f2127c38300f6087442e82370c92103c85e824f11fa380a127c8fd108e1412096c35100f6087442e823705da04b4127807b043a217411b88fd1bfd093e47e8e03054e36f2096c12d06a201ec10e802106060bb412783ed1f0a42cc090c1210f450fb61f6847b0866199c1e784bb054e432474d841f04e912ee516820513dd11ee3718f8887db25c44d8849f2191093e0108351025a01ec10e885d046e0bb412790ad07da10cc2eb8847216a17944fb807304f61e440ca424f86a20bb41278f8c87db) (ReplayFast.packedGroup 6 0x27a0fbcbd11c99079602683bc815b07941c2803d0a521724056819f211907960d38385007a14a40fb8385007a14a4056804d03c907de2e480ad009a0ef41e88f9683cb0e1401e8529015a0ef482d415b8c723d9c025c2850095044e028804d1c7d036640889a900220fac8fb856900020e14213825708d20f1c0f280d90015038e2f78b4680bf024c02f40b9853a090c05c40d58bc20fac06a830d0ad200441c289a9084e10f44b180b301c504360a2802120d102fe00083850cca113a049c64f07ea0d640498626817b0f447c940bb8b8e41f204ac49f1f05017e32783f506b2189c0fd89e501be140c05d401b883e23fa000c01b036a030c1c2805f000202fc05e810d02c223b404a8e64817b030c271805f07120004165801b036a02fc1c2810d02c223b405e804d076a39bc4468e488003000406184e309d2006c1c281b5005604342278160821b014c05e805f803606d402f810d017f000406184e309d20e140b287e106a6278c16c82c106ce0d241a0809d012e2ba421e80be821b030c1c283bf0226030c1c288ed0203161455f405f818600044d98273070a13a4271801b036a00ac2c28101021a3fbc85b853318ca10ac0059219078e017c2e783f30f5504361c2800109d2030c271801b036a00ac227810c805705943f0835313c603ec01582c10692025a086c4e90186138c00d864f020209cc0868c5f22ae0e140b0800b00be0bcc8bc905f0f4a43aa086cf9d21da438c130906080bf13a432782730202030c32087c1091a149c5c483c70b5a07dc357401b80360eac00080c309c60e2402f82cb09d20c6c08690871be6421481a8881017a056c029908106af057426f83708637017c08080010636179c26f921902da196218dc385018623b400d805f07560e2416589fb017a1f9c0268e8d1b223a445b58e4c821b006c1c483ab00be000416584e9017a014c0b089e30542122204ac04d0179017e0618385089e000427480c309c6006c1d580bd00a610fc0b0401b81860e1402f811300be006c08080010186138c27480952126424483e82cb211e043484585e709be4864215837110123f7a086c705107e04348e282a113c63f7c17983a08597040406184e9000219043e0848d09f22e240b282ca812b13a400083e10636137c58b80950cb1017e00d80010186138c27483ab00be307c51b843f02c222044ec83570aba1a0c842903516be3dd21abc4e9146e04041ab84479102317c4ec91570c420fba21fc35313c60b6447c82c087df41148518a091bf9017e00084e902020eac00d80c309c6424c848907d1bea0fbc84585e709be4864215837100bd0fbe81b83258ff61e5c1928f7686af13a40618c1f03950c6e06184e9000217bc1f0833d116210fc2d987530a320d4c3fe401b81860e1422784e90c9e09cc00d80c309c60c6c14d83ab212240dc847908b0aba040406184e30ff61aac3df835687572ce4000431b84e6030c274801b0c820c6c2ae9037143e3dda080c00101860e141f7844f09d2191c24682cb08ae0eac3d58511078e025410d82eb11da111c5a784e302020ed4029804d22f23992080c0bd02010eae00084e90186191c080848d09262adc29a84ad094e0f1c1e780a88203030c00084e90c8e123422b8ab70a3a2d3c1c283ab07de23b42c287ab0a2204021f7c4e9169e0efe5be81608757030c00084e90c8e123422b8ab70a6a0c6c1df84e3095a0eac25383c707de423487390e121621fec39c88311c21076e73e81db1b1d161602986f282930524098409383f6279406f80928a8325946c9453b91da136601e89a8876b014c1da44d38a0e3e02258c013172112a60268e788913072c2ce444780022ce4083820d93f629747f341cb83960a0410643a18e0a266a1aec41f10be3072049c093008d0ca60248abe85c317bc5d283e0853f455c62f420d850a41020e5cf6305063dfa0bfc2ad019316f4590859c80bf20240b040018192134c1bd8001009a017c1c280c30016004c7228aef1c75000600080c98c8a17ac40c40018002191c27480c309522d3c28e853b0c76143c4e180c907de04060bf83c68003000402f810106f602f4794400180be00041bd84d3017a3cbc7968f151e561c14156810d09623c9a080c0170bc2190441e84b3041a0d7428587db0f5a12243cd82e0817b030c27481cb0b9e0a7a000c77d018613a400b8273017a173c24883a1000102f613980c309d2254490c8101017a19dc2cb86dd01d50a7e24885850919096e26c8b5704f6248a02fc4d300be041c0e7cb7d0651017e02f81cf0bd61b9a0e7c05f04b60dec32089fb0fce451c27480c3039e12a460f848d1e36147478a8493183a0a7c2ca425b80be134c1bd825b0b92179c2238f050a823c1a2b9c04d1c6d150638282ad0c82203c5658bad238a21ac26286810d52265c2ce82f304f603cc33580c50dd6124428e8946888f134c22381d90ff61e5c39c8a1b16ae3b8a223cf3f055a24f476e425b8dce017a106c35d0419017e269805f0bce111c3fd879706f63c6c77c81d904b5111e02f85eb0bce134c1bd84470ff615047828f031e0e0ab42c645418e721e5c26981d903260a0c5ab8f48888f3cfc77f87d91e790e065f089fa80bf13a406189512432017c22385ab0b2e196413985728203486444f80c309d209cc05e83810c7618dc2a081008b0b)) (q (ReplayFast.packedGroup 6 0x38c12b85e70036048c4fd8bc702ba2c7c13d8493120e079405f8c5f111227ec8c685e702fa01347228e4303be391a0f2c7fb0f2e179c76f8961048a07440fc81f516b2064410e84b483bf1c14350852d055e1b4c309866c836f02f407182570c0e1fcc0bfc9fb120e3b82055c027017a179c17880ab07a227ec4838f9d1f363b5c29686a1048a126205fc961048a02fa055c7f30c0e0dec795402782be05fc0db80bd004e27ec7bd849f0c6623d2013c3df03c627ec3fd8acb0e961f9c48387970faa1de446589011412180420c83110c62089c3d9859b0156009a0dbc17f02be0c94845417f8036057c05e8df5054e36ea0afc0bd02be095c59c89fb120e3b7a0bec9fb0bde27443dd415f967217bc1e889fb120e3b5a094c2f7179102f6052800120d5029605e86e5017a05f4000801b1b5605fc71280a502521cbc00d805302be03ca0bfc00100360ab42ce82811b8505f602880a482b717642f383850fe60b7c23040bd817a056a0afc4f306e104a609486e50002006c2ad87fb0f2e286c6e141298036000455f815f1bee04a484b415f80a2006c0008b391b563cd42838eda8253141c7bc40f98f7a194206cc04d11e60c4c63240bd86f602f205fc1650d1902f600085ef1e6e1d747d640ad96fa03ca016c02d015a178406c40ad96fa02b405dc0c101e502b6200802d803600b4049c0010cca42c2016c44d16fa03cc060801b005a259404983850a523a5c73b80211d4a14b40ef8e4e812700048568001070a14a474d8f8901260d44862409380023a6c20f804d1602000482481d90042433474d841f1a1e34342f590cb13061fec4b689fb025210dc21787970aa21f9c25181911196088410f815f14862eb2016c01b16fa0e1401683eb0022024c0a687e11fb9024e5be80f301821004016c01b015a00b4049803d031202ea049c385089e00b6056802d0312006c5be894a805b2df407980ad003602fc1c28529017a17bc049802c81ab01440268e3a817f0e1429480ad003602f41bd8f1503ca38ea05ed07d1d0e0a347ba40ad8036000483f90ad0002006c0f28e9b070a1994294404b8942012a00dc01b015a035400d80ad017a00445be83850fc20fac18684170bc2000425b80bf1de601440be40bf8bc200440bf40bd80362df405680bd002220ba05ec5e107d60534186841701aa26a45d080bc815b2df407983770035017e24980d0803703e402f80bf015a06dc00d41e7854e3dca0dbc385000205dc29489fb120e46340da82a7036e013420f869b1f8106de7198e5f173600cc086c4c5087d03e61c2800100be05dc22783850002017c0bb8529015a006c07c8001021a41a41a88e7a821b00044fd87fb107e451c3cb87bf13f223d40268ebb1caa3b042f383f506b20a0450d842b04ee16740e881b70c5608a431786d103ce186207cc3850002017c0bb8529015a006c00089fb0ff61f9c3cb80f9009a107c4658aad079e10ac1e383c9098a17ac086907120de0ab45d6410d8bd600040ec831514360bac8bc8fb081f339ec0858e54817f017c5be80f3070a00040bb844e815b000402f8177070a113c00d805f015a00040bb8385089e0e1400081770a5200840868e7b009a107c3038f6918e241b2056c02116821b8a02fc05f157e0134755405f83f6017a051c281164d025627f889b1735017e5be9004806b110c10d401b8002017c0bb8035015a0e1400d85eb0a5202548ed800b001e07dc02680f8812b0e1400081770a5217ac745804d083e002c7bc800f20761eec4f0401b8002017c0bb8035015a0e1405f8529012a056c005800f0146006c2f3864f06b2131421581f7009a107c56188331f05006e7bd90a31d1a127c296801a81470e1400081770016003c294807b10ba0c0c10e82470bce193c1fa83590c0e028c2c789d50c2a18641028a32848f3dec746903d083e152204ac385000205dc294815b048e002c00789fb0fce0984026841f0d3602541c942619cea287c72640f981f23e0c5e8904483ef07dc73a424782b60e1400081770a5201ec005821d001e09842e781410e82072c12385831ce90506181885d00f625cc54986f9028109860008385240a1d040e58b33163e1e5c4338195208624b4820415b8002426205fc0350002017c0bb8b7d070a3f8c2948e63009a107c34d8fed017e078205ec17d1dd1017e8468035815a02f402f803502b60e142e3800102ee14a413081e51c961c54742426182b6171c2f78001070a481431c880084af17bc3f2415b870a00040bb852902b6095c02685ef070a0f444fd8e5d1cbe46343509239055d095e1de85ef07a2397c59c84971c65056e2f78b47070a00040bb852902b601349028bd11cb5056e2f78b47070a48145e883bd1cb503e6296841f06ba2c3c07c405f817a17bc5be80ad0b8e011402f85c720b60e1416f90e903f614b42f789fb228e46345cd84c507c210ac20a804d02b5017e05e80ad00bd056e1e88e5080bf017c2f78b7d0b8e0114000838503f6095c82f90590952056c9029061092e098477d415b82b6417212bc5c70bde0e1412b8261818200b60b2802c84af17bc1c283d105e2394476b8f99009a10e49028a6a83f70e141af40bd800202b405e85c7070a05dc29481fb03ca39ea0fdc0bd070a00040bb85290bde0f440f28e54817b171c00090570bde000405e409f8fae) (q (ReplayFast.packedGroup 6 0x3a148228239009205fa06cd05b021a036408f80f30e9241bc81d805305dd047e181811f20de40ec08282ad08661ebc77e91370a3a014433c411f860604dc08287af023e3c1209bc303020a1ebc28e82f4820b05d408240d9821a0364079827f0866014c1c183af234a002c6f48f69002a223c73d814b20d204dc3f985e90122215414d897f13a509fe06c874901e503661c1830310ba4694210823701b237a477e843300a205d40dbc17f1cf503661c191a502ea04442678e831bde3c1421980d8822304443c68572822310cc509410d821a418482f8aaf20ad0436086811120e21f248374111985e040c1c1800b002a06dc83d82f3022106de2678b74821b03cc13f810d20e241bc81d819908663bf40ba843f1cf613140268a12821b06dc83d84330a5a250c8ce810d1e0906de0ba8383075e06dc21f82a502a216a415142a58b0e150c151c5b309e909fe13f8175065d09fe1d78175157e05ec13f81b7899e1e340db417b933e09140bd892702ca025c4ad8a7284ff3c140248e8284e710cc3b9426180a20dfa126c3d7048f2b2c89183b916a602a20ccc8710332049a114c9871be10886249851d1841087e3a280f2840b0afc34382c883f7059458e89e283970e0c3f083a3039507de275899483bf10cc632867f0a66414a0e5c4ab02ea05ec23e83708373191463282c7142506de5578f06831f014c1cb4115800a04520bfc0a1071a1c9a0bec27501e505ee060838307f605944298151074a16d4467802e82d7455c31040f585e603d20aac2bf0b15053e35b8940824f10ec19941119ee23f6400e8e8281f3207425c40f58a62007205fc43b1e01016621d82390221006e012801b0bd6016436682bf1389025629681de80b3016415f8837059100a62f586cd098213cc15f8720804b025401480270042009405e80bf03ae02040268841146e05d42628ecd1cba2e6c140918d031d02065a4881d10160fa451b8a7b098a10ac04040bf9082006c05f804d02ea366a05fc021003638c4055c3e90bce11641574095804e0ab40148021004a02f404a81d716ae289455f87a1009a46344208a3702ea13145cd8e5e812b02f401382ad004a00a4010801b157e01344208a3702ea13141ee8d9c80c72c2c20940298052009c012801b070a2afc029804d00c6075c5488baf0016005472e40639c5207645488dca8053009c1568799004e0ab4012801b070a2afc029804d01e61f8c3c08d96804f009c0318029004a02f451b8a7b0a8e0254262842b002a42a42958e92812b009c00d80631bf600940148841017a29ec2a382231f0210ac00a80f305023a4c04a816b1e21025648380f901b100a6014802700c6134c85040638156009c1bd8b391dc500a6013801b1bf617bc1e88dca804f00940138547002a28dc53d858f085613141f485e7012a02f407a812700c614b45cd8ac30386205c0268ba1100a3a44096840d090a00a2031c0bd146e131453d842b0a8e005474a804d10820fa41c28223017e29dc0798f130a3a05942038062824f3e0c2958e4c80c7214c3114039809a018a013c0f5012a009c05e801b00720a04093828113f61fec2238a910b3a46343cb80f303c60a841f78f0b07822e6a093c05112562d24851880b0a5a240a01cc0f5012a009c05e89fb0ff62b2c62f874b231a1e5c3ea88891f0614b43078b9b092613344c08f7b032600e413d85cf128e1bac0e585c90ce100e65cd84c50c1e14b415783cd079e10ac30186010bfa155c229803881eb02ac1bd8025017a17bc09180f3157e013459c8e33019f005441740bf80a2018a04aca1f1efa0254055c2810bde2f1a04ac02502b60252031c83b00c62ab204ac5ef05e2025401283890bde0e144e792051f6d02562f78027017a006c0f180950506049c3b687a705d62074426886905422cd43298851189e0f3c3758211067a23941b284c5146204e204ac5ef004a2ce442a817e810311dc2088063892600a620b8622804f00a405e801b13f6317c4408765231a455c44489d9004e0a0454880cf0b3a09dc0ca81d105420a941558251061621445f68dfd23f614b43078b9b248a070c24d867d0dea306a013c0bd0036018c028802680c727ec8c68dbb1b9a17bc04a4029803622044ec8abf00a2014c07980f7004f36ec59c8d9e804b009c01080bd075e00a45778063054e3f1c3718495054e075c29688810f3227ec62f875b0e8e276415482a3231a22240408a6f173609fc138824d0d161b542bf84d710521dc430580f502f60092031c01b054e372a014c0270052006c70981d715223e6a014c0bd004e008415680630bce02ac0eb814f16ae28943d0879f0e9646344839157164e09f476b8f9d11b22e6c27b84c507960f341e783f1094e00a42a7815501e902ae2f38027055a008405e801b1c2a14b405583dd036e13141ab40ab86f6369a031c027055a006c05e81b505121e640108e150a5a1fec21687390371009e05f80ab004e018c0be41e5854e3e0a0bec5e7017a006c4fd8123231a2c7c0ae849f120e179c7c18ed3173605f415740638156009c30380bd0396018a05fc0ab017e009a0dbc2f3121d02fe05e801b017e06dc84941df8d8231920dbc5e7024627ec0ae918d120e2e6c1578f0902fb13141f88370817f02f4303908f0506018e2f381230ff605743cb80628157009c05581b7017a) (ReplayFast.packedGroup 6 0xecc86040bf848a249c0b288cf012e118c22085ab0b12163c01d80b106e102ce1758a28815710cc477409f8162003401f408f950a2b2a030c5a90b6613d419a401d818607da001c0ab00c2413400e80b3000602f404780bf013e02f4303863901ae02f415d894301e6147429287ae81af1b8c77d409f817a027c05fc37b01de368a04fc0bd013e01443038639095e0aec631851d01e6461c181885d00f611dc12184c507c219dc4418138813f181c31c85ef10023bea047c0b3003a000c04780d7013e02f415d894301e6147405f87ae813f02f41c28ed11dee3bfc0828f050bd6476c42a8f0313f6317c8c6809e820b22846d140d7817a0e142ec8607073a035c0be408f816602f4001801d1e0210e402885ef10aa12bc15d8b490e4e1474079880b0ea20c0c42e8733046e105c0478153026604bc002803d07520eb41f3865681df3b4477d80ef1dfd035e0288080803b02cc08290491eca379400e9047093e1b8c823401d80062ce481a8f652092044482580d702ea39dc02688f50f42238c11b821b10ba0bac079852f003904160598003020a045c0568b39017a217411b903f0eb60c241538288822f02f42f38117024603ca08bc607017a0c0c31c8a5118d5041600180b3015a02f40888b390606040c05f81048223179c30381dd044604b4321804506aa098c42e40ef893e0e02067c0110a25000e015800300024192055c0010165000e00180ac80cf045c8e788868007000c030c02d0165000e82680b3017a0184033852d12863c0405980610006019c05e860f18be124c31c918717361314060837106a616cc28685190a6e0f2a033c0bd03ce4182001c0bd00062ce429684af1e01000e2f780bd20c23dcc59c8f0700a2000a030c0b3019e019c0308abe80cf019c08880bd015600cc0778e7503b61ed474140efa07e0134631872722ae41dc88c80ee815702ac0268e7e80cf044405e852d16720184033411192ca3a12059c02b20c9024600c91f080cb16242a1403b825204ca018d1b7073d00ae02c82ed00b2030c015837b1e0100ae8268065007601642198389070e002c048852920f22b2c4fd9123228e116c0b0865f14b60edc26283cf00560d4c3c581f7023e00c42b084c30a3a195460e8e7c812310cc4fd91bb11de37aa032c059070e002c1228433075e0194294907913f6451c22d8161124e0594467890d02a202cc4ad844080cb263c219803b071201641d7801900ca03cc0298987045220246f7403b80b200ec0488433020e3f34029847113fe09aa048c0590076041c0b080530866063c135403b80b210cc01d809120c204443b98160822300ec0488059018a04441308efa82230164062803b012210cc0dc84a9018a0e1c29484eb0f1605942fb409180b202440b080530866063c0dc409180b202440628645086607dc1bb851d18ca01446d187870221024602c83af012100ee01d906102fe0dec77d417f82fe411a0dbc39f121a118c133417f8866417c4048fcd02ca01640618387075e05fc25485291ece019481b82ad01b22ddc262905d06a60cd4320850e80cb05941c387e1073e24342318065088214f4365417f82ca0e1c3f080c314263194262851d0d9604cc24583210ada1c7c2fb403b80b200ec1df80c5157e05d4030417d9df23c147818ed1111a3bda0bdc0510f1a0b1c632406180a215ca01dc05900c2058401d80530866030c0ef8c650a6641ec1779044807705840298433048a267c21083c3154a17a4182836506ce152c1a28211121a004401d864c80c310cc030843f098a26ea030c059018a0ebc03040918bea03140e5878a80c305d40bd405980b201840c4906a80c341ac048805900c23c020b9d1bb11dd05162d5858f0b2e0cd2048c09120d503663bd8a5a8123413406c8b7d01e605945498711098a278c15082b70122265a06cc0d908662df407983af02ca0c0c42e8a9313ba110c28e853f233a07ec26282d906a5036606c8145086614b48ce84c5087e05f20a2d04520f6133c367867a81b3091421082eb132e27ec15091bb228e1fdc39280f28123110c1b54059a09a416c02c809101b104de55985e9017103660c783d2817f301c06b89aa81231d245f44059a0b6036402c809120d602fc20086430f0e37ac0888051043e01443c740bf870646942f682bf189e0b243218787026e084403d830302ea0db4240409180b2190c3c3898f012241a40a2903a812310cc13a80f30606041202cc17f017e024477e8051080237a40b9903b0472016483485d906c105ce2008de9070605cc11b800b002a06da048c38322ee0242088c77f1dfd043629685fd146a31aa048c401017e0ebc0488111186607a48ce84c503f20434151820b055229f40ed8e748547176415141f988020afc0b982c90fbe04dc2c981f90d690446200811105490a8e2f282a3055302fc29682c2854b0a942ec85e5207e2b2c30f8f00854b37ac1528e371cea016473e42a586523c02151ce371cea14b430f868e8223100415f81730222131450e80ed02d21cd42c0417f880219d40ba898f02fe337c66d903b1bd239ec219804d0af6319463d8a130aa6106c2bb83d909a905fe219817d07060ebc0bf81510b6a233c13fc267089505fe28e919d098a0dc40a5c5b30b56150a09bc5ed057e05cc1648c4f0baa164a08fc0fd09c20d4a086cdf11e0e)))) (q (q (ReplayFast.packedGroup 6 0x1992049c3270035011e023801a80c700040bb40198032006a02fc0c305a100c617b8a1080471ce43f487f51191006e00d80230055009e27785cb007a0152011c05f06f600c478a80270046006c1c386b11c76030c294403186f600c2013c37b1e3a0dec00d80271e6e018c2f683d11dbd018e50f8ee5155e3b8a013c37b1e6e024c0c4802306f602b403d821d0ff6018c3cb863f0322074401382c90281009e42e807b04ba14a42d385d1004d018e03d821d0ff61e5c031409380be0dec7944029969200a2031c6950329017e0118377015900c650f8ede8047008c1bd8f1c80531fd407c402386f600c4014801b00c6024c6d780c513f646ec3fd879718be1d8c32084330e220edc05c84c50502286c246802300bd024e049809b13f646ec06b80ab1e49035e4fd87e723762afc06b83d711de10241c740d79e5e1dfc55787111e4e3cb426285e90d6e18f44af409b9b56369c6da87151b3d024e04989fb2376026c05c40bf809a38f205cc0ab1dad026e3fd879701ed024e50f8d9e80c700c40148063018a307c26287110035018e00d802900620dec031809307062afc04d87810225026e3fd877f108e1bc477181551db9024e6d58db50a5a0bd409d8db280c703040314055886a05ea027c711058e1e12018c37b006200a400d81791596448c6d880c5070e2afc026843311de013a018c01b00520dec01880551b561dfc4408c5f1e6a27648ab85e90ebd015600d802906f600c414181b5110216742bc89d9066206540c9825106160b1455f8847009a0ac43e387b1044d00c66d88433006227ec0b98f2a80630e0c55f804d018200c2014c0551fee00a402a8f1c81230a0c31040598d2a146a02aca1f157e014c7ad404f9e5600c68bb8e4280532ec44fd401b8006006c85e801b00b1009e41180b880370dec78e802906f6006c01380bd0bde00c42eb802508fe18f435b87590abe145c24388e5023a23141e781d103ea09ec0d184ed056900c607182571dc1009e00d80bd004e17bc01885d7004a1adc3ac8517098a121c5cd88c500aa2072018c5ef00623cac141852d0eda20745328ed6804f06d479780310eae009a024c049009d01fe00090dc80fb0c8444b406d802a144a027c0a1057100c62f780010bb228dc53d84dd181900a604d90bd0052026c05f80928053026c85e809b017e3c740148001218d00a6016802900da181c02780f310ba01ec1818243047a2acc26f813706721b0c018832d13b605a41be86e10b96145a027c103005a013c26283e1067a291c1f8833480db0004863802d005201f431f802d070a035c079807b0606002c10e82e102821314048806d056604c4428851d03a20f140c8800280fb0e1403e85e305bd013e027807e80fb00b406b80f305c20244159885103a201f482590471bca413c28f90508123217411e824306720844073885080fb00b417084c500f60c0c1c28091043a002c036807d02622dbc3ca40d7809e00b417084c500fd02fe04d80031e3a00b405f85ef10aa0004864815b0002431470181e3151a3e2205fc02d02b617bc42a80bf009e0b8a05fc0f300f60874028811100f9026e00180590136056c00d409b82be0162031c13b0c7e05d40a0405986f6287c76c4029821200a202ac27b0ed9011e00c80bf018a0efa00ccb39003100c629c82fb0291006600c805900c6431a00cc98f003243f4018824510ba1d240f0401980320624018824510ba011c00181e10852035c85540478062091442e88bf03c100660188245022e085c10e842105fe2a944c787f3001621b4486809b02de10ac220845f008e006402a90c100c6419a02ac02b221a1a947164019848a00c4552842105fe045c10b800b10da243442e816f013611042dd845f008e233c0a183c30b9e151436f888308ba015407780190fe6091442e842105d6085c10e8117001643dc55282ff10da24340b7809b0882117c023845d03c2267c0ba83a5046a124c1ff8241054214bc08c40ef8062091442e8217154a045c005886d121a05bc04d84410b76117c22e88cf02860f0c2e785450dbe220c8328055848a00c4552842105fe045c10b800b10da2434023899f0032133c1d284931075011e0f9804701b6072200cc2450062085c4cf8019045a015415980ef03920b7437b411988f2204c40e89d90f7e240453f8e00822315343ca407d83220b4c0ca4031967200c405f807d219a42e44fd9147038a244203ec03100b2018e1228421042e0bac10e811080632ce405f81890062018c855898f023d018e01880bf0312018c03e905501af287c7c8407d817e00ac03e81b50176071408c880704fa05aa031c031017e06248308a1f1f3900c6001812d0062430c296898f01ae3e1a018c003017e04b4097852d024a014c03182f300a614b44c781291f4e222c4048777085600c2092c52d01e604947d1412f943e3ea208cc05305e614c455781c5100e1dd48ab8889023229fc36b833b02c60de4158412d8e9204b2031c28108420bac031412d817602fa092c03d000a0a0421082eb024a09dc5ec839f0f7a124c2159147075a105c2064063807a001413b8bd90f7a124c8a3806282532efc7d38531110d016602c9062823f42dc55790b4822f17441e141119102244c4cb4065919e0192082c589067d03be17282db039102fe59c80bf0159035e2108a1f05d6) (ReplayFast.packedGroup 6 0x53c0a18f0f13f61d2c00d89fb2376054200dc01b03de0b220a8c1891b620f5c1dc84c50409050e0038142829f3d240a68f391e56169448e414d81860e1c7958143089e36c41eb8077062e102455f41438006016478f4139868604e20a0c9a9008d04d6000814d0031028678480a11d1104ce43c81ab0601024e00982310ffe225c42d88b4801f07bc0d38307001e06c404982d5048a0722096c245114d047e2808128810f07bc08f8307010e091416a8ade82531124066c2f90199047e0d383071352024a08cc2b70b25044e010800281670a140594107957e014401c80ab1dca3d040ec8a911e4500e61f485e7000244241e583c904d2131421580391d950186060817500c10416109820f032e20e2081c0e7000500ce01980f281f3197c2048b8c81ef08dc21640e78316011c841818b008e034628d82811ef903262f2814e817f0c844e4406182ca01840a881050a8502e601080ab800e000a00ec78b09d6007430685f702ca2e2204ecf191e2e1b6c78a409b9fe606247f74037801e007a011c4430139001e05580070046177c01b8385000200b404d8e591f2e3eb46e3804d083e2ad45a48fb51016179c0c192051f81026e01b80c9000e008c72c804d01ee1c247df4037800e00dc72c8f970d123e8a03fc5df052207fc0d6400780461b1406480070172179c01683850046177c902807f00a2014c02680bf013603447208ecb1cda1f740738ec881a3013406840bf80fe013400380b90bce008c2ef8385005a481409980c90002161405f8eb11d4e20bc00287dd1d5e039e15683dd098a137c1ad407f800e02e4064807f054e256401180010bce177c1c2920511ea1ef4439880b1d7a442420f8413082210ac3ee83cd01ce441a03fc007004602e409985e70bbe0e149028129000e02e4099807e81cf0ab48b084c50d09032601185df1352050a05cc0ab0192001c0168abf009a3664761804d0172228476440c9815603240268e9e8193001c000802d0a82431c8678959000e00041c281872162005c3f080f881730e143768022815f28d446c404f8186013a003c00701571b140114007800e044a039c72d04420da2003c0e7054e039c0818037036a001c02684330e9204f4632900521d2141428e830313ba1eba003c4330e92399c06480071d5e2abc08380ae800f1d2473380230bbe1adc2f28073017e02ac00388b3162602e2055c5e50d6e18f42198b2b1d6214b48ce84c5018202ac4518ae5089e277419f834680e71d2473384330e4e04f4039810793d23ac2064c7491cce008c2ef8ea9144e1c443bf80bf098a36544f1800f0191039e081803701ce0134083814121b9041e073804d0282008c320804d1a6210cc5098c65098a147424880050bf21c5c1f640e780463af475583870866039c20e865f1d861844029840b1cda041c0628ecb089e1ab447787ef0fe247148ab886f02323b2415680d90e0a13244a382cd2229039e21980230c820e1c2bd80531cda03142278d9907ae23bc07387eb0a3a44ec5e6848e822b10cc2fe82c70e21040e01b8e9f009a16c42bd4037820600dc00b80230bbe0e0c0e987e12021040e01b80170046177c09680170706008c2ef80a9023d00de01b8017004604948774037802e008c2ef812d1d7a144c0628e6d00a6045201ac037045e00d201bc037036502a621987251006201c8919187076e281c4854023820602a4011856300023eb42dc86e31f2d008e05481031f4602a40c5802308e226a42f085b90dc6298a011c13b046202a40c58fad026a00f42ed8a63042e3ed411b80230736371a09ac4b103420a6418e8a10820725940548e5881a3000475e40a98206034405481350712055488241358ac64392081c0d1115e040c06881572161040e2b180d181a2040c0548965026905562dc86e321c904d675f82a71d59040e4b280d101523af425086e31d55034606889650152040c0a185e107063af4250860f1d6e3b2c0998ec3112204d4764414392ca3a7a081c0170bc202a4096801707063af4250865b023d02a60a180a901a3259476340a981a2040c0a982850b3a317c15082ad0ec602a44b28154815302a42c2861082ab000402f8eb882a7005c00f410381a2054c1188013145605541388ad70205055e142815598be455c57b41538002054c089c7fb02263ada0a9c1530c220134763415381a2054c14280a916ee18443fd82a1055a01343b3805f1d5d054e00b8b428293178425881a100620a62068c0d102870e1c29d413b8b9626a2068c00101a204ec75090bf0d1242ca0a0c41f0af504ee0688e9f009a16c463890b081a3000406880170bc204b474f40d192ca3a62054c285094a22045bb839901521bfc3b083d502ae034209cc25f049504de0a885b306e104ce00b8546825f12f412c83ac825b0134219857b082e25f2094c09521d103e6405881d218e03e47fb41258186144a08fc7e11cd9047600b8512823313ac0884113809a2d22088c64101561242084c27f08d2112a05cc4430172085a011c02311c5040e3fd89190eb502fe02880be806b1c2c01a40c98542032207cc73d173a242a07bc7272232096a01bc037042d03be0268eb881cf10cc1db913f0819038e482823103fa12d206bc2fd02ce04ca05cc21b04560bf414e40ad87060542055c63d02b100960c58024814b062c052409b8002)) (q (ReplayFast.packedGroup 6 0xa606180291c4200d63bf806301860064002808d031e1daa014c06301860064002808d018200f403788bf006a00a402681411cd500d603788bf00da02243bf803d000a030c00c850101822e9c6d0804b006a254c6ef406f80de018c002803d015201c60618019000a02340608c030efe3782036c06301860014060803d00e201b46e981d31c0501c603780c30032001404680c1086601c403c87491fe901e60618019000a0234219807101820f6c1db87ef100a1c942be40718182030c8628ff307b6014c63d406f801200f416f406380c603040618b7d013501b6061806b0031018e03680630312030c87780c3003200140c4808d11ae440a036c0c30032030401e89a9020101ae01e800f03de2412034c9ed015500be1c2844b079211b40174043808606b202dc06f00da016c03580690d9219042ee84b309b601c42d485ad0b0e029c07380030a16109c2aa890480e31904036807100b601a4364800108460df4061840108ba255408e8a2f0212011c7868297212901c6061862c80db016c2598001108601c202dc0070c82177425980c3091a01b4272807900b6246c04b40798106190425980c3091a136c272800700d21b242ee843100f20df429b83f70d7e0e94237809784aa19c203cc1b50106190425980c3091a136c27289550802001c2ee843106fa0fdc1d2846704da30dc35f820704ca0dbc03c89bf0ce1020e32084b3018612344aa806b00d21b242ee87ad189a0894196821880f3089410c405b80d21b2412980790db2016a03cc4050ade11ca03ac8871f0101a60348001024a005c038c047006101a600381130ff61e5c3df806900d6435c03880ab0e72075c5ab911080e3001c6e68e31014637c2035c4b30f1501a600380cf018a12cc533895900a63d847ed8ffd0216409a021c27b053e09da01fc49d06d1006e0298ba2801b003400585cd1352006c1c3814d070a00c6073802b805640e200dc01b006202e405885d30ba2003401f80bf056e03ec0ac80430f3a1a7a01fc0b122aa05b404b4031803602c41c3814d006203ec07e806900d605942e8803e80d70e1c0048385013203c42c784f4806302c41c3814d0012027c08d8043117603b40188069829e0b02021c16f0e56026200dc01b008627ec4838f21070e0e0c1c2809d1da9010e5778003008327ec50f89071dc500c600480fb05ad006e018836306ca0a5401882bd06ca174c2e8801b00822c14460404187060e1c0a68031017200242e985cd0ba2192c145850d008619c45818040808702e42e882cf008301ac01fcb7d0089006e018864b00620af405c8003070e00242e8803f008201ac02281e900d2010c1a18345003603c405b89308087000c10d834f008501ae004816705fa04aa034c36301721bec1c18387097e000c2e8804503d215d4035801b069e0d0c021c10f142e1a5200dc0b9070e07a400d4041817200c415e803f0006174403480410b6a159c0a380450086006e10d82eb068a006c47488b911c22344041869480870e1c1c184bf001217342e88237069e098c0788155098a010c3ad89af136d010e1c38383070a0732020c2bd06c600240ab80d7241500fe2e985cd0d6e0a2a018c00d006200fc020807100860672038c031042e087413d85830005010e15b80fb02b22ef2020c031042e00fc0068041008601c427884e102e201d407d8233053901d61c3814d00120e0c1c283fd01d20adc10440718012174c2e880710c7603ac2d5859907c901c605c838703d2174402280030ba603ec19b829d23ae1a8c195831f01b60a840ad810e8087010410e803f01720e1c0a680090706174c1c285d1001a010c14e820906560c7c09589770262150c2d986c707fa036c06e86a280870e0c2e983850ba2003415b80fb02b21a8c27083fd03a2120c0014041807e0e0c2e983850ba20034119829d056e03ec0ac86a309c204641fe403f81720e1c1c185d30b9a00341b78375016a00fc02081bf04ca010c45e82950b8a23ea020c03f016a0dd41b780410ba6173400685150d7219ba020c00d016a01c401f837506de02e41c383830ba6173414a8b03059e19c201fc0b501720e0c2e985d1001a00fc132820300ea01c42b884250b5a16ec23286ef00821c3434f80df0d3900fe0068031016a010c116838304de01d4038846b0e5100c61c1800d006202d412e825f008601d4038857108ca1092018c03f046e02e400183870ba20a740188233142201140f482eb063a01e400d815f02a1006e05c8387070603942bc8a17003501e61c3814d053a08cc0068a11064201e418e832300120e0c2e985cd02c219c4286831882c30a745088323063a19aa08cc375070e0e0c2e985cd05ba1154335856b116d00fe2e885d3001a056415b86a309c202e400480fb0232164411b85cd007e055c2b2856102c100fe07d8237001a058c0af803e82c703ec11b80090ba6173400680b706fa051c098821300f215a42b7816192360a6c174815f83a21d6a0adc7e30b7d05661c1838505ca0b9c35e86bb07f9055e1c385d30ba2150c39885870d4d05562db88e6817f00342218233017e08620a8c8e911aa063446d414f86920d2c04b414d8b9a17440f88018828707b445681ac8037006c798800102863c3c05c8f4b1e563ce438a8ee082873cac00d8f3100023ce42f785a31001006e795814d1e72) (q (ReplayFast.packedGroup 6 0x3ecc0028fa900723e743e987dd1f8900160058007000600840078fbb0bca0ebc00f8f9d0bb2093c1bd8b7d046e3b94079830110f201fc0028a72803f10cc0058021157e013472f800d00ee3732008c0011f46004400f8017004e372c358800d1cb9009e00780270022005c018802f1f7900c61c386b1010d00be0058007000600840174011803e009c0088001001e002c003800300423e547c88f991f3600be4848098803f007c33a80110002002c003802f1f223e141568199086603641ca8ed7098a006a017c027002e002c0008387000e000c0178031013e394a018c00b000e000c0078027003e00bc0188641002e023c01b800d1b8a00ac6de40379c9e00ac72b4031804e005c6e4800d1cb500be00080750c821ac47d2401f802e00440058001000e000c0108fa91f3a1ac400f402b879e2b2c88c8c5f10de20fc4fc8705055a0d345d6862f076218a2013c00b000e000c44089d9088a3e3200fcdcd001a397a00dc04901e5004600580070006016c00f80110036004c6e4401b8016001c0018001003e00440138021107e317c4fc915710de004c00d8dcb001600846e680071b7a02441568db7150e13140244027801e19143c38fb48037372c6e08dcd024e367a00bc00b000e000c009c6e50015003e034800b957e040c00b8501001e009c005899f034e006c02381c10462004c03e805c801726a400b802b001e14040e0811700d6002a015c027001e005c1b2836d03420c1421081c0804f003c00b811f03da006c482812d0381006e00b836d001e14044cf81a701260702007c017001e259c00d85c913521e0c10c80d503da0bac021401b802e003c4b3801b06da050c14785cd0542086429d82eb132e035200dc0170f06003e00b85010462003c00d82450265006e118804d00a2390200bc01b002e0ebc018401b957e013400d80131d1d006e02680511e1a006c106802716263a3c2ef80630961009e02680270036005c3628e8901f23a32013c383006d006e0139099214a00ac00d80170e8a3f9a00dc05300361f4c03c8fde8057259474790a5005612840738003046201ec30790a68057039c852802b1eee39340a48f62805700fc015807b038e429a00bc103212a062c036802f002e00f2036d099004f0004013909480570dcc118903e804f020c0369083004e429402d800100de013401583911d11020e01390a50c8202740468373001a37e2031c29300c501be01390a50c82013a036cfe700a609cc04190a6804f0004018806d0c8e429c09d864500de10cc013815320fa42447448809009a3f7c0b28071013602cc7bb4037802e002a013c03700da191c853813b0c8a01bc786808b002e009a045cba11e1a10cc6798cef1bea41f48488e8901422024219871113f6080427e8aad0aee13243aa823b0a46106c39b80c7011501b603680a3809a013a036c43300de0e1c4fd91bb228e1c441db84c5079e01b428e840d082e0c3429d8e8880df0e1c4fd80cb086601bc03b853b1b2100160028144813f001425d4073800a01ca04ec0050229026e0028692813300140884097800a103a02ac00500a900ee002803a811f0014123408d800a0932044c00508f5021e00284028107001433f407f800a100203cc00502e901d6002886280e30014549406f800a113a036c0050921002e002800a80d7259c0cd822f0a960a72015c0d10055019e000870080c7176c07140578c7a0322025c0b9020d011e2248046801b00140064049808e10fa01ec00523e100d6317808e805f423401a802f000600141c288ed089e00f4002838511da01247268373034a398c03d81811d29012620f804d0432085c175823f0092079403d80cd1efa107c24f81a507023f9401f807f214901261c2852d03062ca440390a5230e2224376878900e900be01a8003005e00148f881a9070a113c7be849f070a37e41c08c3b213d00be002838511da173c3e990a50c7e00bc24f8f7c805f0dcc54e8e8f1fce429c026802f0856237201ac003006a08c4786821d005a0dcc01e874f1d1d00f66c8828d1b7500d6786803500a22d2440e880b009200f403d84d11c9a17ec74a40498a5e139c5068e4c807b134473140358006004c10b82190d8a192c09c8b4d049500a602b89e68033000485e40098dca380a002cb7d000a001c05d40058ede018c0618019000a00d400480290ab217bc09a8699079e0744036806f01860064035804b00ce01c401e8ebd1c42012479b40719d963d1c0248e2e80cf371c76f80491cb1012e7038f1d00923a7a01ec2f30a620fe47a280671c8100a60318009006a030c00c8029007a43fc8778fa3217a26a407a8eb6801300140618019007a002416f89a90096047c1b281ed12a60acc097870f035e07240828aea80df030c26c801880db030c00c806b007a091427d824901c207ac0db84b1063a30f201ac0c3003201ac0148063018200f48088ddd0bde04d434c83cf03a226a473680491de206dc07084fa80532df4061801900d603040618019005201b40318005007a00d46ec8433021900d606080c3003200a40368005011a00d43b585ff1dde2abc4c78070806b03040618019005201b41ed8063007a00142198035076e14b43f787f1100a461c057840c80db0014046902700d61dfc6f1402980c6030c00c80870051012e01e8005036606c413281ed0251) (ReplayFast.packedGroup 6 0x55f8053001e000401580270012009c002801900160e0c01580210006001c7a88ffd13da00a47fa880d1ff1001e0008005001600ac010800d00f2001a006c3770016009c0028019002e00ba003c165003a0194467803a800b002c0038005017a00040158005005a004a002c00b000a003400185eb0096008c78e40058022003400580030bd600b401580050096008c44e8a908023003400580030bd600ac01080390eae0044040805100b10046296800b005a02540288ed51e8604fc6d2400d8006002c00380328007004486a80030056004402040038002002c01580210006003c1c1807f00c20032001c00b000e009400140118002003c008801f1fe60ddc000800b000e4124009c0131c050046005801f005600840078011001a00642678acb22460eec215801d11490046005801f0056003c00380f3001627ec8c6802d00420e0c4838031002236945cd803d098a005400d4031801620fc8e289fb231a1fec3cb8acb223200843cc8959010a29bc0268237043a0854175803100f23a92018cb9b0a5a1fe2014c6110ff61e5c4fd918d0eca0a1c0908b5f038612844c48a8b03aa14841cc80d3098e1acc91b8028805f00442ff8da48047014404a401d800201fc03c827f0b6a16b42a180ac803700041b8814b026d006601390bc8023001c6f280211c19003600381b5008a05742f8400186f6000400680111e850006005800716fa03cc007800b000200ac010800700fe00744848048801b002c00381cf00360034322801900560004005802100260154007807f003a3692006c0190056002c0008007001e2b2c891807f002600345838048801b008444089d913f6451c56591231b7a2fbc7068bf31c1636945af84fd0f1a268c13c81d90aee148c264845107c5000600680011f4500660bc802a801b0064005802b001a2afc028894d0dfa002c01580210002387400e8da8801b00ac00c8281001600040068c5f0ff624f43b182a1055a2d2402f80ee803f2bbc005401b8712003a008c05b001f00bc0158005001e0a9c0088a1f21550046015800f000a00bc1538a1f0016008400390b70e9210cc1fc852d01e63c54161919d1d2e13140068022801f00bc01580270036003c85c83870016001456587fb22321e5c3318089083e01341878073217d003e015801b004e002c0028433030a1c744c1801f070e0044018800f012d0046002802b004e006c21989830022007e005871d003d00c62198983003e002c38884c5000e1904027805500a603cc0248f1c801f002c219871d1306003c4fd91bb076e0f3c3fd8797050e1294090839916be087435481d1042e187411b80348023002c219801b000a00ac38e80270c8a028c008400f801e382200dc027005e00ac85590ad0036191401880551e2900c632290ab0062028c74b403180160084006801c803700bc8558433001600ac01090b7000e42d44078711040220142628239038a006c78a402382ca0dc41a980710b7616ac07f8441004500be002802d0056002c50f86e51c0d00ae055800a804f00140058007143e000a00fce03001a3a6a008ce9f001a381a007c00d1d410026005807f00110016008800f0016001c0018021000a007c7d58fb31f62009c7cf84331596448c1db802b1f11009e2f3802f1f26004c6e1800d004d00be5659119110227640058509006d007e002800f0016001c001801f0062317c8c3803f004a3e147c585e7005d00fe005800f000a001c001801f0062010c009803e80872abc0218f9a807f3e447d084751b8100c600f800b00423eec7e38f9d0072211c7d4401f8016008400f8fbb1f8e211c7d485e700263734006819f1cbd007e0058acb223222044ec880f100a14b460e801f1cba00343318dca803f002c40788050a5a307462f9187155e007c0188e531cae25746c54031801a371a00fc00b03ae03dc3ad4005800a003c00f8031007e010e2968433027a20fc565804d100a448c307840d076e124c20b83cf074e188c00a8e56807f0014018852d003e10cc0058011000e000c01f883f15961c4440291230996131c307840d076e0e2c228855718f231d46df804323d500fe00f8005006214b4219813d107e2b2c02688052246183c20683b70716003472840318022002c0038003003e002c4408acb13b244640188f9300fe00de3318dc280632b2c891843311de1ac46e1800d1ca9007e0058011000e000c00f8036804f067c72a401f8016001c001801f000a2b2c88c888113b20044007803f0062011c23a8026808f14b47c889850086394c0068dc08063179400580070006001462f9187110244ec008895d0062010c6df81bd0f51010e44089d90c92075c0c9828312e21b8c7c240318062001201fc00b107e20142968903000e3e8476e85eb024600ca00fc01f0022002c0038003006f3e7c0528f88803f003c7da800500162b2c88c888113b2001c0018021003e11d40188fa51b82075c537879903760874150823700ae0852018c5e518be461c017c3e9055d007e002800b18be461c44089d9000e000c00f8f911f3225746df89ad00cd007e002852d001620fc4028acb223222044ec80070006307400f8e53001a009e3318dc0803f1794002852d001620fc4028903000e1f7409180331e850016008800f0016001c00180211f76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36273 : (runProg 6 (evenMask 217) (s36273,get4 s36273 0) p36273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h54 h55 h57 h67 h69 h74 h75 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s36273 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3661,Z7446,(R u1 Z13 1)⟩,⟨Z1031,Z5186,Z1031,Z1031⟩,⟨Z1867,Z6006,Z1867,Z1867⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6830 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z303,Z3864,(R Z7582 u89 89),Z303⟩,⟨Z1315,Z5394,Z1315,Z1315⟩,⟨Z2113,(R Z6199 u74 74),Z2113,Z2113⟩,⟨(R (R Z3021 u51 51) u57 57),Z6956,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4620,Z7794,(R Z617 u74 74)⟩,⟨Z1508,Z5652,Z1508,Z1508⟩,⟨(R u48 Z2255 48),(R (R Z6432 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u118 118),(R (R Z7090 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4986,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5816,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6702,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,(R Z7225 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3710,(R (R Z7474 u54 54) u118 118),Z160⟩,⟨Z1112,Z5253,Z1112,Z1112⟩,⟨(R Z1950 u54 54),Z6064,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u55 Z2795 55),(R (R Z6864 u54 54) u118 118),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z354,Z3894,Z7621,Z354⟩,⟨Z1360,Z5493,Z1360,Z1360⟩,⟨Z2146,Z6298,Z2146,Z2146⟩,⟨Z3048,(R Z6989 u89 89),Z3048,Z3048⟩⟩,⟨⟨Z650,Z4757,Z650,Z650⟩,⟨(R u96 Z1548 96),Z5698,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2301,Z6533,Z2301,Z2301⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7126 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z924,Z5062,Z924,Z924⟩,⟨Z1756,Z5845,Z1756,Z1756⟩,⟨(R u48 Z2465 48),Z6733,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3505,(R Z7259 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3771,Z7498,(R Z189 u67 67)⟩,⟨Z1180,Z5305,Z1180,Z1180⟩,⟨(R (R Z2024 u101 101) u119 119),Z6112,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u113 Z2927 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4141,(R Z7703 u89 89),(R u75 (R u65 Z443 65) 75)⟩,⟨(R Z1408 u89 89),Z5564,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2187 u74 74),Z6328,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3094,Z7021,Z3094,Z3094⟩⟩,⟨⟨Z694,Z4861,Z694,Z694⟩,⟨(R u96 Z1599 96),Z5738,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z6574,Z2340,Z2340⟩,⟨Z3337,Z7162,Z3337,Z3337⟩⟩,⟨⟨Z967,Z5097,Z967,Z967⟩,⟨Z1799,Z5865,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R Z6755 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,(R (R (R Z7286 u54 54) u74 74) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3830,Z7530,(R Z270 u2 2)⟩,⟨(R u96 Z1235 96),Z5363,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z6162,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z6932,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z550 75),Z4404,(R (R Z7754 u54 54) u118 118),(R u75 Z550 75)⟩,⟨(R u96 Z1452 96),Z5618,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2225 75),Z6380,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3153 u117 117),(R Z7050 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z748,Z4911,Z748,Z748⟩,⟨(R u32 Z1642 32),Z5775,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z6642,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3412,(R Z7201 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z1004,Z5134,Z1004,Z1004⟩,⟨Z1843,(R Z5964 u74 74),Z1843,Z1843⟩,⟨(R u113 Z2558 113),Z6791,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3632,Z7414,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,Z7451,(R u65 Z32 65)⟩,⟨Z1037,Z5195,Z1037,Z1037⟩,⟨(R u37 Z1875 37),Z6022,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2663,(R Z6836 u89 89),Z2663,Z2663⟩⟩,⟨⟨Z320,Z3870,(R Z7587 u89 89),Z320⟩,⟨Z1328,Z5405,Z1328,Z1328⟩,⟨Z2130,(R Z6210 u74 74),Z2130,Z2130⟩,⟨Z3032,Z6961,Z3032,Z3032⟩⟩,⟨⟨Z622,Z4648,(R (R Z7826 u54 54) u118 118),Z622⟩,⟨(R u32 Z1520 32),Z5668,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R Z6494 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,Z7097,Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5002,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5825,Z1712,Z1712⟩,⟨(R u112 Z2429 112),Z6712,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,(R (R Z7241 u74 74) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3724,(R (R Z7480 u54 54) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1121 u54 54),Z5266,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1976 u118 118),Z6080,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6872,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z365,Z3985,Z7632,Z365⟩,⟨Z1371,Z5511,Z1371,Z1371⟩,⟨Z2162,(R Z6307 u89 89),Z2162,Z2162⟩,⟨Z3052,Z6995,Z3052,Z3052⟩⟩,⟨⟨Z663,Z4774,Z663,Z663⟩,⟨(R u96 Z1558 96),Z5702,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,Z6542,Z2308,Z2308⟩,⟨Z3320,(R (R Z7132 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z928,Z5068,Z928,Z928⟩,⟨Z1761,Z5849,Z1761,Z1761⟩,⟨(R u112 Z2472 112),Z6739,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3512,(R Z7264 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3794,(R Z7515 u89 89),(R u1 Z195 1)⟩,⟨Z1191,Z5328,Z1191,Z1191⟩,⟨(R Z2028 u119 119),(R Z6126 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2946,(R Z6902 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z472,Z4173,(R Z7715 u89 89),Z472⟩,⟨(R u32 Z1420 32),Z5577,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,Z6340,Z2197,Z2197⟩,⟨Z3105,(R (R Z7029 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z707,Z4867,Z707,Z707⟩,⟨(R u96 Z1603 96),Z5744,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u101 101),(R (R Z6582 u54 54) u118 118),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3352,Z7170,Z3352,Z3352⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5105,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1814 u67 67),Z5870,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2506 113),(R Z6761 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,Z7398,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z287,Z3849,Z7546,Z287⟩,⟨(R u96 Z1242 96),Z5374,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R Z6178 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,Z6937,Z2993,Z2993⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4452,(R (R Z7762 u54 54) u118 118),(R u75 (R Z559 u67 67) 75)⟩,⟨Z1463,Z5628,Z1463,Z1463⟩,⟨(R u75 Z2230 75),Z6396,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3157 u117 117),Z7069,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u75 Z763 75),Z4927,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1646 96),Z5780,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z6652,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,(R Z7208 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1015,Z5144,Z1015,Z1015⟩,⟨Z1847,Z5974,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6799,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,Z7420,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3677,(R (R Z7456 u54 54) u118 118),(R u65 Z65 65)⟩,⟨Z1041,Z5217,Z1041,Z1041⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R Z6036 u74 74),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2673,(R (R Z6843 u54 54) u118 118),Z2673,Z2673⟩⟩,⟨⟨Z334,Z3875,Z7595,Z334⟩,⟨Z1348,Z5414,Z1348,Z1348⟩,⟨Z2135,(R Z6222 u74 74),Z2135,Z2135⟩,⟨Z3037,Z6968,Z3037,Z3037⟩⟩,⟨⟨Z632,Z4709,(R (R Z7848 u54 54) u118 118),Z632⟩,⟨(R u32 Z1530 32),Z5681,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),(R Z6508 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,Z7105,Z3264,Z3264⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5016,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5829,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6718,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3489,(R Z7248 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z181,Z3760,Z7487,Z181⟩,⟨(R u85 Z1127 85),Z5284,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1988 37),Z6090,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u55 Z2847 55),Z6883,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z380,Z4001,(R (R (R Z7692 u54 54) u89 89) u118 118),Z380⟩,⟨(R Z1385 u11 11),Z5537,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2168,Z6311,Z2168,Z2168⟩,⟨Z3075,Z7000,Z3075,Z3075⟩⟩,⟨⟨(R Z669 u69 69),Z4818,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1573 32),Z5707,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,(R (R Z6549 u54 54) u118 118),Z2314,Z2314⟩,⟨Z3324,Z7142,Z3324,Z3324⟩⟩,⟨⟨(R Z933 u81 81),Z5072,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1770,Z5855,Z1770,Z1770⟩,⟨(R u112 Z2476 112),Z6745,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R Z7276 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3821,(R Z7520 u89 89),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u32 Z1212 32),Z5337,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6134,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z6907 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4236,(R Z7720 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5585,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2206,Z6344,Z2206,Z2206⟩,⟨Z3121,(R Z7039 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z723 u74 74),Z4880,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1607 96),Z5749,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6594,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3384,(R (R Z7191 u74 74) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z989,Z5118,Z989,Z989⟩,⟨Z1819,(R Z5887 u74 74),Z1819,Z1819⟩,⟨(R u113 Z2513 113),Z6780,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,Z7404,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3856,Z7551,(R Z294 u69 69)⟩,⟨Z1255,Z5378,Z1255,Z1255⟩,⟨Z2083,(R (R Z6190 u74 74) u89 89),Z2083,Z2083⟩,⟨Z2997,Z6944,Z2997,Z2997⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4557,Z7779,(R u75 (R Z564 u67 67) 75)⟩,⟨Z1479,Z5640,Z1479,Z1479⟩,⟨(R u75 Z2234 75),Z6410,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3181,(R (R Z7077 u54 54) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z774,Z4953,Z774,Z774⟩,⟨(R u96 Z1650 96),Z5788,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z6668,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3439,(R Z7213 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1019,Z5152,Z1019,Z1019⟩,⟨Z1852,(R Z5986 u89 89),Z1852,Z1852⟩,⟨(R Z2626 u119 119),Z6805,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3647,(R Z7435 u89 89),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3703,Z7468,(R Z87 u74 74)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5236,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1925 37),Z6050,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2677,Z6850,Z2677,Z2677⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3880,(R (R Z7613 u54 54) u118 118),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5453,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2142,(R Z6227 u74 74),Z2142,Z2142⟩,⟨Z3044,(R Z6983 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R Z644 u9 9),Z4732,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),Z5686,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7121 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨Z1751,Z5833,Z1751,Z1751⟩,⟨(R u112 Z2437 112),(R (R Z6726 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3498,(R Z7254 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z185,Z3764,Z7492,Z185⟩,⟨(R u55 Z1167 55),Z5293,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 (R u37 Z1993 37) 55),(R Z6102 u74 74),(R u55 (R u37 Z1993 37) 55),(R u55 (R u37 Z1993 37) 55)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6888,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z400,Z4032,(R Z7698 u89 89),Z400⟩,⟨(R u75 Z1403 75),Z5560,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2183,Z6322,Z2183,Z2183⟩,⟨Z3081,Z7007,Z3081,Z3081⟩⟩,⟨⟨Z677,Z4839,Z677,Z677⟩,⟨(R u32 Z1577 32),Z5727,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,Z6560,Z2331,Z2331⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩,⟨⟨(R Z958 u51 51),Z5083,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5859,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6750 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,(R Z7281 u74 74),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z261,Z3825,Z7525,Z261⟩,⟨(R u32 Z1219 32),Z5358,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6146,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,(R (R (R Z6912 u54 54) u74 74) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u75 Z542 75),Z4337,Z7734,(R u75 Z542 75)⟩,⟨(R u96 Z1445 96),Z5597,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z6362,Z2217,Z2217⟩,⟨Z3135,(R Z7044 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z740,Z4903,Z740,Z740⟩,⟨(R u32 Z1629 32),Z5765,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6630,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R Z7196 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z993,Z5123,Z993,Z993⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z6786,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7409,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3860,(R (R Z7560 u54 54) u118 118),(R Z298 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5389,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6195 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z6949,Z3006,Z3006⟩⟩,⟨⟨Z591,Z4581,Z7785,Z591⟩,⟨(R u85 Z1501 85),Z5646,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2247 48),Z6424,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3191,(R Z7084 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5812,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R (R Z6682 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3449,(R Z7220 u74 74),Z3449,Z3449⟩⟩,⟨⟨Z1024,Z5177,Z1024,Z1024⟩,⟨Z1860,Z5992,Z1860,Z1860⟩,⟨Z2647,(R (R Z6813 u54 54) u118 118),Z2647,Z2647⟩,⟨Z3654,(R Z7441 u89 89),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3663,Z7447,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1034,Z5189,Z1034,Z1034⟩,⟨Z1868,Z6008,Z1868,Z1868⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6832 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3866,(R (R (R Z7583 u54 54) u89 89) u118 118),Z308⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨Z2116,(R Z6200 u74 74),Z2116,Z2116⟩,⟨(R (R Z3023 u51 51) u57 57),Z6957,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4632,(R (R Z7818 u54 54) u118 118),Z618⟩,⟨(R u85 Z1512 85),Z5658,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2259 48),Z6440,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,Z7092,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4988,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5820,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),Z6704,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z7226 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3715,Z7476,Z161⟩,⟨(R Z1116 u21 21),Z5257,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1968,Z6066,Z1968,Z1968⟩,⟨(R u55 Z2796 55),Z6866,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z356,Z3973,Z7622,Z356⟩,⟨Z1362,Z5502,Z1362,Z1362⟩,⟨Z2151,Z6300,Z2151,Z2151⟩,⟨Z3049,(R Z6990 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z651,Z4758,Z651,Z651⟩,⟨(R u96 Z1549 96),Z5699,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2303 37),Z6534,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3317,(R Z7127 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z925,Z5063,Z925,Z925⟩,⟨Z1758,Z5846,Z1758,Z1758⟩,⟨(R u48 Z2466 48),Z6734,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3506,(R (R (R Z7260 u54 54) u74 74) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3773,Z7499,(R Z190 u67 67)⟩,⟨(R u85 Z1185 85),Z5306,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2025 u101 101),Z6114,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2930 113),Z6898,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4148,(R Z7704 u89 89),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1414 32),Z5565,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2188 u74 74),(R (R Z6330 u54 54) u118 118),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3101,(R (R Z7022 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z695,Z4863,Z695,Z695⟩,⟨(R u96 Z1600 96),Z5741,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2342 u101 101),Z6575,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3339,(R (R Z7164 u54 54) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z969,Z5101,Z969,Z969⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,⟨(R u112 Z2485 112),(R Z6757 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,(R Z7290 u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3842,Z7532,(R Z272 u2 2)⟩,⟨(R u96 Z1236 96),Z5368,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6164,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,Z6933,Z2989,Z2989⟩⟩,⟨⟨(R u75 Z551 75),Z4409,Z7758,(R u75 Z551 75)⟩,⟨(R u96 Z1456 96),Z5621,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,(R (R Z6384 u54 54) u118 118),Z2226,Z2226⟩,⟨Z3154,(R Z7051 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R Z749 u11 11),Z4916,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1643 96),Z5776,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z6646,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3417,(R Z7202 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z1005,Z5137,Z1005,Z1005⟩,⟨Z1844,Z5969,Z1844,Z1844⟩,⟨(R Z2574 u118 118),Z6792,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3633,Z7416,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3670,Z7452,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1038,Z5198,Z1038,Z1038⟩,⟨(R u37 Z1880 37),Z6024,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2664,(R Z6837 u89 89),Z2664,Z2664⟩⟩,⟨⟨(R Z322 u3 3),Z3871,Z7591,(R Z322 u3 3)⟩,⟨Z1329,Z5409,Z1329,Z1329⟩,⟨Z2131,(R Z6212 u74 74),Z2131,Z2131⟩,⟨Z3033,Z6964,Z3033,Z3033⟩⟩,⟨⟨Z626,Z4657,(R (R Z7834 u54 54) u118 118),Z626⟩,⟨(R u32 Z1521 32),Z5669,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6500 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,Z7101,Z3260,Z3260⟩⟩,⟨⟨Z883,Z5007,Z883,Z883⟩,⟨Z1723,Z5826,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R Z6714 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3465,(R (R Z7242 u74 74) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z178,Z3756,(R (R Z7481 u54 54) u118 118),Z178⟩,⟨(R u85 Z1122 85),Z5267,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1977,(R (R Z6081 u54 54) u118 118),Z1977,Z1977⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z6875 u54 54) u118 118),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z377,Z3989,(R Z7688 u89 89),Z377⟩,⟨Z1373,Z5524,Z1373,Z1373⟩,⟨Z2164,(R Z6308 u89 89),Z2164,Z2164⟩,⟨Z3054,(R (R Z6996 u54 54) u118 118),Z3054,Z3054⟩⟩,⟨⟨(R Z665 u69 69),Z4779,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1559 96),Z5704,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u37 Z2310 37),Z6544,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3321,Z7134,Z3321,Z3321⟩⟩,⟨⟨(R Z930 u81 81),Z5069,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1762,Z5851,Z1762,Z1762⟩,⟨(R u112 Z2473 112),Z6741,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3527,(R Z7272 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3799,(R Z7516 u89 89),(R u1 Z199 1)⟩,⟨(R Z1199 u119 119),Z5330,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z6128 u89 89),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2958,(R Z6903 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z475,Z4197,(R Z7716 u89 89),Z475⟩,⟨(R u32 Z1425 32),Z5580,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,Z6341,Z2200,Z2200⟩,⟨Z3108,(R (R Z7030 u54 54) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z718 u74 74),Z4875,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u101 101),(R (R Z6584 u54 54) u118 118),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3357,Z7171,Z3357,Z3357⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5115,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1815 u67 67),Z5871,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2508 113),(R Z6762 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,(R Z7400 u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z289,Z3852,(R (R Z7547 u54 54) u118 118),Z289⟩,⟨(R u96 Z1244 96),Z5375,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R Z6180 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,Z6940,Z2994,Z2994⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4509,Z7766,(R u75 (R Z560 u67 67) 75)⟩,⟨Z1466,Z5631,Z1466,Z1466⟩,⟨(R u75 Z2231 75),(R Z6406 u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3158,Z7073,Z3158,Z3158⟩⟩,⟨⟨Z765,Z4932,Z765,Z765⟩,⟨(R u96 Z1647 96),Z5784,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),(R (R Z6656 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,(R Z7209 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1016,Z5145,Z1016,Z1016⟩,⟨Z1848,Z5978,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R (R Z6801 u54 54) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,Z7421,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3697,Z7458,(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5225,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z6042,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2674,Z6846,Z2674,Z2674⟩⟩,⟨⟨Z336,Z3877,Z7596,Z336⟩,⟨Z1351,Z5416,Z1351,Z1351⟩,⟨Z2136,(R Z6224 u74 74),Z2136,Z2136⟩,⟨Z3041,Z6969,Z3041,Z3041⟩⟩,⟨⟨Z633,Z4717,Z633,Z633⟩,⟨(R u32 Z1531 32),Z5682,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R Z6510 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7106,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5019,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5830,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6720 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3493,(R Z7250 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z182,Z3761,Z7488,Z182⟩,⟨(R u85 Z1129 85),Z5288,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u55 (R u37 Z1989 37) 55),Z6092,(R u55 (R u37 Z1989 37) 55),(R u55 (R u37 Z1989 37) 55)⟩,⟨(R Z2866 u54 54),(R Z6884 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z386,Z4009,(R Z7694 u89 89),Z386⟩,⟨(R u75 Z1394 75),Z5543,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2170,Z6313,Z2170,Z2170⟩,⟨Z3077,Z7002,Z3077,Z3077⟩⟩,⟨⟨(R Z670 u69 69),Z4828,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1574 32),Z5712,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u37 Z2315 37),(R (R Z6550 u54 54) u118 118),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨(R Z934 u81 81),Z5075,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5856,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6746,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,(R Z7277 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3822,(R Z7521 u89 89),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u32 Z1215 32),Z5342,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z6136,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6908 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4285,(R (R (R Z7724 u54 54) u89 89) u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5586,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2211 u11 11),Z6348,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7040 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4882,Z724,Z724⟩,⟨(R u96 Z1608 96),Z5752,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6596,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R Z7192 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z990,Z5119,Z990,Z990⟩,⟨Z1820,Z5926,Z1820,Z1820⟩,⟨(R u113 Z2518 113),(R Z6782 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,Z7405,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3857,(R (R Z7552 u54 54) u118 118),(R Z295 u69 69)⟩,⟨(R Z1275 u9 9),Z5381,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2084,(R (R Z6192 u74 74) u89 89),Z2084,Z2084⟩,⟨Z2998,Z6945,Z2998,Z2998⟩⟩,⟨⟨Z565,Z4572,Z7780,Z565⟩,⟨Z1485,Z5643,Z1485,Z1485⟩,⟨(R u75 Z2235 75),Z6411,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3182 u54 54),Z7080,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z777,Z4956,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5797,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z6672,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3445,(R Z7214 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z1021,Z5156,Z1021,Z1021⟩,⟨Z1853,(R Z5987 u89 89),Z1853,Z1853⟩,⟨Z2628,(R Z6807 u89 89),Z2628,Z2628⟩,⟨Z3649,(R Z7437 u89 89),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3704,(R (R Z7469 u54 54) u118 118),Z141⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5237,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1928 37),Z6052,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨Z2678,Z6853,Z2678,Z2678⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3881,Z7615,(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5459,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2143,(R Z6228 u74 74),Z2143,Z2143⟩,⟨Z3045,(R Z6985 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z645,Z4741,Z645,Z645⟩,⟨(R u32 Z1535 32),Z5692,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R Z6524 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7122 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z921,Z5058,Z921,Z921⟩,⟨Z1752,Z5836,Z1752,Z1752⟩,⟨(R u48 Z2456 48),Z6729,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3500,(R Z7255 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z186,Z3765,Z7494,Z186⟩,⟨(R u55 Z1168 55),Z5298,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1996 55),(R Z6104 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R Z2892 u118 118),(R Z6890 u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z403,Z4033,(R Z7699 u89 89),Z403⟩,⟨Z1404,Z5561,Z1404,Z1404⟩,⟨(R Z2184 u74 74),Z6324,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3087,Z7016,Z3087,Z3087⟩⟩,⟨⟨Z678,Z4848,Z678,Z678⟩,⟨(R u32 Z1578 32),Z5730,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z6562,Z2333,Z2333⟩,⟨Z3331,(R (R Z7158 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5087,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5862,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6751 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R Z7282 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z262,Z3827,(R (R Z7526 u54 54) u118 118),Z262⟩,⟨(R u32 Z1221 32),Z5359,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6148,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R Z6914 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u75 Z544 75),Z4352,(R (R Z7736 u54 54) u118 118),(R u75 Z544 75)⟩,⟨(R u96 Z1446 96),Z5603,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2219 75),Z6373,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3141,(R Z7046 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R Z745 u11 11),Z4904,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1632 32),Z5767,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6632,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R (R (R Z7197 u54 54) u74 74) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z999,Z5124,Z999,Z999⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6787,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,Z7410,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z299,Z3861,Z7566,Z299⟩,⟨Z1307,Z5391,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6196 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6952,Z3009,Z3009⟩⟩,⟨⟨(R u75 Z599 75),Z4589,(R (R Z7788 u54 54) u118 118),(R u75 Z599 75)⟩,⟨Z1502,Z5648,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z6426,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3206 u118 118),Z7085,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4979,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5813,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R Z7221 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z1025,Z5183,Z1025,Z1025⟩,⟨Z1864,Z5994,Z1864,Z1864⟩,⟨Z2648,Z6816,Z2648,Z2648⟩,⟨Z3656,(R Z7442 u89 89),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R (R Z7448 u54 54) u118 118),(R u65 Z21 65)⟩,⟨Z1035,Z5191,Z1035,Z1035⟩,⟨Z1869,(R (R Z6012 u54 54) u118 118),Z1869,Z1869⟩,⟨Z2660,(R Z6833 u89 89),Z2660,Z2660⟩⟩,⟨⟨Z309,Z3868,(R Z7585 u89 89),Z309⟩,⟨Z1317,Z5400,Z1317,Z1317⟩,⟨Z2121,(R Z6206 u74 74),Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),Z6958,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z620,Z4644,(R (R Z7824 u54 54) u118 118),Z620⟩,⟨(R Z1515 u89 89),Z5661,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),Z6444,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u55 Z3222 55),Z7093,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4992,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2411 48),Z6708,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R (R Z7238 u74 74) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3716,Z7477,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5263,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6074,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u55 Z2797 55),Z6867,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z357,Z3977,(R (R Z7624 u54 54) u118 118),Z357⟩,⟨Z1364,Z5505,Z1364,Z1364⟩,⟨Z2156,(R Z6305 u89 89),Z2156,Z2156⟩,⟨Z3050,(R Z6991 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z656,Z4763,Z656,Z656⟩,⟨(R u96 Z1556 96),Z5700,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2304 37),Z6535,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3318,Z7130,Z3318,Z3318⟩⟩,⟨⟨Z926,Z5066,Z926,Z926⟩,⟨Z1759,Z5847,Z1759,Z1759⟩,⟨(R u48 Z2467 48),(R Z6737 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3509,(R Z7262 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3774,Z7500,(R Z191 u67 67)⟩,⟨(R u85 Z1186 85),Z5309,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6118,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u113 Z2933 113),Z6899,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4152,(R Z7712 u89 89),(R u65 Z450 65)⟩,⟨(R u32 Z1418 32),Z5574,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,(R (R Z6332 u54 54) u118 118),Z2189,Z2189⟩,⟨Z3103,Z7025,Z3103,Z3103⟩⟩,⟨⟨Z697,Z4865,Z697,Z697⟩,⟨(R u96 Z1601 96),Z5742,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2343 u101 101),Z6578,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3341,(R (R Z7165 u54 54) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z971,Z5102,Z971,Z971⟩,⟨Z1812,Z5868,Z1812,Z1812⟩,⟨(R u112 Z2487 112),(R Z6758 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3572,(R Z7291 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z284,Z3847,(R (R Z7534 u54 54) u118 118),Z284⟩,⟨(R u96 Z1238 96),Z5369,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z6168,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2990,(R Z6935 u89 89),Z2990,Z2990⟩⟩,⟨⟨(R u75 Z554 75),Z4429,(R (R Z7760 u54 54) u118 118),(R u75 Z554 75)⟩,⟨(R u96 Z1457 96),Z5624,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2228 75),Z6390,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3155 u117 117),(R Z7052 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 Z761 75),Z4924,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1644 96),Z5778,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z6648,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3418,(R (R Z7204 u74 74) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z1008,Z5141,Z1008,Z1008⟩,⟨Z1845,Z5970,Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R Z6795 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,Z7417,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3672,Z7454,(R u65 Z62 65)⟩,⟨Z1039,Z5203,Z1039,Z1039⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z6030,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2670,(R Z6838 u89 89),Z2670,Z2670⟩⟩,⟨⟨(R Z323 u3 3),Z3873,(R (R Z7592 u54 54) u118 118),(R Z323 u3 3)⟩,⟨Z1330,Z5411,Z1330,Z1330⟩,⟨Z2133,(R (R (R Z6214 u54 54) u74 74) u118 118),Z2133,Z2133⟩,⟨Z3034,Z6965,Z3034,Z3034⟩⟩,⟨⟨Z627,Z4661,(R (R Z7835 u54 54) u118 118),Z627⟩,⟨(R u32 Z1522 32),Z5671,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),(R Z6505 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3261 u119 119),(R (R Z7102 u54 54) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z894,Z5012,Z894,Z894⟩,⟨(R (R Z1734 u2 2) u33 33),Z5827,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2431 112),Z6716,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3467,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z179,Z3758,(R (R Z7482 u54 54) u118 118),Z179⟩,⟨(R u85 Z1124 85),Z5269,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1978 37),(R (R Z6082 u54 54) u118 118),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z6876 u54 54) u118 118),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z378,Z3993,(R Z7690 u89 89),Z378⟩,⟨Z1375,Z5526,Z1375,Z1375⟩,⟨Z2165,Z6309,Z2165,Z2165⟩,⟨Z3073,Z6998,Z3073,Z3073⟩⟩,⟨⟨(R Z666 u69 69),Z4812,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1560 96),Z5705,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2312 37),Z6546,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3322,Z7135,Z3322,Z3322⟩⟩,⟨⟨(R Z931 u81 81),Z5070,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1763,Z5852,Z1763,Z1763⟩,⟨(R u112 Z2474 112),Z6742,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R (R (R Z7273 u54 54) u74 74) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3800,(R (R (R Z7517 u54 54) u89 89) u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1203 32),Z5332,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z6130,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,(R Z6904 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z478,Z4216,(R Z7717 u89 89),Z478⟩,⟨(R u32 Z1426 32),Z5581,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,Z6342,Z2201,Z2201⟩,⟨Z3109,Z7036,Z3109,Z3109⟩⟩,⟨⟨(R Z720 u74 74),Z4878,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2347 u101 101),Z6590,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3372,(R Z7188 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5116,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1817 u67 67),Z5872,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2509 113),(R Z6763 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,Z7401,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z290,Z3854,Z7549,Z290⟩,⟨(R u96 Z1245 96),Z5376,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R Z6182 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,(R (R Z6941 u54 54) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4512,Z7768,(R u75 (R Z562 u67 67) 75)⟩,⟨Z1472,Z5634,Z1472,Z1472⟩,⟨Z2232,(R Z6408 u89 89),Z2232,Z2232⟩,⟨(R Z3179 u54 54),Z7075,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u75 Z767 75),Z4939,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1648 96),Z5785,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z6664,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3436,(R (R (R Z7210 u54 54) u74 74) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z1017,Z5146,Z1017,Z1017⟩,⟨Z1850,Z5979,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6803,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,Z7422,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3699,Z7459,(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5227,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z6046,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2675,Z6847,Z2675,Z2675⟩⟩,⟨⟨Z346,Z3878,(R (R Z7600 u54 54) u118 118),Z346⟩,⟨(R (R Z1354 u74 74) u89 89),Z5417,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2138,(R Z6225 u74 74),Z2138,Z2138⟩,⟨Z3042,Z6970,Z3042,Z3042⟩⟩,⟨⟨Z634,Z4720,Z634,Z634⟩,⟨(R u32 Z1532 32),Z5683,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R Z6512 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7118 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5028,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1749,Z5831,Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z6721,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,(R Z7251 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z183,Z3762,(R Z7490 u89 89),Z183⟩,⟨(R Z1147 u118 118),Z5289,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1990 37),Z6096,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6886,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z391,Z4017,(R Z7695 u89 89),Z391⟩,⟨Z1395,Z5547,Z1395,Z1395⟩,⟨Z2176,Z6314,Z2176,Z2176⟩,⟨Z3078,Z7003,Z3078,Z3078⟩⟩,⟨⟨Z671,Z4829,Z671,Z671⟩,⟨(R u32 Z1575 32),Z5713,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,(R (R Z6552 u54 54) u118 118),Z2327,Z2327⟩,⟨Z3326,Z7152,Z3326,Z3326⟩⟩,⟨⟨Z936,Z5077,Z936,Z936⟩,⟨(R (R Z1787 u3 3) u33 33),Z5857,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2478 112),Z6747,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3553,(R (R (R Z7278 u54 54) u74 74) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z7522,Z247⟩,⟨(R u32 Z1216 32),Z5345,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6142,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6910 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z539 75),Z4296,(R (R (R Z7725 u54 54) u89 89) u118 118),(R u75 Z539 75)⟩,⟨(R u96 Z1440 96),Z5591,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2212 u11 11),(R Z6358 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7042 u74 74) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z738,Z4900,Z738,Z738⟩,⟨(R u32 Z1627 32),Z5760,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z6598,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,(R Z7193 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z991,Z5120,Z991,Z991⟩,⟨Z1821,(R (R Z5934 u54 54) u118 118),Z1821,Z1821⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6783,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3614,(R (R Z7406 u54 54) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3858,(R (R Z7558 u54 54) u118 118),(R Z296 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5386,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6193 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,Z6946,Z2999,Z2999⟩⟩,⟨⟨(R Z588 u11 11),Z4573,Z7781,(R Z588 u11 11)⟩,⟨(R Z1490 u21 21),Z5644,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2236,Z6416,Z2236,Z2236⟩,⟨(R Z3184 u54 54),Z7081,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4959,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5801,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2399,(R (R Z6678 u54 54) u118 118),Z2399,Z2399⟩,⟨Z3446,(R (R Z7216 u74 74) u89 89),Z3446,Z3446⟩⟩,⟨⟨Z1022,Z5164,Z1022,Z1022⟩,⟨Z1854,(R Z5988 u89 89),Z1854,Z1854⟩,⟨Z2645,Z6808,Z2645,Z2645⟩,⟨Z3651,(R Z7438 u89 89),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3706,Z7471,Z158⟩,⟨Z1095,Z5240,Z1095,Z1095⟩,⟨(R u37 Z1929 37),(R Z6058 u89 89),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2679,Z6854,Z2679,Z2679⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3885,Z7617,(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5480,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2144,(R Z6232 u74 74),Z2144,Z2144⟩,⟨Z3046,(R Z6986 u89 89),Z3046,Z3046⟩⟩,⟨⟨Z647,Z4751,Z647,Z647⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6528 u89 89),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7123 u54 54) u89 89) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z5060,Z922,Z922⟩,⟨Z1753,Z5837,Z1753,Z1753⟩,⟨(R u48 Z2457 48),Z6730,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3501,(R Z7256 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z187,Z3767,Z7495,Z187⟩,⟨(R u85 Z1175 85),Z5303,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨(R u113 Z2921 113),Z6891,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z404,Z4037,(R (R (R Z7700 u54 54) u89 89) u118 118),Z404⟩,⟨(R u75 Z1405 75),Z5562,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2185 u74 74),Z6325,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3088,(R (R Z7017 u54 54) u118 118),Z3088,Z3088⟩⟩,⟨⟨Z679,Z4854,Z679,Z679⟩,⟨(R u32 Z1580 32),Z5731,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z6564,Z2334,Z2334⟩,⟨Z3333,Z7160,Z3333,Z3333⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5089,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1796,Z5863,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,(R (R (R Z7284 u54 54) u74 74) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z263,Z3828,Z7528,Z263⟩,⟨(R u96 Z1229 96),Z5360,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R (R Z6152 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R Z6915 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u75 Z545 75),Z4353,(R (R Z7749 u54 54) u118 118),(R u75 Z545 75)⟩,⟨(R u96 Z1450 96),Z5610,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z6374,Z2223,Z2223⟩,⟨Z3147,(R Z7047 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z746 u11 11),Z4906,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1633 32),Z5770,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R (R Z6634 u54 54) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R Z7199 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z1001,Z5126,Z1001,Z1001⟩,⟨Z1830,Z5960,Z1830,Z1830⟩,⟨(R u113 Z2556 113),(R (R Z6788 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,(R Z7412 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z300,Z3862,(R Z7578 u89 89),Z300⟩,⟨Z1309,Z5392,Z1309,Z1309⟩,⟨Z2110,(R Z6197 u74 74),Z2110,Z2110⟩,⟨Z3018,Z6953,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z600 75),Z4605,(R (R Z7789 u54 54) u118 118),(R u75 Z600 75)⟩,⟨(R u85 Z1506 85),Z5649,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2249 48),Z6428,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,Z7088,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4981,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5814,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R (R (R Z7222 u54 54) u74 74) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z1028,Z5184,Z1028,Z1028⟩,⟨Z1865,Z5996,Z1865,Z1865⟩,⟨(R (R Z2649 u50 50) u51 51),Z6817,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3658,(R Z7443 u89 89),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z7450,(R u65 Z23 65)⟩,⟨Z1036,Z5192,Z1036,Z1036⟩,⟨Z1870,Z6020,Z1870,Z1870⟩,⟨Z2662,(R (R (R Z6834 u54 54) u89 89) u118 118),Z2662,Z2662⟩⟩,⟨⟨Z310,Z3869,(R Z7586 u89 89),Z310⟩,⟨Z1327,Z5404,Z1327,Z1327⟩,⟨Z2122,(R Z6208 u74 74),Z2122,Z2122⟩,⟨Z3031,(R Z6960 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z621,Z4645,(R (R Z7825 u54 54) u118 118),Z621⟩,⟨Z1519,Z5667,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6448,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u55 Z3228 55),Z7094,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5001,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5824,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),Z6710,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R (R Z7239 u74 74) u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3719,Z7478,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5265,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z1974 u101 101) u118 118),Z6076,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u55 Z2807 55),(R (R Z6869 u54 54) u118 118),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z359,Z3981,(R (R Z7626 u54 54) u118 118),Z359⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨Z2159,(R Z6306 u89 89),Z2159,Z2159⟩,⟨Z3051,Z6994,Z3051,Z3051⟩⟩,⟨⟨Z660,Z4767,Z660,Z660⟩,⟨(R u96 Z1557 96),Z5701,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 Z2306 37),Z6536,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨Z927,Z5067,Z927,Z927⟩,⟨Z1760,Z5848,Z1760,Z1760⟩,⟨(R u48 Z2471 48),Z6738,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3510,(R Z7263 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3793,(R Z7512 u89 89),(R Z192 u67 67)⟩,⟨(R u85 Z1188 85),Z5312,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6120,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u113 Z2936 113),Z6900,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z471,Z4172,(R (R (R Z7713 u54 54) u89 89) u118 118),Z471⟩,⟨(R u32 Z1419 32),Z5576,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2191,Z6338,Z2191,Z2191⟩,⟨Z3104,(R (R Z7028 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z706,Z4866,Z706,Z706⟩,⟨(R u96 Z1602 96),Z5743,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2344,Z6580,Z2344,Z2344⟩,⟨Z3351,(R (R Z7166 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z980,Z5104,Z980,Z980⟩,⟨(R Z1813 u67 67),Z5869,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R Z6759 u54 54) u74 74) u118 118),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3577,(R Z7292 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z285,Z3848,Z7537,Z285⟩,⟨(R u96 Z1241 96),Z5370,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R Z6174 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,Z6936,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z557 75),Z4444,(R (R Z7761 u54 54) u118 118),(R u75 Z557 75)⟩,⟨(R u96 Z1458 96),Z5627,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨(R Z3156 u117 117),Z7068,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u75 Z762 75),Z4926,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1645 96),Z5779,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z6650,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3420,(R Z7205 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z1014,Z5143,Z1014,Z1014⟩,⟨Z1846,Z5971,Z1846,Z1846⟩,⟨(R u113 Z2604 113),Z6796,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R (R Z7418 u54 54) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3675,Z7455,(R u65 Z64 65)⟩,⟨Z1040,Z5211,Z1040,Z1040⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z6034 u74 74),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2672,Z6842,Z2672,Z2672⟩⟩,⟨⟨(R Z326 u3 3),Z3874,Z7594,(R Z326 u3 3)⟩,⟨Z1333,Z5413,Z1333,Z1333⟩,⟨Z2134,(R (R (R Z6216 u54 54) u74 74) u118 118),Z2134,Z2134⟩,⟨Z3035,(R (R Z6966 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z628,Z4693,(R (R Z7847 u54 54) u118 118),Z628⟩,⟨(R u32 Z1523 32),Z5679,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R Z6507 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u119 119),Z7104,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z905 u50 50),Z5014,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5828,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6717,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3488,(R (R Z7245 u74 74) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z180,Z3759,Z7486,Z180⟩,⟨(R u85 Z1126 85),Z5272,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 (R u37 Z1980 37) 55),(R (R Z6084 u54 54) u118 118),(R u55 (R u37 Z1980 37) 55),(R u55 (R u37 Z1980 37) 55)⟩,⟨Z2840,(R (R Z6877 u54 54) u118 118),Z2840,Z2840⟩⟩,⟨⟨Z379,Z3997,(R Z7691 u89 89),Z379⟩,⟨Z1378,Z5529,Z1378,Z1378⟩,⟨Z2167,Z6310,Z2167,Z2167⟩,⟨Z3074,Z6999,Z3074,Z3074⟩⟩,⟨⟨(R Z668 u69 69),Z4816,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1561 96),Z5706,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u37 Z2313 37),Z6548,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3323,Z7136,Z3323,Z3323⟩⟩,⟨⟨(R Z932 u81 81),Z5071,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R (R Z6743 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3530,(R Z7275 u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3820,(R Z7519 u89 89),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),Z5336,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6132,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,(R (R Z6906 u74 74) u89 89),Z2962,Z2962⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4221,(R (R (R Z7718 u54 54) u89 89) u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5583,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z6343,Z2203,Z2203⟩,⟨Z3115,(R Z7038 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z721,Z4879,Z721,Z721⟩,⟨(R u96 Z1606 96),Z5747,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,Z6592,Z2348,Z2348⟩,⟨Z3375,(R Z7189 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5117,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1818,Z5882,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z6779,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3594,Z7402,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z292,Z3855,Z7550,Z292⟩,⟨Z1250,Z5377,Z1250,Z1250⟩,⟨(R u112 Z2076 112),(R Z6184 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2996,Z6943,Z2996,Z2996⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4536,(R (R Z7777 u54 54) u118 118),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1473,Z5637,Z1473,Z1473⟩,⟨(R u75 Z2233 75),Z6409,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3180 u54 54),Z7076,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u75 Z768 75),Z4942,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1649 96),Z5787,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6666,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,(R Z7212 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1018,Z5147,Z1018,Z1018⟩,⟨Z1851,(R Z5985 u89 89),Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6804,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,(R Z7434 u89 89),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3701,Z7460,(R u65 Z71 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5230,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨Z2676,Z6849,Z2676,Z2676⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3879,Z7612,(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1355 u89 89),Z5436,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2140,(R Z6226 u74 74),Z2140,Z2140⟩,⟨Z3043,(R Z6982 u89 89),Z3043,Z3043⟩⟩,⟨⟨(R Z643 u9 9),Z4725,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5684,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7119 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5053,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1750,Z5832,Z1750,Z1750⟩,⟨(R u112 Z2436 112),Z6725,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3496,(R (R (R Z7252 u54 54) u74 74) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z184,Z3763,Z7491,Z184⟩,⟨Z1148,Z5291,Z1148,Z1148⟩,⟨(R u55 (R u37 Z1991 37) 55),Z6100,(R u55 (R u37 Z1991 37) 55),(R u55 (R u37 Z1991 37) 55)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6887,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z392,Z4021,(R Z7696 u89 89),Z392⟩,⟨(R u75 Z1396 75),Z5548,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2179,Z6315,Z2179,Z2179⟩,⟨Z3080,(R (R Z7004 u54 54) u118 118),Z3080,Z3080⟩⟩,⟨⟨Z676,Z4831,Z676,Z676⟩,⟨(R u32 Z1576 32),Z5714,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2328,Z6558,Z2328,Z2328⟩,⟨Z3327,(R (R Z7153 u54 54) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z941,Z5078,Z941,Z941⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5858,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6749 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,(R Z7280 u74 74),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z255,Z3824,Z7524,Z255⟩,⟨(R u32 Z1218 32),Z5353,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6144,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6911 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z541 75),Z4297,(R (R (R Z7726 u54 54) u89 89) u118 118),(R u75 Z541 75)⟩,⟨(R u96 Z1444 96),Z5595,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2214 u11 11),(R Z6360 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7043 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z739,Z4902,Z739,Z739⟩,⟨(R u32 Z1628 32),Z5764,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6600,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,(R Z7195 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z992,Z5122,Z992,Z992⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z6784,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7408,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3859,(R (R Z7559 u54 54) u118 118),(R Z297 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5388,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6194 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R Z6948 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z590 u11 11),Z4577,(R (R Z7782 u54 54) u118 118),(R Z590 u11 11)⟩,⟨(R u85 Z1500 85),Z5645,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2243 48),Z6422,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3190,Z7082,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4969,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5811,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3447,(R Z7217 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z1856,Z5990,Z1856,Z1856⟩,⟨Z2646,Z6811,Z2646,Z2646⟩,⟨Z3652,(R (R (R Z7439 u54 54) u89 89) u118 118),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3708,Z7472,Z159⟩,⟨Z1107,Z5242,Z1107,Z1107⟩,⟨(R u37 Z1931 37),Z6062,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2680,Z6863,Z2680,Z2680⟩⟩,⟨⟨Z353,Z3886,(R (R Z7618 u54 54) u118 118),Z353⟩,⟨(R Z1359 u74 74),Z5489,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2145,Z6294,Z2145,Z2145⟩,⟨Z3047,(R (R (R Z6987 u54 54) u89 89) u118 118),Z3047,Z3047⟩⟩,⟨⟨Z648,Z4755,Z648,Z648⟩,⟨(R u96 Z1547 96),Z5697,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2300 37),(R Z6532 u89 89),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7125 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z923,Z5061,Z923,Z923⟩,⟨Z1754,Z5843,Z1754,Z1754⟩,⟨(R u48 Z2461 48),(R Z6731 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R Z7258 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3769,(R (R Z7496 u54 54) u118 118),(R Z188 u67 67)⟩,⟨(R u85 Z1177 85),Z5304,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2021,Z6111,Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z6894,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z405,Z4124,(R Z7702 u89 89),Z405⟩,⟨(R u75 Z1406 75),Z5563,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2186 u74 74),Z6327,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3093,Z7019,Z3093,Z3093⟩⟩,⟨⟨Z693,Z4860,Z693,Z693⟩,⟨(R u32 Z1582 32),Z5733,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,Z6573,Z2337,Z2337⟩,⟨Z3335,Z7161,Z3335,Z3335⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5095,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1797,Z5864,Z1797,Z1797⟩,⟨(R u112 Z2483 112),(R Z6754 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z267,Z3829,Z7529,Z267⟩,⟨(R u96 Z1232 96),Z5362,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6160,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2986,(R Z6916 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u75 Z548 75),Z4389,Z7753,(R u75 Z548 75)⟩,⟨(R u96 Z1451 96),Z5613,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2224 75),Z6375,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3152 u117 117),(R (R (R Z7048 u54 54) u74 74) u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z747 u11 11),Z4910,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1636 32),Z5771,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R (R Z6636 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R Z7200 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z1002,Z5127,Z1002,Z1002⟩,⟨Z1834,(R Z5962 u74 74),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6790,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,Z7413,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z302,Z3863,(R Z7581 u89 89),Z302⟩,⟨Z1312,Z5393,Z1312,Z1312⟩,⟨Z2112,(R Z6198 u74 74),Z2112,Z2112⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6954 u54 54) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z601 75),Z4609,(R (R Z7790 u54 54) u118 118),(R u75 Z601 75)⟩,⟨(R u85 Z1507 85),Z5651,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2254 48),(R (R Z6430 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u118 118),Z7089,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4984,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5815,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R Z7224 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1030,Z5185,Z1030,Z1030⟩,⟨Z1866,Z6002,Z1866,Z1866⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6829 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3660,Z7444,Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36273 ok36273)
