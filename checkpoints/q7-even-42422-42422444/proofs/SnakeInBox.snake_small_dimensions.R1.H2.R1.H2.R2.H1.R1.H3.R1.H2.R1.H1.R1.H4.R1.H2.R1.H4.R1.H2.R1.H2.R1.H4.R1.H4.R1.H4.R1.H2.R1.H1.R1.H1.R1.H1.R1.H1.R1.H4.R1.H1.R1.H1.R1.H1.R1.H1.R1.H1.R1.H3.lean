import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32147 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 1071961176731410574) (lf 6346391613663047041048) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 133605092925651) (lf 135247849357345) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410315284712) (lf 1126015363751493652) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9961593105864873598986) (lf 927831143905607708) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639529) (lf 6862999530218191224862) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 9126969352) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 107762474844186) (lf 3162371) (lf 3162371))) (node (node (lf 10268885128) (lf 1135001675037114412) (lf 10268885128) (lf 10268885128)) (node (lf 17114325167) (lf 9372026952319524274228) (lf 17114325167) (lf 17114325167)) (node (lf 133056612024482) (lf 7231799293808627335180) (lf 133056612024482) (lf 133056612024482)) (node (lf 3326245) (lf 1098986069003108390) (lf 3326245) (lf 3326245))) (node (node (lf 270361) (lf 981894675969933379) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 1157559253780561928) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194345) (lf 8781541969884674048014) (lf 16175194345) (lf 16175194345)) (node (lf 3391829) (lf 9076870068527682142312) (lf 3391829) (lf 3391829)))) (node (node (node (lf 145138219417609) (lf 734172511369134104) (lf 145138219417609) (lf 145138219417609)) (node (lf 16174686377) (lf 7600833261072361553944) (lf 16174686377) (lf 16174686377)) (node (lf 64327672045589) (lf 13153894433) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204713140411) (lf 10066624534) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14027202701) (lf 810734798842003486) (lf 14027202701) (lf 14027202701)) (node (lf 8254873627) (lf 9371783751342576058408) (lf 8254873627) (lf 8254873627)) (node (lf 6241869853) (lf 9224065665972369047560) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 9076743924857162055706) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 1135002774548742190) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548465) (lf 8043708259921224646714) (lf 1548465) (lf 1548465)) (node (lf 131957033337000) (lf 9076689873965052117004) (lf 131957033337000) (lf 131957033337000)) (node (lf 3326251) (lf 1126015363751493670) (lf 3326251) (lf 3326251))) (node (node (lf 57727112224777) (lf 954876381639639118) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495245659191222340) (lf 891790796242821134) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 68727597867093) (lf 891795194289242132) (lf 68727597867093) (lf 68727597867093)) (lf 3539297))) (node (node (node (lf 1812062219) (lf 837759151089598488) (lf 1812062219) (lf 1812062219)) (node (lf 12617973941) (lf 9372080980121890029592) (lf 12617973941) (lf 12617973941)) (node (lf 65426915254295) (lf 16375513121) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980599029) (lf 108861718052886) (lf 16980599029) (lf 16980599029))) (node (node (lf 1243039680132513813) (lf 1116979577060089886) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107765) (lf 9150395804158429397038) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 1107960283042988040) (lf 16980353181) (lf 16980353181)) (node (lf 3293461) (lf 945863679390810148) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025421) (lf 1080962877555081268) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459208065542299714) (lf 9298122893429356281928) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 138554573144236) (lf 1098956382188765198) (lf 138554573144236) (lf 138554573144236)) (node (lf 3522881) (lf 9003083072441500418116) (lf 3522881) (lf 3522881))) (node (node (lf 7181017099) (lf 1080981569252753494) (lf 7181017099) (lf 7181017099)) (node (lf 131405666967751) (lf 141302814277652) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982617780) (lf 108856349065236) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3408241))) (node (node (node (lf 112710479093899) (lf 1116976278525206552) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669463) (lf 6862945487022662680606) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254360244374) (lf 1157562559563251828) (lf 135254360244374) (lf 135254360244374)) (node (lf 140204578889919) (lf 9224416954439885979670) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 118209782161559) (lf 981877088682983464) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 9371873826633658515502) (lf 4228341791) (lf 4228341791)) (node (lf 761889) (lf 9224317867551502254088) (lf 761889) (lf 761889)) (node (lf 3375389) (lf 1098993765584617508) (lf 3375389) (lf 3375389))) (node (node (lf 52228882882575) (lf 1144014369366499382) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468220762757849154) (lf 9298239996915272777818) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 140203907735759) (lf 1044913185855143950) (lf 140203907735759) (lf 140203907735759)) (node (lf 3375437) (lf 135254024044626) (lf 3375437) (lf 3375437))) (node (node (lf 103365905588364) (lf 1135043453861691459) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448525) (lf 1157562553255018518) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371822294) (lf 1098986069003108372) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 3288719401) (lf 7379409281792660979736) (lf 3288719401) (lf 3288719401)) (node (lf 120410953375891) (lf 311329) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 1099009158747635732) (lf 2056315) (lf 2056315))) (node (node (lf 11745353871) (lf 1080953531236483100) (lf 11745353871) (lf 11745353871)) (node (lf 12416639129) (lf 7379535385880762466334) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 1125974681820758024) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 9002893898167406329882) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 819750800632234030) (lf 1269787) (lf 1269787)) (node (lf 516129) (lf 9297996782744185028662) (lf 516129) (lf 516129)) (node (lf 62129453998121) (lf 8559982881516640485388) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 1044943972181000230) (lf 3309863) (lf 3309863))) (node (node (lf 160532187676709) (lf 1117002666804314179) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614601) (lf 882782497342234636) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145137) (lf 127552879132686) (lf 16175145137) (lf 16175145137)) (node (lf 3473751) (lf 9224480053213180903534) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11342520453) (lf 711652308504789016) (lf 11342520453) (lf 11342520453)) (node (lf 20535754804) (lf 6862972505321892069400) (lf 20535754804) (lf 20535754804)) (node (lf 102762974726248130400518164) (lf 1098986069003108385) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138004481663163) (lf 1107967979624366102) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 114361021612168) (lf 878304192522305566) (lf 114361021612168) (lf 114361021612168)) (node (lf 104466222637210) (lf 9371927866530652176424) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369933) (lf 9127100424) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 9224480007033692536858) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603019) (lf 837768497676632116) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105521) (lf 8855419042361449857082) (lf 2105521) (lf 2105521)) (node (lf 8255299691) (lf 130851279847436) (lf 8255299691) (lf 8255299691)) (node (lf 3227955) (lf 1126030756914511910) (lf 3227955) (lf 3227955))) (node (node (lf 128105521160329) (lf 1117005968225271886) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 1044913185855119374) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675407239156768820) (lf 1098960780235292692) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3260771))) (node (node (node (lf 10403029131) (lf 918823944382414872) (lf 10403029131) (lf 10403029131)) (node (lf 16376103093) (lf 6862900449926877265948) (lf 16376103093) (lf 16376103093)) (node (lf 65427317907479) (lf 16778272890) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980598973) (lf 9224263832052555104278) (lf 16980598973) (lf 16980598973))) (node (node (lf 47832447000599) (lf 783718705078321192) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 7896026214343152943150) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 8781532959386884407304) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 945864778902454308) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736230924) (lf 1144013272338382900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342661) (lf 9372026963314640552008) (lf 112713432342661) (lf 112713432342661)) (node (lf 1957999) (lf 675618011981463566) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 127556637229126) (lf 3260741) (lf 3260741))) (node (node (lf 7181131787) (lf 1144031964036055126) (lf 7181131787) (lf 7181131787)) (node (lf 130855844044998) (lf 82465788272662) (lf 130855844044998) (lf 130855844044998)) (node (lf 66528440148023) (lf 134148203511828) (lf 66528440148023) (lf 66528440148023)) (lf 3506545))) (node (node (node (lf 13758603405) (lf 734173611149213724) (lf 13758603405) (lf 13758603405)) (node (lf 1107989974287310998) (lf 6420241643651337650206) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401625) (lf 639585916293333000) (lf 5973401625) (lf 5973401625)) (node (lf 1153061709118619838) (lf 9076897045045469675542) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 819742003801809042) (lf 1116985074618228776) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 9076870015751124008968) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 1108013059601661988) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550798350) (lf 954865386523361338) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661167575234) (lf 9372081016405773746266) (lf 117661167575234) (lf 117661167575234)) (node (lf 131407411798191) (lf 891790796242862094) (lf 131407411798191) (lf 131407411798191)) (node (lf 3490125) (lf 135255500439656) (lf 3490125) (lf 3490125))) (node (node (lf 4228243495) (lf 1144052856904466556) (lf 4228243495) (lf 4228243495)) (node (lf 14027432137) (lf 1157560354500165658) (lf 14027432137) (lf 14027432137)) (node (lf 1144050111280234678) (lf 1098987168514752532) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 89620398759960) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 8855148807692109463576) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 127550328455201) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727731871803) (lf 693636808403271702) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 927837191354310794) (lf 1144000075715338268) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622837) (lf 9372026940224896368670) (lf 16711622837) (lf 16711622837)) (node (lf 137453719216338) (lf 82472499068936) (lf 137453719216338) (lf 137453719216338)) (node (lf 3318163) (lf 8560181047596826542106) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 927837191689322542) (lf 50031738724379) (lf 50031738724379)) (node (lf 466977) (lf 9371900852629469298742) (lf 466977) (lf 466977)) (node (lf 1621357445551554600) (lf 891789696731234316) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457321) (lf 14093533222) (lf 3457321) (lf 3457321))) (node (node (lf 161631833538599) (lf 927853684363739212) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595131529) (lf 1157552656979132428) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 137448483930126) (lf 16577896691) (lf 16577896691)) (lf 3539291))) (node (node (node (lf 13490135177) (lf 774708756306296856) (lf 13490135177) (lf 13490135177)) (node (lf 3825639461) (lf 6862999526919656341528) (lf 3825639461) (lf 3825639461)) (node (lf 134705007206597) (lf 13288128545) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 945838390623125526) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 918841536971112478) (lf 14161240211) (lf 14161240211)) (node (lf 137451571470490) (lf 8855220876281263800364) (lf 137451571470490) (lf 137451571470490)) (node (lf 14832853197) (lf 1098953083654012936) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 115454224154660) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 918833285130903604) (lf 120409073868947) (lf 120409073868947)) (node (lf 581699) (lf 9372026955618059157562) (lf 581699) (lf 581699)) (node (lf 2056427) (lf 9003056020057410568204) (lf 2056427) (lf 2056427)) (node (lf 3424565) (lf 9224263857341322543172) (lf 3424565) (lf 3424565))) (node (node (lf 127555698237576) (lf 963886879429279828) (lf 127555698237576) (lf 127555698237576)) (node (lf 13758931085) (lf 1157562552718147598) (lf 13758931085) (lf 13758931085)) (node (lf 139104933028053) (lf 882790193923571732) (lf 139104933028053) (lf 139104933028053)) (lf 3211625))) (node (node (node (lf 42334217805837) (lf 954852741401444376) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309031) (lf 8855148809891132719132) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215052822) (lf 1157559258746617938) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445872513900345000124) (lf 134150485868566) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1252047979033067543) (lf 819747502097350696) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058221) (lf 7600896323561772761134) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 8560181037701221892104) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 1107994367903711268) (lf 3408153) (lf 3408153))) (node (node (lf 103364630364300) (lf 927841589735833654) (lf 103364630364300) (lf 103364630364300)) (node (lf 7822338331541218279556) (lf 9372081008709192351820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574767) (lf 8781325797102559870990) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211591) (lf 137452242026566) (lf 3211591) (lf 3211591))) (node (node (lf 1342130966965354506) (lf 1135026963804553306) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 130855776862350) (lf 1157533965952270358) (lf 130855776862350) (lf 130855776862350)) (node (lf 1684412239320891446) (lf 311316) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3309941))) (node (node (node (lf 1171471) (lf 774708756574732316) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 7822194193255813709854) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 8559928836122088685576) (lf 8120901705) (lf 8120901705)) (node (lf 1056895) (lf 945840589646364698) (lf 1056895) (lf 1056895))) (node (node (lf 1253401) (lf 810742501865848876) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 9298239972726016966702) (lf 12819325111) (lf 12819325111)) (node (lf 17181671632) (lf 9224479997138087886856) (lf 17181671632) (lf 17181671632)) (node (lf 3473695) (lf 1108019656671526948) (lf 3473695) (lf 3473695))) (node (node (lf 105014032031887) (lf 1116994973108994106) (lf 105014032031887) (lf 105014032031887)) (node (lf 48933166964805) (lf 141302814277665) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317913600174) (lf 1107963581577871374) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3457359) (lf 137454926381166) (lf 3457359) (lf 3457359))) (node (node (lf 7449468943) (lf 6420169582758764707864) (lf 7449468943) (lf 7449468943)) (node (lf 1712329) (lf 107756703219745) (lf 1712329) (lf 1712329)) (node (lf 113643749955258445950943288) (lf 15570108436) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3219847)))) (node (node (node (node (lf 13221568645) (lf 100066497421366) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 6862945483724127797272) (lf 11879686313) (lf 11879686313)) (node (lf 51132995625029) (lf 141303619682342) (lf 51132995625029) (lf 51132995625029)) (node (lf 13946297033705294348346) (lf 9076491721079005593622) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 14026924169) (lf 783715955963707422) (lf 14026924169) (lf 14026924169)) (node (lf 1531963) (lf 9371729708147047514152) (lf 1531963) (lf 1531963)) (node (lf 137453652033690) (lf 9224047651573859532808) (lf 137453652033690) (lf 137453652033690)) (node (lf 3449251) (lf 134150754304026) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426366930954) (lf 981880387217866798) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564857) (lf 9372080996614564446262) (lf 1564857) (lf 1564857)) (node (lf 132506789159081) (lf 7748515293456293724172) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195179) (lf 16509747238) (lf 3195179) (lf 3195179))) (node (node (lf 22542605918217) (lf 1117004868713644108) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1157507577135939598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880275) (lf 9076870019049658892302) (lf 16577880275) (lf 16577880275)) (lf 3440993))) (node (node (node (lf 1138699) (lf 878297595049787416) (lf 1138699) (lf 1138699)) (node (lf 7852171301) (lf 7600896311467144855576) (lf 7852171301) (lf 7852171301)) (node (lf 134154714497220) (lf 17248698450) (lf 134154714497220) (lf 134154714497220)) (node (lf 14020102025499227619388) (lf 1107967979624382486) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 46732801155093) (lf 963859941058854942) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 8855364991469339918380) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 891787497707978760) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 135247849373732) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 963869287243235380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 16980517037) (lf 9224470992137856385036) (lf 16980517037) (lf 16980517037)) (node (lf 3408193) (lf 134153572876356) (lf 3408193) (lf 3408193))) (node (node (lf 3154485259) (lf 1135023665269669972) (lf 3154485259) (lf 3154485259)) (node (lf 61028197523471) (lf 107756703195156) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982863572) (lf 1098962979258581012) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3285391))) (node (node (node (lf 10537246859) (lf 981868287690825752) (lf 10537246859) (lf 10537246859)) (node (lf 7986405415) (lf 9371765730346996776988) (lf 7986405415) (lf 7986405415)) (node (lf 135804116066455) (lf 1157560359734657128) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186634616894) (lf 9076743922658138800150) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100615582834835) (lf 918826693899681832) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091053) (lf 9298059828740921819182) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 130851011411976) (lf 778333) (lf 778333)) (node (lf 3522841) (lf 15972810788) (lf 3522841) (lf 3522841))) (node (node (lf 120958896808076) (lf 1080963977066709046) (lf 120958896808076) (lf 120958896808076)) (node (lf 1630279) (lf 9372026969911710318676) (lf 1630279) (lf 1630279)) (node (lf 13503584177088541343790) (lf 9224065669270903930894) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3424585) (lf 9224480031222948347974) (lf 3424585) (lf 3424585))) (node (node (lf 4094009381) (lf 1135039058432458864) (lf 4094009381) (lf 4094009381)) (node (lf 7583965263) (lf 1157559254720086038) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672183) (lf 134148203528212) (lf 140204444672183) (lf 140204444672183)) (lf 3252619))) (node (node (node (lf 43433863667727) (lf 819744752848519196) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 6862972508620426952734) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 693629111150739464) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 10335076378) (lf 2105599) (lf 2105599))) (node (node (lf 84628054144109948558278664) (lf 954857689941966892) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12819292335) (lf 9372080992216517935150) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 76968230027276) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 13153894438) (lf 3195173) (lf 3195173))) (node (node (lf 104464276209806) (lf 927851485340483656) (lf 104464276209806) (lf 104464276209806)) (node (lf 57729259970569) (lf 9127862280) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323209264) (lf 8781532962685419290638) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3277139) (lf 9003056058540317540434) (lf 3277139) (lf 3277139))) (node (node (lf 131404458745999) (lf 7600761203478323494936) (lf 131404458745999) (lf 131404458745999)) (node (lf 1522263958689046594) (lf 115454224138273) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775554793) (lf 16778215444) (lf 136905775554793) (lf 136905775554793)) (lf 3391869))))) (node (node (node (node (node (lf 17314627594) (lf 3539325) (lf 17314627594) (lf 17314627594)) (node (lf 130854635823246) (lf 6420178589958019465240) (lf 130854635823246) (lf 130854635823246)) (node (lf 118211795902611) (lf 137447141048353) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315284664) (lf 1071984262045827092) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671480971) (lf 954852741669879836) (lf 10671480971) (lf 10671480971)) (node (lf 8120639513) (lf 7379508364282998194206) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844770185298) (lf 1044909887320129544) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3187075) (lf 7748515301152875118618) (lf 3187075) (lf 3187075))) (node (node (lf 12349284502) (lf 1144008874291871788) (lf 12349284502) (lf 12349284502)) (node (lf 17114325151) (lf 9372080995515052818484) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 82472767504396) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1107993268392067110) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 1080973872671359048) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 1157560353292206088) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194321) (lf 9076689875064563744782) (lf 16175194321) (lf 16175194321)) (node (lf 3424597) (lf 9224444021117626990696) (lf 3424597) (lf 3424597)))) (node (node (node (lf 145140367032329) (lf 702645109250031640) (lf 145140367032329) (lf 145140367032329)) (node (lf 1974449) (lf 7822194189957278826520) (lf 1974449) (lf 1974449)) (node (lf 64327135043605) (lf 13154394180) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067032763) (lf 945838390623109142) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14027202697) (lf 819744752982736926) (lf 14027202697) (lf 14027202697)) (node (lf 8254873627) (lf 8043681228427855724584) (lf 8254873627) (lf 8254873627)) (node (lf 6241820749) (lf 74769341120520) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 9224317877447106904090) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 1144009973803499566) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105533) (lf 9298086856935755857978) (lf 2105533) (lf 2105533)) (node (lf 136355079848104) (lf 9224263826554996965388) (lf 136355079848104) (lf 136355079848104)) (node (lf 3359023) (lf 1071984262045827110) (lf 3359023) (lf 3359023))) (node (node (lf 57727649128457) (lf 963883580894396494) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052440094493409292) (lf 9529729038) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727597867061) (lf 10066509844) (lf 68727597867061) (lf 68727597867061)) (lf 3162467))) (node (node (node (lf 122891) (lf 837753098071392280) (lf 122891) (lf 122891)) (node (lf 134153036562613) (lf 6198817663272125448220) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003847) (lf 17248977012) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245789) (lf 7748524306153106620438) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237015) (lf 1134996726899245086) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 7379517380278345973806) (lf 4094009373) (lf 4094009373)) (node (lf 9298154428528259072156) (lf 1125974681820905480) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326229) (lf 1044942872669356068) (lf 3326229) (lf 3326229))) (node (node (lf 85835946946058649289785356) (lf 1116991674574110772) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463588810818) (lf 9371909869724328706120) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 131957100478636) (lf 1107963581577723918) (lf 131957100478636) (lf 131957100478636)) (node (lf 3547567) (lf 9076870048736472842308) (lf 3547567) (lf 3547567))) (node (node (lf 3959808011) (lf 1117010366271782998) (lf 3959808011) (lf 3959808011)) (node (lf 114912858267791) (lf 134148203487252) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 294932) (lf 2023543) (lf 2023543)) (lf 3441009))) (node (node (node (lf 10537246853) (lf 1134996726496591896) (lf 10537246853) (lf 10537246853)) (node (lf 135802505322647) (lf 7379454321087469649950) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 1157562559697469558) (lf 5973401685) (lf 5973401685)) (node (lf 140204578824383) (lf 9003083047152732979222) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 100615985488019) (lf 1080956280485314600) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 9150539919346505515054) (lf 8523341883) (lf 8523341883)) (node (lf 729169) (lf 8781695088973470040072) (lf 729169) (lf 729169)) (node (lf 3391773) (lf 1108000964973576228) (lf 3391773) (lf 3391773))) (node (node (lf 86440483642843358226989070) (lf 1144021519950659638) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 118211393167559) (lf 9372026973210245202010) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735727) (lf 1071934784022020110) (lf 140203907735727) (lf 140203907735727)) (node (lf 3391821) (lf 137453047332946) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 1144050655733727352) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 891797393312587802) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371822262) (lf 13288128532) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 7526983234382605828120) (lf 7583703087) (lf 7583703087)) (node (lf 8929206034056162730178) (lf 1056806) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827377979499) (lf 1126030756914511892) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 13892837519) (lf 1116982328255512604) (lf 13892837519) (lf 13892837519)) (node (lf 16711622839) (lf 7527109338470707314718) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 675614713312362504) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 9076680874462378754074) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 837765199141748782) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056831) (lf 9371783759039157452854) (lf 1056831) (lf 1056831)) (node (lf 66527500509225) (lf 9224065668171392303116) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 1071965570347876390) (lf 3326247) (lf 3326247))) (node (node (lf 30239724216359) (lf 1135017068199903304) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 891789696731193356) (lf 128106595147913) (lf 128106595147913)) (node (lf 16174948529) (lf 130851414065166) (lf 16174948529) (lf 16174948529)) (node (lf 3211609) (lf 9224480056511715786868) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13490004101) (lf 878288798956634136) (lf 13490004101) (lf 13490004101)) (node (lf 20535787572) (lf 7379481339386699038744) (lf 20535787572) (lf 20535787572)) (node (lf 121510330785989) (lf 1157559257807093828) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372081034555501134042) (lf 1125982378402283542) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 114361021595784) (lf 900809546275553310) (lf 114361021595784) (lf 114361021595784)) (node (lf 137451705696443) (lf 9372026945722454507560) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241755165) (lf 945830694041714696) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 107756703236132) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 900818892459933748) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153025970829459632) (lf 9150566947541339553850) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 909419) (lf 134149814779916) (lf 909419) (lf 909419)) (node (lf 3277107) (lf 1108019656671526950) (lf 3277107) (lf 3277107))) (node (node (lf 101166882300040) (lf 1117005965339246659) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027432077) (lf 1157552657113350158) (lf 14027432077) (lf 14027432077)) (node (lf 1675405039931916340) (lf 1107967979624251412) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309923))) (node (node (node (lf 10403045515) (lf 918817891968114712) (lf 10403045515) (lf 10403045515)) (node (lf 134153036562613) (lf 7379409283991684235292) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426780905495) (lf 17249026170) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549853) (lf 115458787917846) (lf 16980549853) (lf 16980549853))) (node (node (lf 47832447049751) (lf 783718698635870248) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 8855256906177794457646) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 9076680864566774104072) (lf 6376087583) (lf 6376087583)) (node (lf 3293463) (lf 1044943972181000228) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186381) (lf 1144013269854871604) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853765) (lf 9298276015816687157320) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826572574827) (lf 7231799294908138962958) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293509) (lf 130855172161606) (lf 3293509) (lf 3293509))) (node (node (lf 1342104577880981514) (lf 1080983768276009050) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 114363102445710) (lf 141297310793750) (lf 114363102445710) (lf 114363102445710)) (node (lf 69826975031351) (lf 137447141048340) (lf 69826975031351) (lf 69826975031351)) (lf 3539313))) (node (node (node (lf 13758734477) (lf 711654507528044572) (lf 13758734477) (lf 13758734477)) (node (lf 135252279746710) (lf 6862963501421172195358) (lf 135252279746710) (lf 135252279746710)) (node (lf 5973385289) (lf 639585916427550728) (lf 5973385289) (lf 5973385289)) (node (lf 1153061709118554302) (lf 9224480004834669281302) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 963857191877664914) (lf 1134999476013858856) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243487) (lf 8855419035764380090414) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 9224443968341068857352) (lf 1810641) (lf 1810641)) (node (lf 3359007) (lf 1126027458379579428) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550765582) (lf 963872585778118714) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570228418) (lf 9372063014101892137072) (lf 117661570228418) (lf 117661570228418)) (node (lf 140203773255855) (lf 9529769998) (lf 140203773255855) (lf 140203773255855)) (node (lf 3359055) (lf 137454523727976) (lf 3359055) (lf 3359055))) (node (node (lf 3154436111) (lf 5829873772398985314328) (lf 3154436111) (lf 3154436111)) (node (lf 16174948557) (lf 1157562553523453978) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 1107994367903711252) (lf 2039929) (lf 2039929)) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 92369916026920) (lf 1597587) (lf 1597587)) (node (lf 11879702697) (lf 9150296712871999160344) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 141302814277670) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827243630683) (lf 693636808537489430) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 9597722761) (lf 756694358199435294) (lf 9597722761) (lf 9597722761)) (node (lf 12416524441) (lf 9372080983420424912926) (lf 12416524441) (lf 12416524441)) (node (lf 120960977617050) (lf 8559964864919107715080) (lf 120960977617050) (lf 120960977617050)) (node (lf 3326211) (lf 115459056353306) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 927848737299611694) (lf 50031738740763) (lf 50031738740763)) (node (lf 401441) (lf 9298140897932261146678) (lf 401441) (lf 401441)) (node (lf 1621361843598065704) (lf 9395552268) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506473) (lf 15570108454) (lf 3506473) (lf 3506473))) (node (node (lf 1384489) (lf 954875282128011340) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 1157559254048997388) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846332147) (lf 8781695092272004923406) (lf 16846332147) (lf 16846332147)) (lf 3318163))) (node (node (node (lf 13490266249) (lf 878296495538143256) (lf 13490266249) (lf 13490266249)) (node (lf 4094074917) (lf 9371765728147973521432) (lf 4094074917) (lf 4094074917)) (node (lf 1098999269653364932) (lf 13288611910) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372076526007534436538) (lf 1044917583901671446) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 115459056910483) (lf 927831144039825438) (lf 115459056910483) (lf 115459056910483)) (node (lf 137451705688218) (lf 9371729710346070769708) (lf 137451705688218) (lf 137451705688218)) (node (lf 16980353243) (lf 1107960283042971656) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 127550328455204) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868939) (lf 927840490224205876) (lf 120409073868939) (lf 120409073868939)) (node (lf 680003) (lf 9298276008120105762874) (lf 680003) (lf 680003)) (node (lf 16846282987) (lf 9076842996352382992396) (lf 16846282987) (lf 16846282987)) (node (lf 3359031) (lf 115461874925636) (lf 3359031) (lf 3359031))) (node (node (lf 1044936280432255112) (lf 981901277938794580) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14832738445) (lf 141297310679060) (lf 14832738445) (lf 14832738445)) (node (lf 139104933028021) (lf 10334978068) (lf 139104933028021) (lf 139104933028021)) (lf 3309929))) (node (node (node (lf 1206988891270258698) (lf 954846689523949592) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4228309015) (lf 9150296715071022415900) (lf 4228309015) (lf 4228309015)) (node (lf 135804116164807) (lf 1157560358258262098) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 135249997512726) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044239291973655) (lf 837761900606865448) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685058205) (lf 8043618181331607306286) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 9224263824355973709832) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 1126008766681628708) (lf 3424537) (lf 3424537))) (node (node (lf 120956816408716) (lf 954863187500105782) (lf 120956816408716) (lf 120956816408716)) (node (lf 918844288368394372) (lf 9298140911126400680014) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129856700463) (lf 9076473702282449567758) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260743) (lf 8781695123058330501190) (lf 3260743) (lf 3260743))) (node (node (lf 1342130966965370890) (lf 1144034163059310682) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1712209) (lf 1157540563022135318) (lf 1712209) (lf 1712209)) (node (lf 1684415537855774774) (lf 115454224154644) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3342709))) (node (node (node (lf 25840603750411) (lf 783715955829489692) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655861) (lf 7895981169550786134046) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 8781289765007005958152) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 1098962979258662938) (lf 1056893) (lf 1056893))) (node (node (lf 13745439023113) (lf 819749701120606252) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 9372026949020989390894) (lf 12819325103) (lf 12819325103)) (node (lf 876611) (lf 7231763265011608305676) (lf 876611) (lf 876611)) (node (lf 3490079) (lf 1126034055449444388) (lf 3490079) (lf 3490079))) (node (node (lf 105014031999119) (lf 1116994970222878778) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259987013) (lf 74769206878216) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144046262788145326) (lf 1125977980355788814) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3490127) (lf 135256305746036) (lf 3490127) (lf 3490127))) (node (node (lf 61026049777679) (lf 6641530511643681980440) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974481) (lf 108856349065249) (lf 1974481) (lf 1974481)) (node (lf 113643749955258445950812216) (lf 15972810772) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3244411)))) (node (node (node (node (lf 13221601413) (lf 102265520676922) (lf 13221601413) (lf 13221601413)) (node (lf 1450157) (lf 6641602569237720039448) (lf 1450157) (lf 1450157)) (node (lf 64327135158341) (lf 141303753916454) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140467) (lf 9224065673668950442006) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14027202703) (lf 783713201077731358) (lf 14027202703) (lf 14027202703)) (node (lf 516155) (lf 9371765736944066543656) (lf 516155) (lf 516155)) (node (lf 1810525) (lf 7305604282303086018568) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 135250265948186) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 1080959579020197934) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564849) (lf 8043681238323460374586) (lf 1564849) (lf 1564849)) (node (lf 136904835670185) (lf 9002893890470824935436) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244331) (lf 16778215462) (lf 3244331) (lf 3244331))) (node (node (lf 57727112241189) (lf 1117004865827602499) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747592) (lf 78073982910478) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846315731) (lf 9224443971639603740686) (lf 16846315731) (lf 16846315731)) (lf 3473761))) (node (node (node (lf 1006739467) (lf 810737553325326360) (lf 1006739467) (lf 1006739467)) (node (lf 7852171285) (lf 7822257240352062128152) (lf 7852171285) (lf 7852171285)) (node (lf 134155184283844) (lf 17248878696) (lf 134155184283844) (lf 134155184283844)) (node (lf 114852675792889672658288700) (lf 7305793441184017317910) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46732801187861) (lf 981874339568369694) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 9371873825534146887724) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 9127116808) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 137447141064740) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539877081226) (lf 963869282075697204) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 9371873840927309676616) (lf 1613893) (lf 1613893)) (node (lf 16174915757) (lf 675618010907705358) (lf 16174915757) (lf 16174915757)) (node (lf 3440961) (lf 135253084520516) (lf 3440961) (lf 3440961))) (node (node (lf 7181033517) (lf 1144030864524427348) (lf 7181033517) (lf 7181033517)) (node (lf 12322848423588720590862) (lf 270356) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135043461982863540) (lf 1125984577425457172) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3309935))) (node (node (node (lf 11610988683) (lf 1080953530968047640) (lf 11610988683) (lf 11610988683)) (node (lf 7986405399) (lf 9372026939125384740892) (lf 7986405399) (lf 7986405399)) (node (lf 135254360342726) (lf 1157562558757945448) (lf 135254360342726) (lf 135254360342726)) (node (lf 115457138711704186097745982) (lf 9224317875248083648534) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 118207768879251) (lf 927833893154439208) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091037) (lf 9371846805035894243374) (lf 16980091037) (lf 16980091037)) (node (lf 778321) (lf 134149546344456) (lf 778321) (lf 778321)) (node (lf 3195163) (lf 16375513124) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 1116992774085738550) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 9372081013107238862932) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538449985582) (lf 78067876003854) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457353) (lf 127557442535506) (lf 3457353) (lf 3457353))) (node (node (lf 3020201997) (lf 1144046257687216240) (lf 3020201997) (lf 3020201997)) (node (lf 5436448841) (lf 1107967979624341526) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 135247849373716) (lf 136905775308983) (lf 136905775308983)) (lf 3277175))) (node (node (node (lf 1215997190170861578) (lf 837759151358033948) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 3825639449) (lf 7379481342685233922078) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278171) (lf 74769206771720) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105597) (lf 1098962979258679322) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107210772) (lf 963864889196724268) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 9371765743541136310324) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 891789696731086860) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 945863679390810150) (lf 3227941) (lf 3227941))) (node (node (lf 104464276177038) (lf 954873083104755784) (lf 104464276177038) (lf 104464276177038)) (node (lf 99135754527527676485877828) (lf 17248092168) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13577380161132323012656) (lf 9076680867865308987406) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3293523) (lf 9224416987425234813010) (lf 3293523) (lf 3293523))) (node (node (lf 104465417232526) (lf 7895909108658213191704) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157712302146) (lf 141302814277668) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905775554745) (lf 1071972167417741332) (lf 136905775554745) (lf 136905775554745)) (lf 3416479))))) (node (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 6641539518842936737816) (lf 1450033) (lf 1450033)) (node (lf 133604958691475) (lf 141300398063654) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058410315186360) (lf 1099005860212703252) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222795) (lf 963859940924637212) (lf 11745222795) (lf 11745222795)) (node (lf 12416639157) (lf 7600869293167915466782) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287955625000986) (lf 1098953083653881864) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 8560172040397571784730) (lf 3195139) (lf 3195139))) (node (node (lf 101165338640520) (lf 810743601377476654) (lf 101165338640520) (lf 101165338640520)) (node (lf 516157) (lf 8043618185729653817398) (lf 516157) (lf 516157)) (node (lf 66528037642313) (lf 8559964867118130970636) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 13288128550) (lf 3211559) (lf 3211559))) (node (node (lf 160531650773029) (lf 1080973869248479299) (lf 160531650773029) (lf 160531650773029)) (node (lf 110514274869385) (lf 639588115115261964) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192074449) (lf 9224263827654508593166) (lf 132507192074449) (lf 132507192074449)) (node (lf 3359063) (lf 9224480049914646020200) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188989886728962057) (lf 878287699444989976) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3959873589) (lf 7895981166252251250712) (lf 3959873589) (lf 3959873589)) (node (lf 102762089264516544363790356) (lf 17248583748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204578791643) (lf 1044917583901655062) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 114358739894408) (lf 837759151492251678) (lf 114358739894408) (lf 114358739894408)) (node (lf 138001394393243) (lf 9371846801737359360040) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369941) (lf 882780298319003656) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9224416956638909235226) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 819754099167117364) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 9371873833230728282170) (lf 1515697) (lf 1515697)) (node (lf 1117024664621220008) (lf 115458116829196) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162419) (lf 1108013059601661990) (lf 3162419) (lf 3162419))) (node (node (lf 89464347826477860678582280) (lf 981897979403911246) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1495245659191222284) (lf 9530515470) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 66528305913909) (lf 945838390622994452) (lf 66528305913909) (lf 66528305913909)) (lf 3195235))) (node (node (node (lf 221195) (lf 878304192119652376) (lf 221195) (lf 221195)) (node (lf 134153036562613) (lf 6346391615862070296604) (lf 134153036562613) (lf 134153036562613)) (node (lf 47834326425623) (lf 17248993398) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245757) (lf 8560181045397803286550) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 30238650343447) (lf 1144003926154002462) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 7600878309163263246382) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 107761266884616) (lf 6376087639) (lf 6376087639)) (node (lf 3162391) (lf 1098986069003108388) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736280084) (lf 1116991671687995444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463857246274) (lf 9298140907827865796680) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 138554170245292) (lf 5682272792713718054926) (lf 138554170245292) (lf 138554170245292)) (node (lf 3178821) (lf 9224444001326417690692) (lf 3178821) (lf 3178821))) (node (node (lf 7181131823) (lf 1117010363385823299) (lf 7181131823) (lf 7181131823)) (node (lf 131405666967695) (lf 134149076582420) (lf 131405666967695) (lf 131405666967695)) (node (lf 69827109511255) (lf 115454224138260) (lf 69827109511255) (lf 69827109511255)) (lf 3457393))) (node (node (node (lf 11610988677) (lf 1144003925751349272) (lf 11610988677) (lf 11610988677)) (node (lf 104465954168982) (lf 7600815249972386922526) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973401673) (lf 76974940848136) (lf 5973401673) (lf 5973401673)) (node (lf 140204310388927) (lf 9076870023447705403414) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118208171532435) (lf 1080956277062393896) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 9371900848231422787630) (lf 4228309039) (lf 4228309039)) (node (lf 729121) (lf 9076842994153359736840) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 1126015363751493668) (lf 3440925) (lf 3440925))) (node (node (lf 86441664234464075638292494) (lf 900822190994817082) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 963883583378350274) (lf 9298276025712291807322) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132507191861423) (lf 1107963581577854990) (lf 132507191861423) (lf 132507191861423)) (node (lf 3440973) (lf 130857453863016) (lf 3440973) (lf 3440973))) (node (node (lf 3288719399) (lf 1144050653250650179) (lf 3288719399) (lf 3288719399)) (node (lf 16174948559) (lf 10335035418) (lf 16174948559) (lf 16174948559)) (node (lf 1117028513516011702) (lf 1044943972181000212) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 3288703017) (lf 7822131139562495524888) (lf 3288703017) (lf 3288703017)) (node (lf 8043744303020015894674) (lf 2105382) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827377979483) (lf 1126034055449444372) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 13892968591) (lf 1134996726765027356) (lf 13892968591) (lf 13892968591)) (node (lf 12416622761) (lf 7822257243650597011486) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139035) (lf 675614713446580232) (lf 138003542139035) (lf 138003542139035)) (node (lf 3285391) (lf 9224254827052323602458) (lf 3285391) (lf 3285391))) (node (node (lf 50029859676187) (lf 900815593925050414) (lf 50029859676187) (lf 50029859676187)) (node (lf 499745) (lf 9371846809433940754486) (lf 499745) (lf 499745)) (node (lf 1621361844068098120) (lf 9395535884) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375401) (lf 1107994367903711270) (lf 3375401) (lf 3375401))) (node (node (lf 161631296618535) (lf 1144024267454660680) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035269) (lf 17248124940) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789224625) (lf 134149948997646) (lf 132506789224625) (lf 132506789224625)) (lf 3359067))) (node (node (node (lf 110511187370117) (lf 756694357796782104) (lf 110511187370117) (lf 110511187370117)) (node (lf 20535787574) (lf 7527055291976643887128) (lf 20535787574) (lf 20535787574)) (node (lf 134705007206611) (lf 1157560357318737988) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372081034555501134010) (lf 891795194289373206) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10403111059) (lf 900827138461597726) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261210) (lf 9372080988917983051816) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369885) (lf 1044909887320260616) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 108856349081636) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776331) (lf 900818886352986164) (lf 102815008776331) (lf 102815008776331)) (node (lf 1597507) (lf 9371927876426256826426) (lf 1597507) (lf 1597507)) (node (lf 1007723) (lf 135249326424076) (lf 1007723) (lf 1007723)) (node (lf 3309875) (lf 108864805060676) (lf 3309875) (lf 3309875))) (node (node (lf 127555698294953) (lf 1135020366734786638) (lf 127555698294953) (lf 127555698294953)) (node (lf 14832738501) (lf 1071934784021995534) (lf 14832738501) (lf 14832738501)) (node (lf 1675407238955171892) (lf 1125982378402168852) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3342691))) (node (node (node (lf 1155085) (lf 927831143637172248) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7600770212876601507868) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1157552661676752978) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664395965) (lf 127553416003606) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1252030385236410391) (lf 810740302842593320) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 9150404811357684154414) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 9224254817156718952456) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 1071965570347876388) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230797) (lf 837769597188259894) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289221) (lf 9372062992111659581512) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 7305586271203111387150) (lf 62129856929871) (lf 62129856929871)) (node (lf 3342661) (lf 134153707094086) (lf 3342661) (lf 3342661))) (node (node (lf 1342130966965370924) (lf 1117012565295038554) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 130855844044942) (lf 141297310810134) (lf 130855844044942) (lf 130855844044942)) (node (lf 1684415537923154006) (lf 107756703236116) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3178869))) (node (node (node (lf 112711552966797) (lf 878288799225069596) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287310998) (lf 7379472335485979164702) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901717) (lf 7231763262812585050120) (lf 8120901717) (lf 8120901717)) (node (lf 1153061708850118846) (lf 882790193923653658) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 963870386017198226) (lf 1144006675268616232) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341871) (lf 9150566940944269787182) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 9076897037348888281096) (lf 2105565) (lf 2105565)) (node (lf 3408159) (lf 1108016358136594468) (lf 3408159) (lf 3408159))) (node (node (lf 87421577519247) (lf 981886984287633466) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 9372081028500401651824) (lf 1646665) (lf 1646665)) (node (lf 1144046262788374734) (lf 1044913185855160334) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3408207) (lf 134156391448686) (lf 3408207) (lf 3408207))) (node (node (lf 7449468967) (lf 6198808653873847435288) (lf 7449468967) (lf 7449468967)) (node (lf 1712333) (lf 2550431777) (lf 1712333) (lf 1712333)) (node (lf 66528440393833) (lf 1126008766681628692) (lf 66528440393833) (lf 66528440393833)) (lf 3539321)))) (node (node (node (node (lf 873787397950750852) (lf 94568939282476) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1450159) (lf 9297870665461944008728) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 130849265991713) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 84672461881366) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14026924173) (lf 774708756708950046) (lf 14026924173) (lf 14026924173)) (node (lf 16711622825) (lf 8043564134837543878696) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820241050) (lf 8781325793804024987656) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 127553684439066) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707979) (lf 954858784151855150) (lf 50031738707979) (lf 50031738707979)) (node (lf 96718788214909369626001440) (lf 9372026953419035902006) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136905372803273) (lf 1098955282677284876) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522857) (lf 15972810790) (lf 3522857) (lf 3522857))) (node (node (lf 26940786663461) (lf 963882481382768716) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 141296773791758) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662547) (lf 9076842997451894620174) (lf 16443662547) (lf 16443662547)) (lf 3375457))) (node (node (node (lf 110512261243017) (lf 783715955561054232) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094074901) (lf 7379535382582227583000) (lf 4094074901) (lf 4094074901)) (node (lf 120960574963908) (lf 17248600134) (lf 120960574963908) (lf 120960574963908)) (node (lf 2072701) (lf 1071939182068547606) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 954852741804097566) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 6862999537914772619308) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 1125974681820889096) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 130849265991716) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 954862087988478004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1614019) (lf 9372062984415078187066) (lf 1614019) (lf 1614019)) (node (lf 16175161549) (lf 9003083041655174840332) (lf 16175161549) (lf 16175161549)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935))) (node (node (lf 1044936280432255112) (lf 1117009266760155220) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 990906280989720716) (lf 2416189460) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905641074869) (lf 945840589646282772) (lf 136905641074869) (lf 136905641074869)) (lf 3342697))) (node (node (node (lf 1207006483456303114) (lf 963859940656201752) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 7986470967) (lf 9371657643955939688476) (lf 7986470967) (lf 7986470967)) (node (lf 118211661586583) (lf 1157562557281550418) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243729007) (lf 137449020801046) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1252047979033116695) (lf 900812295390167080) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 7600959373956556062766) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 115457848393736) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 14093533220) (lf 3473689) (lf 3473689))) (node (node (lf 120958896808090) (lf 963870386754863158) (lf 120958896808090) (lf 120958896808090)) (node (lf 954873085387358340) (lf 9371927887421373104206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438094895) (lf 84671925010446) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293511) (lf 9076843028238220197958) (lf 3293511) (lf 3293511))) (node (node (lf 1417261) (lf 1117024659922944112) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 1157552657650221078) (lf 5436465229) (lf 5436465229)) (node (lf 136905775538359) (lf 127550328455188) (lf 136905775538359) (lf 136905775538359)) (lf 3162487))) (node (node (node (lf 43432789794827) (lf 783712101566103580) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655833) (lf 8043555122140730982430) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 9224011622776840503304) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 1125984577425539098) (lf 1056889) (lf 1056889))) (node (node (lf 31337759301653) (lf 837764099630121004) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 9298276001523035996206) (lf 12819325087) (lf 12819325087)) (node (lf 23757406274) (lf 78074720927756) (lf 23757406274) (lf 23757406274)) (node (lf 3522847) (lf 1126035154961088548) (lf 3522847) (lf 3522847))) (node (node (lf 87421510402190) (lf 1135009371618508858) (lf 87421510402190) (lf 87421510402190)) (node (lf 40136939708425) (lf 74769341095944) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696787118) (lf 7305793436785970806798) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3162451) (lf 137455329034356) (lf 3162451) (lf 3162451))) (node (node (lf 91277957943850287122137102) (lf 6862891440528599253016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 141300532297764) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 16375513108) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3277179)))) (node (node (node (node (lf 1122313) (lf 117658683621443) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 7379472332187444281368) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 141304022384678) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140459) (lf 82465922514966) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 11879424137) (lf 878297595452440606) (lf 11879424137) (lf 11879424137)) (node (lf 483355) (lf 8043618178033072422952) (lf 483355) (lf 483355)) (node (lf 6241869901) (lf 84671522357256) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 137449289236506) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769739) (lf 1116988376039227438) (lf 87421711769739) (lf 87421711769739)) (node (lf 2105535) (lf 9298059835337991585850) (lf 2105535) (lf 2105535)) (node (lf 136355549880520) (lf 108861046964236) (lf 136355549880520) (lf 136355549880520)) (node (lf 3260715) (lf 1098993765584617510) (lf 3260715) (lf 3260715))) (node (node (lf 57727112241161) (lf 1135019267223158860) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249731208) (lf 141296773922830) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1126035163149394130) (lf 693636807732150292) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3490145))) (node (node (node (lf 1812045835) (lf 810731500307120152) (lf 1812045835) (lf 1812045835)) (node (lf 64324987297813) (lf 7896044216647034552344) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 15972810785) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 107762206408726) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1243039678521868309) (lf 1080953531370700830) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1044909887320277000) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 891820483057057828) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 981883685752750132) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9150539933640156676168) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980222125) (lf 891790796242714638) (lf 16980222125) (lf 16980222125)) (node (lf 3473729) (lf 137452107808836) (lf 3473729) (lf 3473729))) (node (node (lf 3959791627) (lf 1144030862041055299) (lf 3959791627) (lf 3959791627)) (node (lf 12322920488879407095822) (lf 2105364) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1117027414004367540) (lf 2550431764) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3342703))) (node (node (node (lf 13758472331) (lf 1080947480969371672) (lf 13758472331) (lf 13758472331)) (node (lf 65424633159703) (lf 9372080982320913285148) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211594469526) (lf 1157559260625666158) (lf 118211594469526) (lf 118211594469526)) (node (lf 115457138711701987074490430) (lf 8781695096670051434518) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100615985504407) (lf 954855490918711336) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 8043708253324154880046) (lf 1564735) (lf 1564735)) (node (lf 778273) (lf 135249057988616) (lf 778273) (lf 778273)) (node (lf 3277083) (lf 16509747236) (lf 3277083) (lf 3277083))) (node (node (lf 17044242358287) (lf 1135007172595253302) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468216364308684866) (lf 9372026971011221946454) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 140203907735787) (lf 882783596853886990) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490121) (lf 130855977467986) (lf 3490121) (lf 3490121))) (node (node (lf 11879686285) (lf 1144046259834699888) (lf 11879686285) (lf 11879686285)) (node (lf 7583965261) (lf 1107967980363235350) (lf 7583965261) (lf 7583965261)) (node (lf 135805995245751) (lf 137447141064724) (lf 135805995245751) (lf 135805995245751)) (lf 3309943))) (node (node (node (lf 1216014782356905994) (lf 900809546141335580) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 8120639541) (lf 7527055295275178770462) (lf 8120639541) (lf 8120639541)) (node (lf 67626341195859) (lf 74769340989448) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105593) (lf 1107970178647638042) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210760) (lf 981879287706239020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 7822257255745224917044) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 9395404812) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1044942872669356070) (lf 3260709) (lf 3260709))) (node (node (lf 270367) (lf 963880282359513160) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 1044909887320236040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 111225898279995991730552880) (lf 9224254820455253835790) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342675) (lf 9224444009022999085138) (lf 3342675) (lf 3342675))) (node (node (lf 130854635831471) (lf 8855139800492854706200) (lf 130854635831471) (lf 130854635831471)) (node (lf 1522266157846519874) (lf 134148203511841) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905775456441) (lf 1098993765584617492) (lf 136905775456441) (lf 136905775456441)) (lf 3441021))))) (node (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 3288719405) (lf 6862900447727854010392) (lf 3288719405) (lf 3288719405)) (node (lf 133605361377491) (lf 108856349081633) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410180968632) (lf 1126027458379579412) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706443) (lf 981874339434151964) (lf 13892706443) (lf 13892706443)) (node (lf 12416639145) (lf 7896017198347805163550) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844770185242) (lf 1107960283042840584) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3219847) (lf 8781532969282489057306) (lf 3219847) (lf 3219847))) (node (node (lf 12349284488) (lf 810743594935025710) (lf 12349284488) (lf 12349284488)) (node (lf 516145) (lf 9150422830154240180278) (lf 516145) (lf 516145)) (node (lf 66528037642281) (lf 84671790792716) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 945864778902454310) (lf 3260711) (lf 3260711))) (node (node (lf 160532187643941) (lf 1117002669690388552) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035271) (lf 76968230133772) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145169) (lf 115458251046926) (lf 16175145169) (lf 16175145169)) (node (lf 3424599) (lf 9224471046013926146158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10268778629) (lf 734173610880778264) (lf 10268778629) (lf 10268778629)) (node (lf 168229171806260) (lf 9150359763266782461976) (lf 168229171806260) (lf 168229171806260)) (node (lf 102762974726248130400632852) (lf 945863679390810145) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578660539) (lf 1071939182068531222) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 114361021612172) (lf 837756396606275614) (lf 114361021612172) (lf 114361021612172)) (node (lf 138001528610971) (lf 9298140890235679752232) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820701) (lf 891787497707962376) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 9224470999834437779482) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558603) (lf 819754092724666420) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105529) (lf 8043735281518988918842) (lf 2105529) (lf 2105529)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227)) (node (lf 3195187) (lf 1108016358136594470) (lf 3195187) (lf 3195187))) (node (node (lf 89464347826477860678565896) (lf 1080977171206242382) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432133) (lf 17248141326) (lf 14027432133) (lf 14027432133)) (node (lf 68727329169461) (lf 1071939182068416532) (lf 68727329169461) (lf 68727329169461)) (lf 3228003))) (node (node (node (lf 9597722763) (lf 900809545872900120) (lf 9597722763) (lf 9597722763)) (node (lf 16376070325) (lf 6420178592157042720796) (lf 16376070325) (lf 16376070325)) (node (lf 65426781003799) (lf 16778215457) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599005) (lf 9076689879462610255894) (lf 16980599005) (lf 16980599005))) (node (node (lf 47830836387863) (lf 774711505823563816) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 7822239238048180518958) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 8560172030501967134728) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 13288128548) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280076) (lf 1135006073083625524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 9371927884122838220872) (lf 117111747322053) (lf 117111747322053)) (node (lf 138554572898476) (lf 675618011847245838) (lf 138554572898476) (lf 138554572898476)) (node (lf 3195205) (lf 115462009143366) (lf 3195205) (lf 3195205))) (node (node (lf 7181033483) (lf 1135024764781297750) (lf 7181033483) (lf 7181033483)) (node (lf 131405532684431) (lf 141303619682324) (lf 131405532684431) (lf 131405532684431)) (node (lf 69827109511223) (lf 127550328438804) (lf 69827109511223) (lf 69827109511223)) (lf 3482023))) (node (node (node (lf 11611119757) (lf 1143997876692082712) (lf 11611119757) (lf 11611119757)) (node (lf 135252682408119) (lf 7895963155152276619294) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901719) (lf 9224002615577585745928) (lf 8120901719) (lf 8120901719)) (node (lf 1153061709118619886) (lf 9224443976037650251798) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 118209782210711) (lf 1116985077504344104) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 9150548926545760272430) (lf 4228309023) (lf 4228309023)) (node (lf 663585) (lf 9224416946743304585224) (lf 663585) (lf 663585)) (node (lf 3473693) (lf 1071984262045827108) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798358) (lf 927843788759089210) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113263121064130) (lf 9372063002007264231514) (lf 113263121064130) (lf 113263121064130)) (node (lf 140203773485263) (lf 882783596853903374) (lf 140203773485263) (lf 140203773485263)) (node (lf 3457357) (lf 134155988795496) (lf 3457357) (lf 3457357))) (node (node (lf 3288719375) (lf 1144052854756982908) (lf 3288719375) (lf 3288719375)) (node (lf 1712335) (lf 17248239642) (lf 1712335) (lf 1712335)) (node (lf 1144050661371592886) (lf 1071965570347876372) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 8043492068447412797464) (lf 7583703081) (lf 7583703081)) (node (lf 8929188018558074372242) (lf 141301337702438) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827377979451) (lf 1126035154961088532) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113810124955787) (lf 1144003926019784732) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622745) (lf 9150422816960100646942) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855771) (lf 7305586267904576503816) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 108861986488346) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442059) (lf 918829992434565166) (lf 50029725442059) (lf 50029725442059)) (node (lf 466993) (lf 8855392018564662329398) (lf 466993) (lf 466993)) (node (lf 1621361844068098088) (lf 1098955282677268492) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424553) (lf 1126008766681628710) (lf 3424553) (lf 3424553))) (node (node (lf 161631833489447) (lf 1144024264971190339) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455598217) (lf 1044912086343491596) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445818464106941382832) (lf 135249460641806) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3391835))) (node (node (node (lf 11342651529) (lf 756688304778575896) (lf 11342651529) (lf 11342651529)) (node (lf 1482805) (lf 7822203197156533583896) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 1157562556342026308) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034554964132026) (lf 10066640918) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14161207443) (lf 918823944785068062) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065261210) (lf 7600842279266732589100) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853205) (lf 1071931485487136776) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 311332) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 918833290969448500) (lf 120409073901723) (lf 120409073901723)) (node (lf 565315) (lf 9298239979323086733370) (lf 565315) (lf 565315)) (node (lf 1958123) (lf 137448349712396) (lf 1958123) (lf 1958123)) (node (lf 3326259) (lf 8560181070686570725444) (lf 3326259) (lf 3326259))) (node (node (lf 127555161366664) (lf 1144027565989544014) (lf 127555161366664) (lf 127555161366664)) (node (lf 121509793800333) (lf 1071934785297694734) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664576213) (lf 84664945688596) (lf 139104664576213) (lf 139104664576213)) (lf 3178857))) (node (node (node (lf 42334217674763) (lf 927825091357073432) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825655847) (lf 7895918118056491204636) (lf 3825655847) (lf 3825655847)) (node (lf 103367511432038939215151126) (lf 1098993765584617505) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980353213) (lf 130851950936086) (lf 16980353213) (lf 16980353213))) (node (node (lf 1252047977422454807) (lf 810740296400142376) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 9297978763947629002798) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 108860778528776) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 1098987168514752548) (lf 3375385) (lf 3375385))) (node (node (lf 121508719730843) (lf 900819991971561526) (lf 121508719730843) (lf 121508719730843)) (node (lf 954875284611965122) (lf 9372081006510169096264) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 69826572574799) (lf 82472901722126) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162439) (lf 135253218738246) (lf 3162439) (lf 3162439))) (node (node (lf 1342130966160048138) (lf 1117012562409111619) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1071971074416623758) (lf 891795194289332246) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1684415537923153974) (lf 108856349081620) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3277173))) (node (node (node (lf 7527046286980775231620) (lf 756694358065217564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135252682399894) (lf 7527046288075924013086) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973385241) (lf 78074452492296) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 10335059994) (lf 2105473) (lf 2105473))) (node (node (lf 963870386419851410) (lf 783720904101576748) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 9298140893534214635566) (lf 8523341855) (lf 8523341855)) (node (lf 2105553) (lf 9224470989938833129480) (lf 2105553) (lf 2105553)) (node (lf 3440927) (lf 1126030756914511908) (lf 3440927) (lf 3440927))) (node (node (lf 105014032031895) (lf 1080966176089964602) (lf 105014032031895) (lf 105014032031895)) (node (lf 44535120453701) (lf 9372081032898448162936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262788374702) (lf 1071934784022036494) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3440975) (lf 135255903092846) (lf 3440975) (lf 3440975))) (node (node (lf 7449600047) (lf 6346382606463792283672) (lf 7449600047) (lf 7449600047)) (node (lf 16174948553) (lf 17247289380) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393817) (lf 14093533204) (lf 66528440393817) (lf 66528440393817)) (lf 3187075)))) (node (node (node (node (lf 9463472261) (lf 98966985793588) (lf 9463472261) (lf 9463472261)) (node (lf 16174686383) (lf 6346436649659320827928) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 141303216980006) (lf 48933972369477) (lf 48933972369477)) (node (lf 13946306041455445884986) (lf 8781343815899115896854) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 11879440521) (lf 878296495940796446) (lf 11879440521) (lf 11879440521)) (node (lf 16711622809) (lf 9297942731852075089960) (lf 16711622809) (lf 16711622809)) (node (lf 137453719216282) (lf 9076473698983914684424) (lf 137453719216282) (lf 137453719216282)) (node (lf 3416479) (lf 130852219371546) (lf 3416479) (lf 3416479))) (node (node (lf 10404224882845128286218) (lf 963865988708352046) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564861) (lf 9372062982216054931510) (lf 1564861) (lf 1564861)) (node (lf 136905372803241) (lf 107761535320076) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 16375513126) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174565) (lf 981896879892283468) (lf 31338833174565) (lf 31338833174565)) (node (lf 936859236700815496) (lf 675618011645919246) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846348531) (lf 9224416950041839468558) (lf 16846348531) (lf 16846348531)) (lf 3408225))) (node (node (node (lf 900812294652502148) (lf 783709902542848024) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3557072917) (lf 7527109335172172431384) (lf 3557072917) (lf 3557072917)) (node (lf 134155184283858) (lf 1157552660871446598) (lf 134155184283858) (lf 134155184283858)) (node (lf 14020102025499227619420) (lf 1098960780235423766) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 9371765739143089799212) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 882780298319020040) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 134148203528228) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 954870335466537012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630403) (lf 9372080998813587701818) (lf 1630403) (lf 1630403)) (node (lf 15772262573) (lf 9224443970540092112908) (lf 15772262573) (lf 15772262573)) (node (lf 3375425) (lf 130855037943876) (lf 3375425) (lf 3375425))) (node (node (lf 3959808045) (lf 1117009263874179139) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 17247272980) (lf 1695823) (lf 1695823)) (node (lf 139104664330421) (lf 1071941381091704852) (lf 139104664330421) (lf 139104664330421)) (lf 3211631))) (node (node (node (lf 9887797121271134789642) (lf 981874339165716504) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3691307031) (lf 9371756723147742019612) (lf 3691307031) (lf 3691307031)) (node (lf 135804116164759) (lf 1157559260223012968) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634747966) (lf 9002956946363166375958) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421443301523) (lf 900812289283219496) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 8855337970971087274030) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 127552476479496) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 15570108452) (lf 3490073) (lf 3490073))) (node (node (lf 990895282651873420) (lf 981884785264377910) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954875284410613892) (lf 9372081009808703979598) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503521126143666798638) (lf 8559982882616152113166) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3342663) (lf 9224416980828165046342) (lf 3342663) (lf 3342663))) (node (node (lf 3288703013) (lf 1117024657037197379) (lf 3288703013) (lf 3288703013)) (node (lf 5436465225) (lf 1157555956185153558) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 130849265991700) (lf 140204444672215) (lf 140204444672215)) (lf 3211639))) (node (node (node (lf 43433863536651) (lf 810737553593761820) (lf 43433863536651) (lf 43433863536651)) (node (lf 8120639543) (lf 6641611579735509680158) (lf 8120639543) (lf 8120639543)) (node (lf 103972048106303450790821912) (lf 675614712372822024) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1056881) (lf 882790193923670042) (lf 1056881) (lf 1056881))) (node (node (lf 48929945329673) (lf 927836092177694764) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325179) (lf 9372062977818008420398) (lf 17114325179) (lf 17114325179)) (node (lf 1990891) (lf 8559928838321111941132) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 891820483057057830) (lf 3178789) (lf 3178789))) (node (node (lf 104464276209814) (lf 1144016570873266234) (lf 104464276209814) (lf 104464276209814)) (node (lf 57729259986953) (lf 9127075848) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 107761669537806) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 137455463252086) (lf 3195219) (lf 3195219))) (node (node (lf 131403519221903) (lf 7379400274593406222360) (lf 131403519221903) (lf 131403519221903)) (node (lf 50033618231379) (lf 2105380) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955257345633878072) (lf 16509747220) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3375485)))) (node (node (node (node (lf 40134926082057) (lf 139648916504643) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450153) (lf 7527046284777389129752) (lf 1450153) (lf 1450153)) (node (lf 64327135158293) (lf 1157533969039278148) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140443) (lf 891795194289356822) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14026907785) (lf 810737553727979550) (lf 14026907785) (lf 14026907785)) (node (lf 1007675) (lf 9297996775047603634216) (lf 1007675) (lf 1007675)) (node (lf 8389369947) (lf 8559982879317617229832) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 9002956948562189631514) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 1116988373153112110) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548473) (lf 9371846811632964010042) (lf 1548473) (lf 1548473)) (node (lf 136355549880488) (lf 8560181039900245147660) (lf 136355549880488) (lf 136355549880488)) (node (lf 3309867) (lf 1108000964973576230) (lf 3309867) (lf 3309867))) (node (node (lf 26940786647049) (lf 1144026463994478659) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 78073982926862) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 82465922400276) (lf 2007157) (lf 2007157)) (lf 3514795))) (node (node (node (lf 106507) (lf 819744752580083736) (lf 106507) (lf 106507)) (node (lf 93091568025198314593222676) (lf 9372026936926361485336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 17248927854) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498824769596) (lf 9224254824853300346902) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1243039680132481045) (lf 1116982328389730334) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094074909) (lf 7822230230848925761582) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1071931485487153160) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 13153894436) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 981883680853614644) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918762827842) (lf 8043744296414825070664) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 138554573144268) (lf 9529622542) (lf 138554573144268) (lf 138554573144268)) (node (lf 3506497) (lf 8781695121958818873412) (lf 3506497) (lf 3506497))) (node (node (lf 7181131821) (lf 981902377450422358) (lf 7181131821) (lf 7181131821)) (node (lf 100949364644900102929432590) (lf 115454224113684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513849524) (lf 107756703219732) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3375473))) (node (node (node (lf 95118293049483) (lf 1116982327987077144) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407757334) (lf 6420223629252828135454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254360342678) (lf 1157560360137310318) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204578889967) (lf 9076843001849941131286) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 118208171548823) (lf 963862690173468712) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 9298086850338686091310) (lf 4228341815) (lf 4228341815)) (node (lf 761937) (lf 137448081276936) (lf 761937) (lf 761937)) (node (lf 3293467) (lf 16778215460) (lf 3293467) (lf 3293467))) (node (node (lf 34636696870935) (lf 1144014371850010678) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762355195970) (lf 9372081014206750490710) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 132507192090831) (lf 9529753614) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539273) (lf 134154512400466) (lf 3539273) (lf 3539273))) (node (node (lf 12684992653) (lf 1135043456478969976) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 1157560354231730198) (lf 7583965257) (lf 7583965257)) (node (lf 140204310192311) (lf 13153894420) (lf 140204310192311) (lf 140204310192311)) (lf 3342711))) (node (node (node (lf 1216014783430647818) (lf 918823944650850332) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 3825541145) (lf 7822203200455068467230) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905947) (lf 891787497707831304) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105585) (lf 1125984577425555482) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107194376) (lf 1116987276527599660) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 8043735278220454035508) (lf 12819226783) (lf 12819226783)) (node (lf 1597603) (lf 1125976880844013580) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 1071964470836232230) (lf 3309861) (lf 3309861))) (node (node (lf 270365) (lf 981894680869027912) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 1157552656710696968) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13577380161131920359472) (lf 108861181181966) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3375445) (lf 9224471030620763357266) (lf 3375445) (lf 3375445))) (node (node (lf 130853696299150) (lf 6198817661073102192664) (lf 130853696299150) (lf 130853696299150)) (node (lf 120410953392339) (lf 141303619682340) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641238713) (lf 1108000964973576212) (lf 136905641238713) (lf 136905641238713)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p32147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7a855c67f0cfa149433c8b6b147e2aac5a4850b003e2dfa7e9cfd3183542a61c88352a14f2bec0c350a584ae01b27d4cfa909e9428e1268228a14319f433d84ed0b7617042ca8434a13f01240aa509d84b201b284bc7a309e9424e33f867d0cf616ec27b853ea1230c9c1918240a11f1b8c3fd86d08d371a6c3e2508d864e0c8c2cf824aa00f0ca419181e0962f19f433c85e2962b17dc1bf87e916231f1c3ad4a57817202dc52b4b0d802e005255bc7590fce1f0a54dc69f0e292966056801494670d1c21d49639f7a1d3a036d08f0cf219f458b867f0cf613b429f896300da11b42388b11161a0d1c21a47c1858218fa036c9630cfe19ec847853f0a8219e42768323200e1f0452c806d02b11f0655b86790cfa2c5c33f8b150cf62c643378327095a0b1c31f908d0ff20c3c14082830d2e2a6c51987c1020e15fc01a83df1619401e33c867d162e19ec58c84ed0b3e1684803508d858e12b42fb863f18a31f8c585c7fb0ff12bee37f874b8f261d2a4b1c67f0cf6423c2a086790cfa2c5c58c895f12c60c9c191831d18a214042cd903f15f6168c8489092956f423c33c895f12c62adc5858c518b2a1402585cab70cf219fc33e8b17211e19ec58c895f12c60c9c2a0903f15f6168c280908d0b3642445854ab78cf219fc58a867d162e1414586908f0cf6425c29f8c5107620d1c33d8679163219f455b8b1698a30c9c191824b18a1426e34f86d898a319e433e8b170cf62c6457d85a318a213b42198c2b162210745e35097a12e13b421a90998cfa19ec19383232129425e33f867b211e14fc33c8b150cfa2c5c2828b0d064e0c8c1a3909584821702847c67d0cf60c9c19184f7211e09042dd509385562c2a848c29f18c1423e33c867d162e19ec58c83270646092c57d85a317fe08dc5e3474589ea1d145c9c7ef0f452ade58885a1172619e4194832317fe07840ed8ab6a11b0c8c18e859b0555422e025813aa11319fc33d852f0a7d1de61fe868b80061de43dc868aa10f05b409b508589de006c00b839c8d471fbc35147519fde0642385c70b0ea20d7a841c257202d420622a836aa0ff02c40258014a0fb08f40c4507b8cf213c283cc2f5025a05e283bc5170c0d41d610c81aaa0e70c542fa9071a09a1cea1b5c33706d541be18e81788247049c0918014a0d713a48358658a0db13a432e906ba0921e52834c4b509e1201640288070fed419e16682f10655419682b8492a0c70c9418c81faa0c3164c280505f866a416482ec4af09620d5a82dc73906293e7e27a8f9f039d41661f184f0a0af1034207859b092d0d5619a8354a097412c18a5055866e0052829c2571bb541462cb85e0a09f1a7c3d0504d8d321f923c0c7fb0f011e7634e879d09d11da63cf8768a0971cdc824c80710091b1e3f886c6a08f0fd405950458a621512509ca150b46284a821c5310a851cc63f38730a083165c280503f85a2090a81ec5310a0140ee37483150d3a1cfa81cc2f1055140363dc871c8e0b403438250378fb21ad281ac65f0bd140ce299850086cb0cdc1b2465d8ce21972818c7fb0dc540be33b857d205b0c543e287c70e791fce3ec87f28f0b201c3c2502b8f7e1dae403876aa0533fbc0c647a58f4a13d2813c7070d931ee43644fe18b323f82812d01306b91d563c98754a047010c0f581d2a0433f343814b3d8cfa13b42cf843b08462cf27f1c0471fc51c860ea85408d2b1a54390501f8d1e1c7a80ec6950e15406e38583610ea31a543ab46878d0e0cc43a883608db71b6c359c7f10d65406622a80eea02f3f7c0c84fdb84b23f6c7e85015866219fc33e851d0a3e0db40c9835d031a404e3aa87930e111a36395868d20231a2c001500f8ea240363f887769fcf19ec33c8323063a14c47f382a90c5d402e1a286838e8a1a0c340c681000540263a287ef0e49401e21b8b108e031a5438050058a563e927c9c3331f25400e0f0854087f70ccc1fd500183123ffe7e687169ffb14ac7c94ffb9f7a1dd202bc03d00ad3fe6193832304893ece0018fb303111aee3f786ba823300f409f81189fef0ccc2d185a104563fac1fd477b8f261dea7fac7b90ef13f9e7f384ed09253fce1c1851c9fe307b40e74fef89ea1c143f887a49fdb0ccc1fe822d1fd71dec3c9872c9fd307cc0c84fe78a6219ec33c859b1f8218b27f2c2591f8f13d47e3822c9fc7006c00a4fe18cfa19e4193831d0bc2178c22b82649fbf1c14343872704593f7609f80c0844f089c7edc1911fb33e643934fd78e4e3f563438705031d3f4e12b8bde9fa3096411647a98f5213d27e7c7251f9b1fbc37b4fcb9f923f1c27a4fc9847208aa356c7ef0d593f1e3d48fc58f721caa344c7d90d113f0e2e58af69f830c8c18e82a89f7f1a240014fbd8fde1d127ddc67d0cf2114c2f0408f89de0c9c057845506d20dac07680ef079a023c00a802d020d3ee60c88fab9f561c12348c4f50f561a3e348868f00053ede0c38fb580063ece37b87ef0d01015e09f80569f63011c00a4faf86c23eb63a88fab8d0e1a1634280029f531e947d3c7f10ea13e9627a8f9f03a51c6e3ec871a8f4f1e9c27a4fa388aa104a7c9cf931f4313d47cfc71b0fb21e9a7cec1911f371c647ccc7f10e093e5e0f68bd69f2b01140f6852b03a53e4e02281ed03a53e461988c349f1f0ca418e81fa9f1b0f7c10785090af9) (ReplayFast.packedGroup 6 0x2c5258cc67d0cf608bc85085c10cf22dbc02e80b517821414580cb4f068e424a37ac2690dea2c62579c67b0cf219f45b78327063a117c1348b5f00da17240658bde955712b485789dd0c7d2a9633e867b064e0c8c5508015069a4252550c327064609048594a91866e00641c283528deb19ec33c90ad0dea2d7a52dc181050611d407d90cd0bed28fe25682c70c7e05144eec8010dd31e7c37447f98b22140239dc67f0cfa147a37ac0c917bd1a7e19b80af0b2a3e8a34bc29d0d2d1a6634f86f48d2f0a7c5f5462f8a0e0a04816857e8a4b017433e8679166a141c55041639826096462c405d8cfe19e4276832300ba058c0ac8a5a884f14c4317416380ba13bc19480ab0cf219fc33d8b6d095a0b1c4ee8a3f0cfa2dac23a8283084e167c0b180c30cde0c9c18e863f0ff21a5c3f185f30b8609a412d806c884f19ec33c867f16da12b4163801d084e2d6429289dd147e19f45b58475050618a405a8ff9160118a60bf8aa48a4b058c061867f0cf213b4193831d021205dc548810b021a2cc45b184970c521492213c163018619ec33c867f16da0b1c256867d16d619bc2768327063a16842368aab021205dc548810d16c6125c249860907ea18ec3fe86990f06109c05b873a955719e433e867f16d619ec5b6816301860b1c25683270e7611b40bf8283016e2a9607f908f028927760b180c321a11496292873b820628fa292c6790cfe0c740b180c302ee2a444ed89dd018e03145ae806d07fe117c2ee850082c7058c34b87f90cf619e433f8b6d095a19f45b5866f0e76149252bc04b14b11cee846867f0cf2058c34b87f90cf62db416384ad0cde18fa292c7c11601058e33c867f02fe017433e8b6b09de0ca43688163147e11d414180fd003a02aa0b1c32702061f8c02e86790cfa19fc5b5866f09de0ca40b18b5d08ce02ac52b802f00622aac292828117222f042fa813f0e75058e33c867f01be0384548806d05ce19e433f86ed02fe017433e8b6b09de0ca41938107006200bc0538a570a4a01c45e08b91027e058a52bc02f00622a9239dc6ed0cf219fc0bf805d0cfa2dac27783290b9201b406e8a9109a2059403880a68e7309f40bf8475016a03ea388c7c70e211b8e0c090be8da719f433d842f0b2a16e2350c0ad0d3b012400a4573862a03f439d84958fce1b4a072c2412141036e39d831481af13b4191811b02a9017633f867913b6277433e8b6b15e6036c02e8015015a035c54880e301ca01b45ae85e70b922fa47f38fc118c60a8459840d78cf619e433f8b6d0646036c57989dd13b6017400a80ad09da055452d82c701ae28fc2b9859f018619f45b5828308ea06043378329064e0c7424a86970da21ce43f180fd0bee17cc00e85030b8606cc1338aab00da068c86344958cf619e433f8b6d0646036c57989dd13b6017400a80ad09da055452d82c7095a035c51f85730b3e02bc0c0804d0cde1b8c3fc81470c760434304849516c5017633f867b00ba016c2a345738cf619e433f8b6d0cfa2dac2768327064602bc0568245086e05545808b5914ae168c5e340db95e619e433f80d7147e276c4ee8327064615cc34e86a1002a2e64122867f0cfa19ec33c8327063a036c13285b900da03245ae8403162e117a5ccc67f0cfa19ec33c8b01173219ec33c867f16da19f45b585a321492e662dd80db8cfe19e4193831d0b221654136845f01b52bce33f80d70cfa0ca41938017035642ac28f90848d4319ec33c867f16da13b4191831d008e01247f382af092e2ec4598861116c51a762b986790cfe035c51f8327063a01c40bd8a91018a099403645738d3a2f3433f86790d422e6484f8af31f2e0f1c2b9509f979a1a845cc86790cfe0ca418e81fd17a30f1c86946a18cfe19e4194831d00e21a8234ecbcd0cfe19e4194831d0d3a1a845cc469d81ae427c049831d065207f40f18bcd17a219fc33c869d202a0edc869c52f0ad9427e5e686790cfe2bcc7cb90718a5e15ba837d07106291a860fd81eb15e51a762778329064e06cc1cd90aa81b72d74064806c81af434434e867f0cf219f45b580d721a6036c06c80ad1522296c5ae806d0bce172486d8be88d3b435486880c3009a19fc33c89db13ba0c8c18e8015008e012484f906f14b62a4486b90dd00da03845ae84d121b219ec33c867f16da0b1c256817f0cde0c8c18e81470dc21ba4350869d0dd620040b3863b05c218241578b30a1bb19ec33c867f16da0b1c256817f0cde13b417390dd028e1b8437486a10d3a1bac40081670c76132c304849716c5437633c867f21b70c8c18e90d982160aa45984733900e1cca86bc6790cfe19ec5b6867d16d60c9c191859f0b46091458050d5864e005c08350d389da0c8c86880ad02a9427e2768323213d43461938102a19f13b41da50cd8fd6432e3cf86d6a193038408250c785ce0c52857c2c702911f062d187c0a14b3064193831d17b209948524b498cfe19f433d85b909ee1502552c67f0cf22a9428290ae954b19fc33c8aa5169143168608794a1871efc860c8070dd542fe07f908f029142f62e990bb8e4e1f5e3f887d6a17319f433d86790b2217842f185bb087a093411783f9216f3fac11450b58cfa19e4193831d04ca099c2c884590bc142ce33e867b09fa16ea858c05b002942be2858aaa954b141c55250ad8cfa19ec33c8b6f0b92)) (q (ReplayFast.packedGroup 6 0x19ec33c8b21164a18345914a599562153c5574a418aaa154c02e49e9876214fa35acad51676154459c468982ba020400186890d691b660bf80b704fe03fa210c4210db116be2d785008fcb19dc10785090afd1f1610d80a68eb72b347e18ae68e770fcc11180a88e2b005c0a9470b87d212c4278457d8cee15f237ac3f1014d15ee105857a8dd70b1c31e46d78b2e40f2337c0192151138e070828902050e8e0be83d500f2092e27490c502d509160bf82bb022205120dac469018e03ea034c673094a169c31f4061848a01a40498061064e0c8c33c867b036a13b421d8b5b0cfa2dbc1d186790cf60c9c0838a4100c206d4276843b16b6092c4f389e906462e045e380b701e629745ec86a102a9092e0da8017049510162cb862c848b19e433d824506520c7484481fd15f230340f68c3e848b13bc86781b580d219fc33e84ef065206d42028245008e02ac1c8851c880b13bc1948019003602aa122c67b0cf2279c4f482450029100e385818e848b09140da80610cf619e433e8b6f064e0c8c3378bc70722041c520840309c509160da867b0cf213b419383230cde0e440838a4108062d6c05b8a5d048a0562201c06109da10dc2028403015e2c0437a466f81ca06d633781b50cf619e433e8b6f00ba13bc2828507169e2ab4019839a836b017433d86790cfa2dbc0da8b4f0a0a19ba0dac3850cf619e433e8b6f00ba0ca419381b5155a141c33746d58cfe19f47f9437f83c20ed42a3406980d21b541bf838b0706092e030867b0cf213b419383230496041c375843b1606290436b8bc686ff1b5403480610cf619e433e8b6f00ba13b419483270646092c3378b030a0e2ab40da8385006a0dfc21d8a410daf02e45ad46d58cf619e433e8b6f00ba2d3c28280e50cdf018462b8bfb0cf619e419383230da9138e5ad83a38b4a0e8a26fc5991f7501a6277832900d202a2210c7430ebd0916030867b0cf2279c4f484ed064e0c8c08381551482012400a80b1086e09145ad80b9160501a633d86790cfa2dbc02e80690a0a141c2108b4e879f02c434e43a384962c0a1bfc0610cf619e41938323178e092c5db8239160501a633d86790cfa2dbc1bf8b3106fe1b5c1d1839100d219e433d84df0f8a1f1c3f4867d16de19bc1e78aad006a290423a86eb0bed137e02e866f0afd0f3e0c9873a81af02dc25386e280d30074030867b0cf219f45b7805d09de13b419484e309be0f745a880a7006600c40358069009a2ab45208abd14ba0a0416186e3016e035a1d1c37f0dae017433d86790cde13bc5d58c37079e0e8c2be83d907962d5a1d1c37f00c2315c36b801d0cf619e433e8b6f064e0c8c3e287cb0f8e1d0c38a83a3148200d45568281034e1b565e0824b047a2c0a1d1c6d50fd22dc461b867b0cf219f45b7866f050611d42fa80fd0b86112c06183a28daf017433d8679041e10860198aac86ff0074030867b0cf219f45b7805d0cde2d3c1ef8471084229040728c57175630dc5e086d706fe1d743cf87c9079e3e340178aac879f19ec33c84ef0a920ee41e78b568daf018433d867909da0cec21180d688431084061867b0cf219f45b78b4f08e201741ef801d0cde060414180fd0dae1b643cf87430fd61d7c2fb837f06761bae030867b0cf219f45b784ed064e0c8c125843b160616945ad44218cf219ec8688a41169e0074210867b0cf219f45b7828300c2017433784ed064e0c8c1258b030dd62c545e3833b0172035a210c6790cf64344520831d02f62a4c5a7801d00c22ffc5e5842117391bae33d8679063a05ec549823d17662e54210c16102fa19ec33c867d16de11c402e850507be018433784ed0506031c5af84610b8617d43f287e90fd61f9c3e3879f0f321d6c36b84e906fe03fc210833b01af10ec5ad40618cfa018406b8a590cfe00cc28f43a388c22d7a072c67d0dd50186193832301ca19ec33c867d16de0c9c0838a4108ea0a0c2cf80d70a0619bc2fb8af314b21f8c3fd876309de0ca419d8b3700c20d1c5a880ab00ba0f7433d867913ce27a42768323009a1a840aa8a5d09560e8a030c67b0cf227a452c8b370cde167c06b8503064e041c520867d16de2bcc0618a5b09da0c8c5ad8357016e29740aa815900c202b45524b3786964262579ca5901ae2bcc1c18b19a1224282579ca590cf619e41938107148213bc1cb86d315e52c0633e86790bc12bce22e867d0cf21bd42c885e08deb19ec33c8327063a1bd252cc67d01ae1bae33f851c81af19ec33c867d16de279c4f4805d09da0c9c1918b0102aa056402486eb020e290406b8b4f0a0a2f045bf80f317aa018c52c40d78cf619e433e8b6f064e1bac0838a4108ea0a0c19184ed1602056402681550092167c4f389e900ba19bc277839d210a0cec369801501ae04940568a9316d22bcc2e185910be616e43f183470ff62d443b183dd093a0e8a375c32309da2c040ac8155009204242cf867b0cf219f45b789e713d201743378327003a005c00a81230162035c09280ad166e2a4c5b4810315e60b840be84cb1482170c2c8828308ea17cc2dc87e1086a201c19d86eb162a059c5a780c7070a2c62580c67b0cf22c048488b0296630a041418aad006a290258cc45d16bd2c0633d867914ba167c33e8b6f00ba19bc193822f04fa42842e0833b16322904083801d16022c561ef850508e2) (ReplayFast.packedGroup 6 0x4396221835ea097412c32d50e387f20db4870c43d06d1437e21e8360a0370e4480d50dd88aa42041b483e321564252804d0090455436e1e0904ea1b33ed40c250d78516180a86ac3c1070e0d9a868c34115f72bec0c250cf8df61c6c0e8426f870a0da2135c26f063209aa863c29d1fa143162178354a17f06740c750b987060d4a85bc42f06ad42ce05a80fea15f06a430150ada1321042855c48909e142a600d8352a14b3f3481250a1885e427e2079099800e0d5a84ac59b0825424e3aa835ea123194c2e9508f8a662d7a0a6c137029a13c2846c41f07f11ae635c871ea10b180c28f507784b63eba82ec25d01a9415e10a81fca09f0e041b3502d87060d9a812c1990309406e00c8354a01f17b4286500d84ba06427fcc2590e553f9e37983149fc707ac0c84fd387060da27e7cfa906bd3f0e290851d1f830a543014fbb866a14027d7c23904513eb614480ea9f470db420a83549f4306648144f978ba2142c0c74bdf86da2f7c1aa4f8d83d6073a762c37306bd28fe51f865a9b930ddc1af4c9b86f2326a62fc5ed0b551fc63f884f4986f0d4c1ab836d082a2ffe1af8bfba01e0fe25f5c0d117d31b248084be78d1e2f86396822897bf10541fc4bcb854a2f2a5ebc22901720fe25e6c23b04512f2e153832a978f130416d81588fc71f8c585863a978316ac5dbc7990e490ebe1d7835697671cbc1144bb1845e08aa5d5c22f0b792e761ba835e9733106c20f8dbe972b3b1420e8dc8972706840c24b91832606125c0c77b0dfd2dfe11b8b6696e3107c11d8b6fa16e0fe25b6c5930c8618c25b5c1e30aee15c23f3c41d0fcd2da611c8b6784522d8e7e7818896c3012400d833500292d7e19a906096bb1e94598c7d70ba12aae20d83f887470bac1d14a3f8f3a2032403c5ed083e16aa3fdc33300051fc63bd83f88fdf1a147d3835e8fcf0fe47fd83448d430cdc35047d98ca617323e7c3330d211f362e983fd0ca611e4319408f8672023a317c20f0c5d1f1e0bf8aaa8f830ccc85c47b98672415a3d8c5491661035e23780d68f5f05fc51f46d988de1b622bdc6770af506d60c081b48dd719cc37547ab8cea1f023cfc17f215d1e4e33e90768ee70a1c1324345865e0d122fbc6750bed17d633a85f48be319d42f8414782fe051a0a2c17f0289050e0bf8142829305fc0a446598ce2196232dc6710cb5195e3388656867f0cbc19f4343865e0d0a1a0c32f068117ce33a85f28c7319cc31c435f86620d7a2bcc6770af115fe33b857e81ff060407f40f9830203e207dc18101f503f60c080fc8c7719cc31d463f8ce618fa31bc6730c6d18f6339863c8ebb1e7c3b947358f3e1d72379c79f0de5000e39a80028e5f1cd439746cd8e6a1b32361c7350d851aae39a86aa8dbf1e4c36f46cb8f261b2a360c7930d811ac63c986b08d531e4c35447718f8e1dc23b3c7c70ecd1e1e3f387868f071f9c3c147598fce1d623c7c7fb0f1d1d8e3fd87628f1b201c3c647a18f721f3a36ec7b90db91afe3dc86be8d5f1f6435744778fe211da3cdc7f10f611a963f886a48f331fbc3e647978fde1eba27ac7ab09e913a63d084e88f2b1e6c274478b8f3213a239fc79709d11cf63ca84e888ef1e2c23b43158e7e0c52349c73d0629000e349800287f30ccc1fc43fd86660ff23f2c3351fc505960be816482cf05f40b3416982fa05a21b0c33106c105ae0be816a89430f7c3f24069858201a2122c4a104892d6e19a905c86a70cd41a9458f8cfe163a1a8c33506a10d5e19a8356881f0ce4207440d86721032205c33908152d6633b8f8c869f0cd41a74369866e0da21b3c33706cd104619c841088270ce420946078cfa181a336c6790cd9181633e86048c0719f430146018cfa1802335c6790cd519a633c86688ccf19e433346518cf61942337c3350cdd1c3e3f3870e8e830c54274904f0e811e8e27a8b090f451cde39b83148e870c543a187408e5708b40e9900d0e552d5e1e3836a955f02b40b6908a8407012c55741ff83fe0c6c101468983e60ee43444ab18a522ac2201c33108051c8e403872296ab3e9c37c4b53988a110c61c4b51815e09a25a7c01907352cc65988ba694bb14a461f44058cf619e42024a5b94b62a4c33d867914b92d0e12c8c5e9683005c350435d9f5a0d7259fc24d087a2ab235cc7930d712c065808c1c8d1301043444b3b8bda17423c4c7710f8e1e22572c5a115c91f6e3dc87da8feb1ee43fa4b31966230fa59ccfa120452cde19883611f4e1c62598c3b918692ca6198835c8def062427a8b930ded2c9661c848117cd2aa633e867900ba2d9c2838aa8962713b424b80b109212a965528a930cf601b4552860f16252c8e33f867b00ba2d843078b28955b0cc455646b58cfe19e435a4b218cf619e45a18b3f0c1a2d0258ac331204a0642584c7ef0dee0612582cf990e8d2c0e60b825717ad2c0612b8be095f3183c80b4ad5888a2b9a54bcad5179a096c7e94a958cf619e454c8a970c1a2a52579c0ad02da03ba574c24d1f8d2b9e1988fae95ab09647e94ac99fde063a55ec2571f8d2ac632a855a8eb719f433c875b1562171c2e28ac8956319e433e875b00da17245744aaf82da02423dbc7f10f6d058e193831d04ce058c0364aada03606423d6c7ad09e92a9633d806d160a18345844a938c2a18440304a5d94b62d543078b5294b7))) (q (q (ReplayFast.packedGroup 6 0x3e4402e81e30cfe19f433d86790a5a1eb462286950bda2d2c5a686550c1e30fc0e6852f0e411d6e30484ed18861b4c248845b16421d165a98c348d2f1a5c7c8833f8a5a01740f190970f5a3ef434a8c2518860cfc0ea829f03990cfe33f867b0a8e2d241cf8415067d1a5e6228f9100ba078c33f867d0cf619e42f68b4b169a182c30790970f5a3ef434a81cd03aa151c2a58c248bbb2fec1b045cd8bda17322cec52b2239152e1cf834089f306ec37f818486ff07cc0c6432780821a3a0d9c7450685018647188ed0aa2232202ec67b00c214c402e837f0cfe2b7429f41639246153c48d413182621a72030c061189504ce0f6818c80c341c40308c3e811f00ac055406d96161cfa030d07114ba01740b18061188a2c5c1268c25053e0cbc7e340618c120c8c18e82ab00ba04cc838867909de0c9c2e186551632310c12181b300da2a5c030808f210211544bb83cd15e61a5a0d9c327063a099a030c0610c120c8c18e82ab0cfa19e427784ed086612440d98a4114b60f345578697164a2cb202ec327063a152c2e1826700b90ab61d8854680bb16742a584f902660cdc0b182af0a0214c4191831d055641c433e84ed00ba2b5c552829f09222c1c36985ed18b901762a5859d09f204cc32a82ad00b91676099833702c60abc28085311895152e099833702c60abc280853118963114099833702c60abc280852702c604cc58b824d09be30e414f83331f8d13e609986d518750ab60f68c0c84d307b40c84163981a2ae40f68162836706cc55f8ae2836716842d38ac082c72b84099867d0cf213b40d9806115ee058c26f8591055a04cc36a8c3b00bb1b5433e867915ee0174194832709f1058e33e867903662bdc02e8ae102660ca41938163185a1b5427c8c5882c719f433c81b315ee0174570813306520c9c13486d502c613e62838505153243ac56d42ad985610cc5724269980a0c9c18e8267213906ce5708ab90cfe19f433d84ed064e0c740d985930b36165c1338269180a30b42198c2b04b2167456685a1159d09a609986d50b2e164c6218327063a099c606867d188a30ec12c85ed159906ce5708133064e0c740d990b504d2099c13284df06d60da46258c250cf619fc27b853f09fa04cc19b907109de13b4191831d06920f342488a57055a2c94569860f15dd06ce5708ab9026619fc33e867b09f206cc21e845908aa29645668acb159e153c2a58ac5185e0d8c36a85dd158506ce0998ae10cf619fc27b853f09fa0cdc838867d0cf213bc2768329064e0dac3ad85e706d230b46318c1b070a0d2436a8b8303660f3462c819d14ae125c54a4a59957204cc22c8a590caa311252ccc1d04b2318a2a5cab916060ccc33f84ed0c1a12441fe854b15d513e65708ab90cf619fc099867d0cf213b427c84df0b22179c5638af916022964578860d09222baa52ccb010cfe19f433d854f14b22bd456f83630a3a2b642828c1304ae2f5252cc67d09da183452c849115d92be65ec82571831152e3bd854a94b3183452c8bd304ae303a563c67f0cfa19ec5668acb159e153c56283630a3a2b0c2828c5b189a315c3068a5889f319fc33e867b152e2b345678ac70caa1d6c617845f08021b4c27c859c958f2a5c6318af9183517762828c5a8b3b2c3c2a88ac684d3177413484550b392afe2d18abe9607314c32a8c5495c30cec33d867f09ee14fc27784ed076a2b7603585408a97152c27a4ad7982e093433e867916862c0c22c85e695673fac1fd4a598c1e3fda134c327063a09a23d8cfd50df104ce8388133187d14de7d5818e89f3168463041338cfa19fc29b851f032614741b68329064630d409981e109f229040f88ba701262dec0118b290d6b1aac3ab44f9864614dc194813303c230d4606867d0cfe147c1948327202a06ac04987b0826714dc5fb867d0cfe14742779071079219ec2a3854109f214c462586b503b62e341d88397181a024c00b81ed0f6204ca35ac67f0cf22aca29bcf9120e219fc33d8c3f0a561ad45c6803f0a6e15040ea8c0d13d307b47cf453789de41c41e48c3f0d6a2e344f485370cfe19e46068bf703da076c52c49e98d6a19fc33d8329064607842a346b5a0e21ad461f833509de0f2433f867b00360ec429f83530a620e6c6258093174e1ec40f88132855f19fc33d84fb13d20aba568c69b10150abe33f867b06520c8c27d9002826719ec56f867915c22444191831d0c1e18345688add055e2c4c09980148d6b13bc83883c9072a2ae435a8abb987630d41b98c24957341c461f437f8cfe19ec27784ed06520c8c1bf4ab39572296652c8ab29573290433f86791572154455d46b58cfe19e435a8a4115ae153c56d511d807e073a3d1c1db0f45446e4b18b28a0e319fc33c9070a23315ac33651178516181288ac215014e2d040545113895e125a888c2ff02f1443e01a8293020d44362cd848f01621042287c5ed0a1d442e1b685209f3b3e747ca510985f2441e1448266a20b0854055510388860d827fcc29d1ff144061b683689f7f2c2c82d46af8d5e3efa87fc259031d43f612e818ea1f710f420a840ea1f310f487bc48f0162425287ac2c9055143ce12d822c879f0ce41e7507f867241fa878c5ed0a2543be20d85aca1db096411445a98bda16a2875c385036543a620d8dd8a1cf1f6c3834c9f86ea327a82ec44720b9) (ReplayFast.packedGroup 6 0x2fbe222825716e12f661b68bd58326148a5e9d01316512f465b1822a979717e42dd40db892a036a5dec4d705de05a2341c32f0d052e9e163863a972317e42914b8d8d1a08b25c1cfbd1f9a0d0c05c818696470f9c5914a41895e29025bdc04b02da2abc0568135096a05625b2c38b06cd2d7601b8b5387e20aca5a6c2830be52d2e1978f2c96930bd40bc4b4789d60f325a2c3f916873fec1a14b3d87e6163a59ac6a300452cce22283f8965f1b0c3a64b2d873a0da2595c30302f12c961f380aa9647085404680a69643189c3344b1f8602446258ec78d09092c6e25f815896331d1c1a14b1787de163a589c4b705652c3e22c80ec961b0f841e64b0781e600922ead1170baa1402581c2cd02560552580c2fb01ce05ea57dc21915f30b2c1584af788460d0a1e5c36307952bd61cf834495e3010c0014aef83320634852870295db1d543d94aeb81aa0d843668756863b14b418e4ae98cbe1782572c0071f4e1a947cc835f004a063c21e80f1049a03b229bc2570a6d2b8e2b6808d0add2b862ed90d695bf0ffc22f4add8a66418256dc0af08ae16642074ad9816a11a407d4ad7895a0144569c14713ba18f2567c0dd02052b3613e85a30be52b2e17e85df0cd12b1e14b8106958b088c0554745833a144c3a2818e9587005c0ac4ac188b20daa55fc3b121512aee2c08570957312c425b8410956714bc1d98aad8b02150a02ec05d21b9053602e814c955301748554aa780ba2f2a385c05d0e152a9602e905e9543017483444f180ba419a195c05d20b10ace02e84f085630174195424985620c5c159424784920c7c12346838d060d0a54fc03b0d1d2a763bd87d095331cbc1154a97a14e0d0a54ac32f0d212a4e26b82ef20d5297611d867894b7412432d4a4187fe124a4c0c28308ea17d44b9c57d0d361fa23e0c19d03191c8612b82288e3b1a540e846b99f6a409234bc32f0f5919fe22a84128cfb41343c5467b88360d0a33cc7a909df3f1411444ed95f60d0a03fc04300fd137e7f78fe886830cc434843298d720202191c41506850c7614f8fc6855f096c5ae42ad858a1d02098c1670d3213a2072c799212d01760728c3b0cf619e41568c4b0a620d04622805d0c5a109c2c9859b08f2310c61c82af07fa1ddc3eb8b3b04b2303202ec299068231141568c4b0a6201740f1867f0cf60c8c18e82a9026213f42cd853f0a8230e426f852b187e13b41db82af065230d4606833f84b22ab2194c341067e0db4194832306d2117c056867d03c10abe1a084ee82630ab462585310cf619e43158131066a0abc2804131855a312c29880e518760cfc02e8abb184a1a5c19b898106f21c7409844df86660ab462587ad0e5e1c845fb42ad89be14b43d6872f0f4e1c6c156467d81ca30ec19f83b100922aec612833706f219f238ec01716f519f65868b7a855b14b414f82ad16322fdc7e48c4289bf18240728c3b0cfa0c8c18e8333065e3e4461c8c2509be296c155829f12e51b560cd818c81cb0cfc1b680e4880b407c88e433f80ba0ca4202833f0daa0c740fe84ed076e078c60690151869179e11e8186867f0cfc61d4405867e30ec02e81e30cfe19f433d8329063a147c0c98a4103fa14bc27690890a820edc1cf81d5080a43445f7901517e9101660f901518090cfe19f834186821f0452e8c43080a3f8461c4405880a312c296829f00ba078c33f867d0cf619e454985e7087a15040ea81cd0e3e1c743bd8fc507f208ac2d385a516652a4e1998ae894bb19f433d867906460c7414c82ab0552165c31585e10bc611e4247843d049a3fb461c47c180ba0ca418e87c086830174194831d06821f0629781fc868319f433d85910b7210541a087c118712966559822a93c3066c0c2875ba04206323a2d01d0f6913b633f867921a50d0619c8aa10a010cfe276833f18963094197853117ee0d043a6874b0e021cbc298867b0cf213d43908299037e18b40c485930472310a1a0c67f0cf60d041cf853e8e4319f433d822b1f9208bc62186d38b2616ea276c33f09da312a277ca410e8913b6298867f0cf61504390853e867f0c8c18e8609067e13bc15584ec855b01740f1867f0cf6074c0e6803f03aa0ab45c645258a5e1402276c52d00ba078c33f867d0cf613b462285ed0eb6195461f852f211215041d881d5171a447438d87a712e6183c4f044ed89da0ccc61c86d3188513b6296860909da1eb43808c430da6296424881d50a4a2e445fb4a5b866630e462286d30bda310a52cc67f0cf6151c1a38b488eb719f433c829f166913be19f850309de29041ca45258eb61492520c05d0cfe19e4194831d03fa2f440fd49818cfe19e4194831d09f63e3c0fe83c70ad914962928a9315511d6e33f867d0cf61d6c549860d165e2ccc2838a9e8eb719ec591875b0a0e2a9c3078a9c8eb719f433d8b650c1e2caa34bc67f0cf613bc27683b50a7d0cfe34b833f184a31142f68b3d17791a5e33f867b0eb614bc34b85408eb70cfc33e8679188a30fc2f6865516991a5e34b87218762401a34bc67f0cf60ca4191854706a6006c0f0433f98861824191831d0e421a5c3ad859506d219f433d85b907fe1b4c4c0833e8eb718242768323063a124452082ab0eb529063048323063a1c861558a930cf619e4390475b8cf619e458d8b470c1e2d12390cb1f0c1a2c7234bc6970eb6)) (q (ReplayFast.packedGroup 6 0x3fa2905c1eb202d482619791aca40f07b480b520585fa19aa901c25b1fa948062498632a1b30a2c3034e7183364362708ce71016202bc7084e719ce202b471151ff9c4202b473751fd8ed60ef23cac7670f2946e68dc87aca3f7042405951f98eb21d92823c1090186411a8fbc1c9045547d676a80af1c4106ce20e81b2a3e73d6c0588e94a3e33b540588e6ea3df10743f851eda3da02c40578e14a3db3a4c0568e4aa3d737bc0578da2a3d337bc0588db2a3cb06240df822a9b3b47a48f280af1b3947a608480b123c93a7e6d980ad1b45395e72b80ad1d3d479e01f81db1f6547966d280ad1b69437e1db90dea3c7468c0cd870323c33f348db51df86da00da8eec65f0c65476e0cd8c56a3b312fc0a951d783b641f2606c23d1819460e1989182a38f471c31e51d5807e0d028e9c6bb0e49474637a8036a39f0a740ed8bd0a39b426c40151cb95361f2a8e4c03d0d1d471e3fb878d090d40de03e90370f4d47163908fd92345470e396822aa38308ec8ad51bf837a000a841c1eb210546f619880430d1d46ee0cc87b18f6246da344c3310d1146e638091b7846e061a8dac257236706648d8c7b1030d46be1428240a35b010434851ab80861a428d4c72d22b5469e14e8a98984b0114612432786620c9a8d2c19b030d3a3614e8e8ca347066c8d14feb9fd60ff2622c3311889468e12b818e9b5336a40568db8a343033c06a827501fd035e15d80d6a33f03c405f519d86e632b285ec25b2179466e11d80be984b000c612877d07f546660d08fb692c710744b1519786ea2ca262cc41f18b1465620d841d1be9464e27583c8965f08f421180bf165e0d128c8d1730bcd463e10a82b0a31b11141b0518b808a36da8c4c04522651a1e22286871665461e31a862aa30b1dec60c51838d162cca8c0c41d06e6258e1a1896322ff11141af517d987e1eb28bdc3b30565438e8718342a2f311541b4517586f245d28bbc52d1b2145d60d08a96a2e71aa437f51718592090a5a1cb3306ea2d0a8b7c32f036545b622190ed22d73fac1fc516986ea2a5a8b3cc3f22cb14ac3d65163a1762cea88ec0452239458617882b0829b45540a6515f863205ea8aec52b1b15456e14e822aa2b308a48abc0c9017d4556275843aa2a7197c31551518d1a08aa6a2c29d1a894536207914d0825453e10a80a89a8308e411b8d40a29b12bc21d514b830e13be27786fca2930c0433541df977a1a643f641dd83be07741584bb7976e16b28a3c2950c0d45161ba8342a26f0db489b8368a2871bfc0c350e7a1ce2cea8a0c23921d91aae35587b4a27f0d0c4b190e4a237446c1a1513d8686258c1af513b865e13d43a59101a26e4402853c373214d44e60cd832f227244ec0dd81c721b144ee3d686910e0206e40c2513983361b5481487090e061a3c7e681c1030944de21e87f0a20344041a1513587160da2390c2390e4144ce87587ac982311146085131808a0a74897c68d1f9144b60cd8373152d44ae21e9129849a449e2f585e4a24b0a747e4512386ea066454b51218472447a54eca9d0b55447e150848114b144762968690a233085c0fd47f186661fc2214c46f085115ce0c085729f2306047c846db808a1b6a194c04306512a4e0be8a92829b01240a6462f8cea18ba33ec1810cf93e360228f8c8f8f0b1c3e3507387c241ca838c59520e1407e105901ea1d70cc40014ba78a66410256cc27b15b12b5e1628ad68f5f19cc3d7478188ea1e020d8c4ad174d06be0d88325035d2fd62998bf4969b11d45a6467f815e19fa55dc52f157543761448acea06b165c81a4ae98b2e2ba2375c4ad0dd51e7e256879e8f270a543c9477385f21dca626c2fb189943461818668a16b0c0c0bd4b4b86622d2a855c2970c0d2b161f98ac4a1530a5c0814b2185ee2c82853c41b17f743942218bfaa14b0de41a1509d8526040a844c3e7014d421e2c0851ea0e70f8c1a95071885e103c835c00706a941a618d832504c9419e23885050be9417e2598650a0b308440fd5021841615f280fc5530af94056109901385f207ea399c3250642090212fc0fd04be1ccc3674781850617d2214c0b701fe10a43c086d0a00f11641b4457388ea0a0c2b95003893e18da7fdc73f0ec60e927fcc52f0ff127a629589e898ab1e9c38d8c548c37186c7dd4ff78a5e16042b74fed8b32114c2094fe18c7e27740a34fd58caa174a7e7c5f90a393e7e2fc851e867f110c19f4f91850611d48394f8f8f161e1c227467d8cea0a0c23a867d0be93e360f68ff898c7110c8464c6189622db262ec4b502a9316e1b6843d16892e565cc8b9498b31a2c1fd4c5783b60612596cc3b165931560218f8c949705fc0be80311495314e0c0817d088a033a608c33106e63f3a029c17f007e014a5bec28f020d2dd66088b7d03362dd2608c1990342304236dc17f02fa06fc0dd81170db601ea600c23918013136073817698970a442da8606988b01040014c4388620aca61fc045000530ee1b483e306d530e61688240986b0b6410881e086530ca40e94c2f8a62164c3208630985b00641a84c2b8f361be2612d0110d7e3f1460fc0c1183b04441154c1b800e00148434c198a5613d21d7c01b075d305e2dc82910b7d304e20e83fa981f114c1b54c0d83b63f740c486bf0df9301600b8fb097ef0e0c29046878d0e1dda5fac65f0ad9) (ReplayFast.packedGroup 6 0x395c60f874925063bc4197900d046e2dfc114872d0e5e1a3c0e087aca01b307c76a4ea18392071c80b4e57a2163bc460f8749065e403472b917d1d41395e12c831d22fa297472b92a524c5442e60f8f10a0bb064c885500d9de2307c8f691a7008a4a9414e92909fcf0cbc8e44ef1a4923bc460f91e9008a0a7491390f29de3307c8f54da99ca602b474d4c1f9b52107460f8749065e493406182570166042407a92951de103d612b844707f21ddc3be86c71f321f5c397800320ba0344806818f0ba643b4879817d05c203d403982090ce22ef411a8fe69de3493412b926724663bc439792a5045a0a7c77a524d865e4a6c76e91ff24661cbc863524b84820a442dc511f850e099a704c3030cd936a61978c1f1b8636a4924907704ae0c7488f916b1c11447e6fc920f1be936a66e18c1f249209646d4832f002600449268501053a0c7488f927e9b530cbc18e927d254a36a411c911f16d206fc33c52498e9237da8b5c52b24b541de223841b22d641da6eec037043e06b260fc749183e377420e832f25363ae412d844716e20fe475b877d254a1cbc9258ebaa41f004c0088adc9c173b7c9528eda9bbb307c3a4832f1b7a376c7058dd9254a49246ee4e0b8836440483b4e099c124a9470545578aee155a157d20f04b6111c15752a58026004495052a39f8a14ac3d441b38a5606ca60fcdd1157a307c75752a18a62418293ed27d1b59495e3209257185d4a6614e9298a53f19042df4f8d8a563e327f4c2591fd14a767d58fe8a5330964905524f8a563dba8a8c52b1e29328607980d0957b39e40568e2e8fcf0a7c8a847498fce004c00887490a4e14042cb91a68e931f9c3a4832f0dae3d8c14f8abc8fcf32843a480130022493c29385010b221f9c94c8eaea50314b478d47e7883a08dc91987e70d861c041cf80c1031201449405299a4ce3b6a94bc257252b08dc114872f24654a2601f8cf4a49f06cc6504f7d8a5a14ac7be52078082361a8d3c52d1ec54486259853e99431d2406191fb19412af655e8f10994332848f4511f88363f24880c72f2421438e0f881d299433284871852d0022004c28085971bf1438e6508011002614042c8832f09ea1d2c6fa841b22013a962968df899431d242978df319422bfc6e84ca18dae37e257fc25715fd2e3620d90e2964f0a7c5c64aff853e481a3a4caff252a401c3a48b270026004465085010b2e164494c8ea49ef7108c7af4ea586da3c847008f7f046e108c54b819b03323dec1c58ce09943493c57fd1ed0e932c9c0098011251214042cb85910e922bfc650911f1be9307e11b91a695ff091c19d8439021212646fc8237083a48cc57f86c30e5e307a6d7c78508a1328620d91208e93004400992890a0216442cb8b27253a02b4803836d0e924a5c1b68ea7083608e454b819b03323a941c58ca08e9336bc73d87491cfd4a7694e9297a52e3a7a94ec32f1b5a4a6e11b9233237f1c043978189237e08aa94bc23725394a269448109252d447e11b841d223d2ce62968b38a5334a648f551f5847640262118343053e4022593cb2723e94a661508045252348d47af4b27a52a004c00892990a02165c2c88b268e93107411d923306861cbc3a4822b1fea1e84609861121dd2c9e19d8439015a1264948929b164e107488f823b1db52c9e24082a11bea106c1248b26a53737e47ba823b234f469c9195291815a3a7494d92911d314a7614f8a99953248ca94dc0ad1b654a6694a80ad252f149c19781b322fa36ca94ace4b23f61b5c94a4b39853e2ce294ace551d3e14b40d952938a5a3952948d23304764a3e397829f04554a3672a85291c9d4a2e2958e4ea513149c0d98e9e8daf004400986d6a50f064c8db5285a0de17ca750cea11cb14a0e12b825b1e3d13be27791b6a50308dc003800b0d861c0439780c1031208a409e81d504ae01bc6894dff9bfe02bc6d552798082057493c9010a4ff37d42c98df8855f19e41578415175549f60568dbaa4f716e416a8240975717ac5d552798d92035293bc29f196949d672780ad1d2d49ce72680ad1d2949a62c89268a4e30a84116526f8cba49b60b5926b8d32203a934c5f90b79499e12b92330e5e2f32932c5f90bc1498e75180ad1cb549862de85bb0c8610d292fc68d21e549761e38b64a4b71e9412e8f9904d1496614f8e7ea40b179490285e0a4af18ac92ac2f70cd93a860568ea0a4a716fc2dc925185221812927c32f249b149c8be524b853e43ca923c635248d492612d831c8a970db42a55247845e16fa7cec29d04ae07b47ce524584ae3ee2921c0ad1d1d490611d8ecea47f1c943cc8c5ea47b11645ab47fb883a42943fd874ca4771c04919521f8336487a91cd2330e5e08ac3808189037e06ca91bc3010ad619aa91ac23b065e45426fdcdfb015e369a919c41d242148c612b8be6a45f02dc066522d808a0a74915c257171948a61668150a44f0cbc34652258a562a52851c23b214545ee1d5917a817f03cc05f522381623a3a8f0c19323c148860d091b6a43f3eac1bf521d87860aca90bc32f242d3fbe7f78fe2a43704f406045598ca6156290cc03f1a0d485e0019210a42b0cbc8055159853e08b23f3c7e7068a1d34361872f22b13e5614e8f94a42708bc33c52118efa1d3487151378e961dec87141b3883a0cbc89b81b2a41f111c3f8520d84ae)))) (q (q (q (ReplayFast.packedGroup 6 0x52270c89b030205f450280972452281c0db8a0305f2284c0a984bb097e2834505817d03020b6c50a80690fee1ffc3c6876702a605f40c082db142a139c27084dd096a283c3088bbb090610741d04a1382ae0ac425d84c1051617045098c4080bf226c0c0817d008e017c5448085140606dc9148a069513017c44d8047000a05f41448097010a00c427891d90e62054c25d835114fa29fc19e8a7b951206dc53d4a7f9712076c5f84a7d951a06dc53f473194fa06dc545423f8ffa1cc411f4a6b85ae054202fc05f1136025c0c0817d14020a24278817d14d60a745f2489ba4fa009c954828902fa4b3402c809d09e2226c08180d914d206dc53cc895112e0052534c8a51152005244dd2cd013a016493e8027255205f45e4831705a6226c0fd8a6891374b3493e802700b202745e48317051213c40be889b03f606f453c4bc9851205f415882f90206227444c8bbe913749f40178027259a027402c817d049a0c5c0fd889d14be226444d8a77002a060c06c8be917912d46206840b0b322d42966c15102a60c84965c4eb014d4b2616682a8a58f2efc081527da4fa4aa616b8067255213ac0ab527d82fa0604500927d140e06dc50182f9258b08540fd52a980ce1f12628c09305f605e2627cc510bed30a61f992a8984f0cf41fb8c26977f036400a4bb99772309c5df8423189d2ee69628bb9083e30a2962c41b083a2f0a961c2d304814b0610d82b0a57f047c93ec2cd20712fa65f4927c80bf0b5c02f8150942706040be8a1314094af61698158a57710b495352b9830205fc0be802713d5432614490c8a56f00fc3425161850a458295ac3330d1d4ace61784af09253e5e3eb8f991f4e110c12c8f9721c91d6e0cc875b030d307660e83faa5633a0479984811e794abe73792ad9dbe120476a50e99e223c6c2408e789e3b12c424b4ab18f6e2ac277dcf1d1df63c0420f8dcc9e3b3c748748dd29e3b108c20e8f1ca5570adc13c8736a553088c0534b838d4606645c18024a54f1654208529f85f2085c15852838b0219462a1853f05b212e4328527f8b2a10bc20751538a66454a933c4af0565498e1f38366a31346241aa524785ea0aaa91ac2210355485e17d8266a3df16ec2f291af85a646ba8e4c24905560bd409b51a1859209028c4c3570e1610428abc92b12660d6c49c512b86aa2c4c1a9507780764a72157c25720ee3a84157440386ea066420143a389aa0e8a253c3310d1d10a625384288ef30ccc3bc435d86620d72549c67115251f1e33987c6a03f0f6480f50a18b2a42823a8c1ed0a561d4284dc1eb0086491283bc691245607149224fb1866e3ec282ec545208f0b2c15450458c8218aa705c41b242d31a60f183b71575314e20d82390b560fe48958228979717e457442538b222f2a07acc6901ea094c62992a7083a36a455e844307f21df4397928321d931a612980f51d3d155e2ab841698a7094c07a927e984b1904822496384b23f8a3c8c5810a391a1e320854084a71e4434382530c12011414e92351c151e463438237083a0cbc612468784a614c46e88687065e1a36022868d218d1a1e008801304a641046fb4419876e177220bcfa71f322ca482e818c86e3106c5ff4115822a0ff2185c1d50a89077e2c9929e81eb03d42229047082e0c2c20e918112c61a1c599918306e21ddc3be8c690d8e1f5c3978f1904b62dc40ef430b9ba203d41858417088a094c12b8419082a106c6fb8df50b26462220cc2571d42460a20bc0110026094c185852720810c2e07a844523de0c2a0efc25b0ba6174411480d504fa01d40ef85f6861703d4222904704a6182419787f10f5213d43488419082e1b247fa875518a60ff48c6917f098e0f5c1ba84870f221e3484d86990e7a4684185807502d10abe12b87a50d223f1c7cc81c3032103d69339247083a0abc82391c9065e03d47a74deb8dfe1cb48f242af855e149c93142afa54e0abc20e91c922ae1fc2157d1c9254e37048e48deb04a60cbc1579076a54f1b5c1295077a39237ac83b8de8a4c70044009904104a5462632090baa30b46141fc50bb8b7e16e411785eb045242ec2e842af8b260aba8abc4471e9d094e8c4825322ae39540568e9ca2af455c931841d230631a41298f1aa5370db4948c5eb0a45498e1298df8a2af47241298ed3065e47241298ded083a08dc8f690970fe219e435d915684a70a7c296926304a6462434b872f04564a0e11b91fea4ff4724921d2431c8131a620e8b330efa1cbc3bb8f990d8e3e9c22280070016095c1af8191031e034411480d50d0e0db41ba81e300ee064c078823702b60edc01b809118d149f60be81810199498e129841d24c6111429687f0a4c7498c933d1c91e09498e19782570639094e8c48e9f248e11142969189065e0a7c18e84f50f4e1eb43f882530eaa1b2c3bd87f315e2106420b917f18a60ff41ba836f08fa498c274909b0d3205a48d052638ce219cc30b525b83261482924c36d22fd491e8e48de2a3130a7492380452492004c008832f1bf210748c4852b246a3dc47ba90eb1ff21df47bb924d88860fe2923d24923923d423fac5910bf216e230ccfc50fea08ac9238618a49301142968a94a3db14b47a851e989023d428e4c3f50e9145f6320853ea2173b7c2948ed8a01b14ac2968f709de3164472bc5f92409307e2c085208e93) (ReplayFast.packedGroup 6 0x16e2738313061213742a7857d15a2196a029c02900a6016c014800f02fe05f44368a4b10d200bc04f809d1486020c28185090a162944066ca530b1e157c2ea408382fe003c0be8029005e02740188a4b00b600740419013148e07ac0f68ba9183e2eb2041c17f02fa290c27384e506260c440d2870d0e261c3c82487230e6a1f0c1be835907a205fc0be8a4310d60edc189830909ba15245ac8a510aca15845238a5503ea196c021852d206d016e02d817f02fa003c014805309c6293a03dc5030a16294c2ed860480b710f41b58029001e05fc0be8059149629341ad8ba1001e05f40bf805b008621a4436824d00f61adc36486dd01062d045f1829d022d020e0c0817d019a2f3a02dc1eb180d0166014805385f603740bd4029801e06040bf817d13d60bec029817b001e014c0bf818102fa27ac58089fb0052208441280e3002a01644f7821b00b6422437a89f906ca048c4fb4059830205fc0078821104a05f44f580e300a62c044fd8029002a01641f88083014e0c8410a89f1036e27d40969038810705fc0c0800f104220940be89eb01c6014c58089fb0052005401c824d16822e8c5f28083053a1b6c395408383d6302202cc18102fe003c410882502fa27ac0718053160227ec0148015006e40544f881b720f227d2014c17f0302139c272801d002e00a40158c2913da27dc4fe850900b227bc27081db0a422e3a02ccc2913fa142410d908913f212841ad87c90e6a0df2029c17f0302003c411882102fa27ac41280930116020c4fc805901c6039c0b6801513f600ac4fb836506b62f8c5c58bf3008a076c357805280b305fc0c0800f02fa27ac17d826502fe0604007817d13d602244f8805913de06dc4fa82fb063e0a2c142828713e627b40c182ab176a08ec5fe86410da50166049805900bf0c7c419405982fe0604007817d13d60bec132400f801e0bec08d91af00b2003c17d85c1023a017c0a8816d04c9017e08e85c1001e0bec166826501ce05b441c882b00b2003c0c080890116020c398801900521c5401584bb097e0d94092818100be2114514411d9072016408e832105b613c208ec00f0b8220e4415805905f6060444b8151056204741698ac31636130409342d3829e085416945c1907220ac02c800f064a0c7c14582870b8247449658ac28b83170444bc11f02a11706044808303021704398c14f05a70b4c39880148b83060400c8ac300562c6c25d84c10b82225c53f8845146a28dc19e8a3a912f286c5138a1d143e288c2d2833d1e7121160c08a7f036e28b4515833d145d20e600782fb00b20b5c9608833864a0782415d0dd001d052e0d28a9b0fd9016600782fb00b20a2406e826480b3024c02c411b81c6046c0bb4059801e0bec04e80590562052c6284059801e027495f805900ce005c17d818118a2046c0a7882b002a07ec169482ba0c61cc641881b710690b4e41981b71071053e4208845002904960c08a21144a2874091c35b1861017e0c081b7146a28645188a3d1472060c453400f8302003c0be812500ce280404e809300be005c41588270246281c0db9013140504960be8181001e20ac413805f0e620ed4500814f024a0b341698a07140a06dc5018897113a27fa44bd01514ae1dca092c05f001e05f40c08731076a28040a7882b104e048c02f800f02fa060439883b51402053c4158827140e06dc5018129050a0a1c50289ff0306477c50486f5024a41fc8458bf901ea056458d8a7f09760d5a1dac2d703c1053e0be8181005227fc0158a090032001c002801d14fe225c0a782cd05a604ec502818309c228441f983b524ce2832453c35b17e50ed60be8181067a0ed45054897830205f40158a0915862c6c44b473182fa06040078321043608545008a03036e281c398801900562b0c53f8b1b1412225e25d8a0b067a2832398c05f02fa0604007882b104e048a270c3130622142425091cb034d04a617c918e801f13845e3802709c2017c0078129051205f425d810302b2036419082d714f2012c278c0a718520fb42a34129801e00c401384e100be0d54271828902fa13c40ac831705ae225444b812516a204a41dac3ed076913c62718289097e12d40a7810301b21034094835184360782094c17d14e629b45378a75184e29c2093c2230a8d003e14492c3006200bc01384e109c60a2402f817d001e0b342788a83150e2a040db8a7716462a141b28128801f00c4270828900be05f40ac8b1b09d612ec0818c2d01b229fc1a8800d001e049c025911514f61cc419e8a7c913b04940c18bb504760a7c5fe8c2f180513c6166817d049a13c445288a7115229840928183176a2e1c11d803f17fa30bc5938c0289e30b3418b81b7053e13c40c18bb5180608ec2988bfd04ce164c2dd85d90c5913c60be8a6314be299c591836514ca04a61ad8b8b03b62fca092c129024a0052270c05f0512019c270814b02fa027427882b105f222b445481b7113922b60be8049002e0a2408180d9168229a444dc1b7113113860be8895112e2d04081405f9136024c02f84e1115a0a240be815105ae225444b8103004e2efa456c4e1030205f4500806714d5138644d84e105a6024c0a844e19136024c0a984bf09761384144805f020603641a8c17d004e00c41a88a7f115a22dc19e88af1162005245bc8b7116a0052456c8ab115a)) (q (ReplayFast.packedGroup 6 0x27bc25884fd00222ae445882470b3e21ac168810f0936240443888fd11f20b1c4f88245102a23d40888611028e27740d848158022003440a49f190d627bc27e810f048e16e414884fb106346846304245845e0044006824511ea205616491c8848b23f443888150022003414c81110c2204e40d88e7f1d461fdc400829b07ee00fc86086e911f648c41228e1b016e20c406f88950996059a4f7c86b05a227b627d854493d70a7474048b7853e0a7468548b189fa21ac08782470b720a44961486d822221b420d86f4915325d44b885a112d121b6088829f1d4d21ae3258246908b220c19e887e806b00d40d542d1848e192c168810f09fa492a3c1c7830ec9206e27d881a821f13ec25b84b9021e013442282d1103714fc10e81e0821f12bc436886b097612e425b84fb045e13ac12385450a7e167c2da81d518720b4418c8271051a0a3c142810f110e2234410886f111621e444b847520061ff48268495169a17dc2e185c90a06142c442887d08be0e74061801d01f9043e2cf84eb093613f4008800d09f605fc456881b133a27444ef867508ea043c15482ab021204dc30488a90c55043e4ae88eb13a205fc24d8011001a13ec5b6813912ea043c95790e905760b7c0a381952075206e2cf849b09f60b1c31f87fd10024134374814702120aa45b6810f12ae27345a685c30b8e19a44e9410f8222043c956881b1f6522b60088009001a215c43182c70c7e2004374814702120444154814e8f3f27344ef879f0dd2200437586090c220aac4b848a9913a26b4453c08b0ac20f3244ec4c707aa014a44bc6090c220aac43d486d80224aec123486b89d6310c123484589f612e425b85449073076c957483385ea43d2415c73b04462d5c2c74825997a1fbe12c8ce4801f140c0078b7517da06745b945f58502141c2fa47e998760aca35bc0eb0d6e03ba3e5c16d01d51f0e09b82cd05551efe33f845500ba1c4461d848b05651e3e01f8d128edf064481380d489bf14a426f475f8e4e1ddc5eb44e78886001c393872d1f4e1dec273473589820b6c0aa47318e6232c411d8c7a8e6308e411b8c848e47165c29991dc8e2b0f84389c38d06a51c46207911308251c3e32585be8e1b165421791888b830ce42e046f5853e3a8a194c1eb06511b761f183ef17e91b6e84886328d3b005c34e46d382da2bcc07586b78512041a357c38522f1177e22990f68bab166c20543c9800e0f222e0c59b207915f6197839f201513c601f81db219e315a277cfe70e3d139e5ef90e489cb06640c344e3866213867d5818c834f069c81144dd83f615d2250c23709dd121e19887ee87930d34208437d83323eda189c41b22d10c461c18354861304d424942d38bc6157428e426d8b022fd2100c5990a4907d62f68744834f3e6c7f141a5865e31520a8c1ab0a4104b61128190824f165c8a9412583d60632091c4b7086d04761bb851315da0d7a08dc01906ad038e10f80aa81b3181c7fc858e81a712e415940cd8632027618b8240812f0bec0768174810f03b40bb4085851e040a03dc3530869016674791e91e8d014e24e80298e7e1e3c243400f80520a2456780530052003c0bf817d257221b44348059010a01ec00a408386b60df203dc0d905f20a24132405982fe003c0be8029005e290c0298099012e024c4348a4b10da4ae403884e709ca0c4c18884dd003a291c02c8a5101a61dbc03d809d0b8603340418a4d010e005406c826a819b21a4436807105120df43af8a9b034a07b41df8a4d010e005406c826d062e0bc41a88a49036e291203dc2890a0601ec066858f149e29342a480e186b60efa04ec17d02fe003c0148053257221a44368289013a293404392c6813b034c3b78809001e05fc0be8a47005200bc5218053149601c427384e506260c4418484dd003a03843f485f514a602743af8a9b034a07b404183be813b0df404e835b0bb6293a070c711162206941be809d03da0d6c32e8a4f0bbe2952069c17d02fe003c00e802900a64ae45258099005e290c02c8a51012e139c2728311209a1d640708a4d01a6027452a85c30bb2294c28585f481c305fc0be886910da021c00a80d9019a03842e1826a819b21a443685030a160332070d04d02fe05f427283110bea42a452940d38eb24134007817f02fa291c014802f1486014c52580710512139c27283110612137400e8555013a170c32e880b0ee20efc1ad8a4f00f6176c2fa8a52813b020c1be85030a16445c529408385120d6c52780e1020501660bf817d148e21a4436807109ce13941898311061213742848059034a07b42be87bf0f921f0c824876b0e6a41341be8083002a021c1de8a4c810707b4435828901b2020c52a865b0cba14b42e1826d22660bc40e18a4881070bf413685c30bb2419c52940598a121c4c38787350f860df480f8b5906b229342a483c880a700a400784e7062605fc0be801d00a60164525802f1852290c5288509010629348448b230436291c522809d0e1e1f0c2bf409d86260c440d281a703d6076c5c240838a1205f40bf84e709ca020c52a82fd013a407c5ac8a470a920854100409d85fa0a243e4873506fa0d6c52780e10bbe09b2041c50902fa05fc43584e709ca0c4c1888181049a153c02d857d0a5a1f243e5873515360df40d2835b0f521eb452786c9203a03840698fe3172d) (ReplayFast.packedGroup 6 0xef42c78e090b8617f42f889de877b15242b1856112420ef44d642a389f614fc275849b111a21fc443863d0fee1ff43b5904d0546163c2a485630ac221cc44083bd83d60ef2151c5811c12170c2fe85f11115043e27e84fb11d621bc160810f13da0b2c12286090c5618f417b880105521ba40848146848b004400691c8821f01340ed810f118d0516113860f013a05144668237047209120a2c4fb096e15140cb8195013a126c27782a3128e21dc49482c705360512151c4ef095e06540cb82a312ea21ec4b682c1047205fc33984eb09360044004800d0c7e1f1c3d78803009a04343a18a6903d21f14044890a8547003400884af027213ec27e8631053a0a7c6dd41458ce605fc82d8b0b20621bac151814489df02742778197032a12bc04e8673106205fc1638237125224f430886eb10060a6c3a143bd898e0f541de44ef846e251a113c09d044e13bc11c8934902f00241d6835689df13bc113809d09fa16fc307849b0472251c40b8877119a19cc16385a1032a065c0cc89431072249457090d70bb224e44a48463226205fc04e849b028a18a4374883b062a4374177889e9073065c0ca817f058e19cc12883150dd244c40a244ef844e027427e85bf047a251c40b8877126a168405b841f0846250c41d8ac7215642a414b901b0c062b6c277907d0dfa1c047e287ad23ee3eca277c4fb03aa076c2a2917b1a31089e307809d09de089c466886f01762372113c09d032a065c4188227128e02ec4dc422782fe126c33982c70c7e200c3a181e9046e094414d82269063027411b88768db3160429f44ef813a13f42df860f17862f141228195032e066464284ef10ee22344418183046601a443888030e860b740f4829b10e621ec82c82110596024c0f044ef813a13f42df8199190a066c702901b1bc2065c0ca8bc51786126c27789471372060c11989011062051437286e9092a0c5436c82dd04a207a414d886312ba24844ba828904222be2418c109053a25d416582a920720bcc4ae818b124113be5e28bc30f5e1f1c1638045053a076c31f88030e8607a427781ca848b23ac43782450f8e042414e804d03b6234c46386f585960aa418d81e08c1f02746e886f5047a251c43b8839095e20c449e81090222183c49448398b3e027449a85a1016e250c41d90a9158e0a5c855860320362b6c77d4831813a251c27e8011001a13ec25b84af127a27b441884af096e027443b8011001a0b2c3078137248e205604e892f128e0b1c24d8609054a2b5c37588f11002206c374804d028d1bd66e886f5102a12dc2578237013a126c27e8011001a13ec4a38877127a0b1c31f88010dd2051c02681db11e2206c16588318c6224a409c86111cfd205604e84fd002216fc73d8237126a205455c83ad1df5205604e84fd0b7e00241ab84c309163bea37acdd1013a13f40848237053a21dc494813f0492183c2df89351a2a45ec1d784c309123bea307c24909fa13ec25b84af0c560bdc82e44838596151223ec1d5013a0a7411c847d12520134087447d813a126c11c894710ee0b1c0a486e910021bac14f8bd0821f0b2c40d409d89fa13ec087886b048e16e414889ef10620272168d2a30455091647587af10dd03e60f5819911910276168847d054627bc258810f013a0b4423e8611136622c444380f9001a004440a8139048a13f455c82470b3e1bd41d687af083a076c736447d916227bc2588245102a03e40068011027213f455c847c85a3091407c800d002222c44f784b1102a04e427e8ab905a20a7423ec83912d9027607c800d002222c44f784b1102a04e4122886b111a25d44e88111013a279c30a82d183b639d204ec86b021e26e44f784b113a2003400888b1102a04e427e8ab912ea223408886f507ee271c12385b90522175c04e866881f3003400888b113de12c440a8139048a13f455c886b021e091c2dc849b01f222344dc897513a20b0c08881470dea0b44370847d07ee185486089c713ce175c22f866921a2030c16e8167118503e645889ef09622054087848301f225a44d981110c220b42241c00d002222c44f784b1102a04e443d917b116d0b460068011116227bc2588815027245ec68540f9848a0b144f784b109fa21ac08782470b720a4424d82d101f2090418b84830c22183c45d89d305c2042c33481470bae176437089bf12ae430426880cb02cd120e27e886b021e091c2dc829105a203e41208317048a0b1445889ef0962205424d896d114a1834265810d12ee051c33486e10b86175c2ec878512d625341fb80cb08c6113a07cc2d1048a003400888b113de12c440a813909fa21ac08782470b720a4424d873304820c5c0bb80c309060b140088009001a23f437280f9092a00740d5829f029e234c05b846f04fe03ea47ec011001200340a4829f016e053a07cc011001200343728495053e053c05b846f01f1120e0068011116227bc2588815027213f4435810f048e16e41488241062e05e412282c50b3e126c08380931fc213f41688011116227bc258881515720a7c4b684811a490b4612282c5001a004445889ef0962205409c84fd10d6043c12385b90522167c24d81b10fee20043c686e9028e052405b8241062e0b444b688570216041c45d8179012622da168c01100120034088810d029e29a485480df12d613141fb8482848b))) (q (q (ReplayFast.packedGroup 6 0x206c304862b009a0bdc1548109026e027445381471102223426382c1238d051e02884b9096e09ec24d82bf028e1b9c374876710021bac4ce89ad07aa0e9204ec051097612e4257827b0936274444382c115a500ce27d800d00a212ec25c84af006613f400881390c62065c151896c80a300cc27e80110012027425e84b309820d5c2088149090626cc02888f905b2191c008800d0779014604e84bd006600241ab8011098213f425984110292120c4c98883001a0754028806f1a1e09ec019823b19f1027627e809d0b7e130e13d80331db608ec6e1427b84f600cc04e84fd0022002400684bd096612e42608357127a104449a84830c8619341ded2af048a04e213dc033013a13f4008800904f616fc49a83bd097e12d41ab841109050ef604e827b126a13f42df803300120ef427784c316b6122424144c384f60274008893509fa16fc01984c289df0274008893509fa16fc019824909de130e20884c3075a120a277c03300122d6c2458482877b0274004827b126a13f42df803312520ef45ad84830912122c1514483972a3b0477084231b890ef604e892910ee251c01984fd0022003427d893d027218c408886111ce909ee019809d09fa004400684fb095e12ec13d8929027218c4151c29d053e39d213dc09d097621dc25b84af09f609ec2a2419789fa004400684fb027218c49574149813a13f43874033806612fc26084fb0a8a14fc10e814580ce0ed2087c2371be900ce0a48033028a13ec08784b7095e15140cb827b89fa13ec16582450c560bdc1514197813a0524019814509f6043c257893d001a251c27e8011125218c409c81110c223a72087c033028a02740a48947021e13f427d85bf102e24d4241821904f607841de8317063e06b40cb853f125e1e4c28c8581128624ac0fe85a1067a241478081ed1e81065e04e84fd00222ae4258819684f7027449a84fd0b7e251c27d804d22f614fc13d879309dd120e04e8149126a13f401981450b7e251c08784fb0a8223c4241879303b613be41d8943016e16843e343bd84320ef2241c10f08fb0a4c1eec02f020d0ef616581e0832f24f427e8011001a13ec4948631027221b4958414980660514087809d09fa13ec0a4853f096e16fc11b819684f70a4c004800d00de08641de419789fa004400684fb0a7e150425b8ab9096245ec10c81e1059618c409c81e9053e065c4ba89690b4e3a620a4c10f04420f7401981450292043c11082bf0936218c13d80b5090606ac0d6801d0a06145c4ef84750c5203fc37190cb03b61fac48085f70a7611f2241c0330292051443180b504f6027408784fd050e0a544ae89df0b7611d411c8dd904ae096439c90cd0be5052608782210066051427d81490a0606b418c831f052a0a4c27785790b46169c4da84b7095e1514241879e8af31f1c3d7804d03b6042414e81e1055223d2277c49b09f608f405a80bb10a212dc2578545115a120e026881a8293043c1108033028a027427e8149035a0a542dd8471846e08e47024149821e088401982bf028a126c28b851908e2261c27784830ffa1ffc40084950ece1ba42bc8999096e26d429d80bb11fe076c0a4457989d6126c1ed83a5009a038c00e802f10be09ec859448389f601a437589b50c1212dc25789cd0c22120c4b844ef821e11cc1ee885e88e3126c113847108ea211c1eec293077b00bc0d54033821e027424d887700660f7444683bd0a06145c28c888b10fa11c411343bd821e00cc1ee84ef095e221c04e8877111a0b041de8221093606b40d7831904e20a1c14a8293003a225c43c888b104218f423a87fd209a1254566825b01f913be4468221013a21dc24d84fd0b7e220c3c9806911161ff413e846d092a089c28181ad035e0a4c00e8821017203fa1eec10f00660ef40088009001a12cc25e853900de21c432381db048a04e445b887a877b088404e887709360c7c0d685030a2e1464445887d08e2089c327888c844f09f43d585a3189d00ce04e8877021e13f4008800d09f600cc446853f0a8212dc258917b043216fc44181e10b4e0b2c09c887b053a3a62019c10f0c8e002425c84bd06ae027400884b3110e13ec00684fd082221dc0c9864f0c96150c12281d502724ac4422818510fa1be401986a500461cc2087c09d09fa0044004800d021e12cc25c84bd08220d5c0a28877110621bc43f88870c8e060c13c887105b2091409c887b21d20adc0ca819b053614e44448677044e1a6c349864b1771089e1ee857e828b05142598647044e0b3c12242278022191c259800d0272002425c84bd06ae12cc27e80110822192c11b81e9053e065c4b48e991b62106c6da41e9847238320cbc29f12da12046f74145801212e425e8357013a004400684b309fa104449a893d028a04e449486472562192c436414589660b3c3238244821f027427d860f044e12dc2578145021e251c43b88cd058e05fc0ca819703360ef40f48483890609120f4c09d128e19cc24d84fd09f61824315863d05ee1ffc401869b0e8607a448281fd0a92158c2bc8940877b027443b831b06420914151c2a902122052087c145044e12bc25b84fb0c1e126c087819703361514275849b09fa004400684fb0596206c122804d0c1218ac10d82f705620aa429f8109026e08dc11c82330546051c3e386e10dca26744e8876b209a) (ReplayFast.packedGroup 6 0x1604869486b86623ea48724865a17a43ca431c5cb122d215e11c893881af1b9c06b484984b6414a41cc911134e15444d740d781ae1b8a418c56303f91b86861816a81af20c414882970dc2035c41d801f07e224aa370c297052a1a4c418829110720fc449583f3128214842848cd68d2700241f8803681af0fc4370829705160a54418869301ae0c7c18c88570c02089442448578b0a1482424c857003e21244b2485780220024006814f10930aac1f98bf4904b13ec1f985708dc30a5c145829510621a4c192831903fa1b84412884707e2212442b88350aa60fcc42d4857803e24341f9855313052126426801f12f1211e79181a11d69209614a88248d2720fc1f886928dc31b840c5801f07e22432422ce510472388241cc0d70e6120c614a829705222334145831f06321b8c41883f1105a0f9c46d818111a213f4008836711aa11cc1f983ed11c6236433b822511a60aa415581090c1222744708627025e123c2f480e908b920c614a86e301ae1804412c3f110430fcc29048179c5208e4734481589f6150a06bc6e701ad1ffe12d825719811fbe3f78c928e831d0441287ef9916066c64647418e8238743e2c1a11c651d060cc87c48dcf00cc368c3e70565035e2fd803309fa0a54148831901ae0acc36888db09a6133426388ed11be2384334861f0b7e0ffc22d904f08691b4601980d7056617ec27e829106321b4449984d3099a131c4a48939127a19a430f85bf07fe116c1f883668da30a5c1458291052a17ec37380d70e8200cc15987ef0da2134c3ff46d18da225423ffc03305660fc406b84c7099a0a2c14a85fb00660acc18c829705221b9c3a087ef06ce1b4427e895712be2554334845b0c3e1ff61ff85be8fdf007c3e384d3098e0fc4349898d12fe089459089648f8f0fc44bc47c5833a0964774474180220024006883f1076213426984c710ca215c59087408f8736f40ce8dc68e8308940a746e987d20aca368c6e904b21b4465946e9994608dc63e46d1846e096464345ff833632dc1b98cb88853066c63e4143994e467465240d78dce17fc0198295052e10a437487c701ae20b40a185b10c9b0acc19ec4fb057f0fcc0cbc3ed0a7d050e37488470066214415983f307da216c4248509067a3bf466381991d85035e21486e906ce17ec01984fd00220a54148828b052e09c418f83250632065c0ea81e100ce013403587c305561d042d8840f0822118424b80c30212035c38787c501f61b44818814310f608943264143857e050a3e2c46f08e625ea06bc8cd125621dc49a801f01ad1d0601984fb0e811f0e01984fb0c821d0629f82c387e60aca0cbc4290bfe1b9c37483670bf600cc27e801109f60a54148828b052e0c7c18c82c3032e0aa487b848f221a16c431582b308c219b41f980e902da418c2b8419786320c7c1458291052a17fc2fd86e708521ba416184fd09f6065c247910d0b6218c2161c2ab0586249446689291256007c93b874103361fba3a0c29f19850b0e3e282c311ea25344b28183003e32cc12c8ca285870b0c1128692858749dc0c1822511e5065e019829105160c7c0aa819710ee21e4112887a832f06042ff86e708521ba414a8291051609c41618197016a02dc49288cd126624a449588f1126a083416f847307ae16c44a38673095a1d020cbc7c7032e1f0c46689291256007c14e8c788f8f002486247c38f86060c3e2c8d1044a234a3e1c8f3044a23d23d7c8c9030623ba214c03308521eae1f682b28ecf095c12c8daa8d27234400f894e88531b9c2fd85ff0b3e00cc0088009052a0a44145829704e20c7c374835306ce01ec22d80ed085220fc41d88471092214442a884d067a0d6c34982571c7510a61b3800906a6004407684290f561d9c49547ab8f261f1400f8cb918fe329c8f18cd088530d9c00483530066455c3b384290e72056403387ab0f5e1f0c3e2c8d10192237a3e1c01f030632ac0cb8ca5230232b23d7c8f706b623ea3b3c94f11aa25f44bd80c90dca02e43b381968f571ebc1ad88db0f5623da3d7c8df11f61eae00f818319151e7e3cf8955018a22e23cfc0c70192228a3c9ce3b1c8a0de46474767833231da214c76706b6236c4c8842913411d9e46f89b1132a10a600f833d08511ce643e888506b62202387c0b9016a220a374c03316a51b9e0198009052a0a5c5ae46e59c5a38e42218e308dc700cc15946e1905a062c41a46939d5608dc6e640d79076035c494464d91e6019c43c42c385760b0c15f8ab485370a6c26b864c8c9f0f94159464d853a0a7c321c16724d6196231fc677041e1cda314c4d109ae2722308c5a504fa17ca307c2f1220d17c6008800d04920bcc3e14579a23215b2066c733019a07f229dc28905fa099a28cc95506b6253a277c36709870f0415944c187620d5a257c01101d6442407744058332138a1dec1db08090e9605d80b910410a8e27e8247051e49ea13dc011001200344b6810d14d109161f483eb0a39065e6de8dbf18f6371c1bc819d11a902761cc8097032e329465383730139065e04b819d1d560de404ec9870a0e260a04bc8e311ce141446a4051812e05e2019c4fb00a212dc25c8033013a1512019c0330022014425792bb098505266e5823b1de5051e4bb85551215027627d800d00a212ec25c84b7095e09ec275849b09fa004416582450a7e)) (q (ReplayFast.packedGroup 6 0x170c0088009001a182453488b9118a21a4459889f05c6133c16d86590562412400788930432084c44d8894801f081433882e32556003c02d8223117901a627e85e920a2035c13280350c4618242e180c300d20044075905100622b1a034c069139223144bb89af131a1344170810b06b611940b384510f0e1bba034c2c7086601a44b28395115510ce45c896b072b042c321406980220024006846500d229a445982e306b629ec32c406988ca190c533810b1012259c3c3835b08a100d682880d709fa17a42e1803309f61824316862b05e20994061881b047e00d41ca870b058e10cc034898b138e230c4d6846506b629ec533443390d22214163873910fa299c2328a7a872b04ac96442c789b20b1a034c035006613ec27e862b103608fc2e18609095a1c2c03482c789b6133c26989a312f901a682884fb09fa18b431585e905e2035c132881b006608fc38584ad058e05fc01a86710186170c30480690c7a299a034c8b9116620e44554035806613ec27e862b20a200442f480d70c5a0bc413280eb103608fc1b580c30b86272446289e7135e13440be867315260aa48238321056a0b2416689031292223c2568839131a0fa401a8aa911da09e40c1806913760d1c2199265072920e6232835b07ae20e2549c673006608fc4d7812b0e160acc447898d07a612b4232835b107336bc39e46438c520bbc32141639072058c2aa855313b5268e4d188b3135e1194549481b89f6414406b84fd0c5a17a4178881b0a892c6e1f383f10f8e22ac4c689d31219206e16581dd103509ee13d8111021622ea588c6770cea275257dca7515f606840cc8efc95f7050c66345ff86020bcc31641438bfe050a57cc2f5025e05e22bfc20f0afd0efe1ad83be95030bc4133488186060242439c25b21751f0e6bb80f51b0d10a62148a810f851cce0ad843d0f3e032c41f4657911e21cc4e98880843b08742c7463789ae49b432b4291961618da0efc6410b2616e40ef829118721cca576c4b109251cce61285310c8215041f585930b72077c3998ad789620aca399c29114be30bc17b82c90e660ac2569ce1b0cbe385a568cb631f912b3e8498a529587005c7d84ab5853a187611c8bb71f91186e30e861a9563001c8954a9b86560da2546c529140e07c4558871895171d2c3bd8b8c951316642094a87870a2afa542c1931f3d16760998f9b0b391c561c18714950700e41a0420186720802540c1990342375253fc23b1dc120166d088051b5529f60d0847094f720243c384508f270d6c3c948058886369231ec8050c7929e6152862c94ef0224888424385aa090a47bc9491266227c4e989048f5f1ebc0c18895120623dc4e9c2eb13a502d605a80b7126929d653a814306f20dd47654a75994a3b0c0ce8eaa8853320c2148c7a94e719c48254297852e1812538ceab1d660dcc7564a6f9aba06646364a6d94d6211c65f4a6b8332066c6714a5b9b8a08e46fe45b38ce20b8c52d92aa84870a442d9824294cf0bbc32c4a6587860e041b24a63833646c2530c5f91f9e48d42914a5f8b2614c482247bf8b321efa52ac42f254d294e19884f494a31044527c42b05651ff62ca86230ff929363998a1894970d547e783eb18851c561b3871522551efe05787be879310bc2ca834f07920d52524c897155e0b340ac4a47958e1792522c0330fd102361f3808c94871a1436380ce842f14cc5fa8575042e404a51ec337199d28ee59d80d50d9b1b343ef4a398e7602a451bc3ed0a8528d610190df15e528c62cd8339206528be0229218945b056c21e80ee9457001c514c453144f104c512c40f1876499a511c52909e9288677d81990905287e10682bd0629287613a80c901f5286e1798afa94330b248b0423f87c20aca034c5a700d202ec11f4a158032406c5488b65096e1c541594a138706114c1b44a11866e1402345c68b07f1283e11d923f21d9283611491d3017d282e1d8866e94130c5c19081fa940f010c8714a05827604dc1668b1a811b02348a74a038472076c5b3459d83da1672500c28504ce0c5c12149ff84b242fa4fec0d704c2179235ac6b5004927ee4fd8373193d27ee64d8e9093f3066c12c91b082f704dc0bd813893ef160c1e08571134215b24facc2b0a2507d612c81f493e743e476f40e581ca16aa4f8c9ef1ca611547a749ef88a6115c72049ed860605da213c73502aa12d421348c7899e231a441c4cf11051b3e0da82e109a2031c36790c102cd088611082870561277632f85330add03861eb80e08297141c0a585f493a7135c03c855524dd212614981aa8dc3407c03c82eb0dc10efe1ec8553203e40ac1df40a7842a029a3b3c7671092367a4d8c595215926861808668933308dc11d8e7292d310ac1a7892f06c60ebc1ab90ad003213dc2cd8599232625a42b289958a7e30d42a1496989d60d8c8c98ac5015615bc18d86689283066449bc2590f6124be84c840c92033fcc7e08bf68db314bc32586d891ff0d5c5a7834e91fb0bc457d48f9847a108c49b46eb852a0ac2036c17f095a01b437548f18a2a1812475c00706a523861708168918f171432c48b18b62180a308c0c504ea03f2236c46d0c2122b61fb84c51f1d229e14b810482f70bd40bd489d81ba05da44bcc1b14ad222625b86e8910f0a5c30148838b961962070c4cd01c121c62eb860290db) (q (ReplayFast.packedGroup 6 0xa0e1128e53018a032c42a893921520a8a095c4fb09fa18b431a805b001e00240958edd050608a439287990c823dcc50190ef1a5a130479d4283801e3b74118c2371bed04ae00884fd081e3d8202dc0350c5213f400884fb0c12016c095862d046203bc4af895514ce203440790490de6253414d8733010a249415b82ef0ce205f414e8bbd00e2040c138829320c61d0c0f382c6846313ec27e812b0c6611e4316805b082a00d400780110c1209ac06184af01d60a2413388b105ba08c4141829d12ee242c0f681eb0c6d0a0e31a8eb9156a190479542318c5205f432181671392248c4bb89e30dde430433a8467209a1e1c22783fb0efa1cbc11482b704fa1cdc2f981e504723ae2095c00f002204ac07dc0fb01dd04ae14c805b006a18a40be800f0c1209ac4af89550ce20bbc533880d101e1bcc0348733010a24940958bbd241601c475c8e7d046208cc1538743040a079c0fd89088257016c007826b006a25543998085124a04ac75c82371bb504ae0078045025509e6554909483af08c41198a72825709ac40c922a80d318a4135895f14ce203437982ef1c72190c0b5810900e207ac13c890880b700d40be800f0022093417380ef050627240658e39049e01a40958109057a240c0eb881700b625220ebce2903ae2f74304859f0c82279c1628fbf0c710af671c82cb208e0c6418d82f303c2248c0c581eb11da354c04981aa82570a644e484150c5238640b390f70dda1bbc72c8b0b209a0af42cf812b0b620b3c4f1412b89fa13ec304862b13ce04ac0d8888e857b38a427e84fb1cd2205c52c861d08f2461a034c4fd09f618b44bb822500d22522141c4150c5213f427d860914ce202482682bd1c7238a43218283049e0a6c316896b0c6a2ad473485b112e20b3e23385f2857b0314065825710aa3ae4042812912710a0e3148a67101a1bcc1738e391c52190c0b5810900e207ac02d82790252241213cc2f314120aa202dc2c905520c641204035801e182445c88c500b609ac45182e90b96220c4048495006a09e4413879f08d209d450e80fd1c7238a40cc82371126227c14691a084f3003c462805b006a22e4304826b11460ba4441880f0b9619c4042889f04f209ac451827317b638e471482330e8607940eb8195113222544498293143509e645c826b1146172c12b8eb9025308dc3b34035801e016c01a88b509fa13ec3168011001a0024534826b1146089444f80698b6e091a02dc035116a231433888b9099e003c27e80110012003427d8609018612bc07780eb1132093414482ed150218b43198a69116211e445f85c508ce231c404880f209a1e1c22783fb0efa1cbc114827d056e17cc60082390e86079475c4035918a22e400784fd002213ec20a840f00b600d431988bb07ee01a413580fb9f5a2a02034c8b9002203bc45185cb1e3e095c72c405b918a22e400784fd002213ec31688c300b6035c54080ef1146172c034859f0b4e45c444f4069882a13f403491a10b7d016e4618415117213f400885b9117e16842e2805b00d2183c07740699e5609ac73482571145016e00880eb104e09ac3cf8e68806b004427e8415081e22e423188c5001e002400686090c4629a41718035117e17144638809209a1254236889f00b603ac413826b0f3e2d341418e59083e03ea02dc415054500d6121889f00220034004862314d200d411288a2806b0044007826b01d61904443400f8dce414401a824301ae13f42f485c30066003427d8609001e18cc16782f10552099408480c3056604a4048805b11ee05f43148643135e248c175807902ce4304379806911da09e415e853912061ebc5cd8a1e857b09e44d7892300f20bac27d857502c60e541198d6280d313ec2ba82f10562081447e82211206058c15e8baf0866358a02dc2f104ca030c15888bb1172131402d821f1125016e45988c511320bb42aa865910161a6c1118b1b16b222f2007d051006a090c27e85e90b860044004800d09f61824311800f05ba0c6c17c85750122016c53488b9118a22cc44f8899099e19642aa880b0d3601a444982090b662eb40f58c1480d3035c0d685030a2e407c45e405b81ae18a402d81ab035a0074281851b0a2e058c1df8a671012202c40687590d361bcc034891112f2269c1ef902080d301a448b890d08ca0f5c041406980d2407c4b743bf8c5227244d78923131a276c03c83be80b718a40be84fb0aea090c02d881f12ee26bc4a488ed1246082403c84d925564304470810902161cd444744d997362e7c5d78183038627a202dc17d0ce2299c40690490de6016c16380790aaa01a46b18d6f1252234c1198195086708c439b42c7920a2324219820f041a246c29c88ee80d301e414e88e080b7259c49988db12220824955400f806a188c828824301ae13f42f485c30c1209940618069001e05f4314805b058e19c41778a67101a4124379816b00e2085c0ff865711ee0b6c15882050866274c4b392ab11b510ce48592ab11910b1e4bb8949111e23b417082b705b609e41ca8539253e0b1a1cac9af02fa2fd44ed863f218205ac038807903fe248a02dc00f006a414406b860900b625dc44782db0562086410982c7920606dc491405b8c5213f42f480d704ca030c2e1864305de299c084880d0de605ac03890150e6a195a007d051006a090c06b84fd0bd2) (ReplayFast.packedGroup 6 0x141c1198f9085732c4441d885f10b617d43f682330e850a4644c80c7106909f60b48291018e22fc44c827d11790a4642f885b106a09f62838ee703da3aca0b4c7ef1c3a0674712412b89fa16f400483550256120c53a897a825710a427e85bd00120d54095892b14fa1cc2095c4fd0b7a2bec11b89351286108c20e850b1ef1016e01982b3001e004402d80ef05fa03ac14482670cbe04ac45c82fd04ce170c2ec89c320ae245c175867502fa05a415881ab056a237c14082bd0e861fb41068b3d1382419c1f8897c841b148c1f7851e82d3245c0b4820d11be026c13e858d0a3d09f611081eb03e2211a110c221033a06846ad427383d607c479142219ac206646b6420d864213ec1108219035e09142a14169843e245c2c588df1386270428f850719c607b465e412b9172003c008805b01de0bf4075828904ce197c066891705d617644e18609025625ac3108627149a271c4df8939093e0b042d184cb052209f40b4412b85320a740db88fb187204ac0f3c0a3056104ae49c89c309fa004400682d905ae271c2dd81350b4626646dc40cd814607f202dc8b9001e13f40f3812b0cc209944aa85e5041a04ac0f3800f0cc209944aa805b12d622e41128939019a042c9618884819b016c4b5812b03ce003c330826512aa089449c865f002200343048e2f258604d456981ed019a245a106c0c505c504ae02d820d04d625544b5812b117209ac4aa80c5010a2152106c1e700b609ac4aa896b11720044006822512724b0c09a88850216384c12c8e1883cf22e402d896b05c205f400784fd06320c9418f827101ae270c0f38855041a24e4142828d12aa1e7c2f288df057a09cc15d82b9110a23ec03381e0857b0824107891710622702139c4750cea1d0c2b987ed003a1d0428182470b3e17da106c1e710aa035c4e18675064a0c6445c805b12d60b8400782b7041a09ac14385c30cbe237c0fe891704123e4428185070a16270458b897c841b016c4b5822512a9079e02d896b05120a3c4aa812b844a24e202dc00f0c42271c02d81e705ba1e7c42a812b01ae0a3c165412b80b6003c31089c703ce0b743cf812a83cf22e400782f70c4e26fc14884cb0c42271c24f860903ce270c06b826512aa0b9c8d08939058209cc0b441e780b622e400782f70c4e26fc14884cb0c42271c24f860905e225543cf82e704ee21541068169056a0b04120893882d319cc0be863b0fee200c860874302d2081403881e705790836339817d051e0a4c49c88df058218ec3fb880321821d0c0b48209041a01c448b905911f50bc631089c70ce60bdc0be826b20d2099414385c30cbe28640fe82710512237c49c891710aa0b04175820920de2d32171d0a910a90b7613590690bb22864165c9c30b4624e2148c109021a0aa4166888480b7003c45c829100b62552148c627137e18844e3849f05ee05f427e860904d641a413285d90cbe28640fe8271138624e42dd89170b460b0417582cb1c6d016e173824d0c4e26fc31089c7093e004427e841305ee05f440e86090252016c1278291048e24e440b82c10cbe0b2c11c85a71c46461471342cb8ce618ec731880303da1d0c48b820503f90a4626589c7093e167c165893905920aa4084816705221bb2165c59f138e19cc0be84fd045e0b042dd863b01ae1fdc40190c10e8605ac10281e500e20af61588a09122d016e00884fd0c4e104c31082991c7238c42f2865f01ae38d429582bd00b608bc2df84150fe10af670e8e3722e2215a094c2591c5d016e115872d0ef60fe401ac41503bd003e27e801109f6003c02d82bd139200d4135895504b2096c2e389c301ae04a449c82430c5a18ac14c917108f216d42078e311fd608aa094c26b12aa096c12c8128806b00d415e89c905de18a400784fd002213ec30480c3095e03bc075891705122a04316896b053a06dc0b388fb0de614e440689c10aa2196a162c9770b8a25c215ec05b006a003c15e826b0546075c16582c50c8209ac15181d705ba172c17182c50b3e035c01984fd09f61824315895d02062c0c399883f10f206c48e68ad885c7172c15181d701ae468449242dd84d60a8c0eb80d709fa00444af825904b604a44a491710b6a103c52286e4825304a470e42cb80b6003c15e826b0546075c27e84fb0c5a090c165895f12ee08944a442cb80b6003c15e826b0546075c27d84fd148a18b412180350022172c16285b1081e42a41358953124a1ccc41f80b910090b1606b8602857b003c27e801109f603bc0758289150218b4320805b001e0044075888701de2804162828909f613f45408633148a0af41658443059f0b3c11b82391bd10b3e9208dc08597296c163ca7f046e296a162c9490b8a250a15ecaa909fa0044004914d0d6e0e3c153c3a706a50a8e2e285c912bd075e4f185cb12b504ae081885481f700cc00686d1012101a61f9856c80b700d4007801100b604ac15180fb0532004427e840f0c521824135806912be2554533880d0de6075c5de82a7088a29149058f0c854f482c78f41d78c521824135895f05de01a414c801109fa103c0be803309fe04241538f1f1dc63e7480b81e503ae249483282c902aa255c0868878854f011414c822d256a1cb2151c00f002209340778e5304ae3c62141c0450f9d04ae007801100b600d4095824d01de0a0c4b580cb1ca5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c1f888bd1156148428482731ad90216029806d0dc6016c00784fd010a042c08286610cbe17940ff8265050e09c41428289041a1a4c09480c708d2044c44941298d260834416885f08ce044e1f981ee820b042c042805300da1b8c02d800f04d609f484e826b041a03f4082801d0226228c45f827708ce04a444c818b0412052c79288bd0a160fbc455412984ee0c040ff81fb0ac6081445e82570295044e10680cb12b6119c0898395050200741048129056a0594336831b167a2564283814b03d636520b2c66303cd04a610482eb050219d40be87430fda17d41f98958822705f418c8325063e0a3c831866d124a04a4484410584d603f4106810506320c9418f828f20c619b4089817d019624244ad892502530bac09488f303063ae40f58d6482530f4c27d81e10756160c29f89590c4218bc15b894c8227228c44c87ff03163ae40d08f248217014c371800f09f604c418081650ac60fb41eb40fd91a2032c449408580a601b4371800f010a0fc4098830102ca2ba42b1851d0132397c0b481af012d021600782f10216014c03686e31876016c089826b1c52391c71c8d5302fe010c484890b113224741738277044a0a742688467080a24140b386ef010a125407e88348227042c02986e300b6003c27e86610bca09941438271050a0a24106869302d2224c41688d3119a232440981c5036e0a7436782371c3a31546a3410b80a601b4371800f09fa0bdc0858113025224740bf85e504ca0a1c144820d11ce1a4c0b4417f9c7207ac6a941298216014c036812882171b8c00782f700a601b4098810b02cb13f433681fd20d21792098c00d07ce0242089c05300da044c094c10b03fd044e02d84670226131437184fb001e13f417b862100a601b461d83d3025204c41f083e907d609142b882270cda127c2f2906904ca0a1c50c827105121a4c0f7882d012e19f2098c4670cea13144ce88af1ca6243c24f817d0cbe0bac1e8824b00f22642094c05b08ce19d408986e3001e13f417b805300da30ec24e8e530cbe17941e88265050e0a24106869302d2224c46d83a31191044e007862705ee188403686e307a6016c008800d117627344e8817d09a219d42338113132e12a4274878b0d324134566893d05920aa4084813702ce059496182eb05ce01c414290631211044e02d800f0c4e22ec26889cd0dc60bdc029806d07c20fa41f5817f20ae042e5748e5280a701b437183d300b6003c01984fd002213ec30480c301de03ac17e828904ce197c2ec810b0826014c3188129234219cc2dd81131176273449e817d09a2119c56687eb0f3a129421b89b282270f4c24f81130362119c2318130836305f424f84c50ce600cc3c588ad209a04c45668437126904c601984371369044e45f889f08ce0b0456685a30fc5014e17e86090c420f9c1f6905707e60f4c1f88b11001a024415d801102760b2c16e817f00a622bc45588b3117a226424e8553187a20e2029c17d00a6259c4c8811305c21274098405382fa06c4485890f0226014a16ec00d0122273445f891d036226a2165c46708ca261a0d8c17d05d601e41258d5508f6361a0bfc8bb134a25fc4e581b1123104a61e984fd09f618c44e889df2342131433a84670b7604a41f083e907d6415c1134129918605f4019899d093a22b421b89b88217003c00880ef05fa03ac14482670bb201b4371805b00660034304861f0c4e042c09483ed02fe04f418442279186277c4c589ad13b224840d8c5050dc105fe165801101de03ac14483d302fe230c4dc888d13be26740be84d109464b0c33a878b128e4134236417f8596004407780eb051205fc0d884d1057622fc43483e507c64b0c45e88ab113e141411341b1802203bc075828901860f4c01981b10212124a0d8c4fd0b7213ec0d8903f0a8906c60bf81b102fa0c3445f88b5113e2b342d087e28597119c23189b48577134426688b2836319cc0bf84e90f161e7434c904d100206c445f8acd113d06c60b3830505c222a431d417f894a12a44c94129806613f4008800d092604d48f784368217003c313861f002203bc17e80eb0512099c2ec80c300da1b8c02d860907ea43dc56d810b025205fc434888d02fa1344445867507a6113c3c2873d09520fb443f417f802200cc35b809f02a504a6233846507e2261a085c0c307a60044094817f09a2042c17081670dda1bbc5858787089e119c23289df130e06c435b859f071e45520bfc17f07a622fc461867508ce12b47c784cd07ce22ca094c17f114a25c44ba84d10cea119c2568f8e80db003c00885c300da03bc29d80ea80db170c37183d300b6003c008826b05760fd487b90950c3e189c094827d08921104165860904b62574339806d10f10b2e62e831f020504a62e1812904d6253416e88a305c20b2c6a2807907290b2e45184d100e20fc40b5894f0dde11941ad878708990aee2e1826b0dc630ec02d800f001a13ec15d825905960b8c22183e7077e02441f683f307af02544ca43bf9a9a07ac1cac90905e30c0496242e384d6390c1f8894f06b60b761f389508597206415742bd86ea235215dc6e50576111c2258f0685773d842228f0c857307b46a84291801237720b4c7ef052205a213ec7330f3e209a0f7c27d14da07bc3f7829183321f120f7cb7516220a4410481ef0572031c45f889f117a) (ReplayFast.packedGroup 6 0xacc03dc3f3146d01ae0f68d78801f00cc5a9809d001e027c371400f801e0234035809d012a1b8a035c0fd03fd003e004809d00d60d4c10d81d500f6003c21e84fb012e1cec0548085025614841f383670ae2047c486891b119229d42848afb028a044c073411f83e2051446d80791125025e03d80fa810b002403583530436075427d873b01520f9c1b38571023e025c4868d6b025623242908085033a050a095c1af20ea035c28e409786ce025c090812906ea07b46b3412983da35a2090c9830aa625e208fcc731ac635bc6bc8d81033206145aa8b9c812f07b46354087810e025a07ec4fd09f641642ff86630a7215b2073c085197a331c29581a481b735b40f68d92816b0c94083409d813a028601987aa80bf017c148409d80660b0c045409b8b060aca045c4fb011502161108c7080f700cc27d807b010a30a415983ed0136022e045853e813713ec019807b010a0acc1f68c290a85021603d808515f200cc004800d05660fb404d806f024205e45958317084d026e373803305660fb400483f106a6027c1f9807b01ce026c0ba8a771656036c041409b8dce003c01982b307e20d9c050808501ce13f4247845d08b605bc04d861f05b2178c06b82b0813700cc326408580661b4401984fb010a0afc15940858136027409480850066056404e807b09f600cc159809b0252028404f80671471027627d809b00f6039c01984fd001218cc17a92c505660fc41f683f306a60274050809f154e035c041409d87e60fb427d808b0a85026e03d84fd09f605e459582f50c65022e16c8350810713f42f184fb0aea0d9c28e8163035e027446888e7012e23b42e38f8080f7022404580e7006613f400484fb05660fc41f683f30136025404c812f00a60d4c5a5807b02c6020c06b81510356047c29080fd05620bd40b881730c5a229c12185b1016a462c6eb8da7085214da07ec00f006613f427d864502ae18b431582c90ffa124a041c4fd0a3a178c0d7809d11da234447380970b8e020a03dc4fb001e00cc15983ed07e20224029812f0132025404d83f309fa0c0c07e8e090a3a052c06f845702da124c03d88330c620b541a8854280f706bc0048353006613f4930807b0255052e007803305660c0c22e89ed091e05fc18f835107e6052a0bfc011001a0ac455380850271054606b81510c0d036e06b800f006613f427d817f03ba180c43882f502de115c90040b581b602d443b40fd8bae19b2073c03316a6003c62680e704d60bec13282850066176c58082b3025e117488680fd00120a9c8aa412f87860d9a095c12b119a06bc123800906aa1cc416781c512f604bc46e41c589062884238837711a906de4a889090aaa257a042c2db0109055e27e84fb0c8a29e205ac0db016a20ea097c01f14ea29f441d40fd89fa19042dd400f801e1b8a06dc3a50e1e2142041c1b71f01003e1f984fb01fa035c1f883ed01b6003c290821f0356027c2a1864903c1003e041800f01fa035c097414594da051475a819d1dcd04be30384fb02fe1a1c27e84fb0a7a18b431582f5025e411a08fc03309fa13ec08f81570c8a0b34316417f89f645f208fc4fd09f6048408f863281fb020c00784fb01fa15bc2b683c505fe0f8482c881481fb003c041817f01f906de7928ee919ca34cc0d8c19903b616720cbc98d13061544486416582ca075c4e1417f87ce05a40b1847d07e214740bf80871ec905fe28e84fd0bc205fa07ec4fd0106178461d800f001213ec1f883ed07ce14741a9856d01fa1a4c0b48163013a05fe47688e711be025c2e28f8082d30bfc82b409d94da027477340fd802203f410f81af01da06b404c915e82cb0a8c4e485c712a903f617d911e810f021c4ea8509130d021e283850b1305020e00783f301fa020c0438b2a828b32bc5358cbe810f025404d83b50295020e07e808707e6003c041816d20d205140a5c4fb146d03362838980810703f4007808505b60c0c04190b5019a0ac405080fd001e021416d803302b104a6008800d0c3e188409c40fd81fa187c19e40fd87e60fb427d853f0022020c0078303001a188409c89ed1656033404d86490561021e041800f060613f4008800d0bca035c19e861f0c4204a409c8b2b01fa021a094c33d09fa020c2f2800f01ae0c0c16d82b1006602840ac411386ea0664784408589fa13ec090808481fb026408340db89f6065a066c4fd13f9020e007830301063822042c11f0c61020e1f984fb07ce01b4044857080db13ec1f392c50ae1016e82c854280a70f14412400f80b601b40298085001e09ac72990a904f9003e04280d700a61b8c61d805b001e198432f85d9019a0fcc07e808301b6084c0fe40db82620f42041d057010622cc48889a70cee082c06d41058572352206dc95112220b940be821f0f8e06ac1588465003a00bc15a884d0c2209d406d4083a0ae04c41e98d4f07e2087c0d581ad056200740178503056a041403c8909121a20d4232808308421842082c8a3113222f441382e50416154c0c08275205d03f602980850dc6016c61d80cd07e603f4854869281fb00241f883ed07ce14841a9816911aa1e4c46d40cd801e02142ec865f0cc2014c371805b04fa229c066802f013200741e980fd07e60414065890912b20fc44a783e708ca14244a88083156e407a085cd6b0336358a082c8a31132)) (q (ReplayFast.packedGroup 6 0x3d7c0d085e70df21a94011411180fa00941a5836680fb0f9c0128363069e105455f8353076e2a44199926718860acc21584bb1a4a3b5466a8def1ebe08f48eb8007000a000419986f90dfe1acc36080bf1fba392c74981371836056c03e8d86804b0ccc1988f47065e0cc4796802502220f4c1d38477219204fc0cfc3f1069d04fe1988ccf01e230c4619832f1e5a10541ff842f02022df40838f4d1bc62b1c06180df04e20a4c4f8919b04763b1c35f86c1127e249c46788a1128a24c437e87d104aa067c26585ef093a41f415685ac82230cbc1988f2d149e00941988de3065e3cb409f88ff20363b1c0808ccf018627c40888f05059e0afa09fc32f06623cb407bc3ad056500961988de3004a0cbc1988f2d01ee1654267842f1ea204441d384770412333c20480f313e239044f7813f15964344074413f86620cbc79683a706ae006c00484eb065a04fc32a85251e9504fe4de80b9016e252c95e889082230cc41978f2d099e3d4421782b3075e0eb43258d1d11fe08243fa86d9096a122c7a78f4b0cce3a3c32a813f112103de012832f06623cb41968f4d01ee099c1598033093e0eb47a888ff069e0d5c80d8111000e3b1c667823d01e627c44f784dd1596131a26ec331065e3cb480d8ccf01e639047a68ec7047a3d4407490d1098f21b47a58655048e252a133c32f06623cb41d38477069e333c1b6838d1d8e03cc7a481a1047a099c4f884858bda27d207bc331004a0cbc796842b07fe0acc1e983a708ee333c07980f713e227bc242838d0947161c7e1448586623d346188c33065e3d242f68601139e266c24e83a10ed21d8c3e4873f0992132c26389e5118226ac58f864f1c12247c4eb85490af511de1d3838f00320d4a0a9d163179900961988de3065e0cc47968025023f0eb4067c3a7056502f606886cd0ba1009606785eb10220cbc1988f2d065a212c05e8853069e0d5c251836d00323b1c6678111109e0f541d087690f92047c7a481a10a261aac012411f8a06146c28a882f0afe2172088c32b232625a42038524817b212c06785eb066230c4619832f1e5a10ac05e86d1109d02f61ea832f06660cc421e841508560ffc42c849d098e0e843b087630ed61e3439f83bb090a01c40848111017a208c35e8153023e11da088c109021a04444148b491085033e1988c3118660cbc796886109c23d3426e841508560ffc42c84e910961b4442780cf0d8a1aec8cd40cf893a0cbc1998331087a131c1ea83a10ec21d8c3b5878d0e7e0eec24285ef13e2057406744e990c2138426e8331065e3cb41a6c34d074e0d1c89544dd86623d3426e885289c30cbc1988f2d0b2a10bc2dc864b09c22d4c1a744e1865e0cc479683b1074e34745e38ad71046295409f922289bb169410ac2471079023e52b8203042a023a26dd21d205913663f88fa310d5133e21781de895f166c256c3350953003c81e44a5871e0d4a24fc59b075a10ac24490ac89270e9c3894483a052425c0dc8b0888f71f045b5845c88eb19a426e44719ffe2e4a236c29f1d1911ae14f908288c7107490a445d833a144222dc6e906cd113e11b91e6835317f40d4908684330e0c0f34213960e03cc1b690e101a1048e1aa812306a506b610981ac8347086437540ff88ea413424a8781034603fa226d17f1f462cca225c15d03d61dba224c3331e6511063eb86f8886746f4529442788362a74555442189d6125a1f5c52d1a5d0f7e1338b551b9104760d0811c878b06441db81e304050efe1b69006877b3e9c76243b58b32103c20983390ff2083472b85f90aba499c1c9851c875710f457943a587722cdc10243a38886107c0ab43978a5a09641cac29f034d0d862478fec867b111406a4321865e46fa18dc00f174d0c3691d91b68613076c35c417781be05da0b3c4d502cd0c164168a1700ca42c2052c3ed01490bfe2978aac80ef010c0f584e080eb00fc3484073866201cc3b780d515d61b2403b901080e70cc4039875706c201e403a8fb880e74074875807303210bf6197916485ef1d7c06842f582ba01040798a4285d30ccc62c42e38bce2e0484642e184de040216ec0010f5a0b6e0e481c117a10b0612c82c0859b066c16642d58a5a3cf2166cfb5236d0b2e1999166858709640cd82c19fae3eba15fc25923650aee60e80c0857311e439142b780864012035c2b700d6359a15bc1eb03e23bfa154c23904cd0a9e007833715b9036618f832111e2145406c42a391122bb425887b8852303448138190851f14bc1598435074e160c29f42818bf23e7c29183ef072d09f600c8385225641cc82742678342061a12fc03f0779092e95981de848b09d412f4243883e283a113c0ad0da508862979282834b14c40d2409785de025a106c59124c9082621789b0840b14ac50341fd85f622720f7c0ad0f950176057805c83cf0f1c1b341dd8b3228aa0ebc4b1047d07162c99260834b164c92b417f86622cec62f85ed0a1e16a42e6851307be1294174846b06c2425c2a684d30c1628fa0b8c0ad01d505661bb819d0d6a37220abc3330d15054600387148297011474a4143808a39e2097c03f19f904ae0798dde823f0db455f411381ea377a07ec2ff05f203a2073cafb022629d2054c29d1f4901a61e28068813b0fcc04c806c812f135c0b5408d842606ac18c81fc801f003c042c03309f6) (ReplayFast.packedGroup 6 0x3dc0af834707da00941b1415f87da009407b81a71626057a133c23b01ee0cc4150822b0e5a1b047ee81f5876234720d3c0f7004a0fb419684b1162641ac832412b804a03dc1b5812b034e12c454d41a78b320f847f6840b068e2ac2095c0f71fa603dc0d382e101ee069c095836904de1c2c10a860104cd04ae07b826f06d6033c07b81a706d20db41a38349154a10340ba82150c020a54095827f1ca6393464881f51c5d09fe15183250bda09fa192c37b13890a8e66b80f31be10a56199886110520a540ae8e9b23e617b474c42959ca639342f68e5084ff33740798df684cf033c69f8c6f1b12363c6a782671b19069e057845506d20d1c151840c81ef0cbc1988f2d06663ccc012829501ee38f41b481d7015e0ab434f8a33081903de1978025019e35dc77c8257065e0ccc79984f308d63cf40d390f713d5033e0128325019e02bc19780f7064a0cc479682ad0fd1033e19280cf077609fc156832a84ff0cbc07b8325019e0cc47968e3d1df20f1c79b80b104fd0eee197833101ee0da479643af815e1ada1d0c0251fa503de06783e101ed0e26012836886f7031c46043258666033c1988f47065e11241d6921c819f0ccc19880cf062a3d1a067c295019e0c5419283b1066210bc7a68e411a3a0cc41bd82571e090dee1988a031d8d0c960678331062a39040128295064a41ac838840f1e9a3b1c2cc83551e9e006c12d8a031a390d8e55485d4864b0a541f480f6862b00941b540cf852a009405780cf055b12c425b840c852b0094197833106d63cb213fcf9d1d01095600c907e842b10bc2ca840a82c3095c506415fa0d610320a0c4bf02f504fe2ca9253097a12cc104412b9ca2336c0798df4823f0acc21583ae81c70ccc0f68f1081ab03544eb89890a1223a206ac0d511ae141447240d58a16141c4c240bd87020d3c1f0904e814f0e0c1e4407d84ba112a02ac00f20c100ae0cd8936804b01f4012832f065a0cc422484531e7600ac06a80a71e72047c79e80e30566126c01980bd1e6a015450885251f863cdc33385350caa267c4c7886707b60e84443876513ca1d642f7837a817b10f4012807d065e112422a8e3d08a63cec06a80a71e7217b412d80bc823f0cbc2248111801e1702053c025065e01f4224845308aa029c15381df15be0692053c32f00fa11242ca802508a63cec22a8e3d087a047c05340d580fa0cbc012844908a63cec22a8e3d087a044406a8595023f10b4325887281ab0444019849b005601f419780250892114c79d832d0662035479a85c11e7a015450885251f863cdc33385350caa267c4c783db08e60e848fc837a80ab01f41978f3d1e7200ac012844908a63cec22a8e3d04b6047c570860306320a543348c1f00a9047e197807d004a112422a8e3d08a63cec12d84011e7a00ac21e87911e6e199c32a920313ca26f43ef85a517650356197807d1e72044424d802b004a11242298f3b08aa38f4199843d0a0617b4300898908e6047c06a81e71aee04ac2008407136e273c12d8153147610940ae8161163a1dfa095c11100660cb4292411f822201f419780250892114c79d84551c7a10f4298859b0912191c31586310ca60a6443241118056009493182b281c701f419780250892114c01584a31e6a035429789f681ab01f41978f3d1e72009422484531e763cdc33386550a0617b430089e4814f01f41978f3d014e0cbc03e8449004a0acc2298f3b076e48741e08d771e6e0a7c54640a7804a00ac1b340559e6e19544b0402b80fa0cbc012844908a63cec22a8e3d087a096c01582b30712029c6628ca11bbd00ae21e802500fa0cbc22484551c7a114c79d825b005603542ca842d0c9616e42df92510716015206ac32f0892165405e80d10bd6029c159842d0c9616e2053c6c90e0e0cbc1c383891e6a331485f8ef880ab04ac662402b804a01f4197844908aa38f42298f3b04b60d8c1b6843d1e7203546628b6507123cd430082b30bda28ec59d849b006626ac05e87dd0faa1ac43cb85130a1a09fc1ec820f01c60cbc68b802b00aa01c403c80a7123d015626a832f1842308c2248001066235dc1dd907f0eda1d74740876302be0e8418a814100a9038e1978449002e0f3c740809302ba35da06ac32f00fa3ce4012844908aa38f42298f3b04b60d8c6108c23087a00741f882b3073a038c24d80330b8245ec6ef810101aa03cc427884b105202f41ea83a109aa17bc3ca40e3865e01f400e80250892114c1ce80ab8156038c5628325210903561978f3d1e76056c86880d510da1b2c79b87dd1fa901f608f8025152201f4088834f07060e0409f845508a60acc10a85950c96494a10ac49b02020cbc1998601042a37d46fb8df10bda26ac4cd89b710c20f5423783a10f06109210ac34f0c0204041ab801b06da095415683e703423d9c726823d01e60852156cca919ba336c66b823d0bda091c4a2425584aa32a466e8cdb055a335a12ac25507cf3b6c76b8e211dba099e2f680f310c1095612a82671ca23934156c4850bcd099e07980e3105d095619889f11ee64644583413f804a0ccc5488cd502220d3c1c18f5b1daa06841ab801b1a4a37bc1b6813f004a0ccc22c8e4b160e45cc62b413f9ec20ccc76a89371e210446012811106a60e04621802502220d4c1c0838306da2a4419982b308563b5466a8def1eb6))) (q (q (ReplayFast.packedGroup 6 0x25b407e8119165625dc27e80df01ba25ac2f4894d0b963a6c7bb84811ec1046627e801102ea037c20940fd801e092427d8119043a03f42ba812b12ce242c0a38f1503d6362a07ec01109f607fc07e8578843b003c0088b2b01d6074e56580e8839f13ec0ff8a0920c64a7c2b6411b801e09244b384fb121615d40a380791b150466007824900660044004800d023204ac0a7811b092e25b208dc00f0492259c008800d02ea0024534811b121601e423c81cf129a03146a741cf801e09244b38011001a05d40048a69121601e427e841309f62b2c2ba81471b15046e23c8011001a003c1248175001229a40198a09023625340628e1504f605560aa887a8257003c14e829f1d39046e8349012823305d4080800f093209240088009001a04644b68a69023604ac2408e4b08d6361a095cd9102ba395208dc1011c2a420c6aa411980020404007829d053e386c84d8d588203003c24c824921d225b414e925881ef14644a840c993920d6c4c640b79222245c1ad890c8157003c019849680a3014407540a586ee2f4c3e0406f8a56011e0008690804b415c1014001865e011c77c80ab09e600041978047004a1cac12c82571e7601bc71e4025865e011c095829d053e3a0479e802521ed01be095832f0662011c3df8f2c808f02dc0958331008e04447a8404789e6000405581d30236075408c8101016e0cc409580f7085e3d346f1841501923d3c052871f0e2e1b043cc80c10b5a317c09e86351e9201bc2a3866f008e1cea08dc101016e0cc4055800109e6073c38b8fcd03123b1a08cc0b7066204ac07b8de3085e3d3468e811923ae3b1a08cc0b7066202ac00084f30df61c6c0e781db1d8d040605b8331025603dc21782ce81ef046c05b83311d8e03247a7812b01ee3d3411c8101032600948a5825b048e390449d80af0232172c868894a82030cc405b8ec701ee3d3411c8247119e3c140cc81010032333a08dc12b014a00942cd909e81ef029407b812a820302941ab40c9804a04ac05b80a5066242847a68de3019202bc7208f050156095c0c88fd9179903562f090d90bd1032609580c90b32293c20740c982561664080840f01aa0322080c0a507e223aa06ac0b7066202940958de321423d34055838d1d8e20840c985e70df23e640c68f04819302dc1988f4901920e3c66780b7066202940958de321423d340558f05033a1f043818fcd0bce3b1a064c0b706623d24052812b1bc642847a685991d8e08f406480d50326179c37e8fc52146179206ac3f301a903261988f49082a3d342e185eb228e181c8558c4b051616ac41e893b125a233c49387d308d2007c0cd80c90e5e08ac16f8244816f00941b580b70256029408084eb085625a425980251fa6427c27b811b043a151208dc0a502560094080842b06ae0d3c275827882030094159838106d102de05b84c3062902de052812b085613ac18a896909662a8405b85650ad214fa05dc10702020a2408d40b7814a099c54880ab0742232c48a8875085202ec05b890716fa20da133c02504dd04ae199812b04ce3b52095c32f08920ccc1988f47070604aa133c333065e11241988f47014a2a441998f5b065e11241988f470156029400084f319aa068413381d503b6349455f802506da0e04415802320861a9c7b1871b03a70a7c0e94267815600042798471039d07d6217832b069d01be00d806e81c70a8411540cf846e378a055c1f501c6033c01282670156029414a838104f20d5c215827f243a0daa13cd0a1000e0d2c13c909f125e13dc2a1853f05b2417a14ac0a5019e0094055834f08560d9490e827f83e207b46b5426f84de3f4c0d74267819e099c00d80191589099e06780a506a6033c05283ef06ae293c071c0e3015507d6055833103da3c12067c32f015607b477c40ab865e02ac79b80cf1aee07ac77c40cf865e0cc40678f2c823702bc80c40f7804a4282055c0f701560cc41998f47023610ac23b82b28237029408d40ab81ee0cc47a580a5199e02ac76381f51e920d3c0d0833306623d1c20a842f1bc63d3411e85e70dfe1bf436087a1017e317c2d58f4f13e217ac2cc85e5049a298c78241f5866202941998f47069e088c2178220815703dc19883331e8e02940fa838d004a4284133909f06ae166400d80aa84cf03dc19983311e8e3d2c0fa8223014a009485082208447003c51841f581ee0e6c1988f4b07de0f8c0f1852f0ae103de07b838903ea0e0452780a5004a24bc84f84f722420aca0fac1f5019e0e840128a650446163a0fac389070a1cea0d3c6b702f2014418c8106822f31bc0f58cba81ef0ccc7ae80cf0666361c0f58f10819f00945ab40a5804a0ccc08b83311e8e03dc13780f70762033c052412b8666009419883691e8d045e012812b022e0da40afc0b1055a1ba2095c025025504e690d813882570cc407b8117016204ac52a8f4d019e35fc87b840d15123d446f18415068e3d3c11d829f04561c9439487990e3616ac62f85eb1e921e441028f4a82571c2c07b80cf02560d5400d8019014904ae1a680f6823309340774117866204ac01280f71bc6069c08b8f4d1e3a085208bc3310256009407b815f068e3a3c0d38f510542033c6bf80010476099c11587270e5a1b1c36f811908f2103420580af0b3239047a7815d04b648bc08b411981ee0cc408c81f4834f) (ReplayFast.packedGroup 6 0x142413980da80b3020c29086e706ce016404b88d511260dcc03c80b4812f1b9c1b380971156048403c810a812f0dcc28480b500f222f2041c1ff0a421b9c1b3891112362434464850900b336247b283b91e910036006803387e61b8a006c0a300a600440068033027601640834033818a025c0ff80b72192003c01984fd0022002424883ff08ae462433386e30dce0fc404180d7052e0f7429040978dc61b9c029820320ae025c04a831716f5031605b80a30dce014c00780330022003427d856d0ae20c0433484570922031205bc0a300221ada05ac1291b01028e05180b50146037c06e84fd148e014c0b7816d03f6028c42486e701be0dac06e86e3001e434406380cd016e35c46b78d731ad219540b189af07de032205bc05302da037406f80a3109205bc0fd800f21a2031c06680b701cd033606680b701c207ac49188631211038667480f91dd902de373836b0dc6058c0db81f107de248c48b80b70b963d3a066c6e706d61b8c0668163036e0fbc12c8d8303da02da066cc731b32358c0cc825911a1028e37380df06d6014c0b780dd02da1b8c27e80cd0bd2028c0fd80c701c2059414b83f30726058c290819301ce03ac6c0825901ed03ae373836b01d63b3449b8de681d71b9c0f580b681cf00040078dd71ade3ad47948043046e1f9a070c6e70dc603841f9816281c300040078f271f122ce46cc40a381461b8a066c6e3001e027433540cb84b2095c72940c78dce014c00784fb02de11d2062c5f10275025e179905680cf0b5c033835080c313ec2b7837906ea3d4c0738060811b13ec2b7852111aa065c0a24089828a338c79f82bd1ea501c6000902880d3035c0d54059801e0c6418f82aa80a704ac07e803300b2014c07e8089001e092402c80690ad6259c04b896b099a02344a6854901fa01c401980110012003453482e7019605ac08c86f0812f003c124805900d215ac4b3856312de0f64062808d129a170c2a480fd00e200cc0088009001a175c4b8827701de29a426a8b5312ca419c8fe87e0811b03142e180590a9203f4038800f04920044004800d018e0c1c187808d12e203345658c4d12ee29a408184d7121619740fc8809101a41343798097018609943b98289050a234c0a7892901fe08ec5a6408d818a003c12485d9011a25da066c0c7018a0164007824909fa17ac2f080cd246e1584485820b12dd0336062805909fa17ac2f08665018e03f40078249001a0334080826501220a1c2b188d3041e25ba066c00f0492259c062805912d6119c2e1854901fa01c401980c3019a0432063c0c50b8601642a4800f04920044004800d011a25dc2ec8971018e07f44f6814f04c203842b5856312ce25bc1ec89810a06141c0d688d281c3016407e803300a50336266835b01c21e2422840c7801e0924062808d12ee17644b88acb12d6119c07e80590cca00cc00880c704ca03ac02980c50b8601642a4800f049215ac2b1896712de0f741ec88d30bea141c4b940c7802200340078249001229a4062808d12ee17644b88675159625ac2e180590a9203f4038827105120a14143814f018e24a4469811b05d6242c2b5856312ce25bc1ec80cc823713440be816b0dde430424a8737046a06d2081c05901fa00cc0f18052818b016407e8033018a014e02982b2818b0314077c08901f903160078249011a25dc4d0800f049202344bb80fd006604c483d408d8ca601a602c80fd006613ec03482b280b303f40078249002202344b580590dce03143338977023603ec4a680ef0205046e0078249018a199c4bb808d12d6046c16285cb01ae485c4a640c58b861b9c04680fd09fa03142f480fb023729dc007824901fa1b9c0628977011a25ac4b384cd00e200cc485814705da197440581198ee20384086cb5312c90316007800d0cd6452444040ab8cea08e4119928480b3003c124808d12d603f401984fd0022030c0628257129a040406380fb051202ac388826512da0be490e890b00b207b42228f5c820309ac27e89ed05f6178406b826481f7003404882f920ad0316007808d006613f40088101092e104a046c00f0492031448580fd006645244bb82b30dce259c1f983f1013225bc046854f11a614840a240c5818a03f40f18c4d01f503160f180fd001e092401980c51082043407d817705660c0c08c410d801e09240628841129a062c23e88d2818b003c124894d05ca03f401984fd002203c40c08275018a03a40b9866b12ee19c41598119092e09640c5896d11a6132408684570bc64abc0f681e50cba203c3a182b503b2068c47a410d83da3dba062c00f0492253401980110012003408680c504ae29a44f682b30233003c124897703c63c540a3855112ce0f944b7410d821a38d408c8e1d046e367a08cc00105a104360f68001001e399c88e8e16818f0044004800d029e25ac0638a6881fb1b9c09580fc819303242aa80b681fb003c019849701f9040e2e58e5281fb0044006800f0492002408c8a6912ce03f4178890b00f2040c13f8d8a820700cc41282b281fb03f4007824912da259c008800d0012046453484d512ee046c17781ff20c6073c2a4894d02aa2034379810d02050556007824912da13f4008865b0cba18342e182590b8e25d4874897111621042086c0c314120bbc00782490066059c0868154823305d400782490156)) (q (ReplayFast.packedGroup 6 0x39e4737804f1d2a066c6d98237237246dc37f82db0d1d017e222825716dd013e05e805f013a013c1c883f5018b006409140bd813a013c06283910cde006452540b5888a02d2055c2392369028e00483350b2217e43fc8a610a460c64143828d0bc60b4c129861b0cd502760008e6f1b6608dc64e8e79033246e47db81c70eb501ee1c1900680c3061c37c86fd1f9a3e9c3cd87d70f4205fa027ce7900f602ac02f8e8107ea39bc0668e8f017a3a646d98439013a10f405180010012017c6d98e99083639bc07a824d048e095c47c8e1501da03c48cd8b2f0d7e1bf4808804f00c1027602f841b047a44b474a809d06e102f602f85911b6608dc20e80bd018e093474a85f90bca10f45ff83f906da1dd48f08522819b3a0402f80f51b6608dc20e9297252a48cc70a824d0d86467c587409d86da0272055ce6f01563a0474d8e7904b2017c7478443019a36ca05ec0010179033611b841d16dd02ae7408e6f1d3639e412c805f252a36ca04ec05f047a0b8c2138193252102662f5809c80f7017c04c8c9d1d0239e4737819900f63a6420d8239062646d454b8e8f077e385203dc0011d0239bc73c8c9d033202640668e95035e01ec85f80d70e123a84347407b993a3a040668e9506f216440cc805f0b860fd45f2825704a2093c70a80db1d1e0e6403d8415016e0fdc55181df093101ee1bc81992246429403d8b4509da1d1c21f82070f3602ac28940db88b22cb2066cc9d033203348a5822f24d2105406d8e8f031e2c148a240db8b22022c29380d780022b22066c5f90b22017c12682570bca385421e84591d1e0dd40468b45045e105493440999d3639e464e8e6f0002066412c90ff0e123e643478ea10f49022e0048a1080cf002428040618072005202fce9300be02bc033405f80c23a4c06285991cde022c02f8e8f1512103c20a80991d2a36cc11b80c71d0211dc93340c7a25a39e204cc00901163a4c0628599081e105454480611cde031c74c8239019a3a047dd8527014644a404c40cd9d26022c0628a8900c2031c2cc833b2299032600082ae80c3327474980c9015e385473c8e6f04ae0182064c009018a327474985991cde022c02f8e8f081e10546d9823701923a047dd85271cf200040cc91b88193448c73c40c780120ce41da87f90c4a0832062ce9b1cde39e412c80011b6608dc05ec22917ce1c9c7cc819104521c947e681b9031101860cc8060809f005c6d98d07046e013c0c440b7823a2eac1ef40a1800219e2045ce7901163a540508e6f03360182050c0a11cf102d60798158811739e40458e99014239bc051c001047236cc52e8b7f03822f9a050ce9304b2095c74d84571c29027e0008750813b3e9c7cc835f17b2063a04cc00101c902365ce8b5509c9022e7378e93087a022c74d84571c2a095c0468e81085e406c6d991bb1939023600485f91d26165419c85010a4e017c7478403193a02342168db305661ec41c98bd4811b00049099268811700240008e930b2a0ce4280852700be3a3c21e82590f5a1ea43d2901d0fb63e9c0c785d106be064c94d4089842a42840eb836a810f114c217813f017a0aca042c0012539020e000831c80d316540578a250d3d017e737805f1d2a3a4c73c8069000200240cd833901063a6411c81870df23f341b4879b212e0db429385130a0217b42cc8e9a8107066c2ca8db3126e478c74d8e1515b630ec933867e80f7429458287c080db48741b3405f9cde3a4c02f806988aa019e73c8001055e385202fce93226a327402f823900ce3a6c3df8e15236a39e2033c05f226a327411c82bf1cf101863d88db280bf3a4c74c805f1d02054493f405f801200047498e990b2a36cc11b83390a4a3a5c190916480b716645144059800227a2029c0090b82165c32085f91f9e092c12985230b122864164828d0bc6198415840338f2221b42f587d880630dc421e80d4805f0edc23d401183e2000415b400f831e1c2435486cb0425002601984fb0012026437140098dc600242c186e709f600242b6857106021b8c1f683d700d9002637180090022003c1f88520801f002437183f1001d004600485870dc5002637183f3035e002437184fb07e2004404140098dc613ec00483f300230254045400f8dc60fcc10f80690a39002637180090b0e0274004400d9fbe063a004c1e30dce13ec01985710dc60fb400786e309f6003400483f1013e017c03d400d8dce078c00690b502c600bc0088104805f07ac78a4009801e1b8c00483f106a600ba008c001055e35ba007c6e307e21b8c1f686e706ce078c08b8033001e06bc006800906a6016403590b500c20232007c6e30dce2092006c6e307e6003437183d30dce014c27f80110012016c00783f107da0d9c1a9809d0142080c0b1808503aa019c018809f035e0514044808d01060c1443788d911c6236c476808708e60604255867709a60bb406b86050b8641b2050c05b001a1b9c00881ff02d203ec074409d89f61b8c1f885210a3a087c06b81ab0133027c045c07b00631b8c1f6808a801f003c33583030061016e373805309f615b42b88301006202840b6805a812f14b41ca4031801a014c007801103a605c2006c6e307da00343718009094a028c0068033006200be37384fb0dc6026401780590ada15c4180809c80b31484373808300d601644d3897911b6) (q (ReplayFast.packedGroup 6 0xb0e72682c31ca10e8e19a831a846308c485c8a1507623192118cd1d1416333a062cd271e923cd45438cd680a703146c38053018a481c1188f5b03360e8c7b0816307a60b9c1ea43a384623d6c903819b02c63e6487f4231a40e09847b0859702c60f647ae83dd0b02496c17340f9832603e2062c053046203146c48045055e34fa062c2611b1e01142cb84ad1aee042487592b50efa1f4c3968c531b1a092c32080c4864f110c0ab841503be36341d18d3e8463014c1ef832704610f567b282af1be50f4e02081630d660ee40f9868903fa0214573808107aa3932193c3270e5a1c7c020816306fe0c8c1e982e686470c8c7b24231864e1cb41da81090496077c14c823087bf0f2c02943dd86da0d7424383b7087a2fd428a8ae887b30c9c3dd804102c60ee40f9808515ce105c126843d0aee15642f440eb8fba1c2407543d5849a28b2118cc450efa105492683270e5a08c411543d3869a0a741e943cb864e1cb438f8709008204240f5837f00ee3f8c0c9824d07aa0ed41eb8581183e40d45fa86dd07950f5e0d78f6c87ab092c14c81cb07a7060c11540c585322ec412940558c823db2029c0530a623d1c19b8055035e3d7a029c0530a6235fc19b804500aa08d40628d8d1b1e35dc20d910122810be619b82f880a7014c1e78041256a1c7c38481eb0daa3e540d78f65054e3d9a1e7c3231e91014e0298531066e08d402a8041256a1cb41dad0c7073306bc7b9405380824ad402983350731014e02081591f7a4ad43968f2d006a0db408490c7035e3d3c0298f4c806b19ec1a180351e990e566328d2903320c6c1ca40c5876a363411c80ff018a31ba1e4cd89005634fa1e0c43d1fa50eee2cb84ac876b14c409443a58a620cd450a8055046a24042c083a1062a3dbc8a08f6c8743336c8a08cdc87331cb42988109046a3d3c8a08fd11e9a0a641254395a1fe34b20cac2591fd243fc7e890ed0ba606542d94393858a37ba1c7cc1319f90aee11b82ba87130cdc066438784ae07921c0cb3502b10df602181eb06f901ce222825700e50dfe1dc81ed00860df60b1807f8d6601fa1bdc43d03dd099601f81db04ca07ac384871f0322072c11281b686e30ddc22e43659f1a38a2194c52b07720e945168328869706741a541d98a5607620bcc31902f10d8e11b835b84b209ca1a4c1ed06910d3614e834c86a706641ba802286a30a7462b81db069b08b40c581ca81d70964075434b808a4ad43848132869314ac12f4347847203fa19dc59709510cce0f6852b00e1073e0ed81ce85a30b441fd433182e60872197c045065b0a7412a4325a56a05fa14bc52b03da0a5a042c04101090c8e0cd8076863f0964501423384b208ca18ec42318190c5e0228046862b0664166837e81f714ac0ed80fb03110c4e12c823904e503161c280c4861f0c8c0ef430986ea465c5c1874e85570964155430783b60162182c0190029045e12d8116860716042a04301814e021a0d0c1a105450bee11c80a085f3005c00a42f5876e0db401942f3853e09c2178c4c308b50bbe077872c85db2cc409542eb84b609ca036c2b3070e01b20c0c33503010b9e7cc8fa70cbe14cc0c7818d049a078c81a90df0ae90b9601c804685c307b420242a985521c040a742df81de470a16cca150706028a169c5f90b220b4c2c8808b158211642b3820c85a7116490242d19fea0552167c23704510b3607787088593000c3a6425583da0a12000c001090500260048254858b000422742bd80021e8a03ac00100e90ade00086b8811f002404742b580020bd2157c001059901de0008076855b00047db42ab80023fba151c00123710a5e0008fa0852b00048cc428d80020c2206cc00901b102a600080a885170024561420180120802144c00914910a1e0008a22850b0004802427b8012423a13cc00124bd09de00084de84bf000412f42758012225a139c00117cd09c60008fa484df002434e426b800244ba133c001256d09960008a9e84c30004346425180123ec2127c001248909160009230846b00248204233800241da10fc00121350876000916484270004915420f800248b2105c0011ff9081e000916a83fb000490f41fb80022ce20f2c00124f1076600091ac83a7000452e41cf800239c20dbc0011f6506d600091e6835f000489841ad800230fa0d5c0091ff1068e0048c04832f0024292418180121fe20bfc001183105f60048adc82ef00245a0417380022bc20b8c009079d05be004907e82d700045f5416980123eea0b3c00916c105960048a5682c70004342415980021a020aac0012021053e00087ac828f00043d441458002425a09dc0010f4d04c600084f4825700043d240038002000a094c00916bd048e00486a08243000437b411d801216ba08dc00920a9046600487e4802b002400a411780023f1a086c0011fc9042e0ef8a5f14820832082c7b70aad040e057927e814f0e0c21780a71e3a0d3a080c009066a149207fc00106f903f660f90af0f2103ee7ff8ff0810f021c04440f983aa03de60f854b05fd03be000868e81db00047e540eb8322063c0f181931fee421c32985eb0b9d01a622a806881cf096404f40e58336035a070c19901ad037e000829f008644ba06ec44309b1036e00d83b1186d033600492a0818f106c11c9137228502f631a8616813b00048d5404f8002) (ReplayFast.packedGroup 6 0x6be0018093246634720bec1b5069208dc6f1925d1be503ee00e81871bc633f492e803f01f637ca02ac111036207dc19a8055009e014c1278253035e05f47af425399aa3d7402282e0849f0cd40ca81a3007203bc37f871f0e5a023469241b180a601540fb8f47142a086408c8cd51eba06c4692424b83be309420a857c83ef07dc02780450b360ce4077871f1f2a14c40cb823504c23dba0ffc1cb008d07de02780551e6601140d780ef1ebe1c7c7ca8f5d0b0207da07cc00301f107de29881df0c8210542be853e821718ac92a863080b32d5c4f88e4b247a3d8202ac055066a013c02c827b063609841cc405980b2011419283d680b3164c141852702d101560278059008a0a7414181ad04c20c940d792b502c61df43e9871f0e5a08ac117823700aa042c1da82e703060d32085c2f902163cea0e5c2b703761012085c65f02150236022835080ab0f5c02a8253249d01660278053053a083c02c820b011a072c19b817d035e394491e82611ee5072e2998045199e0adc2c081af03aa1a1c7a6408d808a072c19b80cd07ad0166027820f053a0114029808d1e5a497402c408d809e083c14e804507ea014c02c853324ba16040fb8d1d011a3d3420d8fc9156a1cb431a874b15ea14fa046c53307ea02320fbc04f053a01340ed81f71e9a07f611c8ad083ef092c37a868680b309540e5838b051634a419b81db00b2393c06690071eda0c7c7b741cb84aa3d2a045c593011503de0fb82b08157094468b40999bbe046467e408d83be19042c08435076614fa030cbfb249a110c1b687770bba1f5c1db803280a7014c0278061015a0234201808d00a6013c03080b11b0e0234029804f00c202c400387c30e2a02646bf408d811a014c0278061015a010c055408d811a014c02780610026001c0e58715008603bc3848963049e03da0e5c1cb03fd02360218053009e018404680ad01de1c240f58265043e1b5468240ab81de1c24009836306360f640fe920d24e50236029804f011a093c1a2408d80a6013c03080b1011a0994692408d815a03d410f82651a0101ee1dd83a080933cb468b804919890186029804f011a0d4c03d80ab05da2e8c5d28d871b12123c87b819b14aa10f42018d411b1a018422b8d8e85db36240cd83331b160a5c1d18d8e852f09647cb80d71d42058a055c07b06a6023404c83351b0e088c8ae8d8b052e0d0463780390609026619a80990676363a04cc259064e3a84221825902560264176407b80f602341a983bb1b1d01ee1a983c9011a0d4c19a83a5079e28546c78c6f00f60b646a780ab1b190f3e19d8d82874b0d4c04683a5142a096463781990f6234fa1d2cd7f06a70234029804f049e0d4a1bfc25921ce258a127c04303d6093c19a8265094e1014384896307760d867298d2d02ee33721a9c08d00a6013c1a281eb00860994077870912c61b541dd81671a650b361668962868b010c077870912c603bc3968335074a03de19d8f4e811b014c02780f71aee0d146bf837f1b0e0ce487b843d06c233d469f8237011a31bc0bb835286ff2e945d186091a7e0df611b841d064200a46f5869686c30b1469f4345868a361c02e83538192353a1a2cd771a7e08dc91c412580521bfa07bc053009e03dc09281ff83d6010c077870912c61b5479d8f350b2e14c404584a91e5a07fc2718f3703260f7460f412583d6010c09281cb068a093c20284e303363d6c7268cd7067205da1a2c1cb024a07ac02180ef0e12258c36a83cf1ed20d847ad41ff86b215241dc81ff07a2244a0e5c12503d6010c07781590e121cb4351896307b6072c1bf8353049e0df41db826d0672166c1fb8177068909b67b0826d1eb90f6e19b8531022208d47b041cb82223d1a092c04301de1cb438f87090dfe07ac1f98125032247940c1822503950d161ef831b1c9d0be66fb8df30b02165c32f8c53064637d2014c74b0ef60d141a183f900520fea0c3cc8105f2378a07bc3e3046e010c132817306b603bc68b874d1a5a1bfc8d28189030e165c69381d5032614c407b808b1a520dfc68e4029898a127423283db00510fce02187ce87c7099467e43238a62190452f8fcf0e1614fa0cac3350609012602482f881f306dc156874d01f1014e029819506450f2e0098df31be20c6c0cd8df7241e0b046fa432380260c8c6c4819b0796362c18d8d8f241e0b046c643cb9b12066c2a48d3f22ba0a8a191c01300820f8c191831b06c506560888053032a0f2c3e18d87002634fc11b83871b1e08d42938282870f139c876431586363d720cac19500a50aee2938234832b001c20981951aee1c546bf41958826004c0038041032a00740cc831501de1c2415d87151e9643fc18d8f4e8577004c1f9831b21fe3cea0cac4130c12010400380ef00060564396877d0d76065438a8f47199e406c20a82bb1bc5065602080ef0fba1cb43848f33198a3cb46109135087a1de41c3847f1c7a065422c8f3a882703d43a48f46881b11dc24f82b2881343ec76244039a7e353c8f18d88834f11540d3417982f2041a1fbc37f032e33621f9ccc5062a3cda1f3ce53142638f21f1c04106590f8638d8f9487bf394c727825902fa3ebc72843d99c9e468c7b2436382c63e641b1819b21fe0abc6fb43639be20d8c7b44273846e09ca029c11100a50f5614e80ec87a717e41068b3f0bc5))))) (q (q (q (ReplayFast.packedGroup 6 0x116480381ef005a089a011c19d06f2008a055c3b1157e0d5c1b6841517f5027e12b809e80e70f0c827400f806a3b5407a8ebf1b86003c8ff80731d8e02ac01a80b506963b6205ac013006a0c6c9078edd04863b6a039c035001e47fc022803500263b5407a8ebf001e47fc0398edd06360cb476c40739f2e096422184e70eee058c08a822c801f00d476a8dc301ea3afc12b80731d8e003c055c27d1951003e0ce800e80e7095c01a8dc301ea3afc0398445016a357c0318ca922fe0db48358093082a343401f918281331cbc7e840638ea63e9c36482f680a7111c12b824502d602e40ab4049882a467a01ac0350092018c7ad833900a637c411b8099091e43dc88680b10156393422b81251ed203ec79a40ab84ae1ec40cc82c5049d026611b80630092013c0a580ef2351018e0c38133018a166c19c80c1017e014c031819b008a06b41a084e3039e1d5c0dd80ab0131061e06080c91b4504ce06480bf018203146d180530b36378c33f84551452123c5ab8df7009e3e346f940c5818a03060648053009200d40cd802b236e1be4099818701823e647d387b1055e1b54126804503c6013c51a89f121ed061e7cc8e5307b20b9c02c8e408183392c7b080c11eb904ce380821c81830b9c91e8f46817f032401a80bf1b3a04cc2958261018104ce6ce829d021a1b5c6ff40bf8192066c11b91b70df61bf438d8fc5017e02c48ad804e817f00d472580ad009e431c7ca80be818b00d46f7402181e6008205fc013030e3d72055c19b06e610242764063809e123c031910c811b123c02a910c80bf0fc40474035806a012402f80c90336004c0468237126e0a8c8db86fd1f8a08ac295829d1b520c6c93a408d9d3e0f2c087832c80bf00d407a800700923cd404682571be208dc1228229007e1cb469386c107620d5c20a805f017e0312046d2731be2011414e807b846e0b7a01ac07b006a066c08780ef09c613e4023403580f600d4024808d01d2335a046c3350092014c00e8195049e00e402580ef009e1bfc38f872d011901ee01a8053023200d405581cb03360cd4087827523b6031c15e86fd199e04cc7e2807a83970cd40298195034600e415781cf19f902ae01a804900a63d2408c8d27007e072a01ac0c904a6014c12a819b021e00d468b828101560a5c19981631e760b9c79b4281802e33146ef826d846e03fa01ac10f033600d43e784e301de13e2087c19b000207040e389e0806b066c024805304da00d408787fb06660d8c6d1923d1be5043e6488c81046e107449b8a97077e043a13ac33301de1c241ca4035999e0de40ac8fbd006909b6029826d0516340c67e819b046e107449b8a97077e34b2136c0931a390956129804900a63cd46938e4d04aa01247a480e919ae024c0294255866e093c6f88199046e107449b8a97077e3da2129c1cf00920b146f8424f9a4e068c66b41cf807e073a118c337032d0866572816283ff011402740ab81563cb20fbc04b0329072e063830719ae3d941c281e68363105420f81df1e7106be89b86fe826714ac1538cd8821f3d3c66e828b1a5903060098dff063637ea024c1330092004c08780c1036206bc02780ad03ed06be009829d008a09540d741b18446061e18d8f608183043c0248261009e02c405680c0821f04cc024801301ea043c0c381510396013c05681b103ee0c6c7b98da917de37da0fbc531046a3dcc92780cb05f5072e009829d008a0b2c0d7831b037309ac7b941af9eda3dbc15d80ec830f0cec79d410f82660124029818702a206bc0d884e7070e450408741b18192490a0d7c15104b2001c0d784e7218d06be7a6804514060d1c118418784b203d479c823914060afc68b8093198904ce9528048824b046402a40498222012207dc0eb06b5018e0b2827500c6015613a84bb051101260298055009601240ca80fb01d23204162811918c903ee02a805301f60664063812501920ccc72082191c9d049608c81071a3903ee0258195190203ec11b801b036a3192083c16707060cd4025816d09b61234502827509760d3a074c17d03fd031e01f828c809301240638f3301d233546f7823706120afc3ad83b703da09b2074ccd5033237bc7a38237236e0cdc15f86f91ec23e640998314818f0124063805500a633146ef8199024a1ec4126825704b238f479d816d15e603a421e82e3020e3ce41498280824b08dc0cc8937094246d479d824d1c7a116457940c78092015406381090c1204940be81cb0f9d05f60cc8001038e0704577412599022de45bb837c818f012402a81090c12049419b8531019a08d48ca92110e021cbc1d0819909ca031c0874125999e378c6198c310332107409291b681f728f400a40c18192392a024c05500a6012406080fb0126345a07dc05500a6012407d8237027b03ac54a813781de06dc0df91c281f703040498cfc81d70c8416e40c1872603041628dde818300fc16287cf0a5643ac0778df30efa1f4c39680eb05f10126304801d009605f4060823700923d1c1458d248183061c67e4049803a0124025810901f604dc06081ae826f107409b828b18663904618825700522f8209bcd1d252e340a060c41d009605b40d881890dfe1b043bd80c1027a04dc0498479071d06c608481bd037206c41458c33186208ac014872c8363030c00e8d1d066e0e2c8038fdb06c1) (ReplayFast.packedGroup 6 0x2ee14e811681730bf473b40a7863219aa04cc0831e35025e72a87bf1eed022629682f280fb39440e98da280e305cc3a640519eea074c6fc4041891e069201dc03b008201445098111017e02e40a040418082357c01d8d89048a35ac0388051014e353c8e28d8c80e301041228d91007602246c78d5f1b1235ac0cd8d8b0a52053c80e90fd00a2353a020c0410076037c02080bb00e20e5c76f40718176010401d81a70486088c1038ed8808302ec01d8041011201c450a805119ba032c1464071806a02247bb8f69033601c47b78051014e394c8e28f72808302ec01a803b012e014404c816b014e3f4c2c2843d056640b407d804f008201f4422835a813300ec0c38097817600d401d809900a2029c1618035014e097404b815e813302ec01d8051006a021c04c8e4f04ee395204cc15f01323d948e28f6c82bf00d47b591c51ee9037e0448edc81773abc05d803b06b2057c04480df142a0e0c05f8fd319ba45e421e89f11bee02e415a804e81bf00ec0448f77010e037c7b9415f80760eec78c415d8a5205c205dc0bb016202bc027804102ba057c11182811c5d057e6f9815f1c9d057605d80b10183076402740bb8b8600ec05d815d02220e0c05f80a722f2085c0608fd302d6001420384010b0a05ec15984bf069d057601d8051010e057478d8f17053e14b4076415d8b86093c12140bb809e02ec0ae4171854203b20aec04f0b8600ec0b881b91ee2092414e8051014e05d472a8f75028205743008f6b0bda2a3a0dcc03b0b36040478a41719e36152402780410b8600ec0d38253048502ee02080698a5a011a01dc03b1aee357c1228d91017611541b4806906da363469f8d41201102ee6b58d4f010b095c041403b807602147108ebf08aa0da402e806906da3b7c76d91f51b8502160b880b100b600ec05d8085037207ec78c41b9837211541b4836d02e202c4034803b0176021414f8043043d06e601d8171016202ec04281fb1c5d021678d8e55010a115411c805b1eee27e415f8f6b226a337a0b8c03b009e01040b882a103e61154057836900d2016c1b681b9043f087c13c8f171f921cb43a58af71ba109e61778fd0843f3ce41898ef883e703bc396822b046e368a0b8c03b009e010405d8e55010a3c6c057823900b60d6c7bb40bb80ba090a042ce5500d23dd201dc03b017605c40ee81f304f23b740428ede83e7077410f846b03e5087e10f81dd049e3c6a0b8c0bb007605c413c8edf0162016c0428edc84f33afc2cd8533091e44342ef84151dba010c0b982790e9a0a641a1863106da12e42774171843e05c2146c199094237da0b8c0bb016200ec0b8805b03e7021478c41718162016c78d81f302e234b40da8239054e3dca0f9d0f7087a123c05881f2849f010c12741f384b614cc2cd8337002a00e407782790fba0a6436d40bb809e02ec75781f3051a3b7a0f9c223007502ee02781f3051a00d402080ef0e121cb48d187211ed63dd405d82811eed07ce027804103e60a84091c0ef0e5a048a0f9c0410076088c140814b84023dda038c1f30a5201c201dc2931b160a4c76c82930076052c72741e5805637ca01dc03b03ba0a4c7b781e5010a3dc20f2c1dd1ede096c003859b144e10f402181e505d6013c11c848f034a3db2149c3311abe0cc4149814b1a9d0a4e198803b03ba363c12d82451b2214a405082371a7d09de12c8276851b01041508212850708ac13fcfc5028d08ce2cc8066810b0a7c02182788077044401d80b1015e013c0428d4f251a482471e40858562021476c8eaf05063b7a042c04102c605547cc8fc5010a0a841098123852e08aa042cf1b241a3dc201dc08500763b646868d5f1d5e016c1198edc8077021401d8d6b1b160d2467a403b810a0444091803b1e2a016c1cb8f6e8077016c01d82770296032a01dc5291a2600ec13f41239e363dc4697805b04663dda04cc25d04ed0216088828d010a35ac6a78d911b16048c294805b009e053c6c782a10131021602d8293010909fe78a827f05e5021678d8f711eee395412c8123010a013a146c111051a0ac66b58d9115fe362a146c11105190a5e11b8dd0851b0a34149c52d01390a360648f1a8507095c13b428181de1cb417590f3046e0a846fc42759abe3b7c139c29f002109568bb804684a709140778709049e3abc9068ed8849f00d478c815f1ba109166b580351abd090e71080351c5d087636b805a83eb08ec75b41799b7a08e46ec40898b32114c19b8a13011230ec1b5806703ea03520b4c2a10219055e12c8082814f16540538086818324040b483830abe0d9a05dc453043a0832053c157014d01468409179015e115435780c100a205e405d421d8b32114c19b806706d630ec0fa421792020c442c28a4e82af436c0ab41f58ace0f320d3c455015e1abc87b81a683d31ab40ac41cb8cbe085a09fc42f027d03661f780d88153011405441578162055a0ddc61902a901b6062806c830f284c05f416b82a2284c48080a70b2a43540ab415f84b609ca0abc2b309162942060c45502be03020a5c45518760f3484041418602284c05f81338b022402062c0b10189045611b81e881f7122c058871512d200140a040c589164aea060c32b091625a205fd02d168e2c341e683e503ea240205cd0db01620e0c8168715149e130c002834f0916050205ac33702ca)) (q (ReplayFast.packedGroup 6 0x1d629580ad00e9036e00c833501260594517832d009d029675780a51c42095c222826901b61c24686803f01dd029665481ed0a560cd40618143014a0cfc76b8edd020a1c6402d91ff0292357c102829f06763b7a0a4c11904ce34320a1c0c303da14ac1db83b91abe045414f829d1dbe013c8ff85310406059c5629105074e265208ac3350286059408a408f815a0cd402a816d00962814144834f09d6464c0474143803609c408bc03f1a1904560ff827081b34a3c0a7406384ae45fc2228062812f0ee4021835c80fb0ee4881402f86ee00bc5944075886607dc6af405396ae079c20e8c5a80830bc417f402d84fa0104027807d022a00b475f80751abe014c76e80b501923882029c02d1d7e0104027807d022a00ec3a4833704de343403a8d5f1b86107401f825900a6388406c843d07f22dbc5b887770efa08bc76d87d70e5e17448ac85eb038a3b7a03ac33702e607ec3be874d1dbe03345c68eda805b0104027807d022a00ec19b802d0e9209bc08b8143012e05240ae913508b205a4296829f00ea08dc54c407580ea33f20b4c0351bf24a5c72a415d9be20b1469341499a5a363c7b4834924ba3dba04bc143006a066c08780c9012e052405a830d1b4505266968f770a5a0af20a1c03504b2020c94a8df8822f00d413281fb1a5d025e01a819b00ee0952016c07d006a010402781151e7a025c79d81fb1aee012c016409780fa01040278097022b00ec19b8f331daa1d2401a826f1ec6469c692829f09e20d2401f819b1eba084c7ad925d1c9644d46c3845905563d82016cddf005a3cd489a838b087a116471e825709422dc40c98b911e7100b66ef83370336478c2508e3d049a401c0568b0f005a005204bcddf046e01f401a8f3d0b86096487681430e4e1cb489a87d70ef610f42e983fd0c2a184c086407d812e0104027803b066e3be4757874904de344c0ed8dd100fa10740d7818881ab06c46ef409780763c42036c1db03a1010613e8317012e045c08a80d500da010206ac52b0a5a03541188ed8822b010418b8097022e00ec3a48109006a40341248231053a14b40a48f770b2204541238439232a2bf20a4c52d006a403494c90c722ee1c9492e828b1f9a3dac8ed8d2e822f027c16a4097862e3be404b8eae81f72f04115406d95161cb403640d59dbe164c76d40978082025c293833700ce4a042c98f16812f2a2c396912480db47046e1405d8a5a3dd202dcf951db1016689b8051883a370a020c03b00823b5401d80591e21010601d80411e22014476a4059806a469a028c03b006a3d8c150810d00760d6410781fb00b2361a020c03b1eba14ac01d8f5d1e220f8409d403b8076016c027403b80a2010422a82270075016e028806d00760104057805b08aa2d5c06a805d018603ec76e8f6f1ee6057404b40fb81f6442c0b48ede81f7403412c810d01c20a8466f406d80a2035402e803b008211545ab8f1b00da3abc0b88f1680a300ec0208455066e0364027803b008202bc02d805d022e11545ab913505161abc0a1814901f60144885816b0a5207947b2416b9bf2057e0158f6a80a30964028810c822f0cdc01d804108aa02bc06c811682933c6c03682a100fa0a0a0a1cf3b1df23cd475f802b1bbd05060a4835a824300ac65a411780ba165434f9113081d03660b2802703dd035602e8041015e115401d85950d3e103c3699112814f076c09040739dba3b5c4ff8ca880bb0174020c03b0082114c1b48c0f0b322d5c08b9205065607740b7804f066e016c2e183f501b2029c03983e723d639448e081ff244d01ce01d804108a616645ab8c0f022e48141b4833703ba05bc19580d9014e44d40278073008a03ba039c6ff0e5a01cc12b92711dbe37e466f8199236d01ce78d807301c5029e06a80a70c0d03662cc85fb085a192c20585bf1e3a090461c80d90a8d045e10e8040821730e42a340fb9dba3dcc6fb831d1a59039e3c78046817714ac76c409f806a3afa04cc71d029d01f614b8eae80db3c542948f1a80a30a840284041807601b402083c702222aec4d0886c80db01b404f8e5280db010404c809f2516096405d806d00f902ee07d8e4e813f032404ccf191c5e044404c407382f208dc0fa4041808201cc04f80bb00760fd41ac805904b2020c72a40bb8192027a05cc52d1eed027e0398e2f01323c62043c259218e456470d40738082166c1184041808200ec04f80b9001201cc043900d017603247318e5d192a0aa471340bb83da02ec09580e71cbe325c7cc87c081cf096403e40bb95fe057c76f40b9813e02e47b780e7041e013a05cc09f03da02e407d80bb1c320a740228284817300d405c40fb9f1a013a05cc04f1f3a0d9204fc041017202c40b38e2f013e1e3c0374073807644340398a4e81733c540a1806e8083010405c8e351cca39746d3802b1c4d039e70b829d2516043205cc0411ca6039c05c40df8876191c08540b99c5e0106020809f81923c52020c04101923c6408b859b21ee123c21e852b0a62037a020c041013e02e47958e7d1e060bf439791c11bb502e610380fa808302e402081171e322bfc7bb4117840e026612d809881730e2405c8f1901773e7457f8ea88173081c12d80bb017239fc397915881f7050c05d92251ced02ee29580ba81bf096c08b814705321f6c36d406d80da00ea05fc03f1a59) (ReplayFast.packedGroup 6 0x88606f8e2e843f0a5c11441e983be3c5a020c1e700820fc41ce40c181823b6a0e8c0030eae16047e78f9f06da064c5948c6909c5067e04e8d7e821723c40854095818a0254159405583ee01540b6848b0d6e0ffc15983ed033d028e21780a30fea0e3432582b280ff2b6c22b807f075e05b488940d9822e00fc0878d26811f395494980d880af3e9c0e8808f173900f601e81e900ad001611d8004841f053c0a2812b203a1e5c107421d86da2fea10bc481009d084e01f8d1c841f3e9c01741cb81620572052c04b054a029209cc29d0395029616b80a4800b0b7c14c8007000a056435d82e9083e04e2103c0ef0e5a08ec8e082df06b63a0c74382991d160ae4174420588ae1ada0fcc23b05bd07d65638791221e421a0f9c03b16ae017c22f40f783f203da02fc33703ce0f1c02f41eb88ae3bc2082c3ed020907467d38f99078a465a0e5c04505bd069e01f8d1682ff0ce4119417b80e2011a006c257001905e6021803f19e504ee01f90ea826b00fc695406d847201b2092d0db0565037e09580df028d02f60ce83771b9200bc05e851281bf3fd47d3844c817b10f427b912680ab02b402a40a5815a04d204bc0ad0249022601d8ed4810314c48be407180864a22018cd5f1d5e00c476380a500860b340778edd02fe3b6419b831a8063022476a8eaf017a00c42c980250a6601c476e825912c6482c384870705321dec3ed817a80e302f401881eb0b26009432f80711dae17e41e985e3076e072a038c025017a00c429981811d7e0224038403181123b5475780a5010207ac0218edb1d7e106c0188edd249a1c144b14031804a197c018858110da0edc04b4031804a197c2cb8edb1dae0dcc01840818102022476a40819d5e02940128edb07463b74221896306fe40740408ed6817b07941f94097882e058a044c097095e022204bc09700763b4c75683971da2166401d8339032e05e204bc0250112069c7578097099e3b7412c89631fb2037a04bc1e503e5022601d8115040200ec76383390112166c0cb40898a5e025c0a680890a5a3aec77a8ef304b2258c3838fc5179a372a044c04303e604ec3f9871b0b0214bc75d829f011207440f181d51fee150432980bc812f079401d852f0086051409887970eaa07cc75d8eb914e23acc04b8089165216540f183b70ae23adc2bb900e83e7010c0f582ab01123bd204bc14f0e5e00ec75d8eab1d7229c414f90f31c3a02bc04b407380e6389a0f8c03b1c8101065598040814b079404e40818eae1f7c04040719daa01c41b980a50685037e06f8eda83cb14b476f41dd846e0c820ecc01b076208841ab41c5859245120dcc581064505ce296829f03750206221910305ea4392036c52d00d901f6164867a8023010c0b186b302e61ef43ab83b90a5607c4008807d15aa156c14d808080db01b40ed9000827311e409c41b38a5a03620c4c18901c506c600d84c0830f14c40c341af8476201a0d3c5990201069601d8dec826b05b409a41899f8a14b40a3414d86721654033412586724434247816d00ea04940a6416b888a04c43f8875502d5061e3248a7881ab10540ef919501a905ee22187cc82f301cc766417580e63bba0b8c0f51d7d05ae20a924920d5052614f852d013101b614f806c828700947644099807e0262088c0731db101b601f806c8133076c04c410781063802079c4eb086d01ce2a48073019700ec08a407f815e01fa039c115005a01cc1988d5e80e714ac039804f1daa0a740a14073822a05ac654811502220eec0658ed71d5e01cc0078f990291032e0a88fd3020e10f46e18eaf0196388407981ed052105ae76a8dc303663afa0b4c2131c3d057600c870c82230094088803b1d8d050e7c98eae822b0094763411184ea044476a8dc31d7e10740128ec71dbe44dc1434111a2163b7c757829f03da2bfc08a8e20820b441410140df979a370a06dc0b10672068c22b816d075d029620a841b03be3b6a012c051004a029476c40a983aa092a052c0af07ea02a40528f9d1d5d02a6708832f1c390296058804e80a3014476c409782563e9c1af90fb22dd0236298859b0822069406f4051804a014471081111dbe2bfc757405180a2357c0f883b90a56009405480a480ab0ce402a841080a30144027832f1d5d0146012833900a2068c29580751dbe3abc0f680da80eb0ce4046405180a232a41ba8075012e357a03ac051004a3abc0f68ca906ea14ac054804f01b601d476f40db8152013c14f90171fb6093476e845715e501d687b910d087a105489e405b83da3f6a012ced900a200949128043007e357c0498d0c80a301d475f40259db2009476a804f03fe4ad438f805b1d5d009603a8ebf1daa32a41ba80971abe009471080511685009603a8ebf19520dd476a802519520dd406d4025887a110c5798edd1d5e093413181ed162a0edc01240db86be1d4c7fa805107f1030620d916e811f09341d5407580ea3b6203fc457151101d603a83f51d5e01fc710825715fe3e741348edf009e47c4383848f1f8a370c52a8bcd1db501fe1ac80751d5e01fc6af80c11abe0ee4047407f83da14ac057811900fd0296027808f808609cc4f98ae680ff02a408a804f053e023c2478ede80eb3b5475781ed00ea38842228257052209a47cc875f1b8501d675781ed014a036c6af83b900ea013c7ca807f0e31))) (q (q (ReplayFast.packedGroup 6 0x664029807680bf01940108005009e011401e8067009600bc01d82a700ba017c7058f1680bf00d47058eda80bb3c4401a8ed4809700cc1ba805f00ba105420e804b03be469a033cea500ce374202ec03306ea017c2438415084610f420785950b36017202fc1c50065012e341841d1ef5008603280af0a920084002804f00960b546ef92a5008a3ce41038ef8809702bc002804f018603d48d391eb02724a94163403d80420b5404f8ef8805f08c47824021804200bc6e84021805e00841d8839f000a013c7578d1303b600f2017c05f00960cd40028035009e045418d802e80cf00d46e1405f9d4a00cc940800503fe09b40f2404b80420eb4092900d00420eb4092804a8043019419a805f063600840ef8005009e0d5c00d81ff00ce00bc7574067806a37440ac8fcd1a26475c78b405f804200141ab834f06da00cc94081ff03ca066402f821923d9017e02f928080cb4034025d151006a02ea010c04b00424a02025c005009e0cd40668021082a149c7578f17156a0a7431a830b03f9008601983350a4e019c010859b0b2a166421586510096066402e82c10171012e04d910a8043149c19a8067000a013c01080350b2e00be1308edc80431054293804b0ca2019400280330a4e079480691a700ba06642c092b505a2058c15682330e121ecc10b8fa7047a00bc0108dec80cb00140ff404b8a4e0cd40028033023a15140ea81e503fe0ada002c033003a001405680f90062079402580950236025c03280d2812f02b4025811b014a084403281e0812b03e4018800503ca029404a80ad006601d47638ed501fa08440f08167012d03f607c81e5006201d4019801d000a3b54763804b02da02b404880d3076e059c75f837501aa446a07cc0950066066400281d5204a1be47cc818d0dfe071c07740d38436034a04aceaf000a07540848041010200a68a88c0b18124a04296803303be09ec20a8ef900521bfc5c98f13012a0a9c782409584f63be40ef841500660dd45a2913f087a2f2c78c40819e2e01f411c81c9036d01068a8928104463c42002c0051d5e02046e84005812a00d4018852b1db201d476a80ad1b86010419a8119048e059408b80051db5010604a8035006200cc2958ed900ea3b540208ec7012f3afc06a837500ae2c6204ac03303ca025407491ec812b00cc0f28199201a010403bc07722ed01d603a8095012d017e2968020808302b4019801d00be0464020408d891e088c04640d3964a080a043c9411f0901f60fe8f16809b166c0269155082101362cd80d3082100ce019804d006a01f42958ed91952088c76a8087082a077c76d901b1731021e01a852b1db2088c76a802d1d8e00c42c0852700c23b7432f8ae280fb00cc026803500fa3b1c0168ca880fb00cc0268035004a0904654807d1d7e0cd418d8edd04b23a84124840d1da901f601a8031010e3b7406482610486013c049807500fa3b52043c035010e3b54018809300fb09041b980351a1a036409d807d0e9a0c3c76d4087806a0804012404d809a14b4019900d19be079407c82d5003237e41008137017205540778fc50dfe021c7ba81e70bce066c11940878e1a02bc05880c9010d03e629380f9029a017207cc1e5007647b4806852d01fa0fac00b813721d603e40948232826f010c0ff816f22ed04a63da819b06e643c40a540f9a01a08e407c40fd83ca08e40da404d8a5a00cc8068cdf03ca469c07e8f3d009a0fac01f81db005a47b409d81cf01de1d5c3a682330dfe06140c98c1f06da439433d8f7703a20172026c04d005a47b2026c04d0a5a03f479e8ea503ca14b46238c49201a107409480450382043c01482330dfe1604030907d030a3ddc542805c82531074001846305a21df43a6849d07f20d0c262843f06de3fea07ec1e50a5a37e416283eb141608cc08782ae810308dc16d8136806745449408cbb0496020401940fb8cbe06e2040ccbb1e224a042cb81011df203ec04080fd2502165c0808ef901f602041fc802d0eee0ef478240fd9e22165c0808ef901f6197c65d8f13005a21b420c8f0481f7105420d81e881034a0421e9035049a197c57485eb01023c4c1068f171d5e08e45b481bf01f502062cb9035005a09340808eaf1df23c141b983430e9a1cbc10f40339e223c640198443043900ce78c8f110a4e03f409482a703be190477c8f05082a2fec1b683731e2616041818c1f010207540c984b7047e3abc0198441030903f678c8f111e2e03f4789824f1df209f478281af18c637420d7cf191e221dd43cc81af1ba1093e78b90a7043b00b478240fd9e2e3c64788802d03ce3c1477c841b043a03f2125c2232501079e1c880fc8043079c0108edf03363daa0f3d00d0496079c03b8d90849709f4010836d1ed6337c76f810f070105d60cd819919cd00861c1817500420b6450a8df919be031e4a08f7680430e0c0ba8021142a322455f80c719fd00867ba824b070605d40cc803b0042179c80383690e0204cc21e82e31efa053a125c38302ea2854677823d070605d450a8abf036a319a010c38302ea066401083c105c5008601d8a15070605d47008f7f19c2396c0cc85e70df21a94010417582ea079c01842499f2e058a123c1df0862190414742459d7a00d47984241806a3b5a119c52d1ed508c68f6822b806a3b1a114cecb006a3d5a034c10f00d1) (ReplayFast.packedGroup 6 0x2c411b8189009d004e7178023002601dc03940238026009401580071c9e395400881ed053e03b403880d71a06124c7288c430361004e0158023002600c46d180471ca1008e00c91fb002600c4003802300ea38ba011c52f030200646d480231c95004e71080131c5e01de015800700eb390438a80719caa01a472640139c5e01841ac801300e201dc714831b00e901de00380ab04c23842038c071000901d60d88abf002608040d581d901e6024c1cd40719b4607fc11b80130162392c1c380471ca606ac7284061821a340a028c23701410136150820a8047001c06e40038022000c011822300b9008e01a8003011201ec0a14003806a14c4001804d00460cdc01682351965008e0268003006a008c0288ca7196600942c089dd17ea078c1db84170095014601a8ec70042013401a802500a23b72026c03500c2045401a8003009a14c4045802d00ee32c2030c0610b86013407a8003006a14c412c80711d8e07cc0104071804200d400b8c7b194e037c0458cb080c300d4011802b004a03540304051804616042cb865f13ba06a40c380f68007000c026c02b013d000e01a80230a620134763811506ea000c0ef80fb082a018476e404d806a022c03b8eda8047004401a8ed7009a00ec008805d00a200d4016802b0046329406680c91f8a3fd464580b519663f4414c8aaf08f2304c63d40238056004401a8ebf0022012c352802280a30084008404d8022028c058803500423b1c028807521ee02c4247802b00e2013409384608147028c115801081470044015805d013e00d401285310482048c07c80a90276090c6868081195102360128123195101ee0158531016205fc04640718a620532015c01100560eec01a80211d8e370c0888edd16ae09ec0998259087a3b6c0a98ed680570eec2578359002200d408a827b00ba370c76d8edd083e08ec8b6401b888a034a00cc01b016e00ac21780710032406c0ae8355015e02c41b683e9009e029c21e803b00f61c9c7d38f9906be39047a491a31d8d01ee2ca80e3045e03041594071803601c41d4811e80e3006c01586090b2a10bc14f807b015e295455c81d708f2125c0828071023901ee015829f00f6028c04c802f0f1e340c63281990019028e2ca803b0202045203dc03b042601ec0b48eac80f700ec03d809919f5006e217834f0412165400d80a3071a0acc2598c170b72042c2df40a3885e0d3c00d813f16a5006e217834f041211e485b801b0056165405180c505660e3405e80d902e502f63c78172814710bc104802b0c12125c05184b30fe902de93f80b1005610bc2ca8215009e11e414e80e70199028e0158609085e00ec104842111fd00ae0158010810f08dc6e7402b899e00ec0438ed31bda10bc01582292036334c05189411eb100ae01d8ed30056478c7ac8adb1c91021e21780871dbe02dc7bb8cdf1bf2406c0af40b79dbe021c21780b719be406c7b591e31bf102de2178adb1ca9021e76f801d010e028c0638df8810f066400e8595085e021c56d80b7046e1ec412682571cc204941bb92210eae1ed459483710eb61be42a98f99017a399a05bce071b5a0ddc12b8745175646ca043c0871c1e381c12c80e4810f10bc00e80b70eae06644a087b1010e095c6e48e6b087a040a05bc0b71c0e3e14775894119cd02de80e8595024a02bc207843d016e32240908cf0816f27fc05b8ef4824b04946448cb523c63262092d01d0e0242fc12b8dad244238aa060c4b7097a16fa001c0030181048e001820e823b000c0dd40998006026208dc00302d5043600191d481cb000c072410980061f3a07fc00322dd038600180e08003000c00040dd8006037207ec003054503e60018c1081db000c12f40e78006186206fc00303a5028600180a081af000c07640d380061fc2066c003028d02e600181cc813b000c0864011813a3be46e88eaf00223c5c023c00301da05140238fcd037a41f204ec0b91d5d004604e80d31e22029c75781b1082a2afc1b68335052e033406b8f0517f63c640d58f15002204646b540d79d5e2afc00d8cbb070609447898d6b00860a52066c0031ba2029c7578cbb019a05440d08f1281a710bc0d840cd9e0a000c0a7801b019a3c4406f81ad1579029e10e80a71d5d033685b83b10139029e05381cb0199029e6e88003046e3c4406980a71a25034e00180a500320cd40bb8220819b034c21781b10199034e001804f07aa3c5a066cd13052e06d2040c08102ed02ee001827e81730a5c09e40a98006053a052c1ff0009027600180e6802f02040d14015802e020400a409b9ad6025e02180048103024c040409580062b3a040c0310006053c19a809d1aee077469f407d8006035a03bc41b000644ea033c179005d01960018a9480bf000c0bd40538006067a025c0030255011601f80048083000c172403d800604c2019c003150500be0018340805301140024021806a00c2002c047000700840028003009e0a740918eae80070424002803322a24a0475780030e9a00f415381df005200bc20a8f11228a133c77c403d800a020478b81bf04d500a6002827b005202a477c4021800a3abc02281c903820104014807c800b008400280351d4900860108005819200147104021806608dc16d80fe800b019400280330042013c2968045007a019c025802f0076017c78d81e5234e)) (q (ReplayFast.packedGroup 6 0x6cc04186950017060c0054009801200c4006811700090026008801300123b52009cebf022200c400e8013022e042200ec0a5003a0064297808d1dae32a41ba803103ea370c20e806317fe0dec710401d80b200f200cc01100323b1c667819901fa378a00cc01100323d24763803500d23d4200cc01d013600740188019004202a40ee801e804309140fd8d74803f025c69e401d8022004c68e8ec7006a009200cc01d003e0064011804f1d8e033c8e7401f9416017a00ccd1d0026333a005c18b017100260048019000600ec00f800b1e623cbc75e80691ded002e00f8009000600ec0108029004e002c7874027805a009c114402d853e01a404e8f54804300ec00f80091d8e0024001803b004200960a48f50804300240108adb082a000c01d8025005a3c3c784802f1ad609cc1008f0a805f00ec0098cb9010e45d2016c03b00060024012802115b610540168229012e361400981a519a608dc8ba402d801200ec0348f48804b344469180691a3d007e0048021000600ec00f802508ae080477880cb006e3472012c0090076007c001802500533ab476981571da1009601d80030012009478781491a21009600480030076011469181571a41007e00480210076007c009802900223d3c0288ccf12823b1a00fc0090076014a00bc00300a90026004801900223afc0258031004200bc08b81ff0026015c65440098012004400b801f004a00ae0548065203a0c840e1812c804b00640018f3c803f027406b80170a5e000c19c819702fe16547c5401786720a7c06b8201032e165404e8f728013004400b80690022006400b8003001244e404b8d7c802f005c0048003003e025c6cb401f8006002400b801f03da03b4010804d03f633dc6ab80e9010231ba00fcd9303f63e0a00cc041004a00ac00f80190076025c6c680471a79007e01580250022025c00f402b80560094010800d0052004401780bf007e04bc4a08c648057003402480048053000c03f40258006009401d80191da600c46e08ecf053e003408b81f8804b006400180250b320044018800d022e03bc3968029053e3f4476e402982823bd2012c0310042003401680708007000c0524009802e002401280350052096407281571ed500a60128f69004f043c0024009802e00a40088025004e008456d841508ae00241978032804f008422b816f02da07bc013802a806700ec0f680ed00de043c7428d0901fe004c4fd4009804200640068009008a00d445b80d71a6201a469c40098012089a014c02115b600440128035082a005c0148237008e06cc7c38f83003244b47a24029802e009401a80e9008a380c0348ceb002634da00bc021002e00440128035005e02a4014800101d6011480e869503ba060c11c803300ba36dc02d80db03d634d202ec1ed04d2089405c405b806a3dbc0ab8f70806700440128017005e03ac11c80a903ba407404b8035004236340f58d4304b2055c1348d9a802f00440198025002e0064006805b053e035c09a802e80b700d402ac005007e34ba00bc025006a3cf40108033002e009401a829f0052035c04c805503d63a2406d8d1a80ab0a7c06b80e91992016c0394033802e00940088097003e31b40358a6f0002101200fc035003236346a0804701d206cc6444017802201540108025006a00cc035805d08da007c2cc845703d6005a00fd017049a09646bd801f1e85017602a80330042020403340418082006a02ac0130066069c01740338066006a028c03b1bc5012601d821280430044064802103e2324400880e91c41010e0008004804307c40108019048621140474021802201240188021008638fc0fd8d4a8093004c030404380ca010c07582371a7500de7a6806d1ea1005612c8050800f001c00a402d800e0152015c0070409008e00381f6803f001c194401b800e065200bc0072299004e0038016801f00d40ba400d8232001e00380108017021c0d940078036004c00591e3000e003402e83f5001e0214769400b8036001c005800d00463b2a006c01b003e0124006802d0016335a00fc00d00163b5a006c02d0036004c8f1800d033a32a2006c01300ba003400d91e307ea003c14f8ede8037006c009825700f9006e003800b0852006c0cd802d1bc9006e003802d1b81001e0088075000d002e008801b0056044c02e40078026095c03b8191031e00f40c981e300260174222825701ea001c00587550d960d7c8c6833d01a20db41db815b00f203c400f8091006e31b203bcf99009500ae00d801304ae01440154049846e46d4009402b82e2017200dc02b0026012400d402b800e1c5402e802b0026006c0318ec6803700ac003871500ee006c6e0407780ba004c22280948037006c20a901b0026001c38a825701c231fa00dc0070e2a02ec009801b00ee095c8ac402b86da004c83584150036001c38a82571bc63b1c16782370e5a1c940b086c11f9a333c943802a8037004c00d805c80ef370401a8dec80eb004c08d805c80e733b400c8cca80e307fc017405d80ba02c4052405d80e601c4009825700ba041a039c01300e2095c028801300e2017403940718026030c05980031d62374c11b807080e70214772407183663c82024c25700a100ae00383912036012401b4023846e004c12b80a08027004c05680a48027004c71e8e2101ea392c1218e5523d6) (q (ReplayFast.packedGroup 3 0x440018001000e002a001c0090022000c006817d19110036001800d1eee002400a8010801b00340038018801b003400b800e800f001401c800680330024008804300170024008804501521a543978005003200ac075800b0459006601c801b1a2d005e0648010801f00440048017053e035c04c8005001e00640748c64801f004400180d91a060b4c09a400d801e00640048011012e02a4002800101d21a54006829f0366002c041400d8006002463a800d19120774666400f802200240018005003a00040078199008e3222007c0090022000c00080c90332003c64c82d319dd00760048011000a004e14f80a90002) (ReplayFast.packedGroup 0 0xa002400880130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32147 : (runProg 6 (evenMask 217) (s32147,get4 s32147 0) p32147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h37 h50 h51 h57 h67 h72 h74 h82 h83 h85 h89 h101 h108 h111 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u80 := (R u112 (R u96 (R u72 Z823 72) 96) 112)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s32147 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1198 u85 85),Z4922,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,(R Z6393 u82 82),Z2112,Z2112⟩,⟨(R Z3099 u108 108),(R Z7277 u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z326 u3 3),Z4158,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1431 32),Z5236,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R (R (R Z6756 u37 37) u74 74) u101 101),Z2314,Z2314⟩,⟨Z3317,(R (R Z7445 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4362,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1607 96),Z5649,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6922,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3496,(R Z7594 u83 83),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4571,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,Z6020,Z1845,Z1845⟩,⟨(R u118 Z2867 118),Z7141,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3708,Z7838,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4050,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u96 Z1245 96),Z4958,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2155,(R (R Z6537 u37 37) u101 101),Z2155,Z2155⟩,⟨Z3135,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3135,Z3135⟩⟩,⟨⟨(R u72 Z395 72),Z4203,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u25 Z1485 25),Z5372,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2352 48),Z6792,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7472,Z3341,Z3341⟩⟩,⟨⟨Z648,Z4414,Z648,Z648⟩,⟨(R u96 Z1649 96),Z5727,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7007,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3525,(R Z7617 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z1005,Z4622,Z1005,Z1005⟩,⟨(R (R Z1945 u37 37) u54 54),Z6133,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2958,(R Z7179 u74 74),Z2958,Z2958⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4078,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5056,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2199,(R (R Z6617 u37 37) u101 101),Z2199,Z2199⟩,⟨(R u118 Z3189 118),(R (R Z7362 u37 37) u101 101),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4243,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z5518,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R Z6816 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3418,(R Z7524 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z679,Z4454,Z679,Z679⟩,⟨(R (R Z1735 u2 2) u50 50),Z5777,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7050 u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3619,Z7763,Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1052 21),Z4678,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2009,(R Z6212 u74 74),Z2009,Z2009⟩,⟨(R Z2998 u114 114),(R (R Z7206 u74 74) u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3827⟩⟩,⟨⟨⟨Z282,Z4111,Z282,Z282⟩,⟨Z1396,Z5197,Z1396,Z1396⟩,⟨(R (R Z2240 u108 108) u111 111),Z6708,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3250,Z7387,Z3250,Z3250⟩⟩,⟨⟨Z548,Z4294,Z548,Z548⟩,⟨(R u32 Z1575 32),Z5565,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2464 48),Z6868,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3451,(R Z7549 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z742,Z4511,Z742,Z742⟩,⟨(R (R Z1791 u3 3) u51 51),Z5864,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2821,(R Z7089 u82 82),Z2821,Z2821⟩,⟨Z3671,(R (R Z7801 u37 37) u101 101),Z3671,Z3671⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4723,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2058 112),Z6292,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3046 u115 115),(R Z7254 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1206 32),Z4927,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2122,(R (R (R Z6417 u37 37) u83 83) u101 101),Z2122,Z2122⟩,⟨Z3105,(R Z7287 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z334 72),Z4174,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u96 Z1445 96),Z5258,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2327,(R Z6763 u74 74),Z2327,Z2327⟩,⟨Z3321,Z7450,Z3321,Z3321⟩⟩,⟨⟨Z618,Z4374,Z618,Z618⟩,⟨(R u32 Z1630 32),Z5661,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2647,Z6940,Z2647,Z2647⟩,⟨Z3505,(R Z7599 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4579,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1851,Z6061,Z1851,Z1851⟩,⟨(R u118 Z2879 118),(R (R Z7146 u37 37) u101 101),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3721,Z7851,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4055,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4968,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2162,Z6557,Z2162,Z2162⟩,⟨Z3151,(R Z7318 u82 82),Z3151,Z3151⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4212,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5411,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,Z7488,Z3357,Z3357⟩⟩,⟨⟨Z653,Z4426,Z653,Z653⟩,⟨(R u96 Z1656 96),Z5743,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2692 49),(R (R Z7012 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3557,(R Z7629 u83 83),Z3557,Z3557⟩⟩,⟨⟨Z1035,Z4638,Z1035,Z1035⟩,⟨Z1963,Z6145,Z1963,Z1963⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7185 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4086,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5062,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2208,(R (R Z6627 u37 37) u101 101),Z2208,Z2208⟩,⟨(R u118 Z3193 118),Z7369,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z522,Z4258,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5526,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),Z6844,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,(R Z7532 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z697,Z4466,Z697,Z697⟩,⟨Z1751,Z5785,Z1751,Z1751⟩,⟨Z2787,(R Z7055 u83 83),Z2787,Z2787⟩,⟨Z3637,(R (R Z7770 u37 37) u101 101),Z3637,Z3637⟩⟩,⟨⟨(R u21 Z1062 21),Z4690,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z6237 u82 82),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3009,(R (R Z7212 u74 74) u82 82),Z3009,Z3009⟩,Z3831⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4122,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1409 u89 89),Z5208,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6734 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3260 u111 111),Z7395,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z559 u67 67),Z4303,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1579 32),Z5576,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),Z6879,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,(R Z7555 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z748,Z4526,Z748,Z748⟩,⟨(R (R Z1815 u67 67) u115 115),Z5868,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2829,(R Z7098 u83 83),Z2829,Z2829⟩,⟨Z3677,(R (R Z7806 u37 37) u101 101),Z3677,Z3677⟩⟩,⟨⟨(R u21 Z1159 21),Z4732,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2067 112),Z6344,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3051 u115 115),(R Z7262 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1229 96),Z4933,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,(R Z6425 u83 83),Z2134,Z2134⟩,⟨Z3115,(R Z7293 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z352 u67 67),Z4187,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z5309,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z6771 u37 37) u101 101),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3326,Z7455,Z3326,Z3326⟩⟩,⟨⟨Z628,Z4390,Z628,Z628⟩,⟨(R u32 Z1637 32),Z5692,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6962 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3512,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4590,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z6080,Z1860,Z1860⟩,⟨(R u113 Z2921 113),(R (R Z7151 u37 37) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4062,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u25 Z1309 25),Z4980,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2179,(R (R Z6569 u37 37) u101 101),Z2179,Z2179⟩,⟨Z3156,(R Z7325 u83 83),Z3156,Z3156⟩⟩,⟨⟨(R u65 Z450 65),Z4220,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5427,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2376 112),(R Z6803 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3378,(R (R Z7494 u82 82) u83 83),Z3378,Z3378⟩⟩,⟨⟨Z663,Z4435,Z663,Z663⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5749,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7024,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3566,Z7740,Z3566,Z3566⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4650,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u118 Z1969 118),Z6168,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2984,(R Z7192 u74 74),Z2984,Z2984⟩,Z3794⟩⟩,⟨⟨⟨Z267,Z4094,Z267,Z267⟩,⟨(R u25 Z1371 25),Z5069,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2214,Z6644,Z2214,Z2214⟩,⟨Z3207,(R (R Z7374 u37 37) u101 101),Z3207,Z3207⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4266,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5534,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),Z6850,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3433,(R Z7537 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4482,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1760,Z5816,Z1760,Z1760⟩,⟨Z2796,Z7064,Z2796,Z2796⟩,⟨Z3644,(R (R Z7775 u37 37) u101 101),Z3644,Z3644⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4702,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2029 u101 101) u111 111),Z6260,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3848⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,⟨Z1413,Z5215,Z1413,Z1413⟩,⟨(R u48 Z2259 48),Z6742,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7404 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z565,Z4318,Z565,Z565⟩,⟨(R u96 Z1599 96),Z5582,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 (R (R (R Z2487 u80 80) u108 108) u111 111) 112),Z6883,(R u112 (R (R (R Z2487 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2487 u80 80) u108 108) u111 111) 112)⟩,⟨Z3464,(R Z7564 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z764,Z4542,Z764,Z764⟩,⟨Z1820,Z5930,Z1820,Z1820⟩,⟨(R Z2836 u115 115),(R Z7105 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3684,(R (R Z7814 u37 37) u101 101),Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1164 21),Z4907,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 (R u72 Z2074 72) 112),(R Z6361 u82 82),(R u112 (R u72 Z2074 72) 112),(R u112 (R u72 Z2074 72) 112)⟩,⟨Z3074,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3074,Z3074⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1238 96),Z4941,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2141,(R Z6440 u83 83),Z2141,Z2141⟩,⟨(R Z3130 u57 57),Z7305,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u72 Z386 72),Z4198,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1466,Z5339,Z1466,Z1466⟩,⟨(R (R Z2347 u101 101) u111 111),Z6778,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3333,(R (R Z7465 u37 37) u101 101),Z3333,Z3333⟩⟩,⟨⟨(R Z643 u9 9),Z4402,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1644 96),Z5707,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2673,Z6994,Z2673,Z2673⟩,⟨Z3519,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3519,Z3519⟩⟩,⟨⟨Z992,Z4610,Z992,Z992⟩,⟨(R Z1868 u108 108),Z6108,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2933 113),Z7168,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3760⟩⟩,⟨⟨⟨Z194,Z4068,Z194,Z194⟩,⟨(R u25 Z1316 25),Z5004,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6604 u37 37) u101 101),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R Z3180 u54 54),(R Z7330 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z475,Z4230,Z475,Z475⟩,⟨(R u32 Z1521 32),Z5484,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2386 112),(R Z6809 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3388,(R (R Z7499 u82 82) u83 83),Z3388,Z3388⟩⟩,⟨⟨Z669,Z4446,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5764,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2775 118),Z7035,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3615,(R (R Z7745 u37 37) u101 101),Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1045 21),Z4666,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1996,(R Z6193 u74 74),Z1996,Z1996⟩,⟨(R Z2993 u114 114),(R Z7199 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3823⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4103,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u25 Z1375 25),Z5137,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,⟨Z3234,Z7381,Z3234,Z3234⟩⟩,⟨⟨Z541,Z4278,Z541,Z541⟩,⟨(R u96 Z1560 96),Z5549,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),(R (R Z6859 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3439,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3439,Z3439⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4498,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1765,Z5849,Z1765,Z1765⟩,⟨(R Z2812 u51 51),Z7081,(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3654,Z7796,Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1100 21),Z4714,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2038 48),Z6284,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3032,(R (R Z7224 u74 74) u83 83),Z3032,Z3032⟩,Z3854⟩⟩,⟨⟨⟨Z320,Z4142,Z320,Z320⟩,⟨(R u32 Z1424 32),Z5224,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2295,(R Z6749 u74 74),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7415 u37 37) u83 83) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z587,Z4342,Z587,Z587⟩,⟨(R u96 Z1603 96),Z5586,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2516 113),(R (R Z6903 u74 74) u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3489,Z3489⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4558,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1834,(R (R Z5999 u37 37) u101 101),Z1834,Z1834⟩,⟨(R Z2862 u54 54),Z7133,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3703,Z7820,Z3703,Z3703⟩⟩,⟨⟨Z1194,Z4913,Z1194,Z1194⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6373 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3080,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3080,Z3080⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3879,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4923,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2113,(R Z6397 u82 82),Z2113,Z2113⟩,⟨(R Z3101 u108 108),(R Z7279 u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z328 72),Z4162,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u32 Z1432 32),Z5237,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2316 u37 37),(R Z6758 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3318,Z7446,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4366,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1608 96),Z5652,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2628,(R (R Z6924 u37 37) u101 101),Z2628,Z2628⟩,⟨Z3498,(R Z7595 u83 83),Z3498,Z3498⟩⟩,⟨⟨Z894,Z4574,Z894,Z894⟩,⟨Z1847,Z6024,Z1847,Z1847⟩,⟨(R u118 Z2869 118),Z7143,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3710,Z7839,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4051,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u96 (R u72 Z1247 72) 96),Z4959,(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨Z2156,(R (R Z6539 u37 37) u101 101),Z2156,Z2156⟩,⟨Z3141,(R Z7313 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R u72 Z398 72),Z4206,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u21 Z1486 21),Z5377,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2359 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,Z7473,Z3351,Z3351⟩⟩,⟨⟨Z650,Z4418,Z650,Z650⟩,⟨(R u96 Z1651 96),Z5730,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7008,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3536,(R Z7619 u83 83),Z3536,Z3536⟩⟩,⟨⟨Z1008,Z4626,Z1008,Z1008⟩,⟨(R Z1946 u37 37),(R (R Z6137 u37 37) u101 101),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2959,(R (R (R Z7180 u37 37) u74 74) u101 101),Z2959,Z2959⟩,Z3765⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4079,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5057,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2203,(R (R Z6620 u37 37) u101 101),Z2203,Z2203⟩,⟨Z3190,Z7363,Z3190,Z3190⟩⟩,⟨⟨Z512,Z4246,Z512,Z512⟩,⟨(R u32 Z1533 32),Z5522,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2399,(R Z6817 u83 83),Z2399,Z2399⟩,⟨Z3420,(R Z7525 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z692,Z4458,Z692,Z692⟩,⟨(R (R Z1736 u2 2) u50 50),Z5778,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7051 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3620,Z7764,Z3620,Z3620⟩⟩,⟨⟨(R u21 Z1056 21),Z4682,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2010,(R Z6221 u74 74),Z2010,Z2010⟩,⟨Z2999,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z2999,Z2999⟩,Z3828⟩⟩,⟨⟨⟨(R u72 Z284 72),Z4114,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1405,Z5198,Z1405,Z1405⟩,⟨(R u48 Z2243 48),Z6712,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3252,Z7392,Z3252,Z3252⟩⟩,⟨⟨Z550,Z4298,Z550,Z550⟩,⟨(R u32 Z1576 32),Z5569,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2465 48),Z6870,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3452,(R Z7550 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z745,Z4512,Z745,Z745⟩,⟨Z1796,Z5865,Z1796,Z1796⟩,⟨Z2822,(R Z7091 u82 82),Z2822,Z2822⟩,⟨Z3672,(R (R Z7802 u37 37) u101 101),Z3672,Z3672⟩⟩,⟨⟨Z1148,Z4726,Z1148,Z1148⟩,⟨(R u112 Z2061 112),Z6313,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3047 u115 115),(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1210 32),Z4928,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2130,(R (R (R Z6419 u37 37) u83 83) u101 101),Z2130,Z2130⟩,⟨Z3107,(R Z7289 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u72 Z335 72),Z4178,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u96 Z1446 96),Z5259,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2328,(R Z6765 u82 82),Z2328,Z2328⟩,⟨Z3323,Z7451,Z3323,Z3323⟩⟩,⟨⟨Z621,Z4378,Z621,Z621⟩,⟨(R u32 Z1631 32),Z5662,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2648,Z6945,Z2648,Z2648⟩,⟨Z3506,(R Z7601 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z941,Z4582,Z941,Z941⟩,⟨Z1854,Z6065,Z1854,Z1854⟩,⟨(R u118 Z2882 118),(R (R Z7148 u37 37) u101 101),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨Z3726,Z7852,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4056,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4969,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2167,Z6560,Z2167,Z2167⟩,⟨Z3152,(R Z7319 u82 82),Z3152,Z3152⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4214,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5414,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R Z6799 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,(R (R Z7491 u82 82) u83 83),Z3359,Z3359⟩⟩,⟨⟨Z654,Z4430,Z654,Z654⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5744,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7013 u37 37) u101 101),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3559,(R Z7630 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4639,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u118 Z1966 118),Z6148,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7186 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4087,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5063,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2209,(R (R Z6628 u37 37) u101 101),Z2209,Z2209⟩,⟨(R u118 Z3201 118),(R (R Z7370 u37 37) u101 101),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z531,Z4259,Z531,Z531⟩,⟨(R u96 Z1547 96),Z5528,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),Z6846,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3428,(R Z7533 u82 82),Z3428,Z3428⟩⟩,⟨⟨Z705,Z4467,Z705,Z705⟩,⟨Z1753,Z5786,Z1753,Z1753⟩,⟨Z2789,Z7058,Z2789,Z2789⟩,⟨Z3639,(R (R Z7772 u37 37) u101 101),Z3639,Z3639⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4694,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6240 u82 82),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3018,(R (R Z7214 u74 74) u82 82),Z3018,Z3018⟩,Z3832⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4123,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5211,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2253 48),(R Z6735 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3261 u111 111),Z7397,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z560 u67 67),Z4306,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1580 32),Z5577,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),Z6880,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3460,(R Z7556 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z749,Z4530,Z749,Z749⟩,⟨(R (R Z1817 u67 67) u115 115),Z5870,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2833,(R (R (R Z7099 u37 37) u83 83) u101 101),Z2833,Z2833⟩,⟨Z3680,(R (R Z7807 u37 37) u101 101),Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1160 21),Z4904,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2070 112),Z6348,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,(R Z7263 u74 74),Z3052,Z3052⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1232 96),Z4934,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,(R Z6428 u83 83),Z2135,Z2135⟩,⟨Z3119,(R Z7294 u83 83),Z3119,Z3119⟩⟩,⟨⟨(R u72 Z380 72),Z4190,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u96 Z1456 96),Z5312,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2343 u101 101) u111 111),Z6773,(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3327,(R (R Z7461 u37 37) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z634,Z4392,Z634,Z634⟩,⟨(R u32 Z1639 32),Z5700,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6963 u37 37) u83 83) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3514,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3514,Z3514⟩⟩,⟨⟨Z989,Z4594,Z989,Z989⟩,⟨Z1863,Z6092,Z1863,Z1863⟩,⟨(R u113 Z2924 113),Z7159,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4064,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u25 Z1312 25),Z5001,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R Z2183 u108 108),(R (R Z6571 u37 37) u101 101),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3157,(R Z7326 u83 83),Z3157,Z3157⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4222,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5430,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2377 112),(R Z6804 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,(R (R Z7495 u82 82) u83 83),Z3384,Z3384⟩⟩,⟨⟨Z664,Z4438,Z664,Z664⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5750,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2718 113),Z7025,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3572,(R (R Z7741 u37 37) u101 101),Z3572,Z3572⟩⟩,⟨⟨(R Z1040 u83 83),Z4654,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u118 Z1970 118),(R Z6172 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2985,(R (R (R Z7194 u37 37) u74 74) u101 101),Z2985,Z2985⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),Z4095,(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨(R u25 Z1372 25),Z5070,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨Z2229,Z6648,Z2229,Z2229⟩,⟨Z3211,(R (R Z7375 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨(R Z537 u3 3),Z4270,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1557 96),Z5537,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),Z6855,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,(R Z7538 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4486,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1761 u114 114),Z5830,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2797,Z7066,Z2797,Z2797⟩,⟨Z3647,Z7783,Z3647,Z3647⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4706,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2030,Z6268,Z2030,Z2030⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7220 u74 74) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3849⟩⟩,⟨⟨⟨Z314,Z4134,Z314,Z314⟩,⟨(R u32 Z1414 32),Z5216,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z6744,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7408 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z567,Z4322,Z567,Z567⟩,⟨(R u96 Z1600 96),Z5583,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2500 49),Z6891,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3465,(R Z7565 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z767,Z4543,Z767,Z767⟩,⟨Z1821,(R Z5973 u82 82),Z1821,Z1821⟩,⟨(R Z2838 u115 115),(R Z7106 u83 83),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3686,(R (R Z7815 u37 37) u101 101),Z3686,Z3686⟩⟩,⟨⟨Z1167,Z4908,Z1167,Z1167⟩,⟨(R u112 (R u72 Z2076 72) 112),(R Z6365 u82 82),(R u112 (R u72 Z2076 72) 112),(R u112 (R u72 Z2076 72) 112)⟩,⟨Z3075,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3075,Z3075⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3931,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 (R u72 Z1241 72) 96),Z4953,(R u96 (R u72 Z1241 72) 96),(R u96 (R u72 Z1241 72) 96)⟩,⟨Z2144,(R Z6444 u83 83),Z2144,Z2144⟩,⟨Z3132,Z7306,Z3132,Z3132⟩⟩,⟨⟨(R u72 Z389 72),Z4199,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5362,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨Z2348,Z6784,Z2348,Z2348⟩,⟨Z3335,(R (R Z7466 u37 37) u101 101),Z3335,Z3335⟩⟩,⟨⟨Z645,Z4406,Z645,Z645⟩,⟨(R u96 Z1645 96),Z5712,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2674,Z6998,Z2674,Z2674⟩,⟨Z3521,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3521,Z3521⟩⟩,⟨⟨Z993,Z4611,Z993,Z993⟩,⟨(R Z1869 u108 108),(R Z6115 u82 82),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2936 113),Z7169,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 Z1317 25),Z5005,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6608 u37 37) u101 101),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3181,Z7353,Z3181,Z3181⟩⟩,⟨⟨Z478,Z4234,Z478,Z478⟩,⟨(R u32 Z1522 32),Z5487,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,(R (R Z7500 u82 82) u83 83),Z3412,Z3412⟩⟩,⟨⟨Z670,Z4447,Z670,Z670⟩,⟨Z1712,Z5767,Z1712,Z1712⟩,⟨(R u118 Z2776 118),(R Z7037 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3616,(R (R Z7746 u37 37) u101 101),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1046 21),Z4670,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1999 u37 37),(R (R (R Z6201 u37 37) u74 74) u101 101),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2994 u114 114),(R Z7201 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3824⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4106,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u25 Z1376 25),Z5189,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6672,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3235,Z7382,Z3235,Z3235⟩⟩,⟨⟨Z542,Z4282,Z542,Z542⟩,⟨(R u96 Z1561 96),Z5550,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2458 48),(R (R Z6860 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3443,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3443,Z3443⟩⟩,⟨⟨Z724,Z4502,Z724,Z724⟩,⟨Z1770,Z5852,Z1770,Z1770⟩,⟨(R Z2813 u51 51),(R (R Z7082 u82 82) u83 83),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3656,(R (R Z7797 u37 37) u101 101),Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1101 21),Z4718,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2041 48),Z6285,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,(R (R Z7225 u74 74) u83 83),Z3035,Z3035⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u8 8),Z4146,(R (R Z321 u3 3) u8 8),(R (R Z321 u3 3) u8 8)⟩,⟨(R u32 Z1425 32),Z5225,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2302,(R (R Z6750 u74 74) u82 82),Z2302,Z2302⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7420 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z588,Z4346,Z588,Z588⟩,⟨(R u96 Z1604 96),Z5597,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2517 113),(R Z6908 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7590 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4562,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1839,(R (R Z6000 u37 37) u101 101),Z1839,Z1839⟩,⟨(R Z2864 u54 54),Z7135,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3704,Z7822,Z3704,Z3704⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4915,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6380 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3082,(R Z7274 u74 74),Z3082,Z3082⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1201,Z4924,Z1201,Z1201⟩,⟨Z2119,(R Z6412 u83 83),Z2119,Z2119⟩,⟨(R Z3103 u108 108),(R Z7280 u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u72 Z329 72),Z4166,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u96 Z1440 96),Z5239,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2317 u37 37),(R Z6761 u74 74),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3319,Z7447,Z3319,Z3319⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4370,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1627 32),Z5658,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2645,Z6926,Z2645,Z2645⟩,⟨Z3500,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4575,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z6029,Z1848,Z1848⟩,⟨Z2872,Z7144,Z2872,Z2872⟩,⟨Z3716,Z7842,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4052,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 Z1255 25),Z4960,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2158,(R (R Z6540 u37 37) u101 101),Z2158,Z2158⟩,⟨Z3145,(R Z7314 u82 82),Z3145,Z3145⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4210,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1502,Z5381,Z1502,Z1502⟩,⟨(R u48 Z2360 48),(R Z6796 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7478,Z3352,Z3352⟩⟩,⟨⟨Z651,Z4422,Z651,Z651⟩,⟨(R u96 Z1652 96),Z5731,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2679 u115 115),(R (R Z7009 u37 37) u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3553,(R Z7621 u83 83),Z3553,Z3553⟩⟩,⟨⟨Z1014,Z4630,Z1014,Z1014⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z6139 u37 37) u101 101),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2962,(R Z7181 u74 74),Z2962,Z2962⟩,Z3767⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4080,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5058,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2204,(R (R Z6624 u37 37) u101 101),Z2204,Z2204⟩,⟨Z3191,Z7364,Z3191,Z3191⟩⟩,⟨⟨Z518,Z4250,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5524,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),(R (R Z6840 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3422,(R Z7528 u82 82),Z3422,Z3422⟩⟩,⟨⟨Z694,Z4459,Z694,Z694⟩,⟨(R (R Z1737 u2 2) u50 50),Z5781,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7053,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3632,Z7765,Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1057 21),Z4683,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2013,(R Z6223 u74 74),Z2013,Z2013⟩,⟨Z3005,(R (R Z7208 u74 74) u82 82),Z3005,Z3005⟩,Z3829⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4118,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5200,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3255,Z7393,Z3255,Z3255⟩⟩,⟨⟨Z551,Z4299,Z551,Z551⟩,⟨(R u32 Z1577 32),Z5571,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2467 48),Z6872,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,(R Z7551 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z746,Z4514,Z746,Z746⟩,⟨(R Z1812 u115 115),Z5866,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2823,(R Z7093 u82 82),Z2823,Z2823⟩,⟨Z3674,(R (R Z7804 u37 37) u101 101),Z3674,Z3674⟩⟩,⟨⟨(R u21 Z1149 21),Z4727,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2064 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3049 u115 115),(R Z7259 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1212 32),Z4930,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2131,(R (R (R Z6420 u37 37) u83 83) u101 101),Z2131,Z2131⟩,⟨Z3108,(R Z7291 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u72 Z336 72),Z4182,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u96 Z1450 96),Z5261,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2331,(R Z6766 u83 83),Z2331,Z2331⟩,⟨Z3324,Z7452,Z3324,Z3324⟩⟩,⟨⟨Z622,Z4382,Z622,Z622⟩,⟨(R u32 Z1634 32),Z5671,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6951 u37 37) u82 82) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3508,(R Z7603 u83 83),Z3508,Z3508⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4586,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1856,(R (R Z6072 u37 37) u101 101),Z1856,Z1856⟩,⟨Z2885,(R (R Z7149 u37 37) u101 101),Z2885,Z2885⟩,Z3733⟩⟩,⟨⟨⟨Z182,Z4058,Z182,Z182⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4970,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2168,Z6564,Z2168,Z2168⟩,⟨Z3153,(R Z7323 u83 83),Z3153,Z3153⟩⟩,⟨⟨(R u65 Z443 65),Z4216,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1515 u89 89),Z5417,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2364 48),(R Z6800 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,(R (R Z7492 u82 82) u83 83),Z3372,Z3372⟩⟩,⟨⟨Z658,Z4431,Z658,Z658⟩,⟨Z1659,Z5746,Z1659,Z1659⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7014 u37 37) u101 101),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3560,(R (R Z7733 u37 37) u101 101),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4642,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u118 Z1967 118),Z6153,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7187 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3774⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,⟨Z1360,Z5065,Z1360,Z1360⟩,⟨Z2211,Z6632,Z2211,Z2211⟩,⟨Z3203,(R (R Z7371 u37 37) u101 101),Z3203,Z3203⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4262,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5529,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),Z6847,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3430,(R Z7535 u82 82),Z3430,Z3430⟩⟩,⟨⟨Z706,Z4470,Z706,Z706⟩,⟨Z1756,Z5787,Z1756,Z1756⟩,⟨Z2790,Z7059,Z2790,Z2790⟩,⟨Z3641,(R (R Z7773 u37 37) u101 101),Z3641,Z3641⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4698,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6244 u83 83),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7217 u74 74) u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3842⟩⟩,⟨⟨⟨Z293,Z4124,Z293,Z293⟩,⟨(R Z1411 u83 83),Z5212,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2254 48),Z6738,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3262 u111 111),(R Z7401 u82 82),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z562 u67 67),Z4310,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1581 32),Z5578,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),Z6881,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3462,(R Z7562 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z761,Z4534,Z761,Z761⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨(R Z2834 u115 115),(R Z7101 u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3682,(R (R Z7812 u37 37) u101 101),Z3682,Z3682⟩⟩,⟨⟨(R u21 Z1161 21),Z4905,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 (R u72 Z2071 72) 112),(R (R Z6349 u82 82) u83 83),(R u112 (R u72 Z2071 72) 112),(R u112 (R u72 Z2071 72) 112)⟩,⟨Z3054,(R Z7264 u74 74),Z3054,Z3054⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3915,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u96 (R u72 Z1235 72) 96),Z4935,(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨Z2136,(R Z6433 u83 83),Z2136,Z2136⟩,⟨Z3121,(R (R Z7299 u37 37) u101 101),Z3121,Z3121⟩⟩,⟨⟨(R u72 Z383 72),Z4194,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u96 Z1457 96),Z5335,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2344 u111 111),Z6775,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3328,(R (R Z7462 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z638,Z4395,Z638,Z638⟩,⟨(R u32 Z1642 32),Z5704,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2671,(R Z6968 u83 83),Z2671,Z2671⟩,⟨Z3515,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3515,Z3515⟩⟩,⟨⟨Z990,Z4598,Z990,Z990⟩,⟨(R Z1865 u108 108),(R Z6104 u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2927 113),Z7161,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3758⟩⟩,⟨⟨⟨Z187,Z4066,Z187,Z187⟩,⟨(R u25 Z1313 25),Z5002,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6572 u37 37) u101 101),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3158,(R Z7328 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z471,Z4226,Z471,Z471⟩,⟨Z1519,Z5432,Z1519,Z1519⟩,⟨(R u112 Z2378 112),(R Z6805 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,(R (R Z7497 u82 82) u83 83),Z3385,Z3385⟩⟩,⟨⟨Z665,Z4442,Z665,Z665⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5751,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2763 118),Z7031,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3613,(R (R Z7742 u37 37) u101 101),Z3613,Z3613⟩⟩,⟨⟨(R Z1041 u82 82),Z4662,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1972 u101 101),(R (R Z6177 u74 74) u82 82),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2988,(R Z7195 u74 74),Z2988,Z2988⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z4098,(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨(R u25 Z1373 25),Z5072,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2230,Z6652,Z2230,Z2230⟩,⟨Z3222,(R (R Z7376 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4274,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5543,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R (R Z6856 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3436,Z3436⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4490,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1762 u114 114),Z5831,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2807,(R (R Z7074 u37 37) u101 101),Z2807,Z2807⟩,⟨Z3649,Z7785,Z3649,Z3649⟩⟩,⟨⟨Z1095,Z4710,Z1095,Z1095⟩,⟨(R u48 Z2032 48),Z6272,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3029,(R (R Z7221 u74 74) u83 83),Z3029,Z3029⟩,Z3850⟩⟩,⟨⟨⟨Z315,Z4135,Z315,Z315⟩,⟨(R u32 Z1419 32),Z5217,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6747,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7410 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z568,Z4326,Z568,Z568⟩,⟨(R u96 Z1601 96),Z5584,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6893 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3467,(R Z7566 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4546,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1822,(R Z5977 u83 83),Z1822,Z1822⟩,⟨(R Z2839 u115 115),Z7128,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3697,(R (R Z7816 u37 37) u101 101),Z3697,Z3697⟩⟩,⟨⟨Z1173,Z4910,Z1173,Z1173⟩,⟨Z2083,(R Z6368 u82 82),Z2083,Z2083⟩,⟨Z3077,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3077,Z3077⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨Z141,Z3951,Z141,Z141⟩,⟨(R u96 Z1242 96),Z4956,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,(R Z6448 u83 83),Z2145,Z2145⟩,⟨Z3133,(R (R Z7307 u82 82) u83 83),Z3133,Z3133⟩⟩,⟨⟨(R u72 Z391 72),Z4200,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5368,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R u48 Z2350 48),(R (R Z6785 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R (R Z7467 u37 37) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z646,Z4410,Z646,Z646⟩,⟨(R u96 Z1647 96),Z5715,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7001 u37 37) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3522,(R Z7615 u83 83),Z3522,Z3522⟩⟩,⟨⟨Z999,Z4614,Z999,Z999⟩,⟨(R Z1870 u108 108),(R Z6116 u82 82),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2942 u89 89),(R Z7173 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4071,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1327,Z5006,Z1327,Z1327⟩,⟨Z2189,(R (R Z6613 u37 37) u101 101),Z2189,Z2189⟩,⟨(R Z3182 u54 54),(R (R Z7354 u37 37) u101 101),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4238,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5508,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),(R Z6812 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3413,(R Z7522 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1723,Z5771,Z1723,Z1723⟩,⟨(R u118 Z2780 118),(R Z7044 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3617,(R (R Z7747 u37 37) u101 101),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1050 21),Z4671,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z2001 u37 37),(R (R (R Z6204 u37 37) u74 74) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2996 u114 114),(R (R (R Z7202 u74 74) u82 82) u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3825⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4107,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1380,Z5192,Z1380,Z1380⟩,⟨(R (R Z2237 u108 108) u111 111),Z6692,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3236,Z7384,Z3236,Z3236⟩⟩,⟨⟨Z544,Z4286,Z544,Z544⟩,⟨Z1572,Z5561,Z1572,Z1572⟩,⟨(R u48 Z2460 48),(R (R Z6861 u37 37) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3446,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3446,Z3446⟩⟩,⟨⟨Z735,Z4506,Z735,Z735⟩,⟨(R (R Z1788 u3 3) u51 51),Z5859,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2815,(R Z7085 u82 82),Z2815,Z2815⟩,⟨Z3658,(R (R Z7799 u37 37) u101 101),Z3658,Z3658⟩⟩,⟨⟨(R u118 Z1137 118),Z4720,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2044 48),Z6287,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3041,(R (R Z7226 u74 74) u83 83),Z3041,Z3041⟩,Z3856⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),Z4150,(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,⟨(R u32 Z1426 32),Z5226,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2307,(R (R Z6751 u74 74) u83 83),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7421 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z590,Z4350,Z590,Z590⟩,⟨(R u96 Z1605 96),Z5601,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2519 113),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7591 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4566,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,Z6005,Z1843,Z1843⟩,⟨Z2865,Z7136,Z2865,Z2865⟩,⟨Z3706,Z7829,Z3706,Z3706⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4917,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6389 u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3087,(R Z7275 u74 74),Z3087,Z3087⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1203 32),Z4926,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2121,(R Z6413 u83 83),Z2121,Z2121⟩,⟨(R Z3104 u108 108),(R Z7282 u74 74),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u72 Z330 72),Z4170,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u96 Z1444 96),Z5241,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2319 u37 37),(R Z6762 u74 74),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3320,Z7449,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4371,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1629 32),Z5660,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2646,(R (R Z6938 u37 37) u101 101),Z2646,Z2646⟩,⟨Z3503,(R Z7598 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4578,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1850,(R Z6045 u82 82),Z1850,Z1850⟩,⟨(R u118 Z2878 118),(R (R Z7145 u37 37) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3719,Z7850,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4054,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4963,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2159,Z6541,Z2159,Z2159⟩,⟨Z3147,(R Z7316 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4211,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1508,Z5410,Z1508,Z1508⟩,⟨(R u48 Z2361 48),(R Z6797 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3353,Z7487,Z3353,Z3353⟩⟩,⟨⟨Z652,Z4423,Z652,Z652⟩,⟨(R u96 Z1654 96),Z5733,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2681,(R (R Z7010 u37 37) u101 101),Z2681,Z2681⟩,⟨Z3555,(R Z7628 u83 83),Z3555,Z3555⟩⟩,⟨⟨Z1015,Z4634,Z1015,Z1015⟩,⟨(R u118 Z1962 118),(R (R Z6140 u37 37) u101 101),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2965,(R Z7184 u74 74),Z2965,Z2965⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5059,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2205,(R (R Z6625 u37 37) u101 101),Z2205,Z2205⟩,⟨(R u118 Z3192 118),Z7368,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z519,Z4254,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5525,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),Z6842,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3424,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3424,Z3424⟩⟩,⟨⟨Z695,Z4462,Z695,Z695⟩,⟨Z1749,Z5782,Z1749,Z1749⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7054 u82 82),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3633,(R (R Z7769 u37 37) u101 101),Z3633,Z3633⟩⟩,⟨⟨(R u21 Z1058 21),Z4686,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2022,(R Z6224 u74 74),Z2022,Z2022⟩,⟨Z3006,(R (R Z7209 u74 74) u82 82),Z3006,Z3006⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4119,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5202,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),Z6730,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3258 u111 111),Z7394,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z557,Z4302,Z557,Z557⟩,⟨(R u32 Z1578 32),Z5574,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2469 48),Z6873,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3455,(R Z7553 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z747,Z4522,Z747,Z747⟩,⟨(R (R Z1814 u67 67) u115 115),Z5867,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2827,(R Z7097 u83 83),Z2827,Z2827⟩,⟨Z3675,(R (R Z7805 u37 37) u101 101),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1151 21),Z4730,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 (R u72 Z2065 72) 112),(R (R Z6320 u37 37) u101 101),(R u112 (R u72 Z2065 72) 112),(R u112 (R u72 Z2065 72) 112)⟩,⟨(R Z3050 u115 115),(R Z7261 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z4932,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2133,(R Z6424 u83 83),Z2133,Z2133⟩,⟨Z3109,(R Z7292 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z341,Z4186,Z341,Z341⟩,⟨(R u96 Z1451 96),Z5265,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2340,Z6770,Z2340,Z2340⟩,⟨Z3325,(R (R Z7453 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z627,Z4386,Z627,Z627⟩,⟨(R u32 Z1636 32),Z5689,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6956 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3510,(R Z7604 u83 83),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4587,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1857,Z6077,Z1857,Z1857⟩,⟨Z2891,(R (R Z7150 u37 37) u101 101),Z2891,Z2891⟩,Z3735⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4059,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1307,Z4972,Z1307,Z1307⟩,⟨Z2170,Z6568,Z2170,Z2170⟩,⟨Z3155,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z447 65),Z4218,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1516 u85 85),Z5423,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2375 112),(R Z6802 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3375,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3375,Z3375⟩⟩,⟨⟨Z660,Z4434,Z660,Z660⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5748,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7015 u37 37) u101 101),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3561,Z7735,Z3561,Z3561⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4646,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1968,Z6155,Z1968,Z1968⟩,⟨Z2978,(R (R Z7189 u74 74) u83 83),Z2978,Z2978⟩,Z3793⟩⟩,⟨⟨⟨Z257,Z4091,Z257,Z257⟩,⟨(R u25 Z1362 25),Z5067,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2212,Z6641,Z2212,Z2212⟩,⟨(R u118 Z3204 118),(R (R Z7373 u37 37) u101 101),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4263,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5530,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3432,(R Z7536 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z707,Z4474,Z707,Z707⟩,⟨(R Z1759 u114 114),Z5788,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2795,(R (R Z7060 u37 37) u101 101),Z2795,Z2795⟩,⟨Z3642,(R (R Z7774 u37 37) u101 101),Z3642,Z3642⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4699,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R Z2028 u111 111),Z6257,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7218 u74 74) u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3847⟩⟩,⟨⟨⟨Z298,Z4126,Z298,Z298⟩,⟨(R (R Z1412 u83 83) u89 89),Z5213,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3264,Z3264⟩⟩,⟨⟨(R Z564 u67 67),Z4314,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1582 32),Z5579,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2484 112),Z6882,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3463,(R Z7563 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z762,Z4538,Z762,Z762⟩,⟨Z1819,Z5872,Z1819,Z1819⟩,⟨(R Z2835 u115 115),(R Z7103 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3683,(R (R Z7813 u37 37) u101 101),Z3683,Z3683⟩⟩,⟨⟨(R u21 Z1163 21),Z4906,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2073 112),(R (R Z6352 u82 82) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3055,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3055,Z3055⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3923,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1236 96),Z4937,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2138,(R Z6436 u83 83),Z2138,Z2138⟩,⟨(R Z3127 u57 57),Z7303,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u72 Z385 72),Z4196,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u96 Z1458 96),Z5338,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2345 u101 101) u111 111),Z6777,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3331,(R (R Z7464 u37 37) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R Z639 u9 9),Z4398,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1643 96),Z5706,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2672,(R (R Z6993 u37 37) u101 101),Z2672,Z2672⟩,⟨Z3517,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3517,Z3517⟩⟩,⟨⟨Z991,Z4602,Z991,Z991⟩,⟨(R Z1866 u108 108),Z6105,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2930 113),Z7162,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4067,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u25 Z1315 25),Z5003,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6580,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R Z3179 u54 54),(R Z7329 u83 83),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z472,Z4228,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5453,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R Z6808 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3386,(R (R Z7498 u82 82) u83 83),Z3386,Z3386⟩⟩,⟨⟨Z666,Z4444,Z666,Z666⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2770 118),Z7033,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3614,(R (R Z7744 u37 37) u101 101),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1044 21),Z4663,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,(R (R Z6180 u74 74) u82 82),Z1977,Z1977⟩,⟨Z2991,(R Z7198 u74 74),Z2991,Z2991⟩,Z3820⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4102,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u25 Z1374 25),Z5126,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2231,Z6664,Z2231,Z2231⟩,⟨Z3233,Z7380,Z3233,Z3233⟩⟩,⟨⟨Z539,Z4275,Z539,Z539⟩,⟨(R u96 Z1559 96),Z5547,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3437,Z3437⟩⟩,⟨⟨(R Z721 u80 80),Z4494,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u114 114),Z5837,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2810 u51 51),Z7076,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3651,Z7786,Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1096 21),Z4711,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2035 48),Z6280,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,(R (R Z7223 u74 74) u83 83),Z3031,Z3031⟩,Z3852⟩⟩,⟨⟨⟨Z316,Z4138,Z316,Z316⟩,⟨(R u32 Z1420 32),Z5222,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2266,(R Z6748 u74 74),Z2266,Z2266⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7413 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z580,Z4338,Z580,Z580⟩,⟨(R u96 Z1602 96),Z5585,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2515 113),Z6895,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7588 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4550,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1828,(R (R Z5997 u37 37) u101 101),Z1828,Z1828⟩,⟨Z2840,(R (R Z7129 u37 37) u101 101),Z2840,Z2840⟩,⟨Z3699,(R (R Z7817 u37 37) u101 101),Z3699,Z3699⟩⟩,⟨⟨Z1184,Z4911,Z1184,Z1184⟩,⟨Z2084,(R (R (R Z6372 u37 37) u82 82) u101 101),Z2084,Z2084⟩,⟨Z3078,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3078,Z3078⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z161,Z3971,Z161,Z161⟩,⟨(R u96 (R u72 Z1244 72) 96),Z4957,(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨Z2146,Z6536,Z2146,Z2146⟩,⟨Z3134,(R Z7311 u82 82),Z3134,Z3134⟩⟩,⟨⟨(R u72 Z392 72),Z4202,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5371,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u48 Z2351 48),Z6787,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7471,Z3339,Z3339⟩⟩,⟨⟨Z647,Z4411,Z647,Z647⟩,⟨(R u96 Z1648 96),Z5716,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7003,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3524,(R Z7616 u83 83),Z3524,Z3524⟩⟩,⟨⟨Z1001,Z4619,Z1001,Z1001⟩,⟨Z1924,(R Z6119 u83 83),Z1924,Z1924⟩,⟨Z2946,(R (R Z7175 u74 74) u83 83),Z2946,Z2946⟩,Z3763⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4074,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1333,Z5053,Z1333,Z1333⟩,⟨Z2191,(R (R Z6616 u37 37) u101 101),Z2191,Z2191⟩,⟨(R Z3184 u54 54),Z7361,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4242,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5514,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z6814 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3417,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3417,Z3417⟩⟩,⟨⟨Z676,Z4451,Z676,Z676⟩,⟨(R Z1734 u2 2),Z5774,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3618,Z7755,Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1051 21),Z4674,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2002,(R Z6205 u74 74),Z2002,Z2002⟩,⟨(R Z2997 u114 114),(R (R Z7205 u74 74) u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3826⟩⟩,⟨⟨⟨Z281,Z4110,Z281,Z281⟩,⟨Z1385,Z5194,Z1385,Z1385⟩,⟨(R (R Z2238 u108 108) u111 111),Z6696,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3248,Z7386,Z3248,Z3248⟩⟩,⟨⟨Z545,Z4290,Z545,Z545⟩,⟨(R u32 Z1573 32),Z5564,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2462 48),(R (R Z6862 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3447,(R (R (R Z7545 u37 37) u82 82) u101 101),Z3447,Z3447⟩⟩,⟨⟨Z736,Z4510,Z736,Z736⟩,⟨(R (R Z1789 u3 3) u51 51),Z5862,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2816,(R (R (R Z7087 u37 37) u82 82) u101 101),Z2816,Z2816⟩,⟨Z3660,(R (R Z7800 u37 37) u101 101),Z3660,Z3660⟩⟩,⟨⟨(R u118 Z1141 118),Z4722,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2047 48),Z6288,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3044,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3044,Z3044⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z4154,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R u32 Z1430 32),Z5228,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2308,(R Z6755 u74 74),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7422 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z591,Z4358,Z591,Z591⟩,⟨(R u96 Z1606 96),Z5633,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2520 113),(R Z6916 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3495,(R Z7593 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4570,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,Z6008,Z1844,Z1844⟩,⟨(R Z2866 u54 54),(R (R Z7137 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3707,Z7831,Z3707,Z3707⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4921,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2110,(R Z6392 u82 82),Z2110,Z2110⟩,⟨Z3093,(R Z7276 u74 74),Z3093,Z3093⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32147 ok32147)
