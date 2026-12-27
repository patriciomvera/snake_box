import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38852 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 1071934784022036494) (lf 90117)) (node (lf 11879686313) (lf 981883685752750132) (lf 9003083092232709718120) (lf 11879686313)) (node (lf 7583965261) (lf 9298239969427482083368) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 130850541649958) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9346855575561) (lf 3359103) (lf 1107967979624382486) (lf 9346855575561)) (node (lf 16711622809) (lf 8456355907) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 7379517383576880857140) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 1157559258746617938) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698127499) (lf 1080953530968047640) (lf 1062960569982205990) (lf 14698127499)) (node (lf 2105535) (lf 918813494055895056) (lf 2105535) (lf 2105535)) (node (lf 14698569931) (lf 1117002667207360584) (lf 14698569931) (lf 14698569931)) (node (lf 3195139) (lf 1125974681820905480) (lf 3195139) (lf 3195139))) (node (node (lf 7046766601) (lf 92364211773480) (lf 9002920942854914785348) (lf 7046766601)) (node (lf 119310502109321) (lf 6346436652957855711262) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 2550407180) (lf 1712289) (lf 1712289)) (node (lf 3424553) (lf 129749620146188) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 8707745986390446866446) (lf 40134926016521)) (node (lf 7852171315) (lf 1135007172595253302) (lf 7852171315) (lf 7852171315)) (node (lf 1522266157712302146) (lf 7379517379178834346028) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16846315731) (lf 141303619682354) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850312) (lf 10939777091) (lf 7453376400973216923670) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 117658683949142) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 1135006070600597556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702429936633724986) (lf 1108019657409740916) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14832607389) (lf 89620667285532) (lf 1108019656671526950) (lf 14832607389)) (node (lf 680003) (lf 7379409281792660979736) (lf 680003) (lf 680003)) (node (lf 14832853197) (lf 1080980467258097748) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 7453376393276635529224) (lf 3293449) (lf 3293449))) (node (node (lf 163831125213194) (lf 819749701120606252) (lf 8781560015069509140550) (lf 163831125213194)) (node (lf 12175256455500754599946) (lf 7379535385880762466334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803241) (lf 141303619682316) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 1062957271447273484) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122891) (lf 3441009) (lf 8781559984283183562766) (lf 122891)) (node (lf 65424633258023) (lf 918844288233209928) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230546) (lf 9150503889449974857772) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664330421) (lf 1157554859760517188) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252030385236410391) (lf 918813493921603600) (lf 8781695096670051434518) (lf 1252030385236410391)) (node (lf 16980091037) (lf 131954482593904) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 9150666024534118629430) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 1107960283042775048) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218043535) (lf 819744752982736926) (lf 1107994367903711282) (lf 122606218043535)) (node (lf 116561924366530) (lf 810731504266543128) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523604055) (lf 1117024657439916144) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 9224416946743304585224) (lf 3293463) (lf 3293463))) (node (node (lf 3288719399) (lf 1116987273641484332) (lf 9076870049835984470086) (lf 3288719399)) (node (lf 59929625468941) (lf 8043591156435308150824) (lf 59929625468941) (lf 59929625468941)) (node (lf 1639378441399271468) (lf 1071934784021995534) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3293509) (lf 1098989367538040844) (lf 3293509) (lf 3293509)))) (node (node (node (lf 17043571204107) (lf 3424633) (lf 9224434964440348983310) (lf 17043571204107)) (node (lf 8120639543) (lf 1080976071694614604) (lf 8120639543) (lf 8120639543)) (node (lf 16443482325) (lf 1135001672554086444) (lf 16443482325) (lf 16443482325)) (node (lf 136356019716278) (lf 1157560357452955718) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 10330573028833030774806) (lf 756694357796782104) (lf 909834881834975270) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 702640715162943504) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961290) (lf 9150566947541339553850) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243728959) (lf 7305586267904576503816) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1315079681447624708) (lf 1134996726899245086) (lf 1071984262045827122) (lf 1315079681447624708)) (node (lf 57729259970569) (lf 711654511487467548) (lf 57729259970569) (lf 57729259970569)) (node (lf 729121) (lf 141296371384328) (lf 729121) (lf 729121)) (node (lf 3440927) (lf 1071934784021839884) (lf 3440927) (lf 3440927))) (node (node (lf 130854635823246) (lf 1080959579020197934) (lf 9076861044835752968266) (lf 130854635823246)) (node (lf 52232104534087) (lf 9150485872852442087464) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740299874350) (lf 1157562553255018518) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3293515) (lf 1108019656671526924) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 891790796242960398) (lf 1335435)) (node (lf 16174686377) (lf 1135006070465912884) (lf 9224480056511715786868) (lf 16174686377)) (node (lf 7583965201) (lf 7527055302971760164908) (lf 7583965201) (lf 7583965201)) (node (lf 132507057660081) (lf 141303753916454) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44531361898505) (lf 3473791) (lf 909809593067388950) (lf 44531361898505)) (node (lf 67624059232307) (lf 1080980466318344259) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804250415255) (lf 7896044232040197341236) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904835801273) (lf 1157555961688080488) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698373279) (lf 734173611149213724) (lf 1126010965704917030) (lf 14698373279)) (node (lf 2105533) (lf 6346382606463792283672) (lf 2105533) (lf 2105533)) (node (lf 1810525) (lf 8855401037858544992332) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 945830694041829384) (lf 3260675) (lf 3260675))) (node (node (lf 101166882300040) (lf 981877088682983464) (lf 8781695121958818873412) (lf 101166882300040)) (node (lf 8560262142083443769540) (lf 774706002561171486) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990819) (lf 107756703195148) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 137447141064716) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001391241) (lf 3260777) (lf 9224254820455253835790) (lf 92919001391241)) (node (lf 16443187381) (lf 900822190994817082) (lf 16443187381) (lf 16443187381)) (node (lf 133605361377491) (lf 819749698637578284) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 891820483057057825) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295670937) (lf 734173610343907344) (lf 8781541974282720559126) (lf 14295670937)) (node (lf 4094009373) (lf 1117012562409111619) (lf 4094009373) (lf 4094009373)) (node (lf 9076798001593970114710) (lf 837769594705231926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555311407322) (lf 639585914816921608) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 10551816850933027094542) (lf 981874339434151964) (lf 945863679390810162) (lf 10551816850933027094542)) (node (lf 1728707) (lf 756688308737998872) (lf 1728707) (lf 1728707)) (node (lf 16980353237) (lf 981902374967394390) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 9224263824355973709832) (lf 3326221) (lf 3326221))) (node (node (lf 499757) (lf 900827139401121836) (lf 8560235114981610897478) (lf 499757)) (node (lf 981896882577490058) (lf 9298059819944828796958) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355549880488) (lf 675618011645919246) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391803) (lf 1126007667169984524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624270987) (lf 3539313) (lf 8560235084195285319694) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 963880282359513160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771155) (lf 94566456344620) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513849524) (lf 1107993268392067105) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985504407) (lf 1080953530431176720) (lf 9076897045045469675542) (lf 100615985504407)) (node (lf 4228341791) (lf 136350381621368) (lf 4228341791) (lf 4228341791)) (node (lf 14564368585) (lf 1135007170112225334) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 7231763262812585050120) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270367) (lf 900809546275553310) (lf 1062960569982206002) (lf 270367)) (node (lf 1468216364308684866) (lf 1116976278928293912) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523603999) (lf 141300800765985) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 9224443968341068857352) (lf 3424537) (lf 3424537))) (node (node (lf 7449468967) (lf 94566456254508) (lf 8707809069770579001418) (lf 7449468967)) (node (lf 121509793849541) (lf 7896026211044618059816) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 1125988427059118094) (lf 139104127393965) (lf 139104127393965)) (node (lf 3227975) (lf 1062964968028782604) (lf 3227975) (lf 3227975)))) (node (node (node (lf 43432789794827) (lf 3539321) (lf 9076897040647423164430) (lf 43432789794827)) (node (lf 3825541145) (lf 1135019267223158860) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254355) (lf 819750798149206062) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 1157540566511796298) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 783709902542848024) (lf 1071964470836232230) (lf 12416393367)) (node (lf 516145) (lf 6641539514444890226704) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 1116994970625966138) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186097745982) (lf 9002686722688942260232) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 160532187676676) (lf 783718705078321192) (lf 1108016358136594482) (lf 160532187676676)) (node (lf 99135754527527676485861384) (lf 9297942725255005323292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827033) (lf 945844441561317384) (lf 1827033) (lf 1827033)) (node (lf 3178789) (lf 82465922400268) (lf 3178789) (lf 3178789))) (node (node (lf 3288719377) (lf 1135014320159031342) (lf 9224471026222716846154) (lf 3288719377)) (node (lf 61028197556239) (lf 7896125290236420390952) (lf 61028197556239) (lf 61028197556239)) (node (lf 16108085422) (lf 107756703236129) (lf 16108085422) (lf 16108085422)) (node (lf 3408207) (lf 7231799294908138962958) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 73733) (lf 3473761) (lf 1062927584633176078) (lf 73733)) (node (lf 1378133375436881971) (lf 918834390481076278) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948553) (lf 783720901618548780) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 108862456250418) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 82209907429036952849055752) (lf 94568939282476) (lf 1071939182068645910) (lf 82209907429036952849055752)) (node (lf 11585104751533025091634) (lf 1135023662652096579) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804116164807) (lf 7896125296833490157620) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 1157555961956515948) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119859250954378) (lf 774708756574732316) (lf 1071984262045827110) (lf 119859250954378)) (node (lf 1450145) (lf 7526974227183351070744) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 1080976069211586636) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 1107960283043086344) (lf 3326211) (lf 3326211))) (node (node (lf 1044936280432255112) (lf 1116985077504344104) (lf 9224434994127162933316) (lf 1044936280432255112)) (node (lf 8560262142083443769480) (lf 7527055295275178770462) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 111061479538700) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 115454224252940) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92369178460297) (lf 3309933) (lf 8707754993589701623822) (lf 92369178460297)) (node (lf 31339772796967) (lf 954865386523361338) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970819895490) (lf 7822320301741961707564) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1675407239156768820) (lf 909834887673495620) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14228553880) (lf 774708755769425936) (lf 7748542320551616135190) (lf 14228553880)) (node (lf 12685107373) (lf 119855223881795) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 9298059833138968330294) (lf 8120901719) (lf 8120901719)) (node (lf 138004951417018) (lf 882780298318807048) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 86441664369572614550765582) (lf 89620667678748) (lf 1098986069003108402) (lf 86441664369572614550765582)) (node (lf 11953868503918762827842) (lf 7895981166252251250712) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16980353181) (lf 1135024762298269782) (lf 16980353181) (lf 16980353181)) (node (lf 3326223) (lf 8781559980984648679432) (lf 3326223) (lf 3326223))) (node (node (lf 7315234829) (lf 954857689941966892) (lf 9224317901636362715206) (lf 7315234829)) (node (lf 59928820162635) (lf 9298113863140357341214) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 141296773939214) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 1062958370958917644) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 3162487) (lf 9076743918260092289038) (lf 24740957921293)) (node (lf 135252682408119) (lf 1117002669690388552) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470319301) (lf 8043744281021662281772) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 909835981346619425) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100066162573463) (lf 1134986279256612880) (lf 111055640870950) (lf 100066162573463)) (node (lf 8523341879) (lf 5756068777307456864272) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 900822188511789114) (lf 14564270233) (lf 14564270233)) (node (lf 139104664527037) (lf 8707502788712033533960) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319071) (lf 89620801503262) (lf 1126010965704917042) (lf 1319071)) (node (lf 13423403202) (lf 6715326497336932417564) (lf 13423403202) (lf 13423403202)) (node (lf 122610177982622) (lf 141303216980001) (lf 122610177982622) (lf 122610177982622)) (node (lf 3375389) (lf 78067875823628) (lf 3375389) (lf 3375389))) (node (node (lf 91277957943850287122137102) (lf 837765199141748782) (lf 9224317903835385970762) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 819747499614322728) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554371571884) (lf 909815645481811990) (lf 138554371571884) (lf 138554371571884)) (node (lf 3408201) (lf 1062977062656868364) (lf 3408201) (lf 3408201)))) (node (node (node (lf 87420906365067) (lf 3277179) (lf 882787994900414486) (lf 87420906365067)) (node (lf 12416639145) (lf 119857706909774) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 1135002771931119662) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 1157555959674814538) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416393353) (lf 837759151089598488) (lf 945864778902454310) (lf 12416393353)) (node (lf 466993) (lf 6420241635954756255760) (lf 466993) (lf 466993)) (node (lf 16846135515) (lf 954873080621727816) (lf 16846135515) (lf 16846135515)) (node (lf 1056893) (lf 891787497707978760) (lf 1056893) (lf 1056893))) (node (node (lf 161631833489447) (lf 837761900606865448) (lf 7453376426261984362564) (lf 161631833489447)) (node (lf 110514274869385) (lf 7527109337371195686940) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810649) (lf 1157554855733985288) (lf 1810649) (lf 1810649)) (node (lf 3309861) (lf 1062931982679457804) (lf 3309861) (lf 3309861))) (node (node (lf 7583703085) (lf 900818892459933748) (lf 9003083080138081812562) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 8043735271623384268840) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 141300800765990) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227987) (lf 9224047654872394416142) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 565253) (lf 3162467) (lf 1125977980355887118) (lf 565253)) (node (lf 1482805) (lf 963870386754863158) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 8855247897879028072492) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 141302814277682) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559497) (lf 10939383875) (lf 7453367393773962166294) (lf 114910844559497)) (node (lf 1548349) (lf 1080981569252753494) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 963869284760207412) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979451) (lf 1157559260625666158) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164998020239958028) (lf 819744752848519196) (lf 1108015258624950310) (lf 10478164998020239958028)) (node (lf 1597507) (lf 6346391613663047041048) (lf 1597507) (lf 1597507)) (node (lf 8389369933) (lf 1135039055815114830) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 8707745983091911983112) (lf 3482023) (lf 3482023))) (node (node (lf 3959808011) (lf 1135014319756378152) (lf 9224480030123436720196) (lf 3959808011)) (node (lf 43435877294091) (lf 7896017198347805163550) (lf 43435877294091) (lf 43435877294091)) (node (lf 1621361844068098088) (lf 141302814277644) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3277107) (lf 891820483057057804) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1138699) (lf 3285391) (lf 9224263827654508593166) (lf 1138699)) (node (lf 34638307680295) (lf 1116994973108994106) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 918828887218683948) (lf 51132995625029) (lf 51132995625029)) (node (lf 134706483601589) (lf 945863682545041476) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650343447) (lf 819734301515366416) (lf 9076707893861119770646) (lf 30238650343447)) (node (lf 12685058205) (lf 1135039055815114819) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 9298113876334496874550) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019261) (lf 1044909887320064008) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12819095695) (lf 774706001822973982) (lf 945864778902454322) (lf 12819095695)) (node (lf 117111747322053) (lf 7379508360984463310872) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 9298276025712291807322) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 8707908112678497615880) (lf 3490065) (lf 3490065))) (node (node (lf 129754989985965) (lf 981879282807103532) (lf 9224416980828165046342) (lf 129754989985965)) (node (lf 59928551710733) (lf 7527046293573482151976) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 909815644944941070) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 1126008766681628684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42334217805837) (lf 3309943) (lf 9224416950041839468558) (lf 42334217805837)) (node (lf 1515577) (lf 109962102554696) (lf 1515577) (lf 1515577)) (node (lf 14564368581) (lf 981879285223211052) (lf 14564368581) (lf 14564368581)) (node (lf 1684412239320891446) (lf 1157552660871446598) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117659959279767) (lf 878287699444989976) (lf 130849266090022) (lf 117659959279767)) (node (lf 12819325111) (lf 684626313432203280) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278219) (lf 8855401027962940342330) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 9224011622776840503304) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3557138473) (lf 981874339568369694) (lf 1098993765584617522) (lf 3557138473)) (node (lf 57729259987013) (lf 7822131141761518780444) (lf 57729259987013) (lf 57729259987013)) (node (lf 778273) (lf 725157614459142152) (lf 778273) (lf 778273)) (node (lf 3490077) (lf 909805195020582924) (lf 3490077) (lf 3490077))) (node (node (lf 130854635831471) (lf 918829992434565166) (lf 9076843030437243453514) (lf 130854635831471)) (node (lf 1062970472298815690) (lf 837761898123837480) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574767) (lf 1157555956185153558) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539273) (lf 1099008059235991564) (lf 3539273) (lf 3539273)))) (node (node (node (lf 95667176464522) (lf 3441021) (lf 1044917583901671446) (lf 95667176464522)) (node (lf 12416622745) (lf 138549404860494) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907479) (lf 9298239972726016966702) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554777) (lf 1157562556744679498) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10671595659) (lf 89620398850072) (lf 1098987168514752550) (lf 10671595659)) (node (lf 1564861) (lf 7527055287578597376016) (lf 1564861) (lf 1564861)) (node (lf 138003676356811) (lf 9298122893429356281928) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105593) (lf 1062924286098194440) (lf 2105593) (lf 2105593))) (node (node (lf 3825541159) (lf 918826693899681832) (lf 7748542345840383574084) (lf 3825541159)) (node (lf 128106595147913) (lf 9298122869240100470812) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777873) (lf 88520215609356) (lf 1777873) (lf 1777873)) (node (lf 3227943) (lf 108856349081612) (lf 3227943) (lf 3227943))) (node (node (lf 11879702701) (lf 98966985883700) (lf 8781713156148537688168) (lf 11879702701)) (node (lf 5436465225) (lf 9150548923247225389096) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991730552880) (lf 127552006717478) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375445) (lf 909805195020779534) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 1098956382188912654) (lf 548869)) (node (lf 11879686289) (lf 1080962877555081268) (lf 9076870068527682142312) (lf 11879686289)) (node (lf 5436448785) (lf 1080956278002286632) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074449) (lf 141303216980006) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175854093) (lf 3383707) (lf 1125982378402299926) (lf 26939175854093)) (node (lf 9150418326558640242840) (lf 963886879429279828) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415315) (lf 7896026217641687826484) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 1157560358258262098) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373277) (lf 1116982327987077144) (lf 1071967769371164710) (lf 14698373277)) (node (lf 1548473) (lf 1080943083862753296) (lf 1548473) (lf 1548473)) (node (lf 16846119123) (lf 1135017065716875336) (lf 16846119123) (lf 16846119123)) (node (lf 3219847) (lf 882780298319118344) (lf 3219847) (lf 3219847))) (node (node (lf 89464347826477860678582280) (lf 954855490918711336) (lf 9076707919149887209540) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 6420241643651337650206) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445732885817342951584) (lf 10804838412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522857) (lf 130849265991692) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 8781532962685419290638) (lf 40134926082057)) (node (lf 7852204085) (lf 100066497904694) (lf 7852204085) (lf 7852204085)) (node (lf 1522266157846519874) (lf 7527091331768779194412) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1126035163149394130) (lf 135247849472033) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 936845490254913672) (lf 734170311808974864) (lf 7748524306153106620438) (lf 936845490254913672)) (node (lf 4094074925) (lf 117660831432790) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 7527109351664846848054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067229403) (lf 1157560360539963508) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1302559) (lf 107212853329948) (lf 1126035154961088550) (lf 1302559)) (node (lf 1614019) (lf 711652309242986520) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 1135023662786642004) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 8560181037701221892104) (lf 3178765) (lf 3178765))) (node (node (lf 163831125229578) (lf 837764099630121004) (lf 9002920943954426413126) (lf 163831125229578)) (node (lf 120410282221707) (lf 7527109338470707314718) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789159081) (lf 141303753916428) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424565) (lf 1071964470836232204) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033287691) (lf 3457393) (lf 9002920913168100835342) (lf 5033287691)) (node (lf 65424633258007) (lf 109962102161480) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308436063486623812) (lf 9298077842039919706156) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1135043461982863572) (lf 1157555959272161348) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047979033067543) (lf 89619861979152) (lf 9076843001849941131286) (lf 1252047979033067543)) (node (lf 1564735) (lf 1135043456478969976) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 9298239977124063477814) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 5534662808028219293704) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122608365592727) (lf 819741998096760862) (lf 1126008766681628722) (lf 122608365592727)) (node (lf 1630279) (lf 819738703521300504) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1135039055949430896) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 8781713103371979554824) (lf 3326231) (lf 3326231))) (node (node (lf 3288719375) (lf 1135001675037114412) (lf 9224444002425929318470) (lf 3288719375)) (node (lf 100344827939109294114897932) (lf 810740300359565352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 1071934785297694734) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342661) (lf 1107996566926999564) (lf 3342661) (lf 3342661)))) (node (node (node (lf 25840603766799) (lf 3449251) (lf 9003083042754686468110) (lf 25840603766799)) (node (lf 3825639465) (lf 1080976068271767619) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 819750794927980590) (lf 16443416773) (lf 16443416773)) (node (lf 1117028513516011702) (lf 1157562556476244038) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84628054252200188107210760) (lf 774708756306296856) (lf 945863679390810150) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 6198817656675055681552) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955625001034) (lf 9298239979323086733370) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 115457138711704186634747998) (lf 7453160220494521352200) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 160532187676712) (lf 89620801896478) (lf 1108013059601662002) (lf 160532187676712)) (node (lf 99135754527527676485877828) (lf 6420241642551826022428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 663585) (lf 1157532865501102088) (lf 663585) (lf 663585)) (node (lf 3473695) (lf 1098956382188716044) (lf 3473695) (lf 3473695))) (node (node (lf 1450033) (lf 1116988376039227438) (lf 9224434997425697816650) (lf 1450033)) (node (lf 61028197556295) (lf 900812292907139112) (lf 61028197556295) (lf 61028197556295)) (node (lf 1966319) (lf 3355754529) (lf 1966319) (lf 1966319)) (node (lf 3342667) (lf 1126035154961088524) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 909805195020877838) (lf 1597579)) (node (lf 16174686353) (lf 98966986276916) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 783720898397323308) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 141304022384678) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44531361882121) (lf 3506559) (lf 945838390623223830) (lf 44531361882121)) (node (lf 4228341811) (lf 1117009266760155220) (lf 4228341811) (lf 4228341811)) (node (lf 122609976631495) (lf 837768495193604148) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360920) (lf 1157559260223012968) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102265185861770) (lf 711654507528044572) (lf 1071972167417741350) (lf 102265185861770)) (node (lf 1515697) (lf 6420169582758764707864) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 8855419052257054507084) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 1044909887320375304) (lf 3285391) (lf 3285391))) (node (node (lf 127555698294953) (lf 981877083783847976) (lf 9076843027138708570180) (lf 127555698294953)) (node (lf 7969930299079227113608) (lf 7822194193255813709854) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16241934498) (lf 107762944606220) (lf 16241934498) (lf 16241934498)) (node (lf 3260715) (lf 107756703334412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110511187435657) (lf 3342697) (lf 7453376396575170412558) (lf 110511187435657)) (node (lf 16443220149) (lf 900827140340645946) (lf 16443220149) (lf 16443220149)) (node (lf 8929206034056162730178) (lf 7379535393577343860780) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 891820487016497220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295670941) (lf 878288798419763216) (lf 9002902903167637831702) (lf 14295670941)) (node (lf 8389107757) (lf 1135026963804553306) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 7896107283534492270646) (lf 1777753) (lf 1777753)) (node (lf 138555311407290) (lf 675614712372756488) (lf 138555311407290) (lf 138555311407290))) (node (node (lf 10551960966121102950414) (lf 1080953531236483100) (lf 1044942872669356082) (lf 10551960966121102950414)) (node (lf 1613893) (lf 6715389545532692463640) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 9150666042126304673878) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 7748542312855034740744) (lf 3211535) (lf 3211535))) (node (node (lf 368653) (lf 918828892922937388) (lf 8707809067571555745862) (lf 368653)) (node (lf 119860392116362) (lf 918821190637289502) (lf 119860392116362) (lf 119860392116362)) (node (lf 131957033337000) (lf 725162012908371982) (lf 131957033337000) (lf 131957033337000)) (node (lf 3522875) (lf 909835981346619404) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1663115) (lf 3178869) (lf 8707809036785230168078) (lf 1663115)) (node (lf 135802102669463) (lf 981894680869027912) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368595) (lf 7896161321232462676012) (lf 14564368595) (lf 14564368595)) (node (lf 1135043461982617780) (lf 1157560357318737988) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118208171548823) (lf 1116982327450206224) (lf 9224480004834669281302) (lf 118208171548823)) (node (lf 8523341883) (lf 136347898544195) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 900822185290563642) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 7305550239107557474312) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270365) (lf 900827138461597726) (lf 1071967769371164722) (lf 270365)) (node (lf 1468220762355195970) (lf 1134990677437808664) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070935) (lf 141301337702433) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 9076897037348888281096) (lf 3473689) (lf 3473689))) (node (node (lf 4228243471) (lf 810743601377476654) (lf 8781596046065551425610) (lf 4228243471)) (node (lf 130305886871749) (lf 8855256902879259574312) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554573168844) (lf 141297310810134) (lf 138554573168844) (lf 138554573168844)) (node (lf 3293511) (lf 1071972167417741324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 43433863667727) (lf 3187075) (lf 9224470993237368012814) (lf 43433863667727)) (node (lf 8120639529) (lf 1135019264605519939) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254343) (lf 8855355985369596788782) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 1044946175029739594) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563877015) (lf 878297595049787416) (lf 1098986069003108390) (lf 14563877015)) (node (lf 516129) (lf 6862900443329807499280) (lf 516129) (lf 516129)) (node (lf 138003542139091) (lf 8855392028460266979400) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 9076473698983914684424) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 30239724216359) (lf 878297596123529256) (lf 1108019656671526962) (lf 30239724216359)) (node (lf 114912455614661) (lf 7822239228152575868956) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827025) (lf 1157540562082611208) (lf 1827025) (lf 1827025)) (node (lf 3195173) (lf 882787994900283404) (lf 3195173) (lf 3195173))) (node (node (lf 7583703087) (lf 95668451393582) (lf 9224480033421971603530) (lf 7583703087)) (node (lf 61028197523471) (lf 8043699242826365239336) (lf 61028197523471) (lf 61028197523471)) (node (lf 1958062) (lf 141300398063654) (lf 1958062) (lf 1958062)) (node (lf 3457359) (lf 7453160223793056235534) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 4630585349) (lf 3490145) (lf 1071934784022134798) (lf 4630585349)) (node (lf 168228903354419) (lf 100066497511478) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027399313) (lf 7379508371979579588652) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 111061479538738) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316511015049) (lf 95668450910254) (lf 1098960780235522070) (lf 97316511015049)) (node (lf 16845873339) (lf 116559172321364) (lf 16845873339) (lf 16845873339)) (node (lf 118211661586583) (lf 918833288486420532) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854496202495295672) (lf 1157559260491448428) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119859250970762) (lf 783715955829489692) (lf 1108013059601661990) (lf 119859250970762)) (node (lf 2105521) (lf 702645109988229144) (lf 2105521) (lf 2105521)) (node (lf 6241820749) (lf 9298276018015710412876) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1125974681821003784) (lf 3350935) (lf 3350935))) (node (node (lf 3959808045) (lf 1116985074618228776) (lf 9003083072441500418116) (lf 3959808045)) (node (lf 8560262142083443753096) (lf 7822203200455068467230) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 141300800765964) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 127550328553484) (lf 3162419) (lf 3162419)))) (node (node (node (lf 109961364504713) (lf 3342701) (lf 8781541969884674048014) (lf 109961364504713)) (node (lf 65424767508531) (lf 963872585778118714) (lf 65424767508531) (lf 65424767508531)) (node (lf 1089990970954113218) (lf 7896107278036934131756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1675405039931916340) (lf 909834885526011972) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14228553884) (lf 783715955024183312) (lf 8707773012386257649686) (lf 14228553884)) (node (lf 12685107357) (lf 1117024659922944112) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 900819989488533558) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 891787497707765768) (lf 2072701) (lf 2072701))) (node (node (lf 10671546511) (lf 107212853723164) (lf 1107993268392067122) (lf 10671546511)) (node (lf 11953832472922519257092) (lf 783709903281045528) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9298154428528259072156) (lf 9150666044325327929434) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375377) (lf 9002920909869565952008) (lf 3375377) (lf 3375377))) (node (node (lf 12617908397) (lf 954870334929666092) (lf 8781695123058330501190) (lf 12617908397)) (node (lf 59928551710789) (lf 8855419026968287068190) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 88520215904270) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 1071965570347876364) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 9224317870850037137422) (lf 42333143965709)) (node (lf 1107989974287310998) (lf 1117002666804314179) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14295916741) (lf 9150548925446248644652) (lf 14295916741) (lf 14295916741)) (node (lf 66528440148023) (lf 1157536168196784198) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117658348617879) (lf 89619862372368) (lf 115454224252966) (lf 117658348617879)) (node (lf 4228243487) (lf 5829855753602429288464) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 8855355991966666555450) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131228) (lf 8781289765007005958152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319069) (lf 954852741804097566) (lf 1044950569250865202) (lf 1319069)) (node (lf 14362927298) (lf 7379409283991684235292) (lf 14362927298) (lf 14362927298)) (node (lf 778333) (lf 141303753916449) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 78068681129996) (lf 3391773) (lf 3391773))) (node (node (lf 131403519221903) (lf 837765192699297838) (lf 8707908148962381332554) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 7379535391378320605224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 1157536164975558678) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3424585) (lf 1071984262045827084) (lf 3424585) (lf 3424585)))) (node (node (node (lf 96217938927759) (lf 3375485) (lf 891795194289373206) (lf 96217938927759)) (node (lf 12416639129) (lf 131952334995534) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 95665967972398) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 1157559258209747018) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563877001) (lf 878304192119652376) (lf 1044943972181000230) (lf 14563877001)) (node (lf 466977) (lf 7527046280379342618640) (lf 466977) (lf 466977)) (node (lf 122610245066955) (lf 8043744296414825070664) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 909801896485896200) (lf 1056889) (lf 1056889))) (node (node (lf 161631833538599) (lf 900812295390167080) (lf 7748524331441874059332) (lf 161631833538599)) (node (lf 128107132035271) (lf 8855355975473992138780) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810641) (lf 1157559253780561928) (lf 1810641) (lf 1810641)) (node (lf 3326245) (lf 1107967979624251404) (lf 3326245) (lf 3326245))) (node (node (lf 3288670225) (lf 900827139937992756) (lf 9076870056433054236754) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 954855488435683368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 115459526115366) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3277139) (lf 78068681326606) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1122313) (lf 3195235) (lf 7305793436785970806798) (lf 1122313)) (node (lf 3825639475) (lf 981884785264377910) (lf 3825639475) (lf 3825639475)) (node (lf 50033618231379) (lf 9150395803058917769260) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 129753177489458) (lf 16443662547) (lf 16443662547))) (node (node (lf 792721505079378056) (lf 117658683621443) (lf 8707745990788493377558) (lf 792721505079378056)) (node (lf 4094124085) (lf 1117010366271782998) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068439) (lf 8855419039062914973748) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727731871803) (lf 1157560360137310318) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958028) (lf 837759151358033948) (lf 1099009158747635750) (lf 10478164998020239958028)) (node (lf 565315) (lf 6420178589958019465240) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 136347898544206) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 8781532959386884407304) (lf 3514795) (lf 3514795))) (node (node (lf 1342104577880981514) (lf 92369916510248) (lf 7748542346939895201862) (lf 1342104577880981514)) (node (lf 12175256455500821782594) (lf 7379517371482252951582) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1621357445551554600) (lf 129751030005772) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309875) (lf 909834881834975244) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006739467) (lf 3309935) (lf 7748542316153569624078) (lf 1006739467)) (node (lf 34638307680279) (lf 1135009371618508858) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327135158341) (lf 7822338316140471222316) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 1157540566109143108) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830836387863) (lf 837759150552727568) (lf 9224281846451064619030) (lf 47830836387863)) (node (lf 16980091061) (lf 1135039060579942512) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 954863185017077814) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 1062924286097981448) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966579343) (lf 878296495940796446) (lf 1044943972181000242) (lf 14966579343)) (node (lf 954875284611965122) (lf 7527082313574408159256) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604059) (lf 1117012562812010586) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 8781695088973470040072) (lf 3162391) (lf 3162391))) (node (node (lf 15839232173) (lf 1080958479508570156) (lf 8781713137456840015942) (lf 15839232173)) (node (lf 59928820162629) (lf 7895981175048344272936) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441600868428) (lf 1157536164438687758) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3547567) (lf 945866977925742604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017446539126980612) (lf 3342711) (lf 8781713106670514438158) (lf 81000834017446539126980612)) (node (lf 3825655861) (lf 112161125417036) (lf 3825655861) (lf 3825655861)) (node (lf 16443449557) (lf 9150666019036560490540) (lf 16443449557) (lf 16443449557)) (node (lf 1684415537855774774) (lf 1157554859894734918) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1253401) (lf 734173610880778264) (lf 134148203626534) (lf 1253401)) (node (lf 12819325103) (lf 5829873768000938803216) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978123) (lf 9298122885732774887482) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872510601273245884) (lf 675614713446580232) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3020234757) (lf 1080953531370700830) (lf 1108000964973576242) (lf 3020234757)) (node (lf 40136939708425) (lf 7895918118056491204636) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 74769341095944) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 945833992576417804) (lf 3522845) (lf 3522845))) (node (node (lf 130853696299150) (lf 95668451000366) (lf 9224416983027188301898) (lf 130853696299150)) (node (lf 1062970472097464516) (lf 7822320299542938452008) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856700463) (lf 1157559254720086038) (lf 62129856700463) (lf 62129856700463)) (node (lf 3162443) (lf 1108015258624950284) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95668115996815) (lf 3473789) (lf 1062931982679588886) (lf 95668115996815)) (node (lf 16711622837) (lf 138546787237955) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 1116988373556199470) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554745) (lf 1157552661676752978) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550660253) (lf 83568118751256) (lf 1107994367903711270) (lf 12550660253)) (node (lf 1564857) (lf 9297978747454954586128) (lf 1564857) (lf 1564857)) (node (lf 14967070923) (lf 963880279876485192) (lf 14967070923) (lf 14967070923)) (node (lf 2105585) (lf 1071931485487153160) (lf 2105585) (lf 2105585))) (node (node (lf 2751782921) (lf 918826688061136936) (lf 8560199085085080240196) (lf 2751782921)) (node (lf 128107132035269) (lf 8855419025868775440412) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105561) (lf 141296773742604) (lf 2105561) (lf 2105561)) (node (lf 3260711) (lf 111055640772620) (lf 3260711) (lf 3260711))) (node (node (lf 11879702697) (lf 954862087988478004) (lf 9003074085033454960744) (lf 11879702697)) (node (lf 7583965263) (lf 963862687690440744) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279994892218925104) (lf 141302814277670) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3391829) (lf 945833992576614414) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548875) (lf 3391835) (lf 1107963581577871374) (lf 548875)) (node (lf 16174686381) (lf 1116991674574110772) (lf 9224444021117626990696) (lf 16174686381)) (node (lf 7583965257) (lf 1116985075021316136) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 134148203528225) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898509) (lf 3408255) (lf 882787994900512790) (lf 44531361898509)) (node (lf 1531963) (lf 981901277938794580) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 819754096684089396) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 1157562557281550418) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550660235) (lf 1134996726496591896) (lf 1098989367538040870) (lf 12550660235)) (node (lf 1548465) (lf 1134986279391297552) (lf 1548465) (lf 1548465)) (node (lf 16846119115) (lf 1080976068271784012) (lf 16846119115) (lf 16846119115)) (node (lf 3227907) (lf 891787497708077064) (lf 3227907) (lf 3227907))) (node (node (lf 128104984289417) (lf 954870334661230632) (lf 9224281871739832057924) (lf 128104984289417)) (node (lf 128107132035209) (lf 7379472335485979164702) (lf 128107132035209) (lf 128107132035209)) (node (lf 2900034) (lf 10804936716) (lf 2900034) (lf 2900034)) (node (lf 3162411) (lf 134148203528204) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083120300036) (lf 3178857) (lf 9002893891570336563214) (lf 9740205152083120300036)) (node (lf 7852236853) (lf 100064014393398) (lf 7852236853) (lf 7852236853)) (node (lf 120410953392339) (lf 7822239236948668891180) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 141303753916466) (lf 2007157) (lf 2007157))) (node (node (lf 12147990681) (lf 684626312694005776) (lf 8560181045397803286550) (lf 12147990681)) (node (lf 4094074909) (lf 1080983768276009050) (lf 4094074909) (lf 4094074909)) (node (lf 9076770979996205891734) (lf 7822257256844736544822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067229371) (lf 1157562559563251828) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 34636696838159) (lf 954852741669879836) (lf 891820483057057842) (lf 34636696838159)) (node (lf 1630403) (lf 6715371531134182948888) (lf 1630403) (lf 1630403)) (node (lf 14832853149) (lf 8855419057754612645974) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 8707754990291166740488) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 837764093187670060) (lf 9076707920249398837318) (lf 1417261)) (node (lf 119860459299010) (lf 7822257243650597011486) (lf 119860459299010) (lf 119860459299010)) (node (lf 136904835670185) (lf 137449758998540) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424567) (lf 1098986069003108364) (lf 3424567) (lf 3424567)))) (node (node (node (lf 614411) (lf 3482023) (lf 9076707889463073259534) (lf 614411)) (node (lf 34638307581975) (lf 954873083104755784) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230532) (lf 918828890439909420) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982863540) (lf 1098986072023400516) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10256777044239291973655) (lf 79170072240144) (lf 9076870023447705403414) (lf 10256777044239291973655)) (node (lf 4228341815) (lf 1135043453861691459) (lf 4228341815) (lf 4228341815)) (node (lf 16711885015) (lf 1080963974583681078) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 639585916427550728) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843072142) (lf 837759151492251678) (lf 945866977925742642) (lf 8191210140627843072142)) (node (lf 47834058006599) (lf 8855419023669752184856) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 1135043453995942008) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 9003083039456151584776) (lf 3375385) (lf 3375385))) (node (node (lf 4228243495) (lf 1135001672419401772) (lf 9224471024023693590598) (lf 4228243495)) (node (lf 114912724082885) (lf 6863008542915004121128) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 1157555955648282638) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162439) (lf 1126010965704917004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 43432789811215) (lf 3473785) (lf 9076870019049658892302) (lf 43432789811215)) (node (lf 3825639449) (lf 1117004868713644108) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 8855256906177794457646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136356019486902) (lf 945866977925742625) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10330573028833030774792) (lf 878296495538143256) (lf 1044942872669356070) (lf 10330573028833030774792)) (node (lf 860289795624386718) (lf 6346391609265000529936) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765696389844770185298) (lf 1080966173606936634) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711704186634747966) (lf 8559964864919107715080) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 160531650772996) (lf 774711505823563816) (lf 1108015258624950322) (lf 160531650772996)) (node (lf 99135164195684672269221896) (lf 7527055294175667142684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106390194915959185433296928) (lf 1157533965012746248) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 1107963581577674764) (lf 3490079) (lf 3490079))) (node (node (lf 3288719405) (lf 1116988373153112110) (lf 9076870052035007725642) (lf 3288719405)) (node (lf 43435743043599) (lf 918826688195428392) (lf 43435743043599) (lf 43435743043599)) (node (lf 16108085422) (lf 8657453094) (lf 16108085422) (lf 16108085422)) (node (lf 3457357) (lf 675618011981463566) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13020446858) (lf 3408225) (lf 945833992576712718) (lf 13020446858)) (node (lf 8855234388183685070992) (lf 837769597188259894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 8855220876281263800364) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 107762944606258) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 82209907429036952849072140) (lf 3539327) (lf 1044917583901769750) (lf 82209907429036952849072140)) (node (lf 67624193450035) (lf 1117009263874179139) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068499) (lf 7896107282434980642868) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360888) (lf 1157560359734657128) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119857371906186) (lf 878288799225069596) (lf 1108000964973576230) (lf 119857371906186)) (node (lf 1515681) (lf 6862891440528599253016) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 9150666036628746534988) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 1062924286098292744) (lf 3293443) (lf 3293443))) (node (node (lf 127555161366664) (lf 1080956280485314600) (lf 9224416979728653418564) (lf 127555161366664)) (node (lf 8560226109437932765320) (lf 8855211861385427648542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 141300398063628) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 108856349179916) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 7748524301755060109326) (lf 110512261177481)) (node (lf 134153036562613) (lf 918836589504331834) (lf 134153036562613) (lf 134153036562613)) (node (lf 981902380739748034) (lf 7527109346167288709164) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727329169461) (lf 1157533969039278148) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12080873624) (lf 756694357259911184) (lf 9076689879462610255894) (lf 12080873624)) (node (lf 8389107741) (lf 1135026961187029059) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 8855337975369133785142) (lf 5973401685) (lf 5973401685)) (node (lf 138555311210682) (lf 74769340923912) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 10551960982613844549654) (lf 1116982328255512604) (lf 1062957271447273522) (lf 10551960982613844549654)) (node (lf 46734412161093) (lf 7527046284777389129752) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 9298239994716249522262) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 8560199052099731406856) (lf 3244303) (lf 3244303))) (node (node (lf 892973) (lf 918841537910636588) (lf 8781596043866528170054) (lf 892973)) (node (lf 1679437) (lf 8855355976573503766558) (lf 1679437) (lf 1679437)) (node (lf 136355079848104) (lf 88520215805966) (lf 136355079848104) (lf 136355079848104)) (node (lf 3350935) (lf 945864778902454284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740152582155) (lf 3277173) (lf 8781596013080202592270) (lf 24740152582155)) (node (lf 135802505322647) (lf 1080973872671359048) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 8043735273822407524396) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 1126007669787672644) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 1116971880478695440) (lf 107756703334438) (lf 118209782161559)) (node (lf 4228309039) (lf 138549404876924) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 8855337977568157040698) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 7453124191697502322696) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270361) (lf 918823944785068062) (lf 1098989367538040882) (lf 270361)) (node (lf 1468220762757849154) (lf 6198817663272125448220) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967070879) (lf 141302814277665) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 9224479997138087886856) (lf 3490073) (lf 3490073))) (node (node (lf 7449468943) (lf 819750800632234030) (lf 9002956974950468698186) (lf 7449468943)) (node (lf 130306960629963) (lf 9150404808059149271080) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554573168812) (lf 141297310908438) (lf 138554573168812) (lf 138554573168812)) (node (lf 3342663) (lf 1108000964973576204) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9961593105863934074890) (lf 3219847) (lf 9224480000436622770190) (lf 9961593105863934074890)) (node (lf 8120639513) (lf 112161125810252) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254295) (lf 1080959575597367342) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440295513) (lf 1157552661139882058) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 119307280507017) (lf 810737553325326360) (lf 1107993268392067110) (lf 119307280507017)) (node (lf 1056831) (lf 7526983229984559317008) (lf 1056831) (lf 1056831)) (node (lf 14832853203) (lf 9150539933640156676168) (lf 14832853203) (lf 14832853203)) (node (lf 2105473) (lf 74770146443272) (lf 2105473) (lf 2105473))) (node (node (lf 1324087980348211239) (lf 810740302842593320) (lf 1126034055449444402) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 9297978754052024352796) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105567) (lf 1044909887320236040) (lf 2105567) (lf 2105567)) (node (lf 3227941) (lf 891795194289242124) (lf 3227941) (lf 3227941))) (node (node (lf 3288703017) (lf 819754099167117364) (lf 9224416987425234813010) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 918826691416653864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 141300532297766) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 8781325797102559870990) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 106501) (lf 3514795) (lf 1098956382189010958) (lf 106501)) (node (lf 168229171789875) (lf 100060793167926) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948497) (lf 7527082324569524437036) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 141300800766002) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114908697059465) (lf 98966985793588) (lf 1107967979624480790) (lf 114908697059465)) (node (lf 16845889723) (lf 116556688949315) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164759) (lf 954862085505450036) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 1157560360003092588) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 878297595318222876) (lf 1071986461069115430) (lf 1286173)) (node (lf 2105505) (lf 7895909108658213191704) (lf 2105505) (lf 2105505)) (node (lf 8389369941) (lf 1135019264740130892) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 7453367386077380771848) (lf 3416479) (lf 3416479))) (node (node (lf 3154485259) (lf 1134999476013858856) (lf 9076870048736472842308) (lf 3154485259)) (node (lf 1663051) (lf 9297942726354516951070) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 115459526115340) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195187) (lf 129749620244492) (lf 3195187) (lf 3195187)))) (node (node (node (lf 109962438246537) (lf 3211631) (lf 9002902898769591320590) (lf 109962438246537)) (node (lf 31339772698647) (lf 981886984287633466) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 8043681230626878980140) (lf 1744981) (lf 1744981)) (node (lf 1675407238955171892) (lf 1157536168062566468) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 116560313417880) (lf 810737552788455440) (lf 8781559988681230073878) (lf 116560313417880)) (node (lf 16980091067) (lf 1117024657037197379) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 918834387998048310) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 909801896485683208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12819095703) (lf 756694358199435294) (lf 1126007667169984562) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 6715425574329711493144) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1826911) (lf 9298239996915272777818) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 8560235080896750436360) (lf 3440913) (lf 3440913))) (node (node (lf 129754989985965) (lf 963864889196724268) (lf 9003056051943247773766) (lf 129754989985965)) (node (lf 42336231399437) (lf 1080950780444147742) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 882794047180668942) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 1098987168514752524) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 8707908115977032499214) (lf 42334217707533)) (node (lf 135252279746710) (lf 1135017068199903304) (lf 135252279746710) (lf 135252279746710)) (node (lf 16443416787) (lf 963864886713696300) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 945864784204152902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117659959230615) (lf 79173293465616) (lf 127550328553510) (lf 117659959230615)) (node (lf 8523341871) (lf 6420151563962208682000) (lf 8523341871) (lf 8523341871)) (node (lf 9150562459341049888920) (lf 8855392020763685584954) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513900345131196) (lf 9002650693891923230728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319065) (lf 954870333990141982) (lf 1062964968028782642) (lf 1319065)) (node (lf 1646665) (lf 7526983236581629083676) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 141296371073032) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 882783596853706764) (lf 3440925) (lf 3440925))) (node (node (lf 131404458745999) (lf 900815593925050414) (lf 8781695125257353756746) (lf 131404458745999)) (node (lf 990906280989769924) (lf 8043618178033072422952) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 945844442500841494) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 1108013059601661964) (lf 3457353) (lf 3457353)))) (node (node (node (lf 783713206245908618) (lf 3391869) (lf 909809593067290646) (lf 783713206245908618)) (node (lf 16711622839) (lf 136350381572174) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 954858786970566702) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955257345633878072) (lf 1157560357721391178) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14564139161) (lf 900809545872900120) (lf 1062958370958917670) (lf 14564139161)) (node (lf 401441) (lf 774698305979777040) (lf 401441) (lf 401441)) (node (lf 138003676356819) (lf 8855401035659521736776) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 945830694041731080) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 900812289283219496) (lf 9076689904751377694788) (lf 1384489)) (node (lf 114912455614601) (lf 1134992876326469660) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 1157560353292206088) (lf 2105565) (lf 2105565)) (node (lf 3162407) (lf 3355754508) (lf 3162407) (lf 3162407))) (node (node (lf 7583703081) (lf 918833290969448500) (lf 9224444009022999085138) (lf 7583703081)) (node (lf 1712209) (lf 8043744278822639026216) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184944) (lf 127550328455201) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3293523) (lf 882783596853903374) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 22541666230281) (lf 3228003) (lf 7453367389375915655182) (lf 22541666230281)) (node (lf 4094074931) (lf 1080963977066709046) (lf 4094074931) (lf 4094074931)) (node (lf 12470404365078758056002) (lf 9297969755648862617644) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16846348531) (lf 141303082745906) (lf 16846348531) (lf 16846348531))) (node (node (lf 936836693155233928) (lf 131952334995523) (lf 9076680872263355498518) (lf 936836693155233928)) (node (lf 4094124077) (lf 1117010363385823299) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 981883683269722164) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243499579) (lf 1157562559160598638) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1548445) (lf 900809546141335580) (lf 1108016358136594470) (lf 1548445)) (node (lf 581699) (lf 6641539518842936737816) (lf 581699) (lf 581699)) (node (lf 8389369885) (lf 138546921832526) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9076680864566774104072) (lf 3547567) (lf 3547567))) (node (node (lf 163831125229612) (lf 783720904101576748) (lf 8560199086184591867974) (lf 163831125229612)) (node (lf 12175202411205714526218) (lf 819741998834958366) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1621361843598065704) (lf 141303082745868) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326259) (lf 945863679390810124) (lf 3326259) (lf 3326259)))) (node (node (node (lf 106507) (lf 3375473) (lf 8560199055398266290190) (lf 106507)) (node (lf 65425170161715) (lf 102265521160250) (lf 65425170161715) (lf 65425170161715)) (node (lf 102762974726248130400632900) (lf 7896125292435443646508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028021) (lf 1157552660737228868) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447000599) (lf 900809545336029200) (lf 9076743922658138800150) (lf 47832447000599)) (node (lf 12684992669) (lf 131952335110256) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 963870384271835190) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 1071931485486940168) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14966841503) (lf 783715955963707422) (lf 1062958370958917682) (lf 14966841503)) (node (lf 112163609419970) (lf 7822230218754297856024) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087583) (lf 1135026961321525338) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 9003056017858387312648) (lf 3211543) (lf 3211543))) (node (node (lf 129754989985965) (lf 1080958476085649452) (lf 9076861042636729712710) (lf 129754989985965)) (node (lf 44535388872717) (lf 7379508369780556333096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441600868396) (lf 1157552657113350158) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3178821) (lf 1044946171204288524) (lf 3178821) (lf 3178821)))) (node (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 9003074035555431710734) (lf 81000834017453136196747268)) (node (lf 3825655849) (lf 963882481382768716) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206597) (lf 1080958477025542188) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 1157555959406379078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 48929945346057) (lf 711652308504789016) (lf 135247849472038) (lf 48929945346057)) (node (lf 12819325087) (lf 6420169578360718196752) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905995) (lf 963872583295090746) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243729007) (lf 675614714251886600) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3557105669) (lf 1116982328389730334) (lf 1126015363751493682) (lf 3557105669)) (node (lf 57729796874311) (lf 8855148809891132719132) (lf 57729796874311) (lf 57729796874311)) (node (lf 761889) (lf 88519813152776) (lf 761889) (lf 761889)) (node (lf 3359007) (lf 1044913185854963724) (lf 3359007) (lf 3359007))) (node (node (lf 1071961176731410574) (lf 954858789453594670) (lf 8781713139655863271498) (lf 1071961176731410574)) (node (lf 1062970472298815684) (lf 7896107275837910876200) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438094895) (lf 1107967979624341526) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195211) (lf 1126029657402867724) (lf 3195211) (lf 3195211)))) (node (node (node (lf 95668115988618) (lf 3506557) (lf 1071939182068547606) (lf 95668115988618)) (node (lf 12416524441) (lf 138551552344142) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215151126) (lf 1135002772065714222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 1157554860700041298) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698143901) (lf 954852741401444376) (lf 1126008766681628710) (lf 14698143901)) (node (lf 1564849) (lf 819734305474789392) (lf 1564849) (lf 1564849)) (node (lf 16846151899) (lf 9298239987019668127816) (lf 16846151899) (lf 16846151899)) (node (lf 3162371) (lf 1098953083654029320) (lf 3162371) (lf 3162371))) (node (node (lf 7046766631) (lf 918841537642201128) (lf 8707773037675025088580) (lf 7046766631)) (node (lf 114912455598217) (lf 1080949680932519964) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 88520752545804) (lf 1777825) (lf 1777825)) (node (lf 3309863) (lf 115454224154636) (lf 3309863) (lf 3309863))) (node (node (lf 11879702673) (lf 954870335466537012) (lf 9076861061328427384936) (lf 11879702673)) (node (lf 5436465169) (lf 9298140890235679752232) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 141303082745894) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359063) (lf 1044913185855160334) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 141841429250052) (lf 3473755) (lf 1125977980355788814) (lf 141841429250052)) (node (lf 11879653521) (lf 1135006073083625524) (lf 9224471044914414518380) (lf 11879653521)) (node (lf 5436416017) (lf 1134999473530830888) (lf 5436416017) (lf 5436416017)) (node (lf 132507057856721) (lf 141303619682342) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26939175854089) (lf 3441023) (lf 891795194289471510) (lf 26939175854089)) (node (lf 4094124083) (lf 1080980469741125716) (lf 4094124083) (lf 4094124083)) (node (lf 135804250415303) (lf 7379535397975390371892) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 1157554862176436328) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698143883) (lf 89620399243288) (lf 1107996566926999590) (lf 14698143883)) (node (lf 1548449) (lf 5829873772398985314328) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 1135019264605536332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 909801896485994504) (lf 3252619) (lf 3252619))) (node (node (lf 128105521160329) (lf 963862690173468712) (lf 9076743947946906239044) (lf 128105521160329)) (node (lf 128107668906121) (lf 7527046288075924013086) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990851) (lf 17247387660) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 135247849373708) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083657170948) (lf 3211625) (lf 9076680867865308987406) (lf 9740205152083657170948)) (node (lf 11363716799950966136882) (lf 107214598553654) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 133605361361107) (lf 8043600165833586163756) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 141304022384690) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295474329) (lf 734172510832263184) (lf 8707754997987748134934) (lf 14295474329)) (node (lf 8389107765) (lf 1117012565295038554) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 8043618185729653817398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067032763) (lf 1157562559697469558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882882575) (lf 963859940924637212) (lf 909834881834975282) (lf 52228882882575)) (node (lf 1663171) (lf 7895963151853741735960) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 9298140915524447191126) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 8781541966586139164680) (lf 3293453) (lf 3293453))) (node (node (lf 401453) (lf 900814494413422636) (lf 9224281872839343685702) (lf 401453)) (node (lf 112163810721930) (lf 7896107270340352737310) (lf 112163810721930) (lf 112163810721930)) (node (lf 136355549880520) (lf 141304022384652) (lf 136355549880520) (lf 136355549880520)) (node (lf 3359035) (lf 1107993268392067084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171595) (lf 3506545) (lf 9224281842053018107918) (lf 1171595)) (node (lf 65424633159703) (lf 954873077803057219) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 1080958476085739564) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117027414004367540) (lf 1157559257807093828) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1252047979033116695) (lf 963859940119330832) (lf 9224443976037650251798) (lf 1252047979033116695)) (node (lf 4228341807) (lf 1135043458626453624) (lf 4228341807) (lf 4228341807)) (node (lf 14564384921) (lf 1116992771602710582) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 639585917232857096) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1318945) (lf 878304192522305566) (lf 1044946171204288562) (lf 1318945)) (node (lf 12027664488512367419458) (lf 1080947481909264408) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6375989279) (lf 141300398063649) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 9076870015751124008968) (lf 3408153) (lf 3408153))) (node (node (lf 3154436111) (lf 94568939765804) (lf 8560235117180634153034) (lf 3154436111)) (node (lf 130306155323595) (lf 7379517376979811090472) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 1157559254183215118) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211591) (lf 1044950569250865164) (lf 3211591) (lf 3211591)))) (node (node (node (lf 43433863553039) (lf 3506553) (lf 9224443971639603740686) (lf 43433863553039)) (node (lf 8120639541) (lf 1117004865827602499) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 9297978763947629002798) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 945866981079924810) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10268893321) (lf 783715955561054232) (lf 1062957271447273510) (lf 10268893321)) (node (lf 516153) (lf 6420178585559972954128) (lf 516153) (lf 516153)) (node (lf 12765696389844770185290) (lf 9298276008120105762874) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 115457138711704186634616894) (lf 8781325793804024987656) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 160532187643908) (lf 774711499381112872) (lf 1126029657402867762) (lf 160532187643908)) (node (lf 99135754527527676485877768) (lf 783712102304301084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827037) (lf 909815644542287880) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 1125977980355592204) (lf 3522847) (lf 3522847))) (node (node (lf 3288719401) (lf 1135002774548742190) (lf 9076897073632771997770) (lf 3288719401)) (node (lf 52232104534031) (lf 7822338313941447966760) (lf 52232104534031) (lf 52232104534031)) (node (lf 16108085422) (lf 17247387686) (lf 16108085422) (lf 16108085422)) (node (lf 3359055) (lf 675618012786769934) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 1044913185855258638) (lf 872488965)) (node (lf 32439284441139) (lf 900819991971561526) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 9297942734051098345516) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 141300398063666) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 82209907429036952849072136) (lf 89620667195420) (lf 1062931982679687190) (lf 82209907429036952849072136)) (node (lf 8254873651) (lf 1135023665269669972) (lf 8254873651) (lf 8254873651)) (node (lf 122609976631447) (lf 900818889976905780) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812229816) (lf 1157562558757945448) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119859250970780) (lf 756694358065217564) (lf 1062977062656868390) (lf 119859250970780)) (node (lf 2105529) (lf 7379400274593406222360) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 9298239989218691383372) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 1071931485487251464) (lf 3318163) (lf 3318163))) (node (node (lf 127555698237576) (lf 1080956277062393896) (lf 9003074065242245660740) (lf 127555698237576)) (node (lf 8560262138234951729288) (lf 7379481342685233922078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 141300532297740) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 111055640870924) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 8560181040999756775438) (lf 110512261243017)) (node (lf 1499191) (lf 102265520767034) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639938) (lf 837764097147093036) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675407239156768852) (lf 909834881834975265) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14228357272) (lf 756683906732064784) (lf 9224263832052555104278) (lf 14228357272)) (node (lf 12685107381) (lf 119857707204698) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 9150485880549023481910) (lf 5973401673) (lf 5973401673)) (node (lf 1135045111048782010) (lf 74770146230280) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10551960982613844549646) (lf 1134996726765027356) (lf 1071964470836232242) (lf 10551960982613844549646)) (node (lf 42336097181701) (lf 7822194189957278826520) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832738461) (lf 1080981566769725526) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 8707773004689676255240) (lf 3293455) (lf 3293455))) (node (node (lf 7315234829) (lf 94568939372588) (lf 9076743949046417866822) (lf 7315234829)) (node (lf 44535388921925) (lf 1134993975838097438) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621220008) (lf 78073982926862) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375425) (lf 1044943972181000204) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740152582149) (lf 3309941) (lf 9002956941965119864846) (lf 24740152582149)) (node (lf 104465954168982) (lf 1080973869248479299) (lf 104465954168982) (lf 104465954168982)) (node (lf 14832804051) (lf 954857687458938924) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511255) (lf 1157562556342026308) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782210711) (lf 1134996725959720976) (lf 108856349179942) (lf 118209782210711)) (node (lf 4228309023) (lf 138551552360572) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 9150485882748046737466) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527069) (lf 8559928836122088685576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270353) (lf 918841536971112478) (lf 1107996566926999602) (lf 270353)) (node (lf 117661167575234) (lf 6346391615862070296604) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967038111) (lf 141303082745889) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 675618010907656204) (lf 3522841) (lf 3522841))) (node (node (lf 61026049777679) (lf 819750794189783086) (lf 9076743951245441122378) (lf 61026049777679)) (node (lf 130306155323589) (lf 9297978760649094119464) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957301805228) (lf 882794047717539862) (lf 131957301805228) (lf 131957301805228)) (node (lf 3375433) (lf 1126015363751493644) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9961593105864873598986) (lf 3244411) (lf 82466727837718) (lf 9961593105864873598986)) (node (lf 12416639157) (lf 117658683621454) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 1116988373153202222) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528306077785) (lf 1157554860163170378) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119309428007063) (lf 819744752580083736) (lf 1126007667169984550) (lf 119309428007063)) (node (lf 1056829) (lf 9297870661063897497616) (lf 1056829) (lf 1056829)) (node (lf 14832853195) (lf 9298113886230101524552) (lf 14832853195) (lf 14832853195)) (node (lf 1056895) (lf 882780298319020040) (lf 1056895) (lf 1056895))) (node (node (lf 161631296618535) (lf 819747502097350696) (lf 1126035154961088562) (lf 161631296618535)) (node (lf 128106595147973) (lf 819740902544556060) (lf 128106595147973) (lf 128106595147973)) (node (lf 1826977) (lf 1157552656710696968) (lf 1826977) (lf 1826977)) (node (lf 3260709) (lf 909809593067159564) (lf 3260709) (lf 3260709))) (node (node (lf 3288702993) (lf 837768497676632116) (lf 9224435001823744327762) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 7896161319033439420456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 111061479538726) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195219) (lf 9076473702282449567758) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 4630618117) (lf 3539297) (lf 1107963581577969678) (lf 4630618117)) (node (lf 168229171806259) (lf 954863187500105782) (lf 168229171806259) (lf 168229171806259)) (node (lf 1080978823225868432) (lf 7896017206044386557996) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577896691) (lf 141301337702450) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559503) (lf 100066497421366) (lf 7305793441184017317910) (lf 114910844559503)) (node (lf 137451705696443) (lf 981902377450422358) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804653068487) (lf 8043744285419708792884) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 1157562559026380908) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1279072875734892573) (lf 810737553593761820) (lf 1099008059235991590) (lf 1279072875734892573)) (node (lf 9445588753034933305504) (lf 8043483061248158040088) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 1117024657037197390) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 8560172030501967134728) (lf 3449251) (lf 3449251))) (node (node (lf 3959791627) (lf 1134999473396146216) (lf 9224444001326417690692) (lf 3959791627)) (node (lf 50033081294923) (lf 6715425577628246376478) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098120) (lf 141301337702412) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227955) (lf 135247849472012) (lf 3227955) (lf 3227955)))) (node (node (node (lf 109962438312073) (lf 3244399) (lf 9076689875064563744782) (lf 109962438312073)) (node (lf 65424767508519) (lf 1080966176089964602) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369477) (lf 900814491930394668) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 945863684692525124) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 819744752043212816) (lf 9002920917566147346454) (lf 1237015)) (node (lf 12685058221) (lf 1135039058432458864) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 1135007169977630774) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019293) (lf 945830694041518088) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579351) (lf 774708756708950046) (lf 909835981346619442) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 6862999526919656341528) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6376087639) (lf 1080983765792981082) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 8781596009781667708936) (lf 3457297) (lf 3457297))) (node (node (lf 15839133869) (lf 981879287706239020) (lf 9076843028238220197958) (lf 15839133869)) (node (lf 59929625469003) (lf 1134993975972691998) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 1157533965415399438) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506497) (lf 1107994367903711244) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42333143932933) (lf 3277175) (lf 8781695092272004923406) (lf 42333143932933)) (node (lf 135252682399894) (lf 1135017065582231619) (lf 135252682399894) (lf 135252682399894)) (node (lf 134704738771141) (lf 9150566939844758159404) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537923154006) (lf 1157540566243360838) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963870386419859607) (lf 734172511369134104) (lf 129749620244518) (lf 963870386419859607)) (node (lf 8523341855) (lf 7526956208386795044880) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 8043744288718243676218) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 9076437670186895654920) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 963859941058854942) (lf 1071972167417741362) (lf 1319057)) (node (lf 44535120453701) (lf 711654508266242076) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 639585916092006408) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 891790796242665484) (lf 3473693) (lf 3473693))) (node (node (lf 104465417232526) (lf 900827139535339566) (lf 9003056054142271029322) (lf 104465417232526)) (node (lf 1062963875027697860) (lf 9297996775047603634216) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574799) (lf 1157552657650221078) (lf 69826572574799) (lf 69826572574799)) (node (lf 3490121) (lf 1071986461069115404) (lf 3490121) (lf 3490121)))) (node (node (node (lf 86871083442314) (lf 3416479) (lf 945838390623125526) (lf 86871083442314)) (node (lf 12416622761) (lf 136347495546947) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003799) (lf 9150666020136072118318) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554793) (lf 1126010968322555978) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7969822190145161576584) (lf 918823944382414872) (lf 1071965570347876390) (lf 7969822190145161576584)) (node (lf 96718788214909369626001440) (lf 8043555114444149587984) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070931) (lf 9150548940839411433544) (lf 14967070931) (lf 14967070931)) (node (lf 2105597) (lf 1044909887320277000) (lf 2105597) (lf 2105597))) (node (node (lf 3288670247) (lf 900827139132686376) (lf 9224263857341322543172) (lf 3288670247)) (node (lf 119310502125705) (lf 8855401011470265925660) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810593) (lf 1157562552315494408) (lf 1810593) (lf 1810593)) (node (lf 3211559) (lf 107756703236108) (lf 3211559) (lf 3211559))) (node (node (lf 7583703057) (lf 918841538447507508) (lf 9224480037820018114642) (lf 7583703057)) (node (lf 5436465229) (lf 8855401018067335692328) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991998988336) (lf 127554154201126) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342675) (lf 891790796242862094) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 40133852274697) (lf 3260771) (lf 8560172033800502018062) (lf 40133852274697)) (node (lf 64325524299827) (lf 1116992774085738550) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522263958689046594) (lf 810742499382820908) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16577880275) (lf 141303216980018) (lf 16577880275) (lf 16577880275))) (node (node (lf 936845490254913678) (lf 138549404860483) (lf 9224254824853300346902) (lf 936845490254913678)) (node (lf 4094124061) (lf 1135024764781297750) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 1080962875072053300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702428837122097210) (lf 1108019656671526945) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1810589) (lf 918823944650850332) (lf 1126030756914511910) (lf 1810589)) (node (lf 614467) (lf 6862900447727854010392) (lf 614467) (lf 614467)) (node (lf 14832853205) (lf 9298239993616737894484) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 9224254817156718952456) (lf 3211529) (lf 3211529))) (node (node (lf 163830319906826) (lf 810742501865848876) (lf 8707773038774536716358) (lf 163830319906826)) (node (lf 12175256454401242972170) (lf 9297978755151535980574) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136905372803273) (lf 141303216979980) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375413) (lf 1044942872669356044) (lf 3375413) (lf 3375413)))) (node (node (node (lf 5033271307) (lf 3408241) (lf 8707773007988211138574) (lf 5033271307)) (node (lf 30239992635415) (lf 918844286085726280) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429731908) (lf 8043699245025388494892) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641074869) (lf 1062957275004371012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447049751) (lf 918823943845543952) (lf 9224317875248083648534) (lf 47832447049751)) (node (lf 16980091053) (lf 131949851967555) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 981884782781349942) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 1098953083653816328) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014031999119) (lf 810737553727979550) (lf 1071965570347876402) (lf 105014031999119)) (node (lf 116561655931074) (lf 7896017195049270280216) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376054863) (lf 9298276037806919712880) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 9076842994153359736840) (lf 3277079) (lf 3277079))) (node (node (lf 1433647) (lf 1116987276527599660) (lf 9224434995226674561094) (lf 1433647)) (node (lf 59928551661581) (lf 7527082322370501181480) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329504812) (lf 1157554856136638478) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3227973) (lf 1062960569982205964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171471) (lf 3408249) (lf 9076861011850404134926) (lf 1171471)) (node (lf 3825655833) (lf 981896879892283468) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 1116987274044571692) (lf 14832804037) (lf 14832804037)) (node (lf 136356019716310) (lf 1157559257941311558) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 10330428900450345598984) (lf 878288798956634136) (lf 891820483057057830) (lf 10330428900450345598984)) (node (lf 12819292335) (lf 702640711941718032) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 8855419042361449857082) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243728991) (lf 7231799291609604079624) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3557138437) (lf 1116979577060089886) (lf 1062977062656868402) (lf 3557138437)) (node (lf 57729259986953) (lf 9297870667660967264284) (lf 57729259986953) (lf 57729259986953)) (node (lf 729169) (lf 141296371286024) (lf 729169) (lf 729169)) (node (lf 3408159) (lf 1062927584632881164) (lf 3408159) (lf 3408159))) (node (node (lf 1071961176731410574) (lf 963865988708352046) (lf 9003074068540780544074) (lf 1071961176731410574)) (node (lf 44535523139655) (lf 8043681228427855724584) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648379043718479918) (lf 1157560354231730198) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3244363) (lf 1108016358136594444) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1187857) (lf 3539325) (lf 1098960780235423766) (lf 1187857)) (node (lf 16711622825) (lf 10939777102) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215052822) (lf 6863008549512073887796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 1157555960211685458) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643851) (lf 963859940656201752) (lf 945866977925742630) (lf 12550643851)) (node (lf 1564833) (lf 7527109330774125920272) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 1080973870188331080) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 1107960283042988040) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 92369916117032) (lf 8781560013969997512772) (lf 57727112241161)) (node (lf 128107668906181) (lf 1134992876461064220) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105553) (lf 141297310679052) (lf 2105553) (lf 2105553)) (node (lf 3326247) (lf 127550328455180) (lf 3326247) (lf 3326247))) (node (node (lf 16174686383) (lf 963869287243235380) (lf 9224435013918372233320) (lf 16174686383)) (node (lf 5436448841) (lf 981877086199955496) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107217) (lf 130849265991713) (lf 132507192107217) (lf 132507192107217)) (node (lf 3424599) (lf 1062927584633077774) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p38852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17349728c850c52162c9ad862126ba32a2146c6fb198a1be4663858f196616445e8858d0dee0c4c187828d0b9a172c3d0833918d206423d1c7a310c621e2634c6f9198e1bec662858f196616445e8802f25da02c23d0c6f9198e1bdc664857b0aea119463446bf805e02c2146c6fb0b62288c51386f70b960eb49b1858b0df2331c37d8cc50b1e32cc2c88bd10afe16342bd8393005e2d0c25f826d005a2bf40fb814f0036189437b8cc90dda4d9431c8c85054e03943a387490e2a1c5c3d088750f66089c36286bf05ee1474287828d16de32fc0818ca8a6cb1be466384bf04da1bec662840903ee053c312858f0dee332451286ed1976145407287470e921d3438a87170e361fec39a880f10ce111422080910aca19c400b833308e2196c3de886b10a14d8e37d86f70b96331437c8cc70b1e32cc2c88bd10b1a1bb42bd85750ada0c4c187832b07960ce43218cbb0c2e18642838191197e00b41b88afd093e053c204930119794d8614b8ca8a6bf118c321535d9d4a0a3c7104e078b0a1ef4435881898d332ec3138c689b8f06ac6ce4c699446289c0068e0706260c040238dc703ae071c634535b86120c043108296a6b30c7c021839ca6af3a440e48dfca6ab398c1f18e9ca6a7011c08953518df61bdc2e5534f852e044a9a6c4230fe7001c3f988390e111f3693e81728eff1dfc3e6834aa69708fc952522f89260d4a383c7890e0e20749175349808e00329a3c5a10d251446288853726054d16100818886a70c941a9532588164c92981d30302354d0e18181b2a68303fc00652ffa5fe159299fc56525fe111299dc56526761b9a99ec56525964cee97a880aa6730404006533785be4cd298ac2670de64c5299ac1fb03ad2206440888310e54cce26480b0a62b0a6c34e9314a663054c15982d9062d4cbe16f824ea65b0c2c995c2fb03ad4ca6033806516354c9e30c858aa64b0ce41c546158df6104430a4d8d9b16363418b53238ada15bc18b53218672149c1ea531f8df6185298ec51f0a420d02599c61d0cc12c8e591806316654c6e3d882f6a433161490c819ea63317bc2ef531786460cfa98ac6e725ef4bdc17b531381f20032988c58d03214c3e1918340a61b0c94006530b8c3a197a5a4c6ef0de62d22984c71d102d4c1e37786f318094c1638b8860a60715943a9887710194c062858537095a106c2b2843f25ff203497ec8770ff5204e38d88130ac94bee12d865525f30bdc96592f78f5e4bd644188808e7b21b439e52f390ee1e82978c4cf0d214bbe2d28692a5db080415b81b2a5d7055496b857b062d4ba643187a2a5cf18742c552e5856e08b2971c27701594b8615b8201062d4b7605692dd01651c2e191870a8f1720e43c552df864e003296ec4cd25ad490e1ce924303414b6e191800ca5b3055426880f6a5af055407b52d58fbe1fc2396c06f0e5a1f22969d2130fb94b4619183271f351cb642a872ca59f220c3d352cd864a0d3a375c6ef0a8a1baa965c6ef0dd54b2643b8752a58f1bd42fc92c585ee210c42287b48e7f1bc437a85bc8e17114c21840c181821cfc385877b02e14b0e42a886e8ffb220c3fe52c1907a1f9e44187e6909f1fd431a870f109d20b6435882ca57f48ec0cf52bda486491295dd27d02dd4ae640d8584a56f1dec95ac8390e7d4ace2bf83150626027a3e5c8090f951c163828006a56301040e381a2a55f0c743298595069534ae92f87748f1f1bec37c8d2a8e271c4c3c752ad8f1a4aae00392a98e1e1c32953c7130efd1f3638987cc8e5721b439552a58e0605ca936c24124da4992951c31d0df61be42d385a906aa05d41a4816f0f9620243be52a186aa0d6419e8e4aa53f18643214cc18df61be42c98595198134ae2c985951a554a7637d85e2a5370d3421187ef8f8e21b43f747df90aa1f7a94cc337252f1ef437f86fd8dfa001a94ac01902d14a4e00a8168a5231e240b287070ed94a3e190843b24f51dce3898772a51b0c84210528ba4be1e12944d2330fd948ae003922b02d14a1e120847324ed4a1619086290c4e085493a8420a50720243fa528190721fca93fc16d24fb16143bb886d103549ee21092798fe61c2c93143a38746003293bc3210846085c93ac7f510121e6a939c17d02e149c674d83e31cc149be12092518b0a494410b47038eee1c0c3ca8216a4db05cc935d2130f2949a610987950e061ddc0b85267847e377a932c241042d498e40f8584983b088460a8c190b663072930c79324bf21ac3b4525da4b649442c2525b84420852391c86b0e45496618f923ca4af485c3ef52558df21bdc22a8642a4a7161410a9251903e493e41c8798a49b0e7c00387df10aa1c12924c3292491492e90d81a0a493114c1a05247863e0eb491c9245863e01141cf4c79a4720e82607c6fb0dee31e460752438f1a490640487e0a47f0c7c1d9923da4720e7a91dc7870e061ddc0b75239a43e1f7a91bc22f02e548d691287dca46721ac3de52318df2124432f4c798df61bdc2db85b918f1303e60785b3181948be18f8584a45b001c915c76910d61bf2914c585069a489e40d922590da1f1a911c5852432068a910c8550f11487e383921d903a161290dc58524331e2490bc855103948563c3921390da1dda908c31d063e394a907c1c91d111076190841ca41b10140fa85930bf1482e189830f0315) (ReplayFast.packedGroup 6 0x1bec37c8313061e02a401b85a703151c3e191834082c332d437d86f702c233143de8c5d0b9615ec2bf838b0e1e3314189830f03224dc262ec36306c23442570c56d0af6127c3878cfb0f83396c73e84731d291ef60b08cc50af615fc1c586fb0df20c4c1878d631c5a38f41af8cff1a0216440c88be28e1f1bec37b8d030b6633fa0b0ccb526f21bec37c85a90b4e0d549a88325197e05849bd8e40837b1bec37b8c5d1a9e350a0b0c31302ea32d437c86f70afe0c5438786450c86382410c8435014606f46ce816100b20154570470f82ea32d430c870f043206f46b88e970026059c3b486ff0f260a3c10a470f8c36186418d81750df21bdc32584350e1e35c473e8e9700260cd43de86ff0fda108426b84df1cde012c1d4470f863632d437d86f700320cd43e0870f0ee2361c0b24cbf996a387465f8e0e9b0f16dc2dc8d42997f0efc6c34161863600640b08cbf0669289e70e8e95061e0c045135379996a4d449ba937b26e106f69bc85b303794dee37b93790b6616dc2af8c60a6f31bec37b8d430abe31729b8c57f0af60e4c37d86f926e23a1c6a08cff26ef1654601537586260c3c0c853718afe15ec1c986f91d0e39046b8836126ca34029b6ce4b076639d29b2c59117c54d8e0108d6ea623495c2d98d4124cf194c69752578df21bdc6a286531a61382637c86f70c8a359605586429a9f16dc63041bd8dee1bec6a1857f062a0c4c18480a3037a2c1463080550b6e367262ec6fb18b934461ad8e58998f38949338e0898bb16cc2dc8c5c998b1bec37c857f0af60e2c2d3434188c60d0265ec383067932ee65f8166996b0c4c9a886f71a2a1bec6888309037a31142da8dc6996705ec6fd4bd1a44e16125a1c6fb0df2169c7434afd897e0392513cdfd04a20904146486190321612421c58524ae0e723e2ccbf02c904660a5851d055a1b1443e871b0eb204623d0c71910851c5e189830903650d8e6b28d6306b235ba146c6fb0df21bdc3768cc9198a331c1b18cb3080a12ec2c7828d1686053413687c5185207c42da85fb10821c5c3a487a101c91e0e38e87828f430a345a183631966006c00f936315f90a361468313061206f443087a10df6331437c8cc7051a1bdc6648c290b6a3a4c3148a2690c31bec37c83630b4e1bec66286f9198e0d8c659858f051a1bdc664857f0aea3a1c2d98cb510c20f72513c0a91909218623187a186c6289c19f8cbb0aea15fc14686f719921bec6628363196621843d04a258df61be42d348618b660cb4720436390c232d41b1801b0afe0c5418980a326ca2bf2430c28d0afe15d46a786fb198a1be4663886117a21644135828d0dee3324376857f0aea32ec31384b70a2a19d442f87150ff6111419583dc90c30d8c00d8313061e4c44430828d26da3a4c1d6857f0aea3a1c6a7836306aa0a3451286f90dee15ec2b6864b0c86086430b861b1d2a39f470e82130f261bfc3de93711c820dbc72d849f08e632f29b8c01306654db614686f9198e1bdc664857f0aea189c65d8d4f86720f721b1c6f9198e1bec6628313061e0d8c2c6859117a2064437d8cc50df2331c1b1859117a200b457e8d4f196a4d9637d8cc50dee33242d9828d06260c246ce8055037230a26a7c28d1446289c2bf857507b2012c0064b6f81221cd438b874901c9218637d8cc50dee218466443638dee332437d8cc506c621862da8c290f8b0a342afc313061206f21b1c28d0df2331c37d8cc50dee33243768d711d0e0e0c2af8b6f10821c5c4308d4f06c632ec31384b70ce90d8e37c8cc7051a35c46a78e8706f20e0c7208e5b06aa289421a8363096200641a5833524661f126a7c26b04da2f440178b4286c70a346b88e8707061bec662855f16de210438b88610e92353c37c8cc70dee332437686750ce618a41b18c8501c64d925b7c28d0df63314376857f0aea17ec20087a187ba32d22afc1f503ee2f440168afc86c702dc326828d0af615b474383791cb6129c23d8cbc85e303949b68746851b0a342d886f9198e1bec66286f719921bb42bd85750ada172c3d082f10ab6157c25884b7097612fc65e8cbb19662d0c19c84650c4a029c0548b6f0c8a0ab430b86c5094621d4073871526c620fc57e81f70bf50bc63d086fb0dee172c14686f9198e33242bd857505e2189431386291976321423280a901560cac19c8b4316de32cc0a6851d055a0d8c9b6c7150ea6045a1b1c6fb198a101437c8cc704da0534376857b0ada1d1c3e8885f01c20d8c33980b708f619342518cbc85e30a342d886f9198e1bec66286f719921bb42bf831506264db45b7851d055a4dac36282f104d609b443a8bd116861c5441f85fb080a10246598afd005e028a9b6c6fb051a16c437c8cc7198a1bb49b6867510be218443387150e2e1c6c43a88410e9a4dc45a1814d01ca006c9b18afd26e707dc20485faa6e31bdc66486ed014e029465d8c850a2a4dbe15386c4a6db09b41338b43014a32129b5c2ad0a3a19d4362936990be4d9e43b8874a6cb02a45a153638afe0c5418980a2a6c31be437d85a8a6bb1f0c3b98168a4ab186c92a535b9a5605c265fc771195320243e047a18df61bdc2e686f9198e33245118a27061e0c241808c690b1618849728c850c524d749b0428d9446289c14687a118d3186c2c547a1851a1bec37c8cc70dee33245118a27061e)) (q (ReplayFast.packedGroup 6 0x15ec189830f03220e4460393631a05021e19286f90dee021c38b81610f62118c321858900192b0624980d290eb0c941b8833c8f6315fc2ba931307b91d9e0a6826d097e03849bc86748eb314741568d868ea721f438ec8150eb11c6e30b858a8e2b0dc401b44798e3a1d9a178d2c50bf50b9e1b88034837b020c37c8ce90b222f62043c04b010d045e6fd8e8d04823862043c57f0aea0c4c184811702c1020e2ba86fb0106058455e8ac10afe00340258d1107b1020e37d808316fa021c55e86f71a862b0400693410202339469b869b0d5a3a9208bc3d903664c4a043c6fb01062df437b8d430df2350431386292701020e37b86fb1a861be46a0857f062a0c4c18783090602020c05b811701464bac5818b47010e32d40298d55003a300c0b08da10c52327c97685d3037a3672043c6f90df63504189830106120c3c04180b7022e4bac5a3826d097e15fc18a80a316061d4c37b8d43055a147404386271a424c8467f801f05cd021e178857f0ea615d41ec85b10df21bec6a0831306020c241878083016e045c9758b4704da12fc18a80a316061bdc6a186ed1ae64dac00e808685e315fc3a9857507aa0f642d886f90df63504189830106120c3c04180b7022e4bac5a3826d097e0c540518b030dee350c156851d02961bb42bd856d0c4a4e2c36288750e2a203442f86710c9a128c697847708f2365c6b5808b0ac9045e37b86fb1a860ab428e86f91a82006c08b8b47097e1ec2173c14b05e1045e3a986f70df6350c156851d02961bb42bf857506260c249bf81170eb21c6c43e86c50b620b9a3d8c14b04da0bc23a9c6fb00964e12174c5b10afe15d4189830900960b9e0dc83d9037a32d2041c0830e2a1d4c37d86f71a860ab428e82538296045a044c2ad0a3a02160a5811a81071bec0a586f91a821d1c0418b47097e09b407040838df6020c64f885f0df2350437b830f060202149bf80a91bb6348425b808904c20a3412986170c850226187937f1bb60c0437c86fb1a821bb4338864d04a60a3492a8dde810b1bec2bf83150626021458180e70145021637c86fb1a820ba469784b1101a1d7c37b8d430a3a052c37687b105ce098414680c901ce2ed42a18565026202240428d548f63217c37d86f91a820ba469784b1101a1d7c37b8d430a3a052c376937f01ce19c4329828d01922ed42a18565271a04ac0448d5485d31bec0418c9f10be1ec437b8d43055a052c37c8d410dda15fc18a8313019603345da828d04c20b3c17b937f01ce02a40518d21160612dc0f98675010f300c2c6937481071ec43af87470dee1bec6a182ad02961be46a086ed0afe0c54189862904ce499c5a393650aaa12c425b84bb1a5e348467f82e9019603345da828d059e0bdc098805f013e2c0c041808685d31bec55e8ac11ae2376a041c6fb0af60c3c17481f30106300c098802f176a032c96b40878df61be46a09365097633fc2588d2f0aaa1d1c9338b4704ce1ec43af86f71a860ab40a586ed1afe032c0668bb5051a0b3c17b813103e6021c601802f1aa94e36406875f0dee1bec6a1851d02961be46a086ed0afe0c541898653051a03245da85430aca04ac02f8085013e2c0a9b2c6f90df6350413386f71a8618a4376885f0cea1d1c9338b47271a1bdc37d8d430df235043148219157a2b049b28ddb0c9635c60b084631ae14d962c686f90df6350410c81150afe0c54189830f01ce028c5818053196a4d942bf857b07260ce4059538d8b1a1bec189830f1afe039c6aa81910302300a933c267029612fc0704ddf8df21bec6a0857b0ada377c2519266a7171be437b84512713186c321538790c61d229c2cabd158200325b7c14d16dd4e0e3a488630e694e0669080ab193d4dfe37b86fb1a861be46a086270c5234840548c9ea6fb0734701537b84da19c4072937990ce4dde40a874ca6e307ac2fd520fa41e37ea9b7cded039239729b2c19126214d8e2c993629c7b396473683e31d1138b606692d698bb18a49b7436398ba0d8c716835f1c794d4638d814d0e9a0392989c6fb0dee1732988c6fb2622163c9bb53118df64d9467f52698eba202a704c5651c0f1d24431880e8e6f35c49a847198e321cda6c3c6c510fa1c6c3ac81169ae315fc2ba800d00960f526a7c83d0ebb220c3ae4d118df61bdc18983090366173237fc6ff0ed1289e436885282c3058437b86f90df6190c30b85cb144e2a8e37d86f70b964dec65a4161996a1bec37b857b0ada10d422a816106320c945608acf0b9616cc72d8e7d1c3a32fc24f8e9508e62a8a3f9c7f3002e367265fc6f90dee185c32f86610c8a119c1178219083e2b8693a82128fe7381c19a46ff8dfe21823dec6f9197d1e8e3f9841e8e131c2400346398f46089a0b0c7bd08aa1c3c0b08cb50df61bdc688828d1a9e162430b86390b96289c57080e701a24c4c0564ae18af615b42518ae1198d353e3de8d111a9e1be43304d4f996a4d449bd8a269a231be41878301049e094430b8cbf893a197a3dec70f196a1bec37c86f70afe15ec3de8389197e185c33086450b5208bc10c817526a2157c0de8dfd24d2387265fc70f02c2115465a857b0ada0c3c180849f04a20a345a18cc715c24d445134b4381ce0352570c6fb0df24c423dec70f02c24d443de84550e1e32d437c86f70c8a185c570937b1c82396c1ac8b428f7b) (q (ReplayFast.packedGroup 6 0x3a125fbce5d08e639fa3c7c6f917ee1e3c5fc4cfb87ca39c23e3c86d0f8e0d2618e834899ef2fdc67b859117b933e637f816899e71be40418d3b0b222ffa66fc6fb0dee020c69a869919bd33762c2869f2586207266dc6f719f633cc34b8cf890df1bdc4378d0719ba1a5c66d4cfd90aa20da66bc86b0ed20592437c6f719fa335a350c6a1243e21ba694ce031c3e08fc6ec4d27800e4aa43be4d1b9c4e08fc6f04d178b0a001c95488209a033a6c23d8dd899eb346c63785d91a2d2fde37d8bf6998f06fc2f44bcd979a372c66382431bcd300637d86f90dee30025fbcbf70f1e33d2602c6f901064c4460285931a011f3619087cc998304cc06c4caf863a0d34380c0070f8e21b43804cada4f2108a5e5c6fb0df22f2c6608cad0b2232ba5e6ccc70482091c6e64bcb8df61be45e58bcd0b1e2f1a602c6f926223012691c13300f9348695681a2906b21b441a4bf98b1e2fe268ecea31d064e2c7254cfd9a4e1a646944c019a7e30042ca8cfc9a2b37f474a82411c39341e34e869b010d340e74883e31cb5210e02288428e0f1c1c0d04c0d808a490a605cc0d0bae302a61ccc490afe0e542ba83d90df630e46238c0b0bb233a267fcd9f035e3a42674cd9f07723a42672cda707723a5a662d2bd034132ce2ee85db01052c0618f923895f32be4580806b15d932862c2922706911d3e65a86fb0dee34142eb8c390b6a341a0efc0e506ce077c3a74c9f8dea07d42c985fa9077177c1ce9241107531f6120828f02e648540ce4c6181e202c21c7c415041602821c6c38d0af20e3a603c2c10db1300e20585210b0517e637a85f896fb0554065814496df104c04f4b4b8c8214a436b4b478dee09ec31e868e960b0ab43614acf8eba1d12512c5670ad60f623eac59f0b4200d23bfc56524d204c23a6c4b30176038208dc14f00a6146c08d473982960aa4028811a8e6f1bc428a862d0d890cfe30d832908aa10c218ac26d097e0ba62b28e0701c1058630e86aa824f07247384087810e011c5be4125838a4b1a07bc77f02e1021e37b86f91a8a020c189830f02c2021c07b8b031b7a163c2c88d03180e0dc40c840f78dee021c5668acf0e721cdc6df408782c21bdc37c83150afe15ec189830f010e04941bc80a1160a049c07b82e901960324664866524ae35d40408da285d30584043812506f20c5437b857f06260284582830118fa2eda093c6f70afe0c4c18a8161010e04941bc80a1160a0dbc1878b4b024e1d3400e8189180d049e0b0922f0dee15fc189831502c2021c092837901422c142b68301028a0cfa092c6f70df2351404181250b22482c60341258dee0c4c18781251ade06446598c06824b021c0b086f7159a1bec2bf857506260c241b8930d00960ba40d983d50ba63a1a043c16106861bdc37c8d450106340c202858f09762d1c1b387d5108a1d2c5128d4d010e2d2c13680e4810f1bdc0438ca101061be46a28d030b1e2d1c5128d4d1ade101425d816106860d9c3e98863101e1bb418a856d0602039c05480a5028a375c6918b7f176e049c28b8564810f2d1c04186f70df23514681858f144a35bc6a680871d16101425d816106860d9c3ea88450e961f5c40a87b70dda0c542bf856d06260c04133822501ca2d2c07381451bae2edc092809f05ee07dc5824b478dee340c37c86fb062a15fc189830f003602845828021180e169c0c84b0386de289257ed27d02e1208e41185848747187c1d1474d9ac6021c6b986f70af615d46b584650876348a39cc6f7159a2b3c39c45af8c3e48c20b0c6f70afe0c4c18a816101422c1458186fb0df20c3c0c485a883bf1eec3ec41618dee1be46a28083003605842c785911a06301c2d7802f005a2d2c582826d097e10240ef8b6e8e930ce4058473985d200320efc0830dee1be46a281610b1e340c2c88c07005a2c14204802f169612fc136814d0afe15ec2c683890b5e006c5668acf01ca1d244318735011e077c00680af01f20cfe5a38d1c83bf1bdc18983090672345402a81b318c1058637b86f91a8a0cfc0b0833f18061bdc9598b05029e006c0ef88150e9a1be46a28739180e00bc57e8b4a8e7305d49b041df8dee4acc582833f0e7216bc04186ed108e17e42ea81de8e731bdc04183150afe0c4c204809f160916be04186f703ea07dc603802d16090cfe37b85af0e720cfa0efc3130602077a39cc0db0e7116be2d78739a56600ca2d7c6f70ada0c0418a8145176e05240418d03080a006c37d86f90dda300c2d78029160a07dc64f808f0e7220544238cc50b624dca662c6f70abe31840d68dbe993f1bdc189830118fb018c0eb8c7c98071bdc5668acf1b7a3964006804b193d077e0ef8c02993f39b41f28d1c98071bdc68e808318fa176c37b8d1d0df631f42f480671b892f664238bb5902a1ce23d8c1f7081202321d1c6f90cbd0d8e30b865e82c309ac1368c07005e2d2a043c71702c2021c3d8433f81ce2d2a043c3630e2e021c0b086f7159a2b3c04186f90dda15ec2ba856d06564e2c2318d232626190c19f86190c2e0e0c1d1849f1a7a34c420d87c11a9639ec2f8930086c7021c37b8acf0afe15ec5da83911a060d8c231833e976b1c5c04386f718c21be42bd856d198a4e2c23193130c86185c24f8d31035a1f021d1c3a30a0d2df637b8acd159e00325a3c065176d2c0e04186f70afe) (ReplayFast.packedGroup 6 0x41ca431c467069d08de0d6804506421a5411b921890ab0b4497d41df897a077a429c14b260514460a58510909b0b2c98a483b863e20ea18ac14d0629212e1908cbe908b1bcc9bd483984e24cba3acc14b0eb120be9948b22904f012c6374825863e30323b3c6f30ecd1d360a6874c90431bc4582481f8de6317240ac6f526e1202637c93468faf09dc97047bb8df24bba198c31b06610cde18d83368ceb1bcc33a46738de619ca373c6ef0dcd1ba637786e88dc71bbc37146e58dde1b9219ac31b06690cce18d83328ce31bcc3384347863a0d1a1a5c31d069502460a78090811b053c04645f58dea17d22f9c6f50be517ee37a85fa81cb053407240e1829a038206fc14d01bd038e0a680e28d831bc436046c58de21b1235ec6f10d791b0e37886c2873b0c7c1ce439f863e0e7a1cdc31f07350e8618f83a08bef1bd42fb475b8f761d6a3d6c8150fad1d9640a8764800f1eb4003479d8f5a1e723a1c7ad0e851ca63d687288e8320243a0472790121c9a390c8090e411fae42287ea8fcb21143f247ff90c61ffa3e9c8630fa51e9643187a4900b21dc40247a990ee1ea2401c8831005207641c884c90372154417472590aa1c9240bc86d104d1c7e436871e902321ac425480f90d620922c2c8210b09159640b8564901b20442b2480b901e15923dbc80d0ac91ed6405856485ef1edc17b47118f6a0bda003c711000d107e190841e88470c84211412b829204aa096c149025904be0a4812e82530524094408f829e023a1a6c31d069904c60a481309033101464f47fb8a9e2df23fac6f716951f8637c92f08fa31bdc60347cf82ae2dba39bc2a70e6d1ec60a787b08f9b1bd49b947b986464c723d9c4c926491eae20593208147055c051409d82ae027204dc157013502860ab80a0867b0c8c19e409f82ae027a1d3c327074d05160a881448c271bec30946118df61842307c6fb0c1d183637d860c885f0ca4217442d865210b2215c32908551e6637a920c86770c8c19d4351864a0d42218c329086110ce1948432874b0c9c1d243ab864e0eaa1d4c32707511b6e37b86da8d271be434946918df21a42347c6f90d1d1a3637c868c8d171be434546d98dee1b6236bc6f70dad1b5637b86d48da71bdc369438f82ae0e3a3c0c32319791dde83e8b431df50d3e19285e7069e17b41aa85968ed337d46fc84d983060bdc3d9847190c61e02210c2170f1606821dbc6b30d5d0d061db8340846f06fc0d6831f0b0a4944410881d103e0a14404885510721fd441787990426086c11084210f4e08dc233847306a643ca210c31f0b0a207c41c87990426086440e8855105e208440487f50fc2206c436885324a20a2c143828522361864210841f0cb210d43348646884338046ff847108e611a423b90f720fa0c9421084d709b2361c80081c305ee0d043dc85c10f7621fc3604421863e10849228d710a26070c1a04237863e161440e8855105e208440487f5050a06fc0d687a708e611a46e682368e1b36fc2df4341875a0ec41d9834106cb0bdc2b293090f710d066f483411c0908de18f8585104220243fa87e10e1a206c4368827037e01149228d6f07620ecc3fd800710ee00440ae87d106ca36fc2cd416d846e05b48a2914722920c840be81ad0b0a206c410881910da202443587770fea1da4939816502c608bc12380110432422478380e701aa02c42338435083d05b612087ab0f9a47248e381ad02fa379c0b680030eeb335c3ba47ab84821eac8e491c7035a05f46ed800326b605923d5c2410642161493781991ae91e9e6e68422846f0c7c6bf823722be05f495d831f0b0a2084404870d103621b43bb8045038e40440b8822f048e423c18f800700223c3407387898266034211bc31f046e454c0be81ad0b0a2064435876902ca00547c84237808a0c7c11b81ad243108de022831f038a06b42c2881b1042207440c886d101221544358777104e214c38687f50f121da40d08e07046e05ac0b28163003200540088f9305360c7c3e7842309ba0a443d587a70f76220c446879f044e19ac2cc86570dea1ba23e7c47308d2194c2ce8599080a0d943e78e5791061e9c1484e07a4e6001c00a8f928f5f1ebc17b4de782fa49fa6efc2f70f761ee26edc24102fa2bf26ecc21703461e2e3c587989aff09046bf4dd7826601da6e6c4d71b971ab435985bd1b7f17b42f24d8782664d4a6bfc045063e16146bac81b1042207c436880910721ddc386879902e2084c0ae80069ae3011418f924508460e846b783f708e211cc1f987e70ff135be18f9245084610841db83b308d21112691c0471a45358e18e84731ac520de2c29217106d078687985ef21e9076e0ed82fd03c135ae18e80f68f2320f444187909ac7137c94d4d558156042a6a6c31d17a1058637b81609a971bdc2828d438c3a1aa267cc22102c51cc63d687308e5f20243974c05803233e23c7c78f1809350618e83211cad346e68d8e0a98e739742f78e5a979719ac32c48018fd62114400478f97961e3a637c5010755318e63186f918e619446374d3d8dee13fc35448579072215a438c83910e12f2e32a8bca97ef2fdc74d4d2f8a0a1aa25fcce6317f23a9a67dcd2f19f6397269dd21b256134de37d86f718da16d46384cf7838e4df23c7c6f90f1e33da698c31d069a48943c34d2f87d20fac7294bf988e6)))) (q (q (ReplayFast.packedGroup 6 0x6840cf8285037e140c6e54ddb8c420c7c229921d0fbe10c426b92451aff0eb49874c0d835a011418f921d10c21c9491087df1036497c0d0819f058e303487181c126e23e72606c1ad008a0c7c90e92210342067c163886124be206c3ef8725181a442c0e093711f95303618f886124be06b418f8ddb10ee4874910881b181a0eb43c08d7f1e11376e0d68045063e48742c29221103630341d68781076e3bd20b6c16d265e376c9b5c50326d54dc60d680450772005402e805b10da2d2c1ce85bf02960ab41fe817d02f24b1a9b5c6210e154d96261842e89eb13ac27a8582a65f188418f921d103648840d680450342067c0df82850bce17b42de86b30a061aba0b6c1d1265e16c41ca869502da0c7c0d6921d2442206c60683b91ef94d8e1bc8350a6c30dbc19e534786e20d42997c1d10b620e5434a816d22154ca641688609bb70c7c6ed532588a24c3a6edd12f21d2376c8c453218c4210ca98ec2290c8d4c5602e81a1022a0a140875313883e1fb49198883066131be6378422a52f4a5c19953118f960d32984c045063e345a580cb0107394abe2068610a42f05d44124e0180223aca412c5ef0b351e460088eb0868f1a3c2d44233886a4a320e8c045063e06b42c2921d2482488440d81a1050a07441cf85c109ae1e420e8c1ad008a08cc18f921d2442067c0e481d1255e485a119c1d1255e011418f81ad0466161490e92412442206c0cf920d06830ecc1dc8f76846706b42d88045063e38041198dff21d216341d988250682067c1a38860868300641d9878d0f0a32a4920925f105a0cdc19983410739209600c83b3035a01140d088250f1a1e14654924124be20b419b833306830e7c0b285bf086e10e41fc879909ba0d021a3c2c70032497c919882d02d2059419985bf0536098c0f38405258d0746957834703a14bc60fe81d8a5df011418f85ef0b0a4874920922110360e7c0d185bb09ae0a143c852578e26067a702c371262d1e9e1b583508f231acc35643478832011418f8695035a4ae42c2921d10c2489451392832442206c92f819f034207240e281c10f2221dc92b83470b1a38141a5834d06aa0fe41f087a70b7e17042fc82a1107a4bd496786e90522090432d4e059e4e0e0c7025257835a0c7c3c88045243a48840cf81c9038e06fc23984772066348c854487782f6327a3c8c41925aa0d1e0d68045063e4874910819f039216c41ca925683c307340cf41d1a55e07840d68045063e4bc495c8585243a489492092832442206c0d0819f058e4bbc2c6887721ee108c1a3839d0b7e3be41ef81eb0bf21e440e843478f4e0e5c1aa8346a5f70f8c1a652f183c24b54977c1ad008a0c7c90e9221033e206c2c292410b6208cc43bc877241b0e742ed85be90ef0c7c2c2928324190ede00892aa83c311cc0d68323008a0c7c14390f70b0a487443092832442206c92f819f039a3fdc0f083b70b124d220f0c1ad063e487440d85b103c221dc2df52eb848e05ca970c76505ed48d691a83a0a5ab0dbc1a852c5838e05ca606c04518194aa602292a8901b1fac40652bd97a20d2a957c045063e06b490e922125531da40cf529b898a1a3a5b7c7990d824d9c41f43b7835a01140d085b1072a433c5b79317067a10d41d6928d09ae0eda5b7c38325363bc41078b6ea5370e0c1bd8ef10022301c10c822121f2118c98786490a5a0f6293fc01900223bba93ec25124d309cc069526786aa10d498b526182f64aea92bc69502d938167029316a487071c0cf5239960a1ba2918c0e7006d0ede0d085c1050a0eda913c3ad243f10d4987521787720ecc7d1520d875a3814987511787663632873c66b0c653c3643585849df30f941ce923506993a8e19e930f06aa1fbe21a834b0fde107a72cc0132555381e955879b0425381621a841e9bf30e442b883d89bd30a4c14a83169bcf134c0584dcd90221e4a6dfc45f261d35d61d98013066535c606480ac9adf020402d4cbf835a32f60c08c9f80220592637d2d52489317600a80191f3d2b86570841e981b067c2df81bf1b7d301e1098b7da4c205a25b7c01102d12d2e00a81649687289c32c4b2381ce02ba582c8131115220e1aa835090ef0ee47bc486d835e0ee42e0486ba506107a431c39d06aa1e9e1d6833c8e7f107c9448336846708cc39f90d68ed306fc2f5473f835a08cc02283210b0a487494192211036067c0d081bf050a1cfc3d390d88e7f11cc14390ce869f00547bc428788ce0d4a11bd241074108ce02283210466443c90e9221050e1da4121907b0642218492f921d2442161494192b9102e4894022834f0846135c39f8285046e361c87a8fff0eef0f941a6473f8e7e068211bc20f0326058c0b481750302006477c823721cd0d3e0df911508ce11cc329834f21e90d063d0880c850f0c84931924f0b0a4a0c9288213050a088488b8619050e0d023b4c19f0e7f06ac7c04657805602821a0c42309ae1ac2143c46708e60d4c87a4233808a0c840d68233243108de0738714846708dc119823d048606b40228321037e4ae42c2921d10c2489440b8a272506488440d925f03420a14107828702c605a40f3801900221da43bb842309ae137439f8657255e0d04192832321bd1cfe39f86950dd2372c4468dff1bbd0d0639f85910cd619b41a085be8eef08bc23384730ca61ddc4318ef11686) (ReplayFast.packedGroup 6 0x1a5468885750ada141c6a28e950cd6193c7498d2d0c364f3c3214d458aea15b428383551a221be42d7861f1cb6197c1ac93cf262e3902663cd111cde08cc563808298bf119c2114c578d2e1a6468886f90dee4a1410a8e930432185c3224ac7808a1a5c34c831f1a221bec411921d0e264f940d18cc71d2108ce1198355158e344462b8c5f075a34e41a88e5a9a730d5468883591a89317e18f85852482208c38980451a222c049c283511a05315e2c785ef0b6a1ad42d98c5f0d2e34e434a8d110df215fc2ba856d06260c240da8c5718820f4c9c5850698bf344437c8313061206d462f4d39a8123a62563c233063e163c34a83551a221be437b857f0aea15b4563940b0bde16dc68983d3262e50342838d3909be208c90e8e7f0e261f7c9c2540d886a15fc2ba8d110dee1be468983d3063e4e2c4118861243a204438987df0c5e3a649c2c6fb008a491468393850bd1502e2c7823306aa344437c86f70afe15d41ec8d9d1a260ed46a2c33d1c812b1e37c86f7158e2b0c6a28d1128165034a078e950dba5024748540f8c3e162aa06c6951a221be437b85750ada39f428384df1a71502e18f85ef28164ca699485c0a8170eb41d9833d1c86502618f940790461c4ca02c6fb0dff0114663819e8abf204443042338b1e164c68886f90dee15fc2ba8e6f046638d41e9831b0abe344c2db86fe8abf344473786f90b6a16cc2af8c408467344473783550afe15d4a0285b304660f6465a54059a2239bc2c783550df21bdc5628861105a0cf41d694050b8108ce6888e6f0d2e1ad45eb8e73271639a4931928104664c5aa02c1ab1b25500e00c8336a80305f40b753ffa48249129fed2330f091f1600c87c48dff1bfc9ec53fba5024a329fcd289083d08de0228236a417163490553cf8aea15b4695c4250a0d33ce9e78214873b01141ce4ce79a5605ba670c16f17fb4a9c415439f8f3a496a1cec39f07392f5e190831f1cd24e2c7394bd58cd639ca0decbd5037a341c6794bd58df61be437b8bd51a0e1a5c6718ce70b222f5a5eac6f719be33842c88bfd0d322f52670c6f90dee34e434c8ce0a7ef3a241ac8e5ca7eb1bec189830127e7178c0ec4d3d8c4234f2650c35919414fc62128464a7df073c0b753ed887610729f5c98d133617644b453e993d6175c4f053e7839205ba9f2c04524421f7c0d18cb3074108de11b81a2a7c74d9c3db53e18f9a2f643d84237846e1e3267ac643086a212a63bcc770df61be467a4843863e210a9efc04507394f767058ea70482389a9edc32124f210726b7c03b1add4f6600c8164a7af012c1d54421851e00f421053d588764f4e19b8ca9063616129e8c49d0cc94f3e93a928ca50b1a6494253cd8eba04b29e5d2b9102e16729e4cd2702e11f1e3e387dc9b6f0fa41f18db69b6307340e48db098171bec6055219839248629e3c7a111114d469a882f698f71a5c90e87df008a0e8263bccb30df61be463b85d718f54f167368e5306b238d2635ce631c9e0d647474c498bae31aa608c4672579302e6238c0b1821311e65986fb188e176462453c3807a067a9e0c1ab10461dcc5a553bf80924b7a9dec1fd013d4eee04f809d040e00da9dcc1ff0c214ede1b69316a76b17bc99485be8e031c041a453b386aa16aa0e8c045063e487491087df19fa07429d8c2df275f09cc12853ad80fa01dc9d5c1fd01454ea61f1839ca74f0a843609367263507460e8819ea74b10d426b8430a7474ab40d04707808a06bc38353a1848e05c29cfc2471fcd4e761949348a737140c358537d86524df294bc2b703f20c5a6cbc31f252d36566cb8d95062d4e661f992c10bf118c63358630a72f127c069539587720ecc7c5485782aa15dc0a9857d08ca02ba3bdc8570ef54e4e0738032a72311cc1a5537fa5ee1ba26bac3611ae9495e2f3920d841601e26afc41f06aa119c966439fa4ae1f8a0e8c39d0b6e177a0b6c16d03a2011418f921d0fbe06b440d9221033e48341d983b903923dda0e8c1d102da0e7c18f921d0fbe206c2c287cb035a01149108d5f033d37de229842e9abf01140d6920d077207247bc83e30742135c990846725f50e7e0e8816d008a0c7c90e87df035a206c910819f241a0eb40e4886124be4b541cf8cbf08a61884218842f268e0cec27584811abe35741b5937e873f37ec6fb839e83a301140b6831f243a1f7c0d6881b2442067c90683b9039207447be538f87064c5a9c6c3b3066d4e160df81a2a52f220c94b5381a49e1c22916d22d02c94dfe27a858309164c829bec6210b154dee35886a9056a1b6a9bcc2bb0db54dd613a868ea6e70dcc1a847c58f8a0cca431c3e510c54dc63b6922103411e2e0d0878b0429095e50c825584ae0bec12a486390c60d22997c28509ae1ab27cec4670695376e28193209b97114498b4b6f889e10c21cfc62108a610bc218833b09020dac27a416d808a1a540d6816d00320ecc18f921d0b0a21843ef881b1952497c1cf85c10b7e0ccc19b816902ca142c153862d16dd30361208edc8e4b114c98b416d863e1bfc0e8816d181a06b4022831f0c9a372c90e872524421f7c40d81a1033e0b1c0e093711bb64cbc7d14ef58a0618842184ddb835a01143109249075a0e7c2df84d70bda10c419c844708a216ac2d3827f0d1d372e0e8816d181a06b4022831f1bb643a490e92211036)) (q (ReplayFast.packedGroup 6 0x1b8637d86f70bde0f8c68c85b9243a33f437093188f83344437d86f718e639746878d050d6a32cc977935486c716ec1b187c10b760d8c11983b91b411f0672f80450df62c041f185e31d3108ce90882330fe615ec2bf858d10960e2468883631d26484411986f908ce1f04194886b0cbe3a543358a510b1521ae68886f906120c0430f86211d2a3a5c14b8e1d0cd60a3c66747c188ce34447208e930df21bdc2bd85751cfa1f04232843b1046197c30e8e1d19da33c4677879d18ae3a5a425cd11242208cc37c8e1d0fe6119c42587c10cbe18743328e97045e10a2425cd110afe15d422983d9261d1fce68892bd1cb50d8e2dd8d1110de396c3f9938b109621ac68886f908ce0d8c3e0486b9a224e2c73e86f90dee3a8c1d6833918de190c26f86191d2d212e43787f32716484498b84351a2238746888e7d109616143e0886a8fe721bc119858d0afe15ec1c492551a22390490886f90dee2dcc32184350fe52dce688857b0aea15b430b8619093e1f0474b850719b521be0d685bb008a484437d857b0aea15b4184830116ee185c30c861b093e141c14b921d2442067c0df85e516e62fdc4378e9c96ef16ec90894070df21bdc32184350b760114908823316e616146548b771c860ecc1984b778df21bdc9af4b73a43a48840cf86e19a220c4c18481b9188d16ee9088e530b7639d495c9225102e1b8494e8e708dc3344473782330bde020c2cb864f069516ee7298d111cde484411986fb0aea15b418483010b761b8430e861f0bc64ae473c82970a0e39c440b921703791b8637c8f9d0cbd16ee9088bd088530a3c92842338df6178c441835d0afe16ec6888233242216342ba842918ee06fc68886fb0df21bdc3708d030bde34fc022921d25de48842dc819e8dc31b8463b45bb8afe220c1aa858d1a2215d49fb85bb1c8508ce4418232954b389c931928110461e7495c8a2704262a946f092cd08ce127432c8ea6954b086437c86f7154a3a943258645086a185c20f84771d4d2a961108e2694c706b462d483b99ee3712370c1bf008a0c7c37b88230b0a1c4c92081a3265e0e8235cc6f71046498c389928103464cbc211435d91060d7235bcd11035a3a5a1cdc1ad1b8d0d7611986f70736135c6a1835c88530f6421442338b1a08cc1aa8d110afe15d463585bb87b20cf21aed2110b1e020c11983550b1a0d746358ea7262e19ac327843524c63a94940938b083e3a121aed2110736135c2c780830df61bdc35682850b76161c30c86b70bc60d7235bc66b0ca2494471045bb8dee0e6c26b86a888530d5419e93c4884f34442bf857507b10d762c78083073614ec25d82330df61bdc3768d531cea398474d9271008a0d749508d19075a143c41d881305aa222c373439b9a220e6c737835506a2344472d92471a710e6e2c7823306aa1bec37b8313061e0c2418084271572498c4309281105a16ec2de83ad067a10a40d791170b1a0d541d6833d0df61bdc69a93c51c6a0cb468f92cd08ce10941cd8e68884f0d5421383ad0b720cf435b86e11c691ade18f83b3008a208c2c287132482067c1d094051966390a214ce790766393a213cb45046639e41aa8d110afe15d421383d3262e10d42148e7317ae4e2c93193fb1cd110a621a86f90cd639d430e865f08ce114c9ed8e68884f08cc73c858f06aa163437d86f90dee298c6859263067a4a049e28e35259a119c1cd8e690c4216bc212864317aa39d21cdc6f90dee10749f68435253e39ca119c3551a221bec37c86f70dda15fc2ba856d0d2a08cc0418cc718021a6434b86b70d721ad42148aa509762ddc1e98a631a16334c2838585020604249208b73175a1524213839b271239ca1cdc14b24b20e6c01f83f92605109e37d857f0aea34441e98a6310c248cc2b68d0b0a0e020c37c8435084e4f3c32f8d090c9e392c73a8337000249625bbcbd7262e2ddc2c2924116f649147394b7b97ae16149209263250210d4195938b16f6119c20e92451cd12dee04186fb0df234943278363251a34725bbc6950aea15b4283938b1ce62d160229258954b344437d86f90afe15d42b68d331a1a141c39283d28853331c60082330df61be42dc84290e2e316a214c35504660eb4600833d010610a42a28aa5010638d418f8c7a954b331c1d986e1877e364a214ccc706aa0eb4600833d154a12ec1ff86b70dda1edc21492c90dc12a966a383b31a911b862ba86950ada0d541198cc70106300434b86b70d721b8428386b50b1a1be437b8aa507664f14739861b0c864f3c9664aa58aea15b428380830df61be437b8e351c8e0ee430d8643010a4f3c32f8b770c9e4db2370c3ad0df62dec19e8085077e0ee471a4429998e300435b84bb0dda0ffc3da875d10260eb435a823301061a5c34c869506aa1bec2bd85750ada2d14214850719be0cf407d936d17661b84327812d1a4a02dc2514429980208cc04186970df60ca421480ff02062a940064429875a331c60086b50466020c34b86990d2a0d5437d86f90dee337c19e936d0c9e336421493cf0c8633541968e46968b219c34a86fb0aea15b4326867104da099c5a2850702060ca430f8a370b152d1637d8b45014a326a671c14b055201649814c0184660d549058c00998f08cc37d86f7198e34b469a8d0719c61a541848301052d34b637b86f90df608cc6638d3f0106) (q (ReplayFast.packedGroup 6 0x3152093ce85083a2fe2041cd111d2e1bec37c80831d1e169c581837906aa393c6bb831b002616146548333077e369a041ce27010616bc7428321083a208c752879d0442389c109822f1886346a041ce271a223a5c94e8e9d0bde020c753812703ba193c32892551d0a0c8441185850f3a4a0c1aec6f90dee107c3e3821283bb049c6888e97010e4a7474e85ef064e1bec37c8ab515664ae42c588170c36165c742835527ba2a92093cea71a223a5c043929d1d3a17bc19386fb0df23a943358ab30b16209c31140f79106165a043c57f0aea34441ec81dd010e03dc0938d1119c903de0ee808701ee393c1cd835d010e0774093831f10c248cc1998427802e369a1cdc6b91a220c4c18481b9073503de0ee80870d7203dc0d78da681ef077404380f70d722c0c7478127063e1bec430882d0b7e17bc74e88230e261bfa1aec1dd010e1bec37c835506ba169c747439b8df61be45fb41dd8d7203dc0938d1106260c2438b842703ba16240da87bd073626ac1dc8c0e83bb03dc19281dd0019303e09386b902da368a605c1af278530064ca898d0b6a25925e6c54905ae4cea5b9c2d70dd11cfe21d873e90d7152416b83648e2f077407b83250df21bdc18783010e2e00342c4824f144219845e645bba5ea1ba21efc50302190776435804725662dcc94e8313061234440dc86b9060207741ef8d7b1b8a06bc60043df9a2215fc2ba83d90d72049c1ef85ba96e70c4c1848d11037215fc2ba83d90d72049c18083b91af64a740ee85bb19d232cc60786fb196631225a2c1030d552cce032806307392b1e2c48aa38d52042435547178d7203dc19286fb0df20c3c180800d0e2e16241278661179a26842da8a1c93a721f438e825290d734442bf85750d720f6455147578e321d5a432c5ef1cfd1ae66888865010e3a5c09386b91cfa0114688929d0dee4d5c28186ad1c3a34541428dd88d734a740438d111d2e21ac0938d111d2237f418f804503921ae2435c28701ed219668880f70b5e39f40438e970c3a049c02286f90cbe119c94e831f26ae1ae2043c6f90df6021c2d483130b4e03dc1bc830f031120ee13684bf0ce61f262fc87a110c91c1e0bf816e883b1be437b861719e9021e09380871a0e011418f921d24420684688839a810f049c3e48b73010e1a5407b87c906a64f3c6bf4087824e011418f8087247906f618f85852506317c1a94087824e2dcc3e483ad2492049c07b831f1a220eb40de80871cfa4c3c2c28435250610720dec0f7075a21d40de921f107506f6383812706260c3c4358285032206f2435c31f243a2b1c961869e9077049c189830f06120c041dc8d95024e03dc18f9279083b0a1c20e4707824e34447438c0b0e0e1f265a281268e0f344474381271a0e1c1c6cc42338bf22f6404740f7a53a1f24023823306260c040ec8d2300f220ec43580f690771bec37c8313061e16a42d3802d03111f263e48127253a2ccc62b83130602075c68886fb0dee20ec9518c6d18e2396c2da89d298af049c6db8cfb1b892cce189830103ae08cc0938d111d0e38f49078d371665302e1dc8d988f9308cc3e48dfa96673a246888e8706260c046de81dd039a315a3e4c1271a2237f437d86f90b4e0d542d4817506260c3c0c481ad0706302c6f543a3847e084a07bc3a3024e08cc5998045063e1bec37c86f718ae483c9b785a90b4e05d41aa80f706921f2491087df03420e8414284d71a0e1ab470540f7839203da62bc6fb0dee274c63843a38466049c02286fb0df217a471e85a90b4e05d41aa83a31bda4dbc95f43a3863e0f8c70180f7874634a407b4b339a221bec7438e5b166617a46814b338df634446fe92a30bca4d5a4e9c39d0b6631b2421cd11108520ee6d8883a8ccb1c4c0d043a388ce0e8c680428d8cd617bc55a4127a7ea049a0b0c0471bad049e0b08df1051a049a1d1c6f9061e0c04127866482c337c40b086fb0df2274c72982331cda16a42d3817506aa05bc3be87cb06960e8c6918dd28747119c23a847b1cd20e8c73a49d3851a39c46888e6f02c21bec19289d31cda17bc4f0934893a737c437d86f90b522c0c0ba8e3506364aea146c6fb0bd105866f8831306120c046dd81d7038e058473c82971c2a0a3c4e98d3a82c338546dd80411be2071c189830103ae1bec18785e51ce20a3411782511bb20a140b0428d8df20a345998e74851b1bec1208c63051a175c6324c47893a0942621c6f927a12fde5fb8d0c988305f495d4b7386260c3c184830116e60ee46c683b316e734445b98e40987311940584c0b87661f12600c313060207746054bf78df21bdc68985b518812f5e01f83b516012f561358674976700641994bad88760cd25bdd26316ef493c1094b73876a3672582c045198921be18f858490d734440d68e86909701040364843835a3a523f9c81b0b7d021e04185b3010d1f1e10c84350c951f0637b8d2e8e9f333466585d719a11bb622a842e8dc3012c96f46bb875a2c022ddcd1106260c240dc8c391a6e06bc0e68d9e87bf0c4c1848d1103720fa467f8af300ce30221b1c3e50f8e4d62119d29d06c608cc2dd92111a2215fc2ba83d907be1f041dc8d8e87bf0c4c1848d1103720f7c1f186e10e9d0f7e18983091a2206e437c86f70dda367c6748d51108606bc65a83df07c2310c62086b50d7619ac3378b050dc5) (ReplayFast.packedGroup 6 0x356e204808d17b234da6a9c47b0695354625d858f0ce5352e15d827b0dae15c43494d4983f2075a352c2b50d4a1b5a6a3c1eb0bf11c4614d825b0e2135162ed85f89a8340bc82b83e3207934fe14e81ef1bbd34f628e86c485e307dc20482f09a77143c35e484f8442213c20f4d398b86178a69bc1f70bed34d63a980849a671b7432d4b7180a22dc2087c15102a6043a3abc757012134b695693c29a53143c34d84e69a4b19dc2d34b738a922dca68fd37701c13476134801d03e64d4268dc7190e21346605c825f25c204c268ac1ab02c9344e020924296a7052c0a7814915b600ac5a94d118a961282687cd0f1ada05f46ad4d0f82f606046fa4d0d8442388a2b2c4af0a7e1592685c0370141117610180a288af115c22e80f696fb06b45be81a09a130684683d28b02d1341615f81f90365340e29083d89a03205c3b547f18f2e1fc410a928d043233fe21a80b299f706dc4d54cf98876439a413c327104d111e223931699ef12441a94cf5889612142164cf18a5a4c3a677c52d0da533b6190927a99d70dbc2d54ce983622d2a623c30d02a20bfc0aa80d1188e034a672c15702aa00ca663c03919b200f46634cdf88ea08fc93b4cdb86aa05d42d64cd982ae054403b4b7d80022df410a4ac182a205545604cd5808a00f46c84cd38d6a4ca2668c253025a1d743a84ccf8a920b5c0974ccd855a1b0217bc2c705ed332e9c08216998f01046bc41bb843202d20dbc1b7060a06ea662c0370062130c20980f6996b07dc20485f8895309b425f80e32706023a252c4a90ad21292659c4c3093d327e03182d30261326e136867098f70c6c18f917098f3132426092cc98ef107c94483348feb0aec3fa4c7380920e9a638cc4306a1185630a835098df13143454c6d88ea107a632cc6518d731ac1f483eb226d31ae8a583e5227d3196809900907c6402a631c5e30bd6317e0ff931e98b70d441a98bf78a962fda62bc5ef0b7d314e139824e989301241d385cd078e184a621c4110c25307689d835b22550f6e29380f687af0f6c2b983d698374e547c74c198cc2199c2628692981f09ec0584c03891a10ca5fec4ff26412fe626080b097ef130c1844b0387aa173a552c52107a9298e17080cf0a9e0512432c2010562021a421c041000d20de944928c8faf0a5c08547c782a6055405747c1881a184a3dec4110c191eee18f8c788f1f08fc9e447178cba4dd237fc4c50d211bee260842509451be624a861f085d1bde13f87ba8d730b1412d931a8d6f147402c85b90d5b02143a986c28c4707c42fb45e187960e9a2d7c20b014516660bf859d17fa05c22c1c4c309a203522bfc4d30d2515ee2fe85e289eb17f42f34427889e0e6e05980af04f24b5a18bd08b08764212041c083252d0c4e04184f4861f020c6f443098106300a180c0830fad045e041933081ef020c2c14087862e020e37c86fb0106109c30c80f706420e6c08b81ad10c2021c92f8e8b0b52169c0ba816527b2004472383831ae5021e04184270c324a7408b8e99073603dc1908087276a0eb41d280870a0a020a08bc3010af6045c335830f0106109c30c8309045a0c4c68881b507361be40d6822118350c062bd81170cd60c241898d11036a0e6c94e86fb0df2387c2f78a62822f03dc190839b10c2497c37d86f9022e38640d685a90b4e05d49ec81651c1e00441c18d60822f045c1cd80f70642218492f86f90df616a40ba857e822f021c0418d4b022e0c022bdc30f0106109c30c8309045a0c4c68881b501ee0c840438d4b0736218492f929d0df61be474d8e25108633e41108175183216a42f78e8c860303dc190808701061bdc70c830124a115b628283aa87370e6c07b8d111c3a020c21386191d260c8492e439b8106021c37b830081ef4a7407b4301850a141435640f7810e020c69e80f70ada15ec6a5849f084e186474085e12572205c74185af1cf619ac1878301073616642cb817506aa09443c740f7810e020c69e84270c323a046a585e12572205c74185af1cf619ac94e839b01ed178604380831a7a352c74184270c323a042d78e7b0cd61bec37c8ab5253a0e6a2d7c087010634f42d7831b1a822c0c71d45af8df21bec2d481751a22021c0418d3d1cfa109c30c8e811c2e208c3b9857f835a33e22bac6550845109e04387c10107020c043841d8096162496f439b9a22219473e433180764aaa041c6fb01064fd42f240839a220cc404183090602387414b828f1a22021c1938313060207649ab89d10b150d7641b85e08663020c04383271a221bdc189830906020a5c0d6858b036a268c4e38699138507763ce8214824f006465d833481071bec37c80831cc60c74411877303ba049c74785a90b4e0e0c0ba8d770d6e327a093c3311a223a5c0938ea50df61bdc189830f061206b40da8e27045a3072198c0831cc60c746888e9710461c4c37d83ad1b4e00f40d7819f276a06fc2f28e9c83bb344474b80831cc60c740938ea50b0a32a441187730df61bdc2bf857b0aea393c1ae8e8f071231ac0ee8e8508ca10ec1988cef0b6633aa1aece4f0df61be42d481750d6e4f620eece4f0106398c18e858519521f2c1ac834b08ce109c0438335086a14042164127a4aa0c241898d11036a1adc0418e63063a161494188230f3a389c74286f90af615b4093841d06ba127c7538c530ca2))))) (q (q (q (ReplayFast.packedGroup 6 0xf629e9c41527a54a2e170928aa8070af40438201040600c25cbc273172d38b61398e2c99430c7465053fb85a604ba70ac26f1c294fe619092aaa22f11549e8861b085e445c2a59383094d2e5e2638e2c963b2c745cb53f786f616aa673c01102f6339c0b353f5a20243841df8f7aa7db129425193e589860d429edc29b27b54f7620a8612a7b7098c3d753d981ce034a9e9c20b013d4f4630d8430a79f0b7c0ff8086a797133c34553c58c32192432184cf04f61a429d9c5fd0b9e172c15f85290dad4e2e30d8451085d4e2628f84c10a9603da9aed35d262d4e165348cfb0b6a29829c1cde70c8d4dd62d6936f8b4e08240c4536d85c209429afc29705ba04329aed30f17ee10c263bc43b18ed4d6613b827b0b5932ee4f889f9068a27fa1edd317067a13041ed433399760cca9abc10b0a9a04429aac1c7039a442a9a8c9e1133a16d44f3534d835a1dd299dc01906364992998c35b02f635aa752c0431d4934661678d1890ab150442a477780861dda997c31d25554c86190934c85e31bd41784701863a1c025e6c6ef1799046637881189a8b0fec6a24e9d80963a7298cc04b0ad94c4e13c822ca60713ec1d55297841218520dcc201057e06e221bc3af086d33660248cd8a50b4a1494b52ef8d8e174296fc5fd0b4d4b0e36385cca52f48949098349252e05ba63bc01918ed499611f92b91a2e4944909819902e5387e2398e1f24c920de26f8836a57f103495652b38b5a4ab61048610906f20dc9c652a5828201da951c6170cee190a7ced24f10e208547ce869ea5431b1c2e5529f88260e4a94ec5fd0b554a5e0ba93b2a51709c41285289806e00cc103818aa50b17b42ef527b8d8e1aa293cc6c70c9149de01e8f589cb30c6c72c5275897e2112938c1cd034549ae0bd8afc9d2b08fc74a433588760cd274ac28f1d291ff63fe847ea4ab0a3c6794f0d851e01047865247876a3dc2921c1cd200d48f611f8243221948b641685bc886f10e421b8364a42f137c582c28f16094846021803f1ea1445e30b9116a41f4b2c905c13108f311e444651178cee191a817c4610c910a1e21d8286a01319dc32f46ff8c92190c13d86fe9fe31f8c9224f9d8d6608643244f0da55a4ac277cc285042d381e11f8e06999708fc6654d3f84ba34fa680c1ad033d209668088249d4f0bf40da4ea587d21eea751c49706a53a7628283a89d3714143584e99807a3e3a730c041255639823f9c7f3066d1d4e00c8e1881131b043a980889b330a3c10b4287850e4c4a1bbc48706ee4b326afc2df03ad336666c8d98866b357c19a4e97838e4a921f6c80d07d93a560e492a49d27090c6994e5f8636397a6cccc7306a236641a94e9184ea1a4a747c17d24591cfe23a873e8eef0f9491a87769d1b0a3c0d14e8b832e0852744c0191cd93a1e0d781a09d0b005401e81ab24553a0e01e8d169d030d5401b4e7f82fa34523bac17d0eea500273ec03d1cd939ee01887cf006d39e601e92aa9ceb0c742c24e4f8442393a6a6c3a324d63532739d25f02c51cb639683489ce3071c9a54ce182fe33842cd4e6f901e1672736c31d1a2d39a611f8e6382f64d6c0b34e5f8032397a730c78d1a25397e0208d169a9b05f472f4423a4ea108a1a6cd4d0699397e11f81709cbb135c93b4e5ba7f2500a729c48926151fb621d87ec8f8b00cc018835502ea1f12727c77102d13016110831b18091fce3f987be9c9707f4043434d88ea0d32723c6b30d51390e23a834a9c83159c2b884a097671dc4441cca911062eca71ec17d02f63b3a71dc3b31da138d611682b9015d389e157822c9c4b09e4057486b829221aa710c1690b82206c3b64e1fa4ea107a70ed35d2805386618d8d169c2f0e1401a4e1585b2021a707c3750065320e17d814497330a3c7f84b9799062e5c05d8b34963b2c745cc80b9167d382e30085e2963b02fc05e8b1c9c070f8c81f4dfd85c605126fac1551be937ee809822120c537d60a980ac9be307f40504b7782ce2ddc3b7486988f221a26e6cdcd0c6937b626380368fdb088400c841f109e1fb492f923302d216e4a014deb84fe1a4a6f4c37506a137862398d7a9baf147c29383a89ba7132c3454dc7890a3716225842e98830eac62d83a689ff13fc1d5416582fa006418d8c411046345c3b9819502c936f692f879324b536ee1bc92cc874708841d14da78032369a6dbcd73104536c600c8d169b4f0c6c6d1c0451a2d368626f8cec9b3f0a3c6ce412782fa0d640934d9d835a341c5be4d9997ee0eaa6cad2d725b2131c9664d9383fe075a6c8c43b1af5363e6768d7909ae36361d683a89aff264c9e548638086218a435c6ef10d534660a68d189af70c8478648558dde2152178c14f05e134760a78d1c979b05245e64ce38a36338a0efc14d03bd213629d884c8e230b143884d3f829e34fa2b2c3f90ac935e600c93d28d730a6c35c4d7780863be218ac6f3062921160a688449ab707dc6ad4d4583d6351268ac0151a2935ce18e80069adf003c6b746b785561ada3acc6f10eb1352e31e8d4a9a6f102469b4ccd8a3a33320c7c463262d06360c7830b0319111e1bf8446993712fc64d46fb8a961bea410c51d1041202613f880899b3012466c4c7b863a31ea37bc4cf0ded15fe140857e8e2f131438b45af882a16ba3e8c5310fa135b626b84670865358617e830b049d) (ReplayFast.packedGroup 6 0xe9c6e847c582a2054c0258b5b02191dd600a815102a6042c14281ab1a1104a6567812882c705f40b1456f863a0c46693816e80b715bc6c2805b062205440a98b1486232ba466a805b021e0a143ba831f0f8a0c446ac800f03564e8a188c3110f8a0bfc0eb877515d23354583805b021e0a140ab815102a606ac0d0878d0e4e2b746ae81c715e22e0c5b1805316652b760d5815702a2020456e8d6f15ca01ac56f47c58f8a0c340ab831102aa3394018838303151dd63e28ae9160e055c18882ff1b7206ac00a81d71bde071c56e87751ace39ac1c18ce48f8b2ba458385810aee0c4417f83d503ae1f145608311061a06242bb858107aa2c1c6ac8dad1b7236d40d5817b076a2ee23e2cae915f236e46da81ab076a1f1257ccae906220bfc0eb85770b020f545838ac095d3016c0a881530096043256ec08103562bc2560c15702a2054c56e8af9158230240288b649583018c0338baa8fb72c4c95847d78032059a02dc4d70ade05440aa8b5b1c26016c1ef8db31582034a02dcb5b161a15bc7098b070ade0c341838d85002a06ac02d83ad0772386c2e886c715d1016e66384d70ade055c0a892450fb61f8c391871300b6067c0df87d7198e135c92287e30e26067c0a88db31666019c5c44b5b8a02141458f4ac188ce15bc56087771c210f7e02383de8adf05442b78155061a034417f80d3092a09425abc15302aa114c057456f861a0c1c2b78ae896a7496c008938096434c8495584d70f363be40874b1b897e2b8613686711a3e219a2b7cae1068615bc0a8815501a208bc570831d164237cc58d8d69002205ec66393c8964305440aa80d101a6119c117861716420024005858a8afb16443b3456f8afa15bc0a88155272d2c860a88153021604341428e5c95c32c840a98155015e37d421a821902a2055406880d3045e119c5704b4da7f21dc2590cc471ca92c7e0a88153060e0bfc58682970096042a58dc15102aa0344069822f08ce12746f98e5502ae0554018803302ea0d546b54b0f86360c7c7184af5838e4aea56ec15702a22bd45878add00b22b940358af095bb055c0a8815315ba01ac56d4b0f82a2054c02a806500a62d3a57acadf00a62c3a56fc15702a62bd402c8ade9633011c03b4b17962e32ac05d8b9a962f02f405c8ba6962b011c0864b13a42a4b12587c15102a62d9c0318b56961b15bc183857705fe0a5c283810e8faf011c03a43df82a2054c18382ff07be1f5a585c1890b552c260e38774960f0c4418381b295d7083c0b94ae9845a37d2573c1c702dd2b460e483e307391f160ab81550f89253e22c845f01ed242e2658de69053207441448f3898e133421748eb88aa02ca46cd30f0711220610380a28f5b3fe480083e31fed1586260852901ed15662a286ef03ee175c97c436784b6083c11342f38a821a6437388810d81051e1cb850d0f6e03fe40284e680e3051c03840c5868a0d9a038c0ff018a01c2175c34507e503160a58149121224349a4407180e203fc0a5814f0292006c0a38adb16a600a49e98b4d16ba2d5c0a4814b16c2164c0a4814b1216158c2b082f505e6053411785d70bf2211c42487ad0f060d9c0c1834524c6208c5ad92b5254e033406292c51b510af62b182f505d615642eb85f9278e1ba20a3c8eb00e104160ff8d5e80e303fc038814b029a05245838a63162a235c0a78ad111b200340828b090406027c3e7840f16264b345878b11068a012c0838e51072e2c5a082c14d029603fc46b88d902922c1c038800d029e2b440a38413013e07f40824147829a052c07f88d711b205245838071001a00dc99b81059616064c0828b0c80e3052c0a680ff02922c1c0a78ad100e2235c46c800c81ff03fc170894f028e04cc1274147857a23cc07f814d028e0c141598d5f01f223920a3c0ff129e0af447982e1029a051c07d808701f20da446f81fd03f600c24a7c2bd11e603fc18582711cf603ec018807300e20534472c36911bf237c472800c857b23cc07f82e1028e0af4a01830b036523ce07f88eb85c209cc064824e91cb238c0c988e691bf23940c988ea86d323c4479800c81ff047407f8149029a237c46d934101fe05240a6836911562c640a78ad311be236c0a38b1f03262c6c3ec82711d022c843e7933926a522ae15e81b286d3053c0a4814d01fe2b4c10181fd16322c6c0c98b1f0292053407f88df11b64d0207fc27301ce2b9c455811d17420da40a382730fb200ac053811f0292045c5c780ff129e103c4aac07d013d22ae0528149029e2ba445588a901ce0474575934112aa2b9410081b295d7053c0a48ae315d605645724aeb84e606cc573c2fd049d25560a78149014a2ba40738aeb03262b9c41c815915c524e616c824e81ff052407f804b262e2e8c5c98b908fb30b7c7254369805600a4053811f0ac6158417a82f30292006c4aa80390096011c9e9893917022e145c58b8d0b2636241b487d90f5a1e0c423818324321e626c4c32b065a2e1c5c9c40f07a92e465c8832d172525560a4893b12aa2e9615e8ba1840606ca4aac14f029222a4455800c929f0524015833b1746252c4aa832d129a253c006495592aa254c006494b9292252c0064b8f9742064c5c74ba3835636225c9cba503262e4a5c8cb9103262e8a49dc937127600324a3c945128e00329b4d3690ce9501e20794058a5e)) (q (ReplayFast.packedGroup 6 0x1ee4157875b052e0b6c17e884f062a047c29981090aca18942b985090552094c3a8875d14622d3c566896113ce333c02f8063013e233a5a7c5b90eb128c6536894d13b2333c02f8063013e22fa3dcc2af0eb60a5c16c82fd0586213c18a811f0a66042427685890aca190c1d785d10c4a15cc2b885670a1226ac4e189111342271c49b82ad0eb215242d98cd1137602dc05f931f136a19dc251475b909e0c5408f84f10a65159608f8315015e09e411682af0b12213c2b284f10d5d159618a80af04f208b415780090aca1ee40884565862a02bc13c822d055e00242b28521022115962b281ad0aca0ebc42785d116aa0c540578279045a0a6418282190ae614244d589c3136216cc4dd931f0b1a015c0428755260a1d6c19689a71666167c4b289bf096e189c5ea475b9f4a1ad47d440579356014c1df83b900ae22c404f8c73230a367c8934565875e213c2e88b55062a02bc13c822d055e0c142b98565135626c44d18b5700a622c4051802b134e0cb437cd191051e44b22b2c3af109e174418a853316aa02bc13c822d055e0a6418282f90ae215945168a3100b23f647d08f951f022d3c21d868f1f921be41278f71047e28322b2c57316ae014402c88bf14d2027c051802b0de21624520814b0a120024129875b021613b4099835114b639042b28a5c96af3f741478f9496ab2d5418a884f075e244449489250a421ee42e88b1509da06ac7ec8fa108763f225aac315015e09e411682af0012135c0884b4f947628e43138a30909f0c5415d8531109e3894116484f8a460024298884f021a0b74088484f8a461b2415d8531109d2cce0178188965b014402989aa964300647104b1f8b263ce2447c5db1ec10eee1dd81b68d9f16c40db43af856e06dc0d982fd040a0c2c11686cf0b9614bc2908589001204443548296862b149c2948511075e0c5458f81b68777223c2e543af875e16c40db83ba875f14a429383af0ba22c7e2e582b7111f08140d9484f80120a5c088476f82f625c2319c53907ee051a1d7c52b036e18cc1d789108c67147c288852b0a5200246eb8509036e0ebc4e182ad163d14462b98567129d0c561d785271356147c4db85110012375c29485270ba20eec1d789ab0a56244402b851f136e10d410c8509220245248be83bd02d21dc43b79283249e207423091df089e02a41d191c911c618cc18a8537083d0eee29583af122214a44e182ad0de2147c4db8527135600246eb82190ae6159c230894f089e02a4471884f07761fb64db8511872e26ba1ddcfc11f363eec7c787ed077612cc288484f8b120efc1dc8057224e46046ce86b5050a1abc8c243af801214ac293851f0a52375c21a85730ace1424230894f089e02a40d685d100120864427888f1252247c46b81ab1f7e3e047d08fc91f2a01141d7801909ba137c70383151fba0444496829304f608b2427c5d10552213c0d58b1f843200247df8f811f423e54042831f008a0064703871d1ee221f40868135022220841578695052d213e154814b14d22aac48280591f7e366c7d08fc91fb23e5404283af09ba213c96484b30f6d2c5649785b9123d2c4e01982071623062c13b8c60961f3bdc79f82411e1501c62c680711a1d0bde0f582f6961b132c05a4b0783ee023a57fc45300752be608682b3052d2bce27680f695e3011401e8f7a95db08fc574c173256e031a572c22123bd2b7e79e82211e15187630e86b095bb114401d48dfa52206823b3c37900690da646f83690ece28e246fcadd11be064c3b389be95bb239c3b389e2807700ec2174adb8822178a520ca3f1482162a01dc03b26b91f6601d87d887b700ec1ed494f8076253a2b0c03b0ac12b5e01d93ce958300ec9c448658076385242bc03b1881115e01d84568f8b00ec62d4581807633122bbc03b17ed0f7e01d8864810700ec041431380760c4a187c03b061d0c2601d8308860300ec18040f7807603da043c03b010d0c361e5930e860f011c09d93ac85ff1884215415586464b9a0a9c8b702d622ca01dc30d060e00ec0aa8153015a02bc231822c80771f1401d415786360eb494c403b807616042bb83d482a3071c91d8d12821f0c8468b403b85fe3a745838ac11c62362c0d58151007e383458782ff0076055c0878e45002a4bbc71f83b915ae2bcc05c80bb16662c846da83df1c6d043e5608e0d05fe054c0aa80ad0c4a086442b8503021e0a143c54ac180320bfc74e831b19aa345a0a8c15115812b5e0a981551622055c0aa8b2d00a22b5a0a8c15702a2054c56d8b5500a22bb256dc15702a2054c02c805515b52b3e23a93209583055c0a88153170e2d3c0298ae48f8f00f40d593711a291dd602583a685ff2c7c18382ff052e043c66384d70f8a0f7c5878775002a1f1c7068e13076a49323e3cb07161e043c26b87c71c9a39dc6e483b510863fc23e3cb0f02ae054c14787c71b6a36e41da8c2d16e22bfa3e3c28f198e4aac3c681a3037e2b023bacb0f198e36146c58da500320a3c01d8ccb1b051db60e3899c80b706ac0cf403b80b635f402d8df5043200ec6d587751ba200fc0ab8151002a06ac0b4876d2442067c0df807a8eeb016c01d8dab0092331c6fa82190ee900ee00a87c70076016c56e8dcf06364a641d683b5159e012c6e84add9bea086402d8b571baa0c8474247c7886a1f1a567c05b076a) (q (ReplayFast.packedGroup 6 0x15ba2f9c1ab002a34b2299c01b003e00744f8896d0a5716940c64525838e07246ad451f883638e4980451195862a3c3158a0689df102c20685a688c30634268827d26dd0ebe4c689910b1e25ca17bc0090276043403e810b09fa0b6c08dc2b5052d046651e85dd13a1015e02b81190b62046c0d681b7133d046e02b82f7023206b408d82210b62015c2c48009036e33ec1d789c30b6626ec2778461261e192428f83bf0a22460228fc05700123f04288c3a90a4a02ca230c5b119f600246eb8511077e11847e045118b6206dc29589110012375c2b98511165a22c410585af263e1e0423091808a233f042318f9a89df04642d881b7035a33ec08d83af0442015c09083b309de147c3f644ef8b124c3c3248fa4875f015c227411b80ae0ebc08d844f8a5214c405943af8232015c0d686cf133d0bde2978532824316c40d883b919f5046e08c80570012046c05981210a5e14941dd930f07520bdc9ca9127077e3e3a17bc1ad1355046e08d86950a3e14ac29380091bae04642b9856708c2253c22782f70d6a06b44e1884f02210bde898914d22b20ecc26f8a5e823700246eb811b05ee11848a642f78a22147c21a81190b121184898916d035a0bda08dc225044604640d6851f0a56149c0048dd7086a15cc2b385090b12253c227811b22ba451489482f78d5e011400c828503424ff49c6411b835a1624190811b22a21abc1428e992495046e08d913502da350c899411b808a06b400c83b3271a1fcc48f87bf0dea052c12992210e3a068417b819e8233047c02b80b3023217cc37c8057023600246eb85270a3e27d450083af0d5a2d9208cc11b0be61be408c85270a3e174427786ad85621ab2277cb5d02331be402b811b140e13bc2b885890c922c544fd8119040206cc39b82f90606062c40a85cb13ea20242d185fd140a27c40ec8627065a272c87581c92325205629083ae8233015c08d89fb0b1217cc37c8649140e13bc2b885cd133e20240d58a050c4e046239bc20109bb0ac40d9411b8df2015c2c4902f02361be402b85730ace002439b80b31bae149c4a784dd04422b948c78fd903560ed467d473780ae14cc2e544dd9f2a06ac2b28cfa823717cc37c84ef04121cdc40a827d166606240c58a55005216342d088cf1586101c25d8267119e0a9428484dd0cea217c964811b0e7229a44e1883f8b8e06da26ec6f3119e0a942848009044218ac5478dd70a4e147c5348aab00a63e3c429844f09ba3e4240ac05701591cde277820900ae1cdc2c6883e8e6f13bc1048057107e13bc10485f30df2015c2d085a3102a294448d873710f221f49c3892f0a662992497c71d054a15cc284808500a6232c440801b0052240c494c26501c91cde152850900121cdc41086c515161a541108dd70a4e147c19e8a65154e1a6c51c8b71056217442b28b66923717cc15286f909de15cc28484af096a12f454d8a8b12062b04293827d154e29940c480291196014c40f88210d8a1a5434d822114722d9c427c2b116e1207e0298d34902b0a94284881f102a21f425d84bf096e1c7447a8a4504fa149c0c48a3f0052046c45e45f389de015c28489170be61be4497884f0b1a16842d1892d123a12ec40a484f89de17cc02b8209107f062c13e80ac902b099c40f862926d117ce27780090df217cc2e585cd0a42080451881b28be7015c48b86f9125e0a9c49584ef0a1200240598dd70a4e147c48f884f1252100417c8305060606240c587810b1a17cc41f93670d861b1434d8221123615941588b668be717cc40a85d503b2244a427c057122e1be449780b308c2147c494884f16e2246c34d91670442481a277c05709de14a40594b81857e17145b1c20503691be629486f889df015c00486f91bae149c28f8b6309de27d4500884f16e20ac42e88b65933e06ac7df839713f1213e2c486a88d5b213c5b844ef96c61be428f85270a1213bc0ac83150ba224444db89c30b12271c354869722ce08843ac44ef932a243c15384ef16ca2d9c1588b710d2a1ab25b8c00926bd2d9e2e88f9496cb06ac18a896496c71be45aec51f075d13be11084ee96b714e45aac3f7072e0fc258ac3d1261d28ee0fc81d894630ac4088484f80ae27d4503869505261adc1dd899e8df3015c05945338a4e02ca18ac2b10775015e2c4884f00ae1484354831489df26543ac890e886f071c0bd8968875f002408843158012047c02b85210222022600482af26bd015e08f884f075e0c5410c8573261e14cc2e88437146226ac4e189111346022402988b109e213bc2d989bb0416015a277c4f10df20ed451d84ef229128ee14784ef23c5159689683b5229102261d7884f1462270c08f8911055a10dc4d1831513561744299930f0aca18942848a3b0d2a022251dc2ad0a122d5c27780850e3a21f4360828f183528c621b83af109e174408f83150a6628c44978a69147601640d684f116ad28c628485650c4a213c08f83af0ba210dc15585890d561ee42dc86c510fa1c745188b15126228f402c8b56962b0aac34c891b00b20212518c75b1fba016448d47b9945a06b43adc1ab16ad13b6004810a886f0ebc42785d1023e0c54299930f055e1d6c14b84ed09de042416182d905b61ee4518892f124a247c49889191212244c58a86f1055615240a481e503563e847ca8f811f7e3f2411884369463) (ReplayFast.packedGroup 6 0x5ec0c090d4871b23e42a28906828f0a04181830b028e1b141c647e5804223d2362c281028e09fc470827b02b223b21e1c63b01610e360d988e2828f2c7c57c867b0d0a1a1c312827f04f609d4140825906060c2c0a3838d12de25b44bf88ad07fa06cc4b282a303de1b144bc8055016218ec4ca83c30b723e047ca82411fb51b1602b840b01ee0e4c1c8833906a6260c2bb854f0972262449a899b0a1621aa1e1c5b1075a172c1e18994871b0e3458f827b06060c2c00e8a3487870a9c28c84110d8a0e4c43d832b0fca0f0a51ac8b503660564458438d828e2be433d86850d0e1624004827f04f609d4140825906060c2c05880ad08aa118c31d8393071a15ac205841106a64fb41d385cb016e03440da80df0e8a03f440180fb0d5e2e8c5c88a350f722fdc50989f9041e28ba3dcc7b913552fde1cb8bf6946b286c500820f14692fde9fa817d1e592e8e4bf899512f226244b88b93872e34a20a3c18f028d2e0e00f88ac90173c0c1ac8f0483bf05f477783591de1051e1a88b1f15f219ec34286870c4a09fc13d827505020964181830b05f602c405684550c762fbc4058b65028e283c4f88a43117a0ff45c98a2901f606cc06884a503bd051e02b80f706a2051c2c481b317462c5e27e86ae828f02b41a88057052e4c6407d81030d2a06cc1ea80d1162e051c2528b82901705344b7896d12fe25cc4ca88ad097a0fe437882a7003e03943a3938725e6202c1b3850f12e2040c4c44bef816211541a883f50ad6127c06a81b303bd2e9e4bf8973068a261a5b2c01d004622f20efc35116ca2e9c4f88cbb03bd2e9e1a88ba703be05645c241df80463bc40be81de96cb0d445b24b1f95f219ec342868704fe09ec13a828106060c2c17d80b1015a1154231863b253e0d445f780a30ad61054207849f0b9603540da8b1f16cb25b44b98b8717062d9258fc3510b9606d45d18c0917ee284450789a1143a2e2c2db8b1e98130d444f8899f13ea32ec50180230b6e3c925fbc3510b12302435780fb17ed30261a880fd17ef026c58b805f1706269c52a8949054607b43788d1897df23bc47088f50146241420a840f120223dc2e585b30b2647f48af8241221d051e0a689f913e20fe425e8a01140e1bc40a389f497470a5c5d189ed12da27bc4f8802317222f540be82411e7d2f561478f0097472e8c4b7897312e2083c5dccbab1e063c141ac8f0a975730741af836122492e8e5d1815913452e8e5d18023174f05644d34ba382b226845c9c20f17233bb40be8f0a971f25a45c6c15913392e2e4b78023141d2e262a7849e970f25bc05e8986970b26bc1a289b497072e0c1a2897f02b226ba5c1c98702b226d258bc4a516ce2d9458b4b6796ce286405c895696cf02ec05e894096cb425c85283611dc12c5e2528b1712e6292458a817b1dc12d7648e8927068a248257cc6850d0e09fc1408031006e104c57c863b16ba118c1c44b5d80ae00dc018841301ee0c0c17d858900120d4c2a5854f0d524d3a58ad073210211cc83b4af98502303a555c8e102d6239a547cbef0a262fa2145c28b0a922a3a553c20900ae131c13e80f70c06062a547c28f08f304b423c86e694bf1bd40fa87ae9497150c2a48aa0948b18ac133867090130b649d747f388ea47ca38ec14302761fcc0a18045063e002403e87ed0e3a1fcc004814300fa1fb412a81bf1012017c29a8045047e25046ec82c9051e04bc3b2888b0dce288a404c045063e20242f98f96901306fc0e485eb22d11fce0a180450b1200242a5854f00ee01f40fe81bf0fe62024429828505b610640d181d90d521e1c3c285e30d66484c41685ed2802458c2fe9165035a16f2429c009022520260228009047e376414281128fe700240a1854f00fa06fc03b81fd0a9601142c487f30d621aa414282db056a068c99187872426214c91b880890a7011418f871c9013153c07480d08fe7153c2a580090e57044c20cc00905b62be20a1c0090e56152c2a781430832076a0a1c72b028617ac4049037202e419424c81c90fe5202639585eb0286071c4ed83e9238245a424c87f38df209543eec23f13991cae0a18353206e071c022831f0be63eda0a1c7f30286076c004854b0a9e10662f181ff03ae0b6c08941438fe6076c2ea932d0b1210641f28a6f0e5610cc53887dd09be11d40a18a452195050e0ed885f02861f8e6c985e28fbb1f7409b885e8fbb456c12a885321791cae1f281bf0a6a011426b854d046e0e8453f87ed12a20b243ee87e30dde4b2c12a872b24261c4c4468a1300da05bc69f8d128833162420c905109ee10ca20cd0170fe6076c2ea84190a9a202412a8fef047e11d450c44198fe6297c5388a97068a11d452584191fdd297e99681db0b12137c8368a458d620c3c0ff85e28fe729140e381c90fe529164ed83e507c61fca518c479259520562c48814925f16246e2491b81d603da42fc7ed0bd5214e11f8a12909f28641a28a0e902b13249b247bf84de02c220cc31f008a36c41aa83e507c6106409b8c11101110661f183e5008a0d0c20c831f00ae32cc404813320ca409c40a80f708220df42f387bf1dad20561c08ed7002236da404c0090fda01f43f9c5eb20c91fb606993b101b11efe0df856e8e3b002403e81bf0be63dca37cd309002a3dca367c589085e152c21846ad891603da2b7c17b0022)))) (q (q (ReplayFast.packedGroup 6 0x133c07b8a010b1a332c2cf8a02999714d44fc88ed13da0c2c17d85ed03ea0fec66380d513fe02f466589cb0bce05ac2ed907c9997017c0ec80730baa24fc2fc82cf1a9e04c2663c00906160bec2a78cab8bc6076403e4a01899e1e26345823b9d460e4210fc4db04f60a0410f878911da14cc01188b5082627c210fc28104fe2d4c2bc84db028e015c004827b043e27e4655835113e208ec20a840f140616ac1d3833d13ea164c78b8f231e5a0cb465d839713f64fc4500423b850209ec13f8b53043e23b465589f1097a27e413a89ed0af20fd426d814704b20c2c17d88b518b607cc99681d900be17545fb808f0d162e4439987350c9a4bd49c380e304761bac5054cab850209ec13f8b53043e09d44f684db06160bec209841127e6316e45a89f90012272c03c816b00ce3b12119c30b05f64cb40ec805f0baa08ca5a9c031082600da3c4c78915b61e241408b5309b52fde30185aa96a72d4c44c8b6496a723d401088a3113310542f14789850209d413f84db17ee051c18582fb03b21e245a986c5041e306c44c889d18b6239c47a85db0042240420a88a298b7008c5b289d5082a176c526489d91f2008c521489998361b140048413082201e460e81cd113a400c44c925c983b239c00e88b2913b07342ed9003113a497260dc18122212d4e140827f09b60c2c17d81d904ea2fdc3c48147001230741aa841308160dec1b98079074e31ec60d886b11a622cc63287ad0bba083c0208b532235306e00e88f91836239a60ec0090b560d4420a840d16ca01e41d388f911ce228c60dc0670f592fde4778b8b003a104c45b4789955605ac011801d13aa104c459421f97ee136c0a3827505020c2c17d821f0f1227ac3a481d897ef051c26c84db02d609d410f8a229017180c2f344d989b23bb23c4ca23172213640b5823f13d61e2429e421f828e136c10f8adf172205f426c40dfa70e037a26cc2211df9087e377814709b609d4140825906160bec2c6874903b2311c40589db142623e416681e702d605347768efd043e1362405c6ef09b6051c02b827505020c0c2ee85d711ce27344f082d1082a167c30388b313aa1b6c25e89e7054e34723a4c6030bc5136e0a3805704fe09ec13a828106160bec4b684db0e92202c345897f183615ac5fb8c1d0b0207644b4899b0bba311e6558f0e983709fc3a4814710161a2c26d828111c209ec4b6827512de015c12c830b01ee311c2cf8c1b131a25fc470896f0a9e266c2f180d1126a175c05c909120fa090458f4c478a6a23844b7803712e6311c25e854f01ca266c49a8c610e8a0b4405c8d0b0eba017c098480b89b609ec13f896d028e09d414084c5099e00dc62347498d02015c62d828104fe202c01b841301ee25fc33f827b12da238413a896f028e16240048667092e126c2a7854b071224d41d58989017233141cb874912f1331685b82212111202e62d867f09b609ec13f896d028e0c2c051899b15be25fc20a840f082626342f1833d06a225cc2eb880b195708847a24c5b84fe25fc340867f09b609ec4b6814700ae002413a828106160bec0188adf0162311c62d8c610a9e03dc2068411074e25e419e835112e611944058425044226241cb8f3298c322b4018897f11c225bc00480d1126a01dc05c80651d85311e47080d5170e310676e82211dd1136e13f828104f625b413a814706060c2c17d8ba309b6310433f8c470826104462dc98d115a25fc004899b0bc6175c0ec896900f2019c6fd4c4791c225fc2b5814d12de16241a88973097a007c4568415081e26344bc833d0dea2eac1078971052e1a5431989890212140c33380d10941310613f828111c2136c4bf8ba304f625b413a896f028e0c2c17d868b183a07644b4899b0bba31042d58973082a2e0a620c96912fe0024209840b06e622b403c83a700ce3194800824120c930765fb856b26e6180c2f384a70f131e249964bf791c2306c4b744db84f609fc4b6828111c209d44b7814717ee136c60dc0d5130e2e1c58f8655133530461208c0fa10e11cc84544db9746051c5fb868b04fe0a0413a897f00ae03dc29a88e112de0c2c17d854f0a96034449a899b131202e416784db12e6167c4c685e30bae43148488c09848241f226dc6ef126a25fc00d814d00120d5425e801f07f216ac456838f00be01f409881d90ec61d743b285d50fd61ed44458b7309b60fc25fbc28104ea09fc5d1805701ee14d400d88e112de002418582fb0c9a19fc5f784970a9e0e444cd893512e60b4405c801f115a028402f807d026207643b285d511164b2a5f7c5890ccd2e8e13d890a963f425411090c895f322b4538c01f12e528d64bc898d115a25942e780550b6e3aea3a5c15903662682342c243047e3bfa29ec53d1dc915561c68b0f0a7b05f476d438d82f6060483c414784fe051c1c6897f0a8a266a1c6c14704f60e344fc854514150e36140827504f61a1457c8147071a1a1c02b853501ee28d429e85450aa914f65c88a13041e28bc056810301f629c429e89508aab09fc0a3868700ae14d407b825905020e3451a85570aaa0c0c1858b1f0826234c0f980e50e9606cc38c808f00be019c9968b8e963f051c13a827f0d0a19ec34380570a6a03dc12c828104f62be41c68303061602c42318bee946b008c00e886b0a8a234c2098a5890d7290c20988c28d8b) (q (ReplayFast.packedGroup 6 0x134426685790ae24c5c1ea4e4584be02f4070473983de147439c4e3f85b60f7a432c2af10c938de78e8f1502da3c6271ac2f9060a075a718c04124e11a1e343845b2639301e11080150356301a712c1fb26560622710c1c92785386e137825105f208b2414c207013518c633586311052167270ac35106a60db424c80f68497037c12586629c2702c41378dfa9c23081c04f4e0d84824cc2703c385006537ee71a80b09beb05f4120935b0fad37ce1df81b11c4137be1d992469bcf043466381109bb3041c9ec4dd7860a0c2c1164dd581ce02bc058811d01f208b413780d086c70ecc1b1433386c206041994dd182fa1f5a6e7c22123e137266e490b9092646926e4c491092a42826e2c4551de932f602a8cbc9b73131c0574db5812a01da68ec5411a3930e62a08c389b6703240a24dad841209c40434757858202ca39cc73900a21d5a6d5c6f105924e9a124c25d02d609226d4c02b25b136961fc82ea85d3053428b82e89b3b152403585dd241d366e13e81889b170fec9cc43f387f6176c6a292c107e5273e00f825f097a038a45cc06b00ca273c9de88b89b1311349874d858b9634142e74cb5999e353c65a4d83898603da6bec2d907bd35be15a808697b332d45ec8b068ddb186c3764d3d855a34f26b5c54507f2204a6b4c14b0a3a4f8c4104c438412168c6214d67896a0cb499f4d5d8b3e1f826acc37f262d34fe31d86929a6b07dc2c792c689cb1a542724d2d8a7648e2694c68301ed139640184e49a3f0b240974d1d8c9e1b9a684c63b0d1d291605c825f01c512de25b8a448eff151c3bf4ce58502134c96b4cc785ba051265fc40b01ed1176207845c9883134c140868e9873195437342eb8a7e0baa601c543017e33425e8c6f50596175c34c854526fd2c1e2048b06963b06b40d58fb08ba70eb42dc832d0ba60cec7d048718c3e300a412d3551ff51f96157874b85b6021a34fc4df24b11a06927928110e20854946862d0d3d14ce34d81a089b706044128cbe88e30c745e89390843f1da40d141538caa277a0a3c1470cfe136458e8eda828f23bc4f68b67188105065b287e51145037e26d805704ea0a0410f8533028211c406f8b91028e03dc34084c50d0a035429e41478a66050426d80df172211c410f814704f609d4140856917461e2429e8351047e136477888ed197602e42a7893e81bf11c40a08533043e136c0a3805704fe09ec13a828106060c2c0188037099e4f2c07b864d0a6a1d2c2f686130baa17ac996807300be06cc61c80df11f229fc4d789510dde0a8c0f68d1881bf096406f8cc7029a02e40a94cc7920e238c46d86ef05a21bac15181ed02924bda06fc05f00ae03dc29a825919ca053406f815392c624dc37782d102a5037e167813101be1d8261cc8ed13f2282c49f82d10dd602e4905474b86161d2c04f4c0d8346224c90d4a01929605f4900822122c1252e88d822121b111c613a827b09b60c0c18584708e971624663866682a71bac15181ed25ed050610f827f05020c2c0a981410b3e00dc051467f94023034775414184ea09ec13f84db02820c0c18582fb0bc619fa344c1f503da26ea33fc1d908e205ac4a589ca88e31d2c4f641418b1a14cc26d814704fe09ec13a828104b20c2c17d814113da284c26c80370b3e28740fa83fb030611c442085f91a8a17540ec89cc8283054c10f80570d1203dc33f8533028e09fc13d827505020c2c0a080370706167c61c8cc7013d332e4ed8a730bb229fa62dcc65041e046261cc05701ee316c27b8c3891cb00244724c3980ae30e262dc0570b12316a655c06b0f59316e2198c38974703442a780d48283028477686851db605040684153843e015c34480f70cfe14cc26d8147001209fc13d8275050200c40a98eed09b227b462d8685265a4a9476d4153843e015c34480f70012054c555c13b00ed280634282471e21054e26d8275265a054c13a84db265a2274140827f006214cc0a3827b06060c2c50089ed139a019c76a82211d8d280662d816b129706cc5c7489d942605ac4ed4533843e136c0a3805704fe09d4140801b174603dc44e853311de23e4451802111ea1e242cf890114024cb4555894a9403002418582fb27e601e24a5d32d0bce30742ed8067200114ce10f8057174603dc44e85330036136c0a38275050200745b288b711861e2433f859f1192252c2a78cc70bc6234c06888a9265a175c05c8c1d02d641f24a5c01d116e035446380bd163e1954469489d8616087c00d80a1113a04ec2f6800906160bec655489d8ad20c2c10f801b0142017c26d8147001209fc13a828119961a2c500864d113a33940118b8b149a184c2f585d514b201cc16886eb19aa252a672c05f061623bc48086130baa241c09d82d10dd6236c66ac88b0eca333a665c30b043e006c050853309b60024140830305f6332c480813b00fa07642fe81b502b2238a665c67f0616087c00d80a10a66136c0a3827f04ea0a040a680231996167c5c58cd5017a02e4524854f1291335652c82d10dde0d4429a85890012335403e89d50a9e05042a6816b149210cc58a4cd580be015c004825906060c2c17d81d900e617f44a586db036a04c452a89a70eba0a9c0f687ae9997287466380d5153202f458f8655157914ce00d821f09b6051c02b827b04ea0a0418588ed0a66008c45a89f10142) (ReplayFast.packedGroup 6 0x1b1c97785cd167e3c44206832706462a9256cc30f0d550e26267838895ab13f47884ad388ee091c50c482f905e2b64569806b15a92d065ba8b7f16be2da45b682d11b390cce77590c3213a004c1994b3f9e2218642c5805725de1b1c2e6840d0c862cec3554b3da21a050c8e74b3b89fa040c07b84d3015d2ce685690b907ca3fba59bcb9d17362e7c29f83f90de235a2598c4fd01ed2cae28b851516f128ae0f884050bf527f601189f79e2e05f477749d789ee03da4d9c3e3246a4bea4d4c2211b9a496a19acca925060cd24c2c61f086525f68388977802e3da2391c56b18c51b469f392151c411b2636386c907b119ee0208d008c6f0fac9f781cf0ef233f42ef43378652503a08ac7232466017419b811519fd171644387ff08fd148e04f8032889f0a4c35542758c7a242c005c00b056a09d4191863d06520c941c48637135a113c29185c5006a02c43458ce5093602cc07d80d9049a0a5a2e2c00b056a148c2e2869105f60a5a2e2c20b27ba113c2b3800b056a148c36b867b0da2161e16d85ea8a47148c36388548a4709d419183291365113e13a832301ee14c419489ad050318f4059400b84ea002c59a82810a4603da140c9d7166a18dc13a832506460e242c3803504160a049ee86d1165e113a2c3cb3513ae189413a832706461a3419489ad0b8a18dc4bb8587063226a4227822f13fa14d41918587063225f421489f71e3d25f6191832503020d7c4c2897d1c5238ac1ff49fd9e2e45ec008804525561e6c6cc918d13ef13f4358428184ea0c8c1948b35135a18f414080b093af09d41918329166a26ce4d6863d0afe02c24d6c63b0a521192346c52d1661171631b897704ea18f434682050b8a4c7a346c68d135a05644fe832d13ed26b64d9832d13591a364c2832d12f9148e29185310221113e13a8b350c7a1a3422780f68d1b275c345868d016127ce0c081de93af161c00586670a9e2caa4d4c323064a2ee24bbc275064a0c8c59a8389145625dc10281ff1352064c4eb497784ea18f44f9863712ee4c7c2e28159135118de1048636966b18f44854b2f85be17aa593c6ef267909d613a863d857618f213ac27501be015c2c4890b0d2234fc07b80b1164e153c33380c905c2093a593c0df12161a4469f80b30d262c9c02b80f701be1a441608b2f0d252cc62e183d2965f162400488550bd6180456b86d10cce0b6c595c54b02252ca6377814907fd2c9e02b80f701660b0432689291702162400486130c1a0bf40ff86c7052e044c2a58667049e02dc5928b0d133625fc49a8af912d12c9650589f9127e2be44e54b0d971e056449b89c7135e2be61698d9c951f036c57c8c60925308240c546d1a63e1b44043485598c61832352ceb902fa3ab2351c6ef26fd1a3631d8dd28d17134c14086908c6f09fc0c543ff87fe144c6b3456382f63b222aec51f18363bea28fc17b02fa3cea13ac51f25ce09d228fc2751a96162c30b857f0a3e0c0c1608b0d0d25147e2bf8d4b0dae14a429880b486cb06b47df427584ea1a3431b858a84eb0c2c1818259050209ec13f8275263e184c2e185c50baa162c31b93cb0d1615c425584c509961b5c352833b0d2a188435189290aba158c28f8c8b1786323c6498c9d190a325464c829d058a07b41ff850d065a14dc20d8e3906c9147e0ac8bed17fe2fcc5f18bfb07fe0cb428f4563829a2d040ac8b288abb2cac547855d0ac6215432a8d0d1d3d21560a681591649158e15185410dde158c0f688550b76329c6518ca507fe0cb498045bb8dde0b2c2dd93da8ac7158c374888b164e2cbc286851317e12cbe5f5850b17cd2c9e37788131ad60ffc5f2456385960b445e2455d8a821bbc59786e9111615745938bc1177e14341ff88128abb05342ae8563166a2cec59e832d18452c9e0f68541165e1ba444686ef1bbe0a7459b8023164d2cbe16582d118fd2c9e2a086ef0dd2221c44693871bbe038c14e80bd18fd2a3e3778a8f03da056464b8c91167e322429d850d07fe0534165829d06c92a3e3778bc917d22a3c5938bf505a20ffc0a68d2c96572cac646815917b92cae3778541165632046438bbd16720b4414e81ed029a4dfa595c15917a62f1c5ed8c2517bd24a64948c29183e316462a8c45185e30dc627820f08360cb48944929925230846188c13186630ac6128c3492531bbc5958b3118962eec61e8c51182e0534011851307fe14ec704892896571bbc2a08c1507fe2cbc1ff86ef065a144c6118b2b184e05349804c238a821bbc16886551c924cf260acc3b187e308c6168c15184b106c32a820f22b52cbe6128b2f189a0b4432a814d0a1a4cf231ec27b0c7a08b285bc2d70dcd41e618484f9144941b626184c525bd41462b58579094140be01f92589fe3103407b4fc187a20f3c07b4be18b1a19ac0be868b031a2f827a2c3c501ed3cf61ac89729e67186493c4f118c3249ea20ec41d15fd114622893d09e0b012427f4f038916113407b455f8abe439a780c61b15fd3bf6987931708160f6277cc41300ed3ba62c283eb26213b7607380d09d0313dc4384e77899a03da735c40f277504162f181050bd5216e5e580c70e871d0c42d4e5d8fca0b8c0854e5580021e2e147878a9ca30e3c0508e4d881e173a35dc3e500861aec987406d8f964904431404f809e01b235cc29b041e1ae43d482909c97))) (q (ReplayFast.packedGroup 6 0xc5498580df0d2a0af451e89310582021c10081fb0aa7271c2a1c19313d50af652585890cce037c12780b70c9a015c16b90b71112222c3d087650262017c99b82ef0582021c6d693d903c6081c543818d0b1a19dc36d85b10bea23240328a7280e34c2c18a863d01be1624333864d00121a544a3895712c624244a8893f0596150416086e7010e4bd40388935040207ec49b8193127901c60f186ef05964f6c0a78071057a22a4105895a87131624333930b01be093c18a86a707121a5432680b70b8a15042a98353001211e44a3829f05961b9c44292c927b2094c28d8517129a1ecc4a943898c9a0c5435385890cce4c2c06f824f016e1a542a980d309a60d4c5508963147a29fc2a182c9053e0e242ad8cd087131a9c51e82c9053e1624333930b01be093c05b8aa10a8604b43af87630f424bf41c48a6d0a3633421c4d30b01be16242058557010e078c2fd8625201218ec1c48a930656145c22245fb81be015c34986db0b1a167c2d885fb1579155e36690788aa7154c5508963147a29fc52c854305920d14257812d08fe1ffc3b045538aa617142ab84791291171623c89568aaf00242578479128e254416583450b8a1b9a18ad30b01be1624333864d0d2a1aac35482d9049e02dc06984d3062a1ff408189250aa6155c35b8a55153e258453c84af068a171485b45579212249c2a98b5d123a42dc25785c48aa7154c2ab46b78ffa1624354930b0cce037c35582d9049e034c26983150c9a1a5428e89250d6e155e2ab85410a8a29f452446b7a616162435586a90cce0b6406f824f01a6134c18a89250a3a052c3fe86ef016e193434a847912ae254435b8948924b13f418447fd8b121aa4985866701be1aac16c824f01a6134c18a80b70c9a2a844b18acd0a8605243fe46b7895e0d141fc86b68ffb1bc402b8a7f09fa040c18480f7126229641fa851d095e0d1435bc7fd0f690c562c486672616037c35582d9049e02dc354864d0d2a0c540818ae3124a11e44e389310d6e2b32571c94d14da11e652582d708f12ade2c48ad88b7316dc2dc8ab695ab26344dd815914052a1e6658a85a7d217742ed8abc94fb29bc4a88a7f095e2f324f4c969171a272a495d05b1ec20efc811407f80fe104c435894914b22be44ea4925926e258435b8908921b119405944b5896a12bc54148cf83da1a8a43dc3bf035a1a9439cc0211161186653489ab0e72247a17ac6f50de62aca13dc27b05d706040bd90e484f7077c78b424985b61aaa041c6190d8e190c799827b167e2dfc30c890d0b161b1c2e586190c860924341890d25462b8c7998b3f25da0bd42c682b704f616c4312800915aa16ac20580f70a6a2c5c04184f5174201e453e82eb14f22adc4678a2113ce019c43cc16b0bb64002175c695124a21ec3d082eb11861f3453942eb8d2a249443d87a110f24e1c4f482eb03ea17ea175c92b15322324543814b07fa0baa4f4c0a5061e03ec0f185fb12022a644ad82690e9917ee1fd85fa924b34ec4f48d3d150a040c4924ae38c32015c2c542f584920bd456ac6c70b9616ac2bb8f1085eb09242c6890d0c321b1c2d886250d2a162c4bf8987132a260c4c683fb0a7e0bac4f482f510f61e842fd4abb868a0fca552c149029e2b8a53ec6ab122b0b64128408385b6020a124c6c70b963ccc30c864304f6092434893c5263224520c8c20103212666762817d1d9d24560c789988f4b050429e42499e661864363864304f62cfc2e586790f4a092415b8087052a1aaa3d2c3c7079a03dc27c8f108493186436386430cf2172c12483d1079e2b5407b465d9d8a3bec1f58ef08493186436382490d550bae256891484932cfc0fc85e50406080430c86c70c8619e432685cb121a3ccc2d8862504920bac091858b00ae0f5477a856b08160d4453e865d094202dc06880a50f4929f6091800900ea2a644ef8a4914de231c4c385db0b262486031905685d7243430c858b0d8e16c43128f1116da040c17544f18246119c5b380bf11dd092659f86190d8e190c101820103f2078c33c890d0c9a172c2d886250d2a3c445b684f109fa040c07b830907ea09246b0858b016e0bac3d2c2ef0eb229e45668af913cd0bbe498891315f22482175c9610eb22422124c249095a0bbc55287a514fa0b4461c888511124d9c3f589e917522e545d78aef00ce17741754aa5895a05242a180bf122a32c45e78cb718ce330c57d8cc9068a177403185931b150bbe25682ef14fa05242a18915196e319c57c8cc894fb2cdc5a842ef85de1e941688c390a8212b4442888726ce1ffc23f89e917520d145d749e98a2a1af23d2cbb70eb22d82177c4ad0292150c1678915025a2d043ae851718060bbc3da424993d2150c53e80bf059e04b43b087650f4a222c61c8bf3049231d253ecb6b0eb232e24f4cb590eb22ec248ac6f10a2a24524ccc5710af20f52499c54924161b92491c54907fd24563db93670d7924367998b3f0c321b1c321827b16fe172c4868323064e2a94788490d8d8e18643218f3304f62cfc5bf85cb0b6218942bc840f08161aac7888b6d0bc60a5408192ed010602bc2d5803519ca1a444cc8759016e1934499890d122a2be44914999957629f44f489990bb615725bfc6c70c322de61028ad896eb34a43094b6d8d8e186435581091e212da60ff920c96bf14842a580f6967f) (q (ReplayFast.packedGroup 6 0x13f42c2847d1cf23f0a14ac071034e16243588267052a10bc1458085096612d452585890d62135c02292ab0f36085c1648213053620c43c6877d0d561acc0a48695043608841d884b7010606dc7ed8353035646f44e38acf08f112de0a48ea11fc206ac9e18e6103824b849fd43b1808a06b49398d010b8216f490c81c107624b1a25ac0710b12069c35884d70d561acc7c38c072242020c88c886d07724ffc41844b389fa11f600a801900223b047d3930f262e0e0418442958b1210bc14591cf052a00547e64295808a16242178db706a646ba145c321063e473a133c5891d35069e04281a7052a099c5118a19141a0a2c2788009014e042a133c589052a1ac426b86ab034e10d404280710d2a095405b80d304e613341288d090586292c23c812d15422b243b084b1260a1ffc133847c852b01c414a8445888a036214ac1a7010a292c0a480710d2a09545118a190dde0b5c85b888b111a1d9411884f1015227b414a8cce877b029c086429580be086c10e82951bbe078c0e181d713990c5610d821d0d4508c612a84791445069e0428071045e0b3c06c81a7154202fc8408231077a0a145508435149604b46ed875f0ec242f49b393050966189425a863b062a2b2225ac5890d2a1aa45668103199a24c2259c58921922c7c67989a909ae391a1dec009147a083c6aa8a0a834f292c34a90b7110a4b240d38478862b12c433841a7886a02e405f823f11fe02a44ff8221043a448422a8463014e48f487689271cb6146c129408580e21a544ab8963096a09544a082d11872221c9c3808511b612cc722408580e2258c0428953096a12dc2ab89570d2a09544a082d11872223432a86ef015224fc0d3823f062a0d4c87d41a784aa250412d8ddd210208746ef81c1034e05dc49e8937126a09f471f431592ae09544a0865508ea0ef411084550629155e4ab82551282195484a8353228211d46ed83bc896f255c34a896300e212d412a894105a230e44468655010a254c377858900121aac4a384b716ce236c054893f0536096c1078e2321ba377c0f181a702ee24dc49a8b811b3600a44ad81f7115112de004894704aa250484a820f1aaa24fa25ac08512a6258c4ab854100e216240048695016e1fb406c80d3127a08bc13984cd05aa245435586b1128e342426b895d0c9e12c468e8887260a1ffc23e826721ba07240c99169126e0a7e5c085e484cf4a343fb879d0426099c1108670810b258c4ab80710b1210d4217829f010a1ac44ac841b077a0954222d26912290ef64ab80d9128219548ad832ba21a08fc85e429f92c6255c03885890d2a1aac4b0829f01be245406c894105a2195461c8885110e4d9c9c3832b0c4a18b4713893e865724544a08961095a10d42c483150c92333448480a51c8a236a14fc961086a255c2c4864312ba189c327829f062a202406c4315a2d6448412a90c9047e250214fc0d311b609545b390c8810b255c25689630dde150403880090d2a1a9c4a382cb062a25743278d1d110a221c44592c925fa4c149c384b7127e021406988db04aa2d9c13680e0810b0aec02b8279014a08b448486250d8e052c14f85171026021422283f5077a0cac1ee894c862b258c00486a7128e255c03880df096a195418a8940896b18f449f80090d4e251c2c48435085e255c03884b501b22504107909522b62d9c23a88db22821a2c6dd8ce4896b0024353894701be01c418ac25504a21fb406982f905fa24f462086c7036a0b4e0c98936857b12d4524407f921603da038d30b062a18f406f85890cce193402b80090d2a0d4c03886b10aa20eac15a82d9049e02dc06984d301ee0af42f5807d00fe2c940a48a4b08f229fc4f58c6505a601ac096875d0ab6266c2ab8b811619155e13189eb05a608742ab455b8bd60b6404381e31afa36b44e38a870546370c2ad407f801201f42f582d9049e02dc04383ab06a625644ab896312a224fc29b893d00fe319416a89351afa36b4103893712b622a4151814f0436156215ec0090fb22b5c03b81058bc6076a03fc95112c60fd40f180090bd601f449e82d50bba1b9c44487190f4201fc4548067011e03160bd900080ff082c03f879912b501c698583150c7a1624333864d00121a54353807105860bf416f85eb00fa03144a3895712c6254449f893d0a821b9c2ee88890f42041449a81e70b7637040e38dfe820b037c0c5858d0b4235144ad40c581be292c08281890316006c2c685a50b422a1c2e290b7110e222444587d30f421d9406289db148629cc2028d46818b0af44ef89d5095e0fe406242bd857a351451b45c594962a8453f89eb14b22af40358aba820b292c0a485eb0c7a04144508a3d14fe282c4cd89eb03ce01ac2e293db0eba347a2e2cdaf1b8605640cc9218820b052437790b711164bd43b28105071201ac2ee82bd2002404c4f78971043a05dc2adc21b0f5d0e264e589690b8a07d40f689e11702267215ec06b1a3d041651789f912fe276c0f393da80e30c54353930b0c7a037c2c486670c9a1a5412780b7071201c40a48a4b057a156c37782d7216e222c97a87650262017c08281db05de2c94160808703c6171457c8a2f27b625fa2e2c9d127b625a22adca3d141624c44cd82c905360b04131855717022b5c2a9455794fe05242f18abd14be1d74098805f00d6076c4f542bd80e2) (ReplayFast.packedGroup 6 0x4bc4b7875d27b50d36256888511164bf43b2812d08ee36c4221432b8012076c195802b00ed0cae0048a0f07fe28449578077005216aa12bc0df12161a3a11ac255139a064c4d08b81143a07ac2ec83148233069c0428a4b00e2162434a80b70fda03640698273122a094435582c305f20bf411a86c7036a095c3458317023218f419589ee82330c5c0a48219065627444d181e5054604645b986a31116098c3b28971193e062401488ba82330464517432b8dde16340a4812d0ec61d743b287190f42222c374832b071226740c48b330052168400d89d51166278451581ef080e06bc048432b832617744d743178aa628f212bc32b04ae193c2a18a3c84af28e40c989e2846b01c406c80d304e6094417e82c3122a1fb405b81a7010a292c0a48c411c360f4c9ec818904ae1bbc3278a3913c608d44c84257829228f44f58ac913361bcc11ac1e7279a4f6a026c1a7010a292c0a480710d2a013411a847304ae1fb406c80d3045e09cc48a825105f20bf418b834d1c36376c9ec835687a7282c3278a0486af434c0c48f0906ae05ec4cd43578c9e28e44f18991140a07240e085ba869b01c404281491496069c026823504ae1fb406980d9045e09cc48a825105f20bf418b85890d5611cc36381b5065606b437691548657271c32789be862f16243558473063a1a542698c410c7a3424363842f22aa06d486981ad138e268c4ce899f039207042dd8afc84af11cc23d858904aa422c189842f057a132c06f86ed0d1d08d602681a7010a01c412b835304690c4e327865314450af65648655143d08d612a8589210e08d423b84f1144644e4327842f143e02a434591171881095e02681a700e216243f680d901a609cc48a82510d560be417e835304ae27ac32789e318821b1c89e81b5053f06b44ce4257a19e07242f5913e809b069c0388589009a095c3f680d901a6277c13989150d5628cc1a990cf032607244da829f227d095e12a8a1906a608d68438247219d01360428aa1034e01c40268bfd046a095c3f680d901a6277c139891504a228cc17c82fd032606cc4da425795420b5c3778a4b0292015c2c4869504aa28643288a9b01be1a443478625062623fc96b83171506095c4ff8b47014a1aa454f8b2b124e13e466680f710fa0fd41c282bd1025095e04186250b12086412d86490d96095c11392f32636078c0da89b503de07b44638029130d095e1518256862f189431d863f014e2a7c4ff892704b60a9c31c8ccc86272a843288a9b0b1202e4189863b1a5d0c4e041908f035a095e0db89b4846b095c12a8a190ca22a6c26584d3099e2a0c47f8a49262e02e4842831706b2424c341908c809b2a840d3808500e2013411a825781d6034a11ac4ab05ae1bbc0a4858904aa28643288a9b0996134c267842f150623fc524931701724214844908b065a10e41ab80451aee1dfc580404d834e01c402682350fda095450c82670082095a133d39f1fe5095e34a80851542013411a81db0baa2dcc445876505ae292c0968071046a1fb412a8a19034e091c13380151ee908d60268aa1034e021452580710d2a277c11a82d71fe607245b9888b0eca04c405b824704ad08d604289df00d629ba026c23500be021455082d7034e292c03885890d2a333c3af87630eca1ea438c888b0dd2175415287ed04aa28643288a9b009a076416d8249146618f4148829b13fd01360fe81f903fe231c4da8a99009a1ec2152c00900f908d611a800900fa099e0428aa105ae1bbc44d81a71496052403885890d2a06fc3f682551432194454d80df0d1e189413385b10d8e020c78886ab153e092431f810313fe249c12d82a51a7a21cc43f92f51bbe1ba40f185d503b1099e13390d702da4342133c2470e0a423c9108d00846b226c11a9228848b09dc713423580ae01c40d3823501ee2a84042800900fa01dc2a887ed03fa0c4c12a8a190ca22a6c06f868f0d22099c1228da91aba23fc2f18a990172175c848424580ae09140c783d284cf1624363857b04920762122ca49067a29741979085219a2b4c89442359542002477c8a4914de01dc2078415067a29742f18a99065e175c8974231802a3e5a0d3c071034e0214133823101b2425405f8a4b0d2a2a8485b83532282222c3b28885100a333c6ed915b046a2a0c259914f07ca0d3211ac231034e01c406c909516ce021413380bf11fe292c34a8aa1216e222c3b28ccf00be43740e389df265a08d40ed85d5048a052400480a9014e27fc0858927054a0c3c0f186a284cf069c038823101b2425450c8ddb22b611d41a99140846301c40d380850d2a0954069827304a20b0c48a80b71496002423c812d021628f43af80a50f52282c14d8290834f021403881a704ce0cac22282850b1210bc525869504aa08c45118a19216e222c3b28ccf08fa11d41a98e9721f511f674b910c86570214525869500e2069c1338285045e036423e80bf154242dc4458765047e1624217832b059e052466784b5002a3e1a25ac04106421c24690924f039a070c18a821489671a541ca8505152e142c273447d8b1210bc1958695052a11e42828aa11526106c55743b18e3a42e2133c0710b120214133822f01b21ac4004810b0a0a0ec451980bf05290ec61078295017202fc47f80a513fd0a5637c90b884cf099c0388295034e1624358842f0516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c23b8177133622b44c6898712fe25e42a081f70c9e175c37191c123ca22241f283f082ef2d4c23b85a90b12197c0bb8abd15322324480864f03e60074254817d1dfd05de5a9813108ee178c1aa85a90b12197c0fa859110fa12a4483817708f623e2254c01d095121f646988c710d6193c23dc5d7240511de2f185a915922acc4658903132229d400e85d70a3d04c65a9887d026208ce1198ab30b262942119c5910b2a2932098cb5310fa05042d485890cbe3cfc098817791fe241c327890282633bdc0bb83531e46162432f8f3f161e0fd402684a915662a6c4658a1f08f60b8412884770466071c09844a99e7e12a4469864f118d12a677b8f3f161e0fd4026887f15322864170825504a202dc11984a9038e277a43fc3531e4611cc6ed8f3490fb16a42c4865f13362644456898711c20ebc4b9864f003e3cfa436c1410a3e20341f18ef102fa3c8a406cf2d02fa3bca28fc51f1df51cd6004807888ef09a40f9808f09521cd454d938708ee038a35ec8ff11ea1af44714633932222b44708979131212fc31948098816063c1eb436980120da23ffcb85134d1ec64c685b712c9049e2e78009074e086405784350c821ec42d987bf1fa23e047d081271f611efe2dc87bf12211ff681f9021076a3d7a3edc7db016516e63fe80510b711ff64538055123d1fe645b820f117518ce0a786328e2329cc50e8a371406083c63246f5931a25bc4b8896d0dea1c423edc0df0af2015c31d8d3f135a1b6c1bd83cf082d1f4e1ad817b21e51abe2c486ae8b731efc45f45b38b7216ca3e4cf8102f63aea3dfcb2d00b222c2282c2ad0a091e660db879914f11ec62e581b7117e298452d8a69123e33ec2da8b2d163a1ea61b283e31fad186630c88be8f3f081c01481888f3724445ae8b1c8f332a7c4e186bd14a91be606f85ab121e265434982ad0c4a1412125c5890495182e004841500f21034208833d074e0d4c2c482050c12082430586c309621e5c3cc89a71482290c37c89d48f33008413d81df0d4a15747918f391dee3cb40d883bf15a11e5e4c3896512fe1af44b9477f83fe07623afc0550b6e356a3a6c0e90f7e0352357c0fd01f61aba3a3c27d006606322d9c9bb0b66270a37cc05500ce1bbe0d68f5e8bf700241d385fb134e26bc4ce8b8500ce40dc818816d205517ee2c48b1d0bf629041a28a5a8bf701540d685fa8d87231c45888c3117a1af61a28b1c8d7302f41c646b78f9219d21b3c8b7116a22ec14d83668ce328445308a2d0ce227d21b3c2c506ce083c72b879e8ce31bd431cc2c50d7117ee7ed84731f91171622285e687e31c643f587a1011a0fc41dc8d368b7b08e468d45bb96aa1434406455b801201e420a85e68aaf00240e9809700f1154e2a190fb2226165495e4543847e05f48b1453da28211d48ad4505999a14744e944fd83f60762278c5190dea16cc9f186c287130e247f244e589ca24f403388a889cf102c1d344e580d6019445944b7a0fa05ec77344b5951e2382259c0df0b4224a2258c415082200d2256c96f017e24d223ed081038e3fba23cc0210d4911de25884af14a111160fe81d688871624269866311e64b3421c84cd262e110c856909d088a03cc230867f08db05ec235c35b12e5111650783451425110e2669317088645d499d91408887133498b858911e60c7423a915b230e110600c926488732c5421c90fb08ea443221cc47708f643c2211c241048e303a1ffc71d20890e3658a8c1105290e260e48fec86af132c1a6c6831bf50cae03b81d684af0e3429e423589e22d9c46d42158b5a10442d44211830205ec7fe41a78012076c0ec81fd00ed04660d381191fe5069e0e381cd21b1065e02f81cd03b6277a08cc1c9202502162c482b91aca08b2038c0a5014e1922026c58900e2069c02681191542021412a8a190482090c3288a9b01be065c4ff863d0d561aa41428e2709ae18fc2179077084608520cbc2551432090c120889b0b12083c519822120fe1bb483b81970d52135c656419780121acc35386c720f605b40d690751b1a4ca2042c08502322a8416b8a4b00e2162434a80b70fda036406989df04e624543558a33032604b44da87651702222c54c85d90dd104c64f5864f13c5046602681a7010a292c038811904aa0c4c15e8197046a1954108821904ae189409886a70c76286c50b84ad0836142c27287f9088104c612a8313057a08d432a82110432095c31282851496162434a86a90c9228841a984cb06561894376813086571d7c9b38ccd02062462098c43509ae195416b82550d2a04c49b38ced065611b423590a2826309546668919014e13c458a87db02610cae32a86ef02921d1c19587b70a3a246405388ef04ca1d32195c05707ea2cc2108c6550dde0a1418982bd01be292c0a480570b121a544f682111c4e18f431f87970c4a1aa45108a1724421454256832b0f6e0fd459d432b8a2a4d9c5be86bc846b095418982bd01be1624511824104860cac5058e270c7e10bc11a432b844241fc376823586a62c520cbc1a700e2046412a8313057a01342c486ab0c7a065c5118a3d041e282a0cbc1a700e2046412a8313057a1624355863d01be01340428a4b02921a5437782d70caa225c50689ed046a34144d0819704ae1894363863b142e242c34880b119ca0d3437485d503b60cac02f81e303f6) (ReplayFast.packedGroup 6 0x1b144b942298452013418986c7158d0c4e18987351bb608a406f830b05f604c402680570b1200242ec826f0cc621fc26480ab01ee119409d83390bc20d4c0f981d7071a17ac18582fb03ae0c0c0d987cf1cf616e47608fdf1f0e072460e487f809a13f405745d986261cd406f8131009a015c14185d9266603da28fc1c712d10c4e06f822906260354137887f02620134185873502660bec0eb85ad0a3e17ac309451f8616342c17d81d701be16b401b88850282179c543851e910b16b401b88e112da25cc1d788ad003e2b7a43fc5890d8e1912189c0df0e6a16b401b822906160bec098804d0b122b1c32f84fd0d8e09540f9887f03ae342c2f5888506262a1c0a0851e90ff037c2c4865f04aa07cc2d6830b05f621fc03981d90bc622165c085c30b723dcc7ea8f971fc235347c3487f81be16b401b830b001217ac03c93dd06261e5e543855c8e6b013413b889a871b03541c642298e6a08a21c6c8e112de261c5c3838c8b6b240447185b5120908a611486c384de02b2307c5890a9a1ac2305c99f122e25b45018a07116a01442da87c88bb3162409b865f04a908a697180df0606013402b8283158e08a436d44a98bb2480a23dc9ff13da0af6211843882630134098840d082a104425482bd08f60c0c06f8b6309fa16e4971803306a608543cb85fb82821a9223dc131082a104415e80330b4212a4206833d00120e9c1a9804d031211ec2fd8b810d96021c35e84fd0f2e0b8c5b285b90f9217ac75a8eb11d663ab475e81ad07662b422fdc1310b422ada23dc2bd0952162423d86ab0d52389c08180ac88f7015c36d937903e90af609885a109521034208833d082a0d4c2bc856b009a015c2c48009110a0af443f8b810db60be416086c30b7211ec30181d900f236cc3338ddb0d1e11942fd81f314922974541832d1f4d11ee20883530b1224a42bf84b10f2e197c23d81f31faa060476042bd910a04c42d0858915b2221409885a10952013436584fd0579168630281ff0c150af6206841516c616e400485ed06a6162404382e105c6199c2f580790c1e229c0ba85a103e60af47c38fb70c6e3d92453c215114318f431d80b2910b12a40988411082a10341a9804d0b120c2c18180df04e609f40da865f03e608543cb84fd0b723e1c0be8fd4895304c400484150ad6013430485ff0952221417d81d900f203a40a248858262181c0268ac709521b3430485791252021c258813525ad12a60268131082a17fc56386cd0d8e18242b58009095208b417d826f03b2035403c8144895304c4208840d067a15e402680570d8e376c27e890c8263013409880df0952104c43f863d110a16ac3cf889b89fa02b235ec6bd11f1221643f804d0262178c2548477150e104c06f83530af2162434886930cce150436582e1049e032404392890406081c2ae879690ff2b1c02644a9809a15e409880df095216342c486910cce0b8412780c9158e18f469f80b08a834a843ff92c28953013409880df0af2162425485410e6a1ffc2e6863d0d8e1a3c33382e11ae2093a3ffc5890b922a8a1efc58907be080435582bf010d1efe17c8ea68e6b13f402645418952102c02681310bc6037c1a985790b1206dc36187350a820b8c0bb85ab006a1e5c348866709fa093c3cd80c900a205044e389bb135e175c79d4541809a0d4c2f184a908161cd40db86c30a82014427e879a8a832a1c4e389b5137626bc4d3899d0a8207dc5c280671b151cd60db873502ee2a1c7d9887d0ffd1cd60db85ab006a1e5c75c817b1efd12a602681310bc6037c2bc85890952199c34792a1036e13f42dc87350f7e21f60d68fd68f7f0d4c0db85b90e6a2c74543800903b6017c1d3836507c6230c5398a5b0b6e4f8239ac5890cce271c4da89bb134219547ef85d7135d16e62dc87bf135512a6026813105c212a406f824f019213f40db85cb0da318f405644fd8b1203f407d86b0895304c406f804d05c2093c0998009074e105c2e785e303b62a1c254838523aa47e40908fd28953013417081310bc6076c06f824f01921624295820d010e0c3c355863d03eb0b0405641318bc601342c4865f026211ec0f9800903ea12a454382e3147605dc2d486d108160e9c2e784fd1faa476409091fc89fb173c27e85ef035a26ea27ed1191fb605f427e46e394ea164453946d1809a162432f813108f607cc0fa84a9150e05dc17181d90616076c2bc803519824b5a2ecd1131e7e3f540bd84fd83561b42273ca59149a17644ea44a9857a447417181db147605dc02f85a9240605f4456898d075e2594205875f12f10af60048079057911ee17093ae857b0d4c0049065238244740e389df13b60d141f289d509ce47920f9c1f3057a2a6a0fac477150e07d413e879e83eb002420783a708260cf42d3835303ea157404a823323aa46248d990571fa60f945eb41f58b4e162432f847a8263162432f804d0262104c2d385e303ea2d4c23b8a870aba11ee4cd8991130e0ebc327920288ef0b8c978431381aa169c2c4865f132223841d781f3170e430a0fac56b2516081c0c680d50316025464141318b12197c2b5804d02624a2c06a81f500660e142f181770e6a051417d82fd031507d62b585e302ee1cd40a282fb05fa06220f9c3131542194450c417785c613f2098c5890cbe0d4c1fa80090d2a2d4c098840b0bc6)) (q (ReplayFast.packedGroup 6 0x101601985a7031a25bc4b988e1115a0ebc4c6801f0f9a3bdc7858847047e4ddc4e7414b8066169c0c681b7029625cc4708965115a0ebc487801f00a23ae20a5c1b70b4e00cc0a0868917221a940a582331dee3ce40d789bf1122269c4dd89a1080a090441d81af007a48621b3c0330b4e06341b381b70c7216e42fd8973170628d21b3c5cb2542173c36681b31bae02b20fbc1eb03ee22ca093c127009a0d9c065889a8afb26bc4dd85d7138d128e0db8f6110fa1db47c14127824e0c0631e8ac6824f01341b380cb016e015c2a784c301ee102c2088135026615f400d858106fa0e1470782770602062c2e78dd703f618946e285e71712049c32680fb0c32128c93a88e311ee015445144a38bce128c4f146198c322394338927510fa26fa338c8e506d249d42f78ab28c333d7c7eb8fd11f423ec41f58ca08afb01342a78057098603dc20584110afa375c30c85cb0b9e0aec0d9461980ae15f49bc8ac68afb0d9c10c804d019602dc02b854f098603dc20584110c4a4a846e281b70c3232cc1b58373031a18e433986af0ce2232c456857d11911abe4df89650afa26ea339ca6514c215f44bc4671831a06dc2a987b100aa3f6c7d08f811f2a37d47e84639836e238c47088f70aa6228a30cc4610a83162433044a3836e29d44df8ab314ca232c02a85db10f90d9e026854f00ae130c07b84610b12128c182830b06ce08b46e2905127da0dd496b86610c7e18f435780ae86cf0024026854f09460bf40a281d300f205dc18583670a8213f496e454180ae013426180f70b020e141ba857f1b8a12821b3c009009a153c02b84c301ee102c25182fd028a016420885cf03a601e40bb830507ea08541b3801b0b020dd42508ef508aa029c36d85b90c3216cc7b88fd91fa23e046a68f9486cf01342a78057098603dc20882f50012102c25182fd028a01642e781d300f205dc185830503c6118434a92d70262150433892dd01fa1abc2aa86db0c4a0d9c2a9899f134618e44d0455380aa06b43e4454189460c2c07d92dc894701342a78057098603dc20880090a82128c2a980790c67178c28d45558c6625fa2a9c04d0a9e1624663939a8a8301342a78057098603dc20884610b12002456d851b00f2051466384fd158e198417c86b10c7a140c3ed451b85c60762230c04d019e13f4170824f04e61b0a227c97f260e18ca145c189031a08242d34229942627342ee8a2283f3146c2f2414b91ae238c02888a28287134c23085ad08862a6c50c8a49130e15542ca8543222504c60a7814d114503d633c8dfa809b04c402b814301ee013426584d310fd0166004820303f201e2026c04d045204e407a8133049e4c646ed813100ae050c07b84ab0d2a052c14584fd158e1b1c36480591536249c5508a6f136a221452e43df8b121b2c227428b8296013407a851b0a8206da0a5c589009a08a409c80f50266093c331931906a6376c0988057028603dc255869503e6052c1ef92e50516146c2f18a3b150e47043f990c48a3716245c08b788517162433181f305160d4c54d8a19154229bc4c389ff04c20b442a28b1f0dce221c2a993050b1a19ca0a5c04d045204e407a8133049e07cc27e813100ae050c07b84ab0d2a146c54d8a19124e2a8453789b50de609840a582d10a8a0aa43738887111a4c146ef867303c607c42c686b910aa2a6228dc04d045204e407a80090a361ae43cb8b690b9d1e5e114804d09fa03d409c851b0d72375c98c813100ae050c07b8e4b01591ae62c4830f010e1b34355451b809a13f4114813901ea04cc12793191bb604c402b814301ee1a541ec805986a61624331843903e612ac45087970b7201cc28d89bf125a0164532451b86a610e43cb84ab0de6098435c89af122226744d589c70a8a052c16685dd07ee146c99e46b986a62c744538b5d09a21ae446b48a782960aa402c8a5b13b229b42a282cd0bba079435148a1943e284c511891913422844442c6f30a8a0fdc67147979ee608fc7cb4735847e14f2320ca0d139a064c4d0460f93c628e40c989be83a700240e9925689ab116c26a42298262015c0a180f7009a13f4114930b09a6145e26580ae845308a402684fd0262015c0a180f701ea16249b68475028a331c16182f905c61aac28b80af0c1e1904116460f9136013228bc4ab09a213342218a491506249c5508a6f13be052c28b83f90a8a1774593447581d60352114c04d09fa04c402b814301ee03d42c4864d04520424355936d00ae03dc59a81f28453193400481111bce245406a84d303e5050e07a8131009a162400485690a9a183c1d586a905ba0ad407d9323027604dc1278667028607cc450868e8287050c2f181db150e17620a1c05704162e040a185b90b860f620a1cf8702863f0a07ac131009a015c2c482fb0616037c11482730cc6376c07a84d101ee04ec09b835326322b1c27e81f303ae0a5459e85eb0bb22a1c3088b810b8603c472885b91f6e3d9423a81968bb344740a191e481eb08a4098804d0bb203c406f827d0b5a0c2c17d80570e6a03d407b47358276075c2f586130f2d17669668ddb0b12037c11482730cc609f418582fb0262013402b896f1322261c32985d901ee04ec09b931912fe075c21c83ff167217ac11f8c6a8bb309f44c3827312de037c4c8865301de110a1c6c141115a29c447043139756) (q (ReplayFast.packedGroup 6 0x1a21f3c99d05460f9c12286e683e305044ce81e303da07c4187896913c20e3c0c393dc80d3014c49e89db00d230321f3c99d00c6002403e805705560a8c4f386e726f2375c9898e7b1ca10b36029893d0a8e052434a86a313d50ade02986d12632050434a81cd059a1e5c3718951126e079415b893502d609746ff910307ce06a43518962856f0504029893700c61a54103830f04b2037c13e827712ba236c37386f3029a0a8c3d792f5056e258a371c1cd00a61b44031800900fa050403589af0f6229cc3ed830f01be1b8c3f980a1031a104c2d347f381be29d40168029030e290c06888f90b1e02e486046e392fe16a40b586e322211f6e03182071bae25fc0ac86e68f63014c20a838f0416184c18780df030e16b44bf802b02d6034447c80b920f91e5e4a2806b145d1db6261841301ed1cde02685890a961ac237cc4c5098e198406893ec8dcf272c4fc806b127d1b96120824320f91b464a08a1300d62732366c54b02191b0e632811913b51ae60e6855d12fe01ac49a4673898236e22fdc18d268a037c2d344e586a2117427285c706b607247fa45c783923fda272ca4d0bb6290a22ec1c91d890ebe0e38ece846708cc1d7440393aa278c2ca896885eb072480142b796e61b944ae86511281080e7fe81c920ad07e6004807703b615742fd8211133105060298589001206dc0a085c70b920bd40fc80770bce09246a441f984062e8420188ab056e07e217ac141036e172417a804d09ca19cc22e8ded080519ce33984e5a5da1392339c00900a601dc0ed8141036e172417a85c7009a16ac1ef80df098a1a4c041863f09c90f7e33983de8d53121c07b4673806a16a400480750bf61a949f544e58ce61392352c23308c119ce0db81410b9219c62c48b450d5116f602685890a961aa2272c04d03f202b40a081b70b920bd420184e5006a38b42e385ab00a6002434a807703b604fc543855d0df113960db81410b92162439b86aa880706dc0a085c900ae1624101840f09ba2c5c07b42f5809a16242bb86a883f3013426080b28283050410284dd1156014c2764141836e014c026846700121a542e592a11b0a0afc0a081b300ea078c18582011bae07e42b4854b0bce2a1c2da8355021a100c17a80a70d9e4c3c2aa806389ca2544461806313b51556831902318ee413217ac5e700620bd438b84b6880722b44bc84030b7912de068800900ea12dc06284e5105e254405c8a1285eb00c417a85a90aba15520fcc1b70b960afc0d9830b2542013402b81f90c7303dc2b08619898e37ea2fdc4e5039a276a0fcc57907ea06dc95085cb057e06cc6eb82010616078c0298d850012050403a804d0d2a07e42da8a870b7a17ec1c2861909ca415c0be90008c3328044fc45fb801201d42ae82150e2e031427289f9113a252a062c0c51da516f65438935115a25fc4b4899b12f226342a48b7300d60fc444445b5801201d401a85ab0d260f7c9f5823308c207344e589d51166008456f446184223b3a1efc5ab006a15742d5800900ea24d44568969075e248204bc1b70282172a029c053012e01341ef80570a9e101c2bc841306a2140c250849f019603f42308589158e1b4433044fd81fa02ba203c0f7098e101a1efcac7009a153c02b85890d620f7c07b8053012e0b742228415081e01343fd82b509fa11842a780570282173c36d85b5061e026c97185808b6b10542098099027e12a631e83c2880f027c04e82070b010f7e27e8097009a162435882dd0ff613040574141857e2e8204bc04d012e130c2a784c7098a130402b81410b020f7c2d38b1287bf014c0a08093009a153c04b84c700ae160403985eb0af213043098611030e020c6fd414180a601cc2f5804d012e130c2bc84c7098a1304230813f0416184c20280b0827f162433085eb0b4e2a1c203409780a601cc230804d0a9e015c2c480f70826105404b80950ab62a1c25480df028213f41ef808705ba04fc3558ce50da112a62c485a70cc2101e0c6855d133625bc4c883af0ca212a2093c5a7031a049c2da8c0100461a92093c5a7031a1f241d78fd080a71184026854f0b12049c02980cb098e101c1a88661094d12f67ca82211fb1101e02680530196049c2638ac70c7a339401a80df0b1213f40598d3f030a0c3c358850306a23442202d35926e90d9e78b8f39003237cc75c43019ea23d4c1208f6480a713f402942ad91c22c6c4c8414b881a0e9a0a0c0df098a2c2c34940e3809a015c363808325de17342608ff080a7014c18080ac80a7049c01984610d2a038c029814125c60a2a0a0c033026226444b7897311c222b448786f304da007c203814b12ca05040db414b855207bc02880911d5a16f475741418b622e042e3899512f21464156881f1041014e0718127006616240ba81410b5a1a940a583670b2a247445e805300a2290441f89a686cf232c496805300a2299441f89be82f3287c2ca8a0e8297049c01981750b5a050435280e308c206ac0a588b712322684029883f1421052e093803302ea16b40a084610b12198458740e3824e00cc230804d0246119c2d38367029616c4202814104662e443528ef702f206ac30c84bd1032038c420890311de4c141208d50897b1ffc4d340e3897a20642fd8847116e4ddc11f80e28c331ffc4dd45fb897a20644238bb526ee2c1c07181c715d9) (ReplayFast.packedGroup 6 0x178c2f593790c7a1f9416d81d70b8603fe02f807581fe25345368cd516e5002e03485d50282014c02680570d2a01d4261825d0ad614d42a585bd0e6e0b342f185eb0db60b6c0ff857b0b86021c0eb800b04b2017c07f826b13e903fe07f82d3025e1d8c3b287eb11161ba453f8b55155d03fe4a889590a1a2d541cb80ff0fd10b4e0a482ed05ae0b3c53f8ac9155e288c1fb85bb04e612fc483426b929a26ac536897902920a8c16b88ce84bb013403a84c300ae01a456d80f6835316242d98aff097a15945728221076a463a093c62d0a2101d6034804d00ae049c182830b00ea097430086db0b7a06a212ec5e300d108f64ce82a3139501d6093830b05fa01d403485d50282014c026858907ea15ac2bc8bf705ea18142ab83510d2608cc2e28541093e2bfc11e825d04d627b44f888b500422c3a135c2a315be1ce44d3425d92da0a8c4b2423d95aa08f44b7896d12e624d44c888ad154a096c1678d34847b08cc11e412784ba049c169804d098e01a402b82cd01ee0d4403a8bf70afe150424f80530a06214a12ec2d306060c3a11ec23d04ba09ac50f423d95aa1a2468792c708ca2c3c1898239047a444a232c9a102b227b217ac035096202542e242d3809a049c263806900ae0b4c043846505ea03da232c0690b0e0ada169c075024e03a416942b780d2015c2c482b70d550b4e02684c706a20b4c06f8541094e129422780a70d9d113e029804d00121b32169c06905a6021c17ac5870e6d049e03a806900a6013406881271bf613041698737059a1d2c2f542d380d2013402b858906a203dc2538bf718310b362de82b50e6d0a0e1608670824f037c141407580d22cbc0268127172e01d40584127806e48c46294075809a1304034805300ae002471680ad00ea119427f8425059a094412a8303016e123c07b82d30bce049c996840f00ed0b4e02687171c5a01a41a885ad00a600242ff8415071a01dc71b932d00c63b3c7628ed51d963b5c1ac8be0824f0504026871707ea01a42d685d500a6015c2e7841704662b5436d85c500be0b4c4b989650356049a169c6890bf220f43ae82d313f224fc2a3812a85a72b7c362815904421abc47142cd80d2013402b848d1a8603dc16082b78db617fc2f1407580d2015c19e8671058234e436d406980d20a4c17a8273059a0b4c17a830b05f60adc03a43fd93f217744e542b783b2014c004895480eb0bd418180570db60c2c17d81d900d209cc138804d05261c5c0a0805300620ff42e185a9001201d40318a8703f20adc831822112d90ff602982f506160bec0ec800900ea01a4138827300620b4c02682930e2e050402b86950b9e184c2d684c300c60e9c07b854b089e0ff460e86e3018a2254742824887fb3b347548ed31d8a0c7c01f81ab24310b4e17a830b05f60764034827304e20c0c149804d0e2e0504029805716a6085415282d30db6023403181f912da1b8c4b442d385ea01a413982d285eb013403482930e2e0504029805705ea0bf41828d6104a2126c066848901ee0ff436d82cc87fb0bf4304808d0b9e102c2778033031a069c1ef42f580d2050402680570b120bd404382d90e6e1aac35886db0c72140c1fe83510aee10442e743fd8af24144126849e85eb01a4149804d05f2093c06681f500d20be4026824f019a0b4e14982cd8ce202b2149c5891bae09bc432822d05761aaa124c1cd03923d420f8c1fb03120bec0ec41ef933a22cc02a89d8835303dc260861880d30504029804d00ae1624004806903b6069c03b82f905f60b6c12487370d621b6c04680f715821862046c4151c9901a60a0805300d206a40f8899d127a276c4e688b3059e151c1fe81ef011a04ba0f8c1a900d24c64004805300fa050437181f105260b3498989f9127e267c45a854703ca0ff49fd808d8ec61c640d5808c859b0a14004807d05ea046437180d10f6107c6004807d0dc60bd408582cd0f2e1a9447280d1071207c405c82d28f2f27bc0c9899e8d4b0ae498941a980d24c64004805300fa050402680570352044c085873709ae1db41a886c30f2e015c3b689cd13a2083c4e58dd7057208b413b9359014a037c2c0896927ba1a923cbc0570eda0d4437182cd0f2e1eb47fc80450f751e5e02b876d02d608fc1c480d1098e03dc207833d18f6218492f87d707cf072481142cd9342064c50641a98012014c03e931900d20a1414982cd04b2037c3cb83e7262603440d4811905ea1ec60f8889716f507c6004807d02320e2411f8ff9063e49720d4c00900a601f40a0899d127a276c4e681f113c6239c2a386f3035234623cbc2cd01be01a4004805300fa0504371899d127a276c4e681f113c62e3c15185470de609f468c88e68dc7046411082f487cf014c0a089cb13f224fc4f6899f140a0524167854703ca1bcc9fd875d03521eba166c0690012014c03e81411c4e0c3c103820b056e0b3417a8221140627e44f6887912d90bd617a9062859b267449e89db139a272c4b489e102920b3c2a3825b0546297c3ae812e856f04644f44069a6320024029807d0282013402b80630da201a408c86c3127a276c1a882cf0eda16f439b82b503e20f9c15b8e27061e1b9c105825b150a0b3215bc00900a601f4031830b0f9d01a602986d100c6002403e8069050a083c08586e71bae0ae4989822d04ee39ec04d4069856e)))) (q (q (ReplayFast.packedGroup 6 0x3dc2a585bd0bc60eac78881db12d2267449e89db13c2018c54389eb0d120fec5b988890f4217dc2fc85b70b1a16444ec89e3280e037c69f8280840715ac2f1820283a70294053864680eb0184005814100a60134004807503a6080c2a587371e2208b403e82db034d08b60ed899d150e06b482d420380c200b4005814100a6013402b800901ee038c101840b081e00d42d5807703f2076c4b442038012080c03b8ef906a202542d5822d12ca15f42ae422d80120e9c116897f14e6296c2db824983561f22116cb1d035a06ac3d4420380120e9c02b81db133a276c4ec89e10b6e09741a883750eda03820e9c07500c200b4005814100a6015c00481d301ee038c20a84b1081a01dc0ed80e083a701d4030800b0282014c02680090ad6152c78893b9133a01f40b640758016014c0268057001201d42f1840d01ee2d7c39b844f0bd60eac78882db280e07fc19540758bc60024029820300fa075402b807703a617540268695082a03dc29a854b059a021c06f8074840700b402b820301ee1cdc2f185eb04230b6c6c942038016050497785e3096210443018351067a070607f816d83561bba07fc965134e118410881de81c325a44ce89d90aa622ca030c1bf0bd6002402981bf00fa0184026805701c203dc2a585bd07560a0c026800b0a963c440a0870f029503860048053037e01f4030802d001605042b580e301c21034205840f0b5600d40fc896512fe26340d5888e81c300241d381bf029608b419e837d06f611740e483550406136c7ff4061837e17ac0e6805f001605040268009038e01842a583ab1e22440c1229115092e05b42ec4061838e0734005814100a6038c88a81ad126e01ac4d7402d80160504029804d00121a540ba80e101fe06fc030856b0a6a152c39b807d07563c4414292ad150e07040318207014200b41a88245838e445488190f7035a0f944d741c18232410482d90011b8201140d681c5038206844e38785062a39ca030c0090ada01820a5c1bf045a09240d589ab0ffa0ee41df901c80c3018402980ff037e015c07b82a50016050407180e1009a052c1aa876d0816018c11682490bb626bc435805514b508b682d90410242128a0a5c06100a603fc0df805701ee0a94005814101c60384026846706a2052c122825d0b6e08b40df806300d6103c4a64245809a119c02981410016038407f805701ee038c030814b037e091403181cd081e296c2db81c722290916026846700a6050400580e101fe015c07b80e300c2052c0df82a5048a103c52d85b71ffe072482d424586a2013400580610bda3714149414b86a206fc1528937134e26bc03585db2082416c819814b081e22c40c39023262e372c21a8d7b2099061e1ad835917b1052e19e89ab0766408a030c05301fe06fc02b80f7054a002c0a080e301c205d40a58187048a310c20a833d06a2018c03089ab135e24ac0e487ac80c331ec116895114b6230c030892a848b06fc152895b137629cc035822d06a20dcc1ba818c830f06fc152840d0816103c53982451375052e005805701ee013400484ff02961034154414b80120e9a07fc00b009a015c00480ff030e13fc1d584f901ee0aac0a589e0855717b402b80f700120e9c154c40b081e0d44149c49f094234949c9818c830f014c07f893d02822674070800b009a1a540c3856b0a6a152c4ed8f1113d60b5c95689e1150e0fec37488890f420a4c31185b713b10a4e2de856b05071b240054187828203fc4ce80e10016014c02b80f701c60a940c38413081e10544ec89e113b60d442db825d845a09748dd83e9233d09761f583e523b9061e152893d133a061c20589db048b018c1a8822d845a06b4818422d835a380c82d41879166224c4ce817513b2015443e8061067a0df41bd818c80c301540d68f5f1f023e8403093ef0032349a07fc0e100a6015c00481db03f607c40ec82db0e6e36d407b40e18016014c0268057001217ac0fd80e101ee152c39b82cd1e22097416d808718c601dc0c3888081c3178c2f5800905261d24996892880d305240a688da8017002c034804d00ae08b414180ff01c213141228e530a821b6c6b0827120da062a070c2ab001601a402982a901c10aae07f800b00d201342f1849b0bd612cc41c854081ff08b4141800b00d21754029804d00ae1a5415582b701c20aa429a854b0b7a178c2f586db04120b6c0eb85fd0b8603fc0c542b780d2178c005804d00d2015c12286db20da063426082091621091602684c70982002c2c486ab048a02c2093c1270a22189c50242ab81be4a6a154c057001203dc149825d0bd50a4e44c807684bb0b6c99a422d801608b412280ad001601a4026825d0a962a9c2f1425d80a60024086422d809a19cc070c737001601a402b80f7056e0c1418187490315002e029800b01c208b471382b909d9038602980e104ba258c2a2895084bb151c2a48a7e81c3002c03482fb1bae038402f825983ae17aa070c69500d21754005829304b2037c13c80e100160974026827900a60a4c068806901be150412c85d50282162434a8937126a258c4a088db03da0b440a686a305560a741548961128a242435380ab04d710c49f640e181c204bc66782cf144503863b08765270e222c5b98ac91446241c05c84bf01c109766eb80690baa014c02680570d2a14d42a585bd0e6e) (ReplayFast.packedGroup 6 0xc7c18d8671273a4072109c31b063e022c36d8671092642642489183048e119c109830d86360c7c8c0835523060dcc209917b279619ac5e58659119a214400e8e6e84270c6c045831f1f36006c36d8671092642642489183048e122c366846701ee0e4c02b937d061a084c1f7424786360c7c12390e087df022c18f831b00ae19c49be83ef01022c6480e43ef81160c7c18d91850db619c424891830af60d1e46a86dd22fd0c3605188810b5e0c2c1a34213863e0c6c8c291830246031c2bd874122fe2164699408b8db61b3418f8321063a0c3438c83d1079e2d7c07b8535092e153c365848b1f76084c8e6835106de0dc43d591c727963cac3358a7715522b2c4af8737151a1c5c28589e509c24eac40388cd0fd6022c03283ee8427063c18f83210db61b3438c83cf07a203dc245830d093242c424b831d0d960dbc1b887ab238e3cac2cc83fb0c9608648a2824304261e4c92f816687f71b6c3668719079e0f4407b848b063e0c84186836f238e125c18e86cb16be3c448e8849921620dc479585990e6e19b43d586251cce399429a831b0b86178c8e586dd15022ac454a8abf0a160fec97f843c8e6f0c7c1908aa915961a5c36e8ac51a72472a2ccc31f0642471c1aa866921fe091c2cc4719a61e118c36d833d06d60dbc1aa8875061a1b3418f8321063a253c24b86cb09161e247dd8f2b238e47340c0866b0b3a299c6bf882b11021dcc65e88cc8e2f0c7c19081bf0bd617748e54701863e0c847dd8f2b010240ea186c30d07961e9c56083a48db70c7c18d8321063a1b6c8b9919b0ddf012c2f046db904e0c7c18d831d22e21b6c1e7930f0dd70c7418f831b08a645c236dc6db01b60c6c18e831f22e21b34233845315fe4dac98786c5226e186c8d383d1234a468c07b848f2142090c06186590e8219ac42c919d1d2615ec8d046db86360c7418f91710d9a1b6c2298fc1261d1b6e18d831d063e45c41908467091a152c365848f2142114c18e831f226e090c18e831f226e0c6c8b8936b067e469c05891a30432084c3ca8a271a662f2c8d0857b2339196606187430cb11b3626184c1262e4f9418d831d064245cc4138c7a8d97473c24591a48d9335ec93384708d8b187c57f46ab86e2063a175c2eb13ed168e05986ab015d065695d8861032a335a279c5a3252d12f627984bc879b0f341e380f68d6f0a3c738465b848e4e843bd865a8d6300543c846af9d8e071c77646ab84f23652353c35106a6126465f46a592ee420c83d883720e91a8e0d68fd88977163c25d86b68d1b1a3c62084c501a913c620084f08d13390c9338c6c82bf057c929467186420c7c8bc4639a1de137c871462d9ed637bc7b7462382fa2bd2021c31f00864aaa30cc04307ca1c0207cc0e7272600dc103818b04ee03e4056460984322dda300c3eb1a6238c22fcc3e51ac513fe02584fe800f006418d87730f3a001c74592948bef002c97345438442150a2f9c04b10ad177e1da8bb31a29171616d8d6e8a8f25ac4b4800c805309f401492d6825f151c09745bd808e01f22ddc28f202116a683091bf07ca478a2c3c40f013916062f7858d075a0f1462b860d106226f495543118082071c188456d808e3d4211bc3e9039a08da2accd611abd155e00880151d5d154e18f83b710dd152600288228a8706b472a8d9e8a8320d42ef44f9802a3d52250c241094103fe11f80fe89db011474644e98b5a4afc2d344dba566169a25fc18f18810f9e25f83e71fe912fe0e381cd21d112f627480f68973002c192932689430044731449f83563d6a230c5d70dd5113e208859f04e9059e0c0801102cd0ba625c82e887ef05246d5439780be22e21b3c2fd1cb90cae01e85f2862b0a845e8430f829e1562179c2a105e50c1e22d938285eb091c2a142ed85ae24ca169c31d1dd10b3629c8b92856f15ac1834127886a049a0cbc5d5032d0aae0228d0080b700fc02d419184ee0642154c61720110a961708db285270b4461c426d8092178212ec0191c390786411871303c108b60e383e502de4b4c9ef414186421e8a07fc24321d9038e33386611c8241442a78075898a03da030c2e305be0342029c06911b623d447e8b49120e248c47b404d84be09b450f402d8fa609ea005c057009a00b42bc80530282002c2b480e3098a162426086470c861acc030807500be101a03ac04d00a60504016800b0ad2038c26285890982191c32186b30d9601842618579098e01d42d385ad26b2082495685eb15ae1f949cd86f880eb08641ed805700ea160413b928880eb0d44004818d00ea01f40df8c5f046603fc79c8ce7221d03fe0c68351035a25944d389b104f60cb45904075831a0e3c07f8233035a4152030c4c306a215a42bc83db098e13140048077006610140c6838d00c2018c07f81ad1da1018626184c5080a063410c85690af20f6c62f823306cd00b6005814100a60024016807500c208b41d392ef04ba1054258841106a20a0458e81ad03560d943e483e512fd0a0e52d894d00ca22fa140c937135e0194458425d8016050411692ef00c201d402f805300ae03dc39b82110bd6018c1058610845b018403a805f005a002c029804d00ae00242068b5f01ee0eac2de87371e221a3442a8203071e08440314203a71e0e0c31d85ac80c301d402f8061005a002c0a08053009a015c00486950406)) (q (ReplayFast.packedGroup 6 0x488457481a302460a149a940dd805e31ec18d831f02ce12448c184932132084c8c2817508ce45fc36e83c0816b00bc275402782ea059c0618027005e037418d831f18f612448c184932132122c240800308ce03dc275841306ea3c54123830d067e449c58c80fd0c1202d2017c167005e12042618392805f00bc1468167068e11340dc84db02ce3624146434782ce0a342b381b90d8a129a146c43f01163bf20dcc16708a606e42b9831f063a022c0b38493233e084c8d380c3051a468c36986b50677227c9ce428d893a059a0dcc167091e030c07b80dd80ae4e72017c0270186059c045831f063a00bc19d80dd016e124c24784951b92467c7d580f7087e4e3c2438497035e46746f591a3051a19ac13f81b913810cee26184c1262d03760618027005e059c06e844d1e0603dc246833a81bb381421e833a805f0df404a8032804f037406d816702ea022c18f831d00060d1c8cf8fab005e3c841ed8355004e1c7c3b58ce8805f059c1cb849501ba0d1c21f802f093a4e3c146439781ba09f4263816725ae114c0179316868f09f4263849325ae06ee2298e0481bb09f4263816718f6124c96b802f06a1030e0b3817501160c7c18d8467037631ec8be8f9b0926124484c918301ba036c12380c3072e1cea06ec0dd1c220d1a1cbd25f19d10d1e06e81bb06360c7c0b38c7b0922460c7cd901d04264614045917d072e45fc95683470dba2afc04085ef1e2a4d8c8bd439783760374275808b0376059c63d848b09220c6c18f84932132460c80e84f3048e17a46fe933712860e5c50a43c18cb6438206ec1bb06360c7c0b38c7b0922460c24990991f36022c1eb901d042646148be8e2f1c660fd42848f151052020445288c101ba0f041a385d5118a0fb436f88d487db0c7c18e83ec868f0c6c18f918304260d1c8c2450998f60dd4275c35118f506ee0b3845302ce06ec24584930902381498b836b01ee4c3c26dc52f0b45121e30d86ff0a5a4c920ddc43d02ce05d4109808b063e0c748d2843f090e4e3c8ce8497093a468c1468355005e09fc31887d10375127630d803a892f0c7c18e808b233e084c8d386b30d6a468c30d86fe890f10fc18f831d1f5640ac045919f0426469c0b38f211052020424388d10d6a3c048d1448782ce084c0458f0119e21b4a13fc31f063a468c8d28383279609fa21fc45302cd10f6362816684ff09fc8ce433b863a0c7c8d2808b233e084c8d3816707b6130c1c184a7233a159c2a5833f27960cea1edc72502cd0cee8d186d306750e4e1c98166851b0c7418f919d234a022c8cf831b22e2084c8d38c6f051a468a1c9c31d063e0c6c392917086771ad413fc66b1589064618d8671063e0c7419092d52335059e18f8321063619c418e919b25aa0c7c19091c702ce022c18e919b04fe13cc2f18321063e473c04591c9042606448e8427f86420c7c0b391cf238e0c6c338808b2392084c8e8827f239a31bc146c6b50cd62b143698529067509fe18d818f0ce106468e585ef0dba2afa0b3c31b0ce20c7c18e832123360644355831f064206448e3831b0ce205d4795818f063619c418f8321063a466c24b835506d6115c275930f0c2e14b432186490cd208642ce882b0ee6059a0c8c08b04260c7c18e83212336125c2438deb04fe24a418f831d0642466c18d86710f4e13ac2438deb0116472410991d1239a1ad40c88ab5158a14b436a8a67057e16dc4e04191863e0c74190919b063619c43d384eb0116084c24b84871bd609fc8e491d1239a1ad48e38e671cca19bc146839306e2253c2848cf106360c8455c8a9114f628242f88191138a10fc2db92fd14d61edc3e2853915590e4e18f831d06420d448cd433b8a5a0cea146c31f063a0c848cd84eb0116472410991d10d6a0864315828d0726163c55c852915110e4e52b8529148d0a3618f831d0642466c275849d092e0c6c338837125b2253c05a8531152109fe18f8321239247448e686b5063619c418e919b060609dc36a8a09158a18ac54887a7129d084e98c8213063619c41c992d504fe16440458c6284ff16441ed831b2632084c3388393087a022c14684db06de4a6c185827f0c2216aa146c321063e4c6410991cf2396022c8e4843d239a471c637860d05190f6e190831f2632084c8e5821306420c7c98c831b0ce20e4c2ca931904260c7c19083930b32125c2c890ff063619c404591c90bde0f6c1aa837119c23caa2d7c00326991666190831f039243fa2cad2d5238d164698c821307260c6c3d386708a17142c55a8a530b26264a285c50b12ea163c4c7450b8b2a164452742138c42084c9b583930902122c07b849109264c6418f831b21320c6c18f931923060e4c21e8467048e142c1ba830d1e29142e1a8839289d7125c35444db86de136a1c9c50b072613aa285c4eb0c4210f4045937b0a0613ae18e8321063e4c648cd44e186fa03da21ec3190843002c99343fb87923d12045c6cd0116012c3ba83c7878e2d7c1d543ef80164df21c9c621042713ac5b7408b8db60d4418d808b063e3e6c10986db0ce2124c84c84912306091c22a8083224e46140d5842084271b6c045831b063e19c424990990922460c123835509161b34233918104263c549b1837522f64f2c07b866b10b62f2c02b8a770cb2214406d880f0b3a05d4018839300be01ac9de89e48727) (q (ReplayFast.packedGroup 6 0x1843f142e783b638d49968ad70bc50a36005828f218d091e005903320ce41347f69001051e337a109ca8700c63b4a0dcc84f1425068e550834514b106462d385c309d1059e4ec89dd065a27520a8c9db13be0d144ea4115945e29fc34c8a78818710e412a871d0846286a045c057262e4c3c2618cbe80f717ac361402784320452002c1ab02a1000e18d800301860c7c00280270116059c8be4005800a009e18f831b00060c7406183da800b0014013819f0f0e484c18f831b00060c74061917100f61244249918321324bac87040dd826e03da063c65f1d22199a061c2e700f7000c18f8321063a466c03d808b06a501ee001831f064201ec8e391c9004e16bc87f407b8322000e0258003074d00be26b8f9c804f06e40138321063a084c017402780f600bc19080270372091c13681a2804f009c1a9800300f649240178321034601240614027800601ec92480c7004e33ac18f8321051a471c1b887150d560372146c07b018e009c675802f063e0c8414691c71e5606044c7428d863e0c848e385ef239109fe0e681c91ff1068e2ea81a2804f009c1a9424780f6000c924824683730b9c03d40c780f6000c19e807b005e1754001930f018e0dbc3de81b908a6091e2cc802e837301ec01785d5064206e413681a2818f000c03d930f018e00bc18e8247009207342e3424780f617841864213839243c2063c31f063a09fc03d40b5882a01e203dc02f0baa0c6c1f3807b000631ca03dc31b063e00bc0e490e0805f06fc18f831b016a00bc8bf807b203a071c870407b86360c7c18e9171064245e41a8835319ee48bc233808b0426460c84c9185048e17a4208807b0246031c39e87951b32449a0b3c1af1f3501ee03d820b01464d8c30a402f805e02d605a816700064c3c0018c7306420c74229902d038e43c213fc32108a6466a0b3c0b502ce0c7c18e8321051902d61a9800310ea02d206ec57f0a1502d601380dd05ce0ce4001831f064202d42f990ff1e5605fc4bd898b1302071c2868b5b0a721fa440284e2816b09fc001836b01690ce618f83210be6471a173c45302cd09fe001833c837306e41a9416780064c3a083cecd038e3bca06ed3610007000c08380dd0675000e06e831f06420c74083919b07ae09fc0138003081a103c67582e7238e3cac3808181115d041e08383d702ce06c41d44319a59a06c61e0840b06720db44eb842c82cf041c1fd83d680070f5c001836f0361041e06e831f063a44dc06e831d063e059c10991a70116467c1eb810708a20c262a191a282cf0f5c1a3810787ae059c083861f1bed059e1eb8577084a4c5a083c0dd063e0c748d283d702ce1c9408384f706320c2440a800c82cf0c7c06e831d07ae4e2c8d184f704fe40ac0b383a90612111c267838109a246741c9866b06fd059e18f80dd063a42841eb84f70e4a059c18443a98e4a0f5a1bfc37f15390e4e13f88fb11ba0ea403588a5072623a21bfc0bb12bd09fe18d80dd04fe19c418f8321063a466c96a837f01ba0c7c190831b0ce20c741f6919a86ff037413f833b86420c7c18e8353233509fe1eb845307ae4c5c19d83d7081609fc1bf842b07a203dc21ec4f7068d10ae06e833b08160f5c17fcd03068d09fe06e831d063e10f419d827f0dda468a13fc43d07ae102c13f83d105fe0e0407b86cf27390bfe1c88815273909fe20580dd087a0cec1eb843f1a06037418f831d233e189421582ff0c3e469c35a827e887f102c06e8df8887b0cec1a943c18a42149c216433b86320cec242848f078203dc02b934887830cec24983d7004e022c06e831f063a15cc205840f006a3c8478083c086770f5c19d83fba5aa0fb63d3800286770fec1f6808b01ba202419d43ed87ae06c400183ed07060ada19dc08b01ba0c7c18e919f0426469c8d186b50ae61b4c19d43fb81ba1baa1f6c577098610c430f84a687af03741f6808b07ad0fb618f831b01ba0c741edc35322e10f0618e831f0426469c013919f23461b4c35a88d114ae00844cb40dd904e03721d4c8dd00ca23ea1c9c40f1be1037618d83930642037418e835322e50e4e06e835307250e5e82986b5209d0e4e02583cb06190d1e229842c861b0c6418e800d163a06dc448416789a2034a06ec0dd005f17cc01740dd878a06c42bb93d6800706c42bb84c3075a022c0028321063a000c06e830d07f6153c1a38fad02ce0e4c41888330e4e1c4c98a4393863a0c8404591ab2352315c39191ac868f209c186c1b1098603741c8831f06420c748cd86c5063a0c7c19c85770642466c109808b092e114413fccef04fd03760d883390986381406e848b0926136c07b40dd8be6009c04580dc83634c5c2298351262e149c04583d90362130407b831d0642022c8d58fad035e46a400280030e4606dc2c091ac83634b540d8428d8dd6466a0d8d3170a4e2b04109808b06420c7422991b123563eb40d781b71372272434b869d138a269415a86d881bb0c7c19091c9238e43fc7dd817d036206dc4b34027804e209c06e41b98f4e122c24083fb1e064c3a06ec08b036e0c840b380dd004d068e0e4882482cf06b40d58fc881bb224437040c38f4e0ea405acac1261d00be18e831b0642209c8b9402782ea022c18f831b000a119c0b380c3005e31ec24984912132460c0138425016a13cc12380dd21c205c42f48779037e) (ReplayFast.packedGroup 6 0x15c00582f9027a03dc06684d50dad0c5e17b8057027a03dc09c80cd05fa130c29142f780ae002c17c82e3027a03dc170858900fe198409a82dd0272033436b82fd05f6062405082f7098609d217bc18909561624330862500120d4c0f982750992205405788ab01fa23941d58295170e0ff400e88c702f610e213ac38d02f1033602b80cd027a04d407b84c70407134424b40cd80ae002c17c86d700fe033407980f704ea0c0402b800b05f21b5c17e82fb0b12002407380a708aa0bdc085810d050a171416c820284eb0c0402b800b05f21b5c17e82fb0b12002432386cf014a0d9c07382f70216043414288650407135c2a5866303e617ac1a98b3d0bb2122c36187f1063648847189004819b015c06680f7098e13440758496819b0bf417d8589001215a496b808f0c8e029c085810d0a960b6406c408f80120294085810d10ca127203fc00b00ae037c31e807f0c76148436c80cd099e113c07b86cf0602108c3f0808f01620adc04e8ce5026e060c17e857b062e076c96a930f150e018c36183ad1ec2419c82690410356485a0c1c13700160024254408f819a037c21187e10c7a01fc31d852100ae002c36c8275089e080c05880df0fc20de400d858d04ea015c26780f706021b3c2d8800b0056149c298854f26da04dc09e85e3052e021c0ed871103c61b0c54385f50bb2211c42487a108f62ed43c187f9029e102404786f504c6060c120889d00ce2732298c5270b1a0c0406f800b00ae0f5418b8d8505fa179c3618063052e09443888a8717b21fe445a44a9852e0944089849d8a960362211c63d00fe18ec290805700161b640668275099e03dc18086cf089e037c75186770bc60e4446c83ad0b9202c4015852703b60834043813d00c62a1c833904d2082011434f42758d7e14aa066c0570016148436c807f0c76037c98b84a909a603dc18080cd0cee09d4211818b04022c0a211c05709a603dc2f18301262e0d441ea83171b0a173c02c8ba1006a33941e981370d72082e272846a819b015c25484d301ee01fc31d86cf0a6a4c5c1a8800b0a421b64312863d01be1a2c0668531006a16ac94e820b1702170c043813d27a60c7c07384a5093a10e42b284230a75159621c84a50602122c38e80bf03563f0a29dc46512dd14c6345805709a603dc18084b3030a0c5e02b81b316050c060049302819b01fc31d80570952134c07b800b0d164c5c29086d90c7a037c0048ce5026e0adc04e80cd1b3612cc9a282fd0b9e0a5c1ea84fb0225033615b813706a2015c00586d9001216ac94e8b810b86076c1d386c300c60c5c23380cd0602406c6d3902a860300241d382b7060217648008ed30a5b3834811430180120e9c0ed8229060207bc1f3827f07c62f5a18bc1db06a2036448a831719762e9c0a8827f018a05641f189ae862f076c0059037206640e436e8316895312a403f452986a20f5c0dc8ee08a4f0024555452180fe18ec31e875680ff18f4005805700121b5c16082b5021604442a6807e8a2f145c07b451f9d763c641da8f2e805b17941b0835b236600b49f544e78bca16ac4b984e70ab914564d089a31356083c2b24055916a267c02a89f488d70f9c2ae846b1da60d844b943d3a62e00244ea854702ce09ea093c12707a627ea288c58914c6197c945450d84e20a2a201c5ad0b12197c966800b08063bdc7a08f0b1e463cfc79a828f1c3d100e20186af259a002c28681df02fa2f54514450d930e2644470896d133608843278ae088d7157479d918908d646ca077c579061603bc685446d8b4e08cc01a9113231646dc2368f3e8a170bf41828296855f002c157829687a7049c288862915150bce005916b051e4822163c9ff13de27ec4e583d31416281c09382c70a2a0bca284d08109d605f41c390c288371a7420d91f689e703ec05744eba10205ec77544e98e6a10e2271c0032575136e17d82fd03120e1c0c542d1952e16243338a1900160b44519869d22de448c11f90ca85a32a5c29d85890cce2864168800b01f608d420c8957210204b44ef81c9146112765248aa11506255c5948a5c86371c748a7831b0fb9125e2c484d30cbe09540f9849181e6050a245c3b12101007e01989ed13e223b445a801f07ad121e4c388ff00462922242c35701ed12061c680370f4a3b6c28f8ec288ff0b3c333445180061abc0e38ec308823b22178c00b1d9e3bdc7858f410d6e3b92151c3b31e7108760d581a9133d086e13e879f001616242e787d10c9215fc2c68185010e0b0c226843f054606ac2b289bb133e22c410e821b05e10a8e50889f519f6298445f825b05460bc2226c5cf0b664e1221fc00b1fba3e547af8f810d6e3dc2215c9d511ce007c45943fd91ca211430743fb941e25bc2c98a1c87db002c77b8f0b1e823b9474a8f3a87b72e2c4774179800616b400583d712de05e45c884291e810f5e33f8eed0cfe1a1476d42cf875224e2094c2cf017204a452243c181be06221d4c00b05f60c0c14b43938016421c14790ae86ff09f4599436f931a266c2eb897e86db4a2c06a80ef0f3d0dae1fe8a0a8677035407a936c816b002405a43398a7e0d146d2880108fd0c8693e8254863f002403e82df034d0c762d5855c863707248f2430d8b122b7211acb67046a23fa0d1c1a30bba054205fc009136a268405f893a84ff09fc820406183b6))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac6e380ff00d21444531830b0e9a09bc73d809f086a253c26480cc81ff01842f5805701ee008c2c480d50b0613042038643016200cc6fd93591bae184c09f404d80fe0024089808900ca0474011805704aa022c07b814501fe0d4c49781f303ea013402c80ef03c60c2c274808511de287c5068a23143627b40a6884c809b0954005808703660134077853d09d228845068a230d320bcc6038fe281ff1624260826a81df002c86590951ee60a3c0d589a28117095400481130756153c0f981fd09150226032802300ae162417d82fd027a04e41708135010a03dc04f866101621324019828b04e901fe032811d0016162400480fb02060a5c20c82fd05b201f42f581b30cc2034404f8063055a099c80b9005047e3fba032c00b00ae02b403280f700d60abc044813d0a960392035c00926ad01960578435015a08640058057001215a43398c790992116c225845900ca386c23a807f07524d6413b8111006e07cc28381d3074e01ac1d6833280ff386c10c800b00ae0024713811109ae141c0f981d300d6432c84a9255217901ae035913322ea03fc0dc406b80120e9c1d6933b22b645ac8a082310e7d01962c4865e80a7260c4b9832d12f101362c486868047014c08d807f0016015c2c4802300ca198403580ef08ce153c04580f70986131c1a88203016e04cc03085eb009a04a4899902722ea46648ca828f0c0104a62c4807f00ca198407780570046153c07b84c700a601ac2618203026601842f5808b023602dc02681291cbe4192094c58900fe019433080ef08ce008c2a7806b0116015c07b84c306a2014c2638203026601842f5811b016e01340948a8702f207240b3417981de015c011854f01ee131c03f806500d6130c101813300c217ac2e1819110a904a687d900505a64472026c5eb001605e408c83e7009a04a4120828f2486447a026c00b00ae284c4778a1f1446285c507822907f20134379854505d20cb448c8a1105821f442e485c30dae268450e862503ca12ea101c54f0b1219849f684fd086103be035858900fe0194330802300a6046c21781f301de074c101830103fa0ec2101c0ef00ca01fc0f9806b0b1210bc1a986610046014c08d800b00ae002407b8203015e03f41d5829503ea13a45068a23142e106c50d41f585a22a82077c0650046015c09b847501ed01ae032802300ae01ac07781371cee0352077c06500fe008c03581f300161fd42c4866100a6046c0fa90cb212a0a3c4f78b1f01de0c0414a41f580ca01fc011806b03e6002c3fa85890cc2014c08d805703fa03dc07784cd03ea1b5a0fec00b0b120c042a6813b0866074c1ff871d229e1adc8f541d386a6002c21c90dd22460a3c51940ef80ae162418380f6819f42b487d823f228101960118053023601fc00580570b1201a4181827104e609bc03286d7086a01ac32f8255016e04dc099806101ee115c25584c9089200dc07780cd871a100a035c54f0ac101a62c48251049e033c32f40658016015c2c4830304de191c36b402380a6046c03f800b00ae1624004810b05821b5c0e980f704721584323802304de0944244824e8047015c00580090236042c16086d70b12191c11c808b098e130c23384ab0c4a1f4437c80d1104e0334032812900d2008c53a865114fd008e011805f00d605e40eb8e0b03b501a64ae865112c5008e1628069025e21a401141299472194451e406994a2194452c402386a201a448181290036008c202818d132101a632882610cea241c05c812906be0e4a032c06900ae002c004811b02160b0436b86250fa2284c4778a1f141a288c4a08a17141e151402686f307f2019468f87610eba4c143da86750a26163c17b40659282284c02f80650da2111445b40cd81a2162433080570016002408d810b05821b5c32380690c4a1f4406684d70d660bd40fe8a1311de287c5068a23142e283c2a286f319360b2c1fc885d10ce204c97a851308c20bde50885c314390bd6001800b0b124374891910721da0a3c02280191f3a1c220fec35100120bdc84a91412266453c3bb8045202e26cc03b85bd22d207f496f808705ea458c13b8f3c85ef000c005823f21960a3c66e42398c4a002c2c480090cbe0c8406c81f305ee08d4865909521020a3c51c88f1146628344a38a2f193614fc11c886902590bde268849083a7015c005800900a6046c08582c10dae033403f85890a96074c072411b8016046a066c00b0012043408982c1052d014e03f80570b12002417c82fb05fa033417b805301ee0c040d980e50a96044c2e282d900fa17ac5d18661013e018c156826707fe4012133c17904ce090c1c442ad845226840d58f6081cb1624069865f04aa03920bcc9eb13c619444e640e58b1219845d18301046a07cc245405380ae002c17c86d708b612ac17b80cd00ae002c17c86d70c4a0bf403f85890c8e0ab4029809f0066101417d82fd006606241c680e505be17ac30983de81cb1624068866102f1014e06682f905f601fc02b800b0dae0bdc31282fd0586002402f80770b7a028c16f81d500364a242c6819100a60134072874526ee1d74433867514ea04bc4ae42ad8b12130c26d80d3062e16f416f8667046a07cc28482ac862f0bf473d80d30b12197c12a823503e613ac15642f7819a015c17e813d027203dc17b831709b639ea18bc07f062e) (ReplayFast.packedGroup 6 0xb6c2f181a6810b024c02b801f099e03dc03280df122a2e8c018838b0d1e0c34252807f0b3e002c04280a3852e0abc15980ac810b019416e82db0bd62a1c04285508127007c018807f0b3e015c26780f700ca002c00483531d4612642a7854b0bc6095420c810d150e01f4159829705fa028403184b71fda24d44b780b911c101fe02b84cf01ee037c11d869080630194018807f003e037c02b84cf01ee028c34880ab0d260c0403280230b1216f404982db0fca13740ec864918c61eac2e840a380ae007c26780f700ca167c051813b0b7a024c16d93f28147019403fc00b00fe0a5c17e87ce810b0c043618ba3003e015c2c484d700ea13dc1238667046a1b4460485d880ff0c143e74065803e037c0118057001201941d5811300fe028c05e80f7027a04ec2a780ab049e0d4c34880e5006e167c04240e5803e019403f80bd01be0024089805701ee02ac348813b0b4a061429140bd81be133c265834d2511028e03f800900ca044c00f80df00ae04dc07b84cf098a00cc94480370cfa0db203fc00900ca044c00f80df00ae01fc29584b3031206349a281fb040e01e405181370909028e2f3800907560d4436182fd022635840a28a8701561764372864080ff002403281130756007c06f80230016015c03f80f7026e04f409d854f0156093c1a980851aba0e3c1c683d71446286c50681b90d3a3ca2042c5e303b601ec54385d90dca284c4778a21144628344b78a1d139a053413481eb062901fe004806502220eac00f80df0046002c02b8589099e1314265835108664c5c03f8dfb023a19e434183d504aa0eec2e888550d7a1ee4226851f090e0c4c1ed8439017a0904077407f898a132c004811301be0cea032c01f00ae019407e854d0a2d019602b801f00ea037c2c480d300fe093c03280a30cce17ac2f184b303fe357401b82b70109028e0328057003e01d406980df00fe093c11a80f7099e17ac2f18357096607fc9448257014612d2032c057003e01d406980df00fe093c11a80090016069c03e80e501ee133c26580650a0e0d5c1d39289031a161c24040e5801201fc0d3807d00ae007c03a80d301be093c11a810b06a6008c2c48569060213dc333868f0d22122c0728649057203fc98b930f271e167c2c38a8700c63fb207fc07b0046002c02b83d5077617443dc8641048241d41a0907a81cb034c00f80df049e162433381a706a6002403e807b046a042c03480230016015c21a863f08f6047423183d5010e0eec0f185d10f7202ec12088ef1442288c4a08a0d04ca146434c83f68177002c83b86a520e101fe02b801f00ea034c004810b06a6037c2c482fd00fe01dc2de81d5174a0b7c3338235017615a418084f70d1e1a4424580e50c7e11ec23180230016015c1ea85d10f7218442d9862d03561452072c3010046002c02b82b7271e0f542e887b90c2216cc31690b3076a426a05dc00900ee2e9402b801f01be008c00580f7099e132c03293170a0e0d5c1d38c4907b901fe17e8057003e01d4069835300fe0b7c0ed80850bc501d62a58074810b007c25980df0b12199c11a8d5d1a1600dc1c6852880ff0bf403f809f00c501fe2f582fd00d2007c02b807f202a01ec80984fb16ea2a1a03fc5eb05fa135c00f80df00ae002403f83a70a0213ec07b84c501a60d5c12387c1150d01fe17285eb05fa0b0c26b801f0046002c004807f2002419c8199041051e04541f08947147a04bc3b2888b259619349438255209a034c212806480ff17ac00f802300162a1c25986130b3e00dc685838d1db23b2c76683e3022901a600f80df00ae1624004862500d2132c07b868f06023a8c7408085015601fc08984d71582034c3338d61049e0b7c03e85eb00f6027c031824704420daa03fc625001601fc00f80df00ae01a426580f70d1e02ac04280ad1d460c0421a8009050a040c20c807d0aa201ec233841f073e1fda03fc01f01be015c03484cb01ee189434780ab010a3a0475183010016002403f80e50226106405d40e580ae007c03484cb01ee189406f868f1d02021403f80ab1d460c042c480091582034c333824f05be02ee03e822100f502ae7408ea30b1202ea042c0ab1c4e01aa03fc057003e01a426580f70c4a037c34780ad00fe3a8c2c48085017704dc09e824f01c502164f788ed0046281c0058009022624fc56089ff01a6282c05d8699217d01fe005800901f6040c20c887100fa1b9c2f5836b209901a6312801f01be37ea032c0570b1210c427b8075085d01364ff862905e5007e01180570b12019408e807f009a03f400f80850c8602c46fd8dd704de06cc06880690a96360a042c01f00ca013407e805709922b0407280f6803f019402680fd00461624004801f006e16b40448077071a0334031932d010a02c43228ac101a615643318146819b002c7548ec71db23b147678015035600f40be828f11bd022604e93ab0b79007e032804d01fa01fc08e80230b12007c1038ba1013e16f40448ac10c8602c413b8dfa81131624069883900d308d433181f301dd007e032804d01fa01fc08e8589001201dc019850d1c4a0a2c0c680d100c60c2c13b858d036602c456082350cc63f9c1b48221003d013603f80090226015c2c48089019a013432f86610a9e01a407b826f17f1033603f80090226022402b8589016e04dc6c380f700c2)) (q (ReplayFast.packedGroup 6 0x1bdc2cf83ad150e08348339041034a2c1203ec02b0046015c1ea83bb0ba205b40a5899c80eb03ac00f4073803e015c48d803700ca00c4026824b003e02ac06c808f022e02ca032c031009a092c1a9802b003e008c00580570b12002421a84cd015203dc053830101563a04035810d01b20a1401b84d705b2357c6cd80a10bd601ec32f829700c60ac4032838b07221ecc2cf846313d21744371860a80cb007c6cd804d00620d4c0158065171e1b8c33b818f0c26082a032c03106a600ac65d8cf320590136018801f00ae013426680f700ca04dc06c8273122a029c0354065899a029c96b83a900d50136018801f009a0954672806525ae4b640f9814280cb1624011801f009a3394321825500620ea413c827d024e07cc7a582f30ede4482026c0310b1200ac00f802300ae019426880f7026e1fb406c8273122a0c8403582f905fa02240d9804d014a17ac6cd80630c860b1c3718b8e80cb007c02b806505fa0c1418581831235019698b802b003e008c02b85891b360284039806509a6310407b8649026e023a039c0310056217c038c13504b101962d6803106a600ac00f81db0c260f7c23680c903e5013600f80230b12310405286488063007c011800b00ae162400484c701ee153c2a58113021a0ea401b8419022e17ac0528031009a01c432480651b364b5c2da849b0d1a16b43094065806201c498b804d00ae007c26380f70a9e00242a581130752043415980a5006e045c180802b0b1200d40c58065093619843ea84dd07aa086a038c057003e131c07b854b0a9e01a600483bc80cb00c41a88057003e131c07b854b0a9e002408980370752043408b858908623b74252404d80ae007c26380f70056152c2a78009022600dc04f403180ae007c26380f70a96153c00580090226106401b802b0062195c031403180ae007c26380f7060200ac2a5854f0016002408984190bd600c424c86c3009a0ea408680a5006e045c0118589014e137415686491882049c801824120d100c6026801f00ae131c07b854f0012152c089803706fe0d541d4810d014a002c20c85eb08ce00ac0118589014e4b5c6d484310c92018c2528e050ece31c4018404d86aa015c00f84c701ee153c004854b02260ea408680a5001610642f58037022e119c01580230b12123424d8661014e4b5c6d4864900c615fc1c1859f00632a1c2aa402b803e002c02b80090056131c07b854f0a961cac2de402b803e015c01884d101ee149c01582b68063007c01180570b1200c402680df09a603dc29a806b0276149c3cf806500e23102032c5bd174a017c2c4864d0cce0c7c16f87d90baa093c14c82b9016e01a4378807f010a01944a48a5914521a64176404d8b12197c0048073009a04e403e404d80e60b7c0264073803e0134139936d064101360f98023198201cc018801f0b1201d45198a9b009a02a43218a830c4e0bca026ca9b0b1219140264075998200c41a9801f00ae002422180f7060201ac09d852709162e940528113005213dc25684e908c901ce1a98a79153e295451080a3158500c61a980230b1200c404e809300ea01cc1678a79153e29545108ac30cc6028e1a28653019d0276018801f00ae002403e813b01ee0ea42c4865f122a330424b4093806e0b6c28d81a680e700c401b83a9003e008c00580570b12002403a82cf0cc617ac0f982db0fca0a5c32282b30562024c084813b00e60eac07b84cd1c96049c2dc8fe08127002c2c4803100ea0b3c33185eb05b60a5c15882b3006e0ea43f281f30bc60d4c00f8057001201dc20c879f092e16b407b8c5f09ee16c42b28a9b124e27fc314875880eb00c42c481331a46197c3f64031806e0ea402f801f0046002c02b84d301ee14d4049813b096616f416d8419034e1f9414b81030baa0a641588031059e245405b864d00d21bc403f808500ca27c44a48a5912e601d44d3408594fe25444fc897f00ea26ba03fc957154227fc4da898700eb052409582d704c607b4970406994f2295454f8065895e0ce2018c5d500ae007c26980f709ee04ec180835300be008c2c48cc10cce02cc345868f086a118c2bd862507ba1e643cd851d04a61d443aa87e725d20194018848b0aca02fc5a78a5c80630d4c23d825b0062089a032ca13141e369450c40318486090405d401f80ae007c06f8065006212cc01b818b00d2024c24240698062007c06f8065006e062c2d28065006e007c06f80310a46062201bc00b0a1500c6032801f01be015c004806901ee132c279803700fa03d4018403789e6002c20c8103015d00c600f805700d203dc262806501be245406a8031006e331c11a8529013a0e32034c031006e019400f80df0ad201a448a8691174616ac03a8211071e0e341eb8a13116e2734033845d0bd63b4a03ac065003e037c034891517460c04018803706a2002c02b813b0b7a106403a84f7046a14a42458487057a0f6a034c065003e037c00580570b1202ac03485bd083201d4069847e80d3007c06f80ab006200dc032806900fe08441c7838d00c63b5433b80cc80ff007c06f80ab0062019400585ab0bc6028c018803700ca0bf416c80a103f212d2018c06500d2007c06f800b00ae133c07b803100fe167c04980850cee02ac2f181db01720acc14b82fd01422a1c03190628173007c06f80651c4e02b2049c13b0b7a) (q (ReplayFast.packedGroup 6 0x178c0b081db00162a1c039906720260a3c3e38f6080e7178c0b081db150e019400d818d0062007c039807509de037c0c483050016015c03d85cd0c7a0f0c36b407b83b6128c0d58081116101d600f8009074e105c2e78373048901ce0ed801f085622cc20580810b9e128a032c5e302c2076c018801f00ca0e34026840b0b9e2a1c038c1ab10f90196018801f16a6178c0b081db00ca04d4109406583b6002c5438ed31df63c3c7a4828f038e27445c782af1395013647188b1003a2592018c0e7006100ee6a0803b23aa0f948d9403b87d60fa48ce40318062007c2b5800b00ae0024026803b08221054206833d00ee0e9c0328071092a141c08980370422366c03184dd0bd6014c303807480a7002403b833d06a207e41e9805307cd01c6004801f081a0e9c032841500ee104419e85791c5a15ac00580570b1201c42ff86030c0a2a9c12c868b05f21efc36c86ff2626049c039828103561a8a039c351038101c600483a700ee0cf41a8846703b61b0c031807b00120e9c1a881db0d860cf4114806913b6059c3d68241204d01a61a8827f00e2117403983e680cb007c2b5800b00ae34ac034403b8062007c004807d0816019498b83c500760ef2032c5e300ca076c018801f00fa103c031857900ae1a9c205804d001201fc089803b078e06dc0b6899d134e22c44dd84e500e2061c1f3407f83b600dc6cd8a870b56139c769802d204501f62f1806503b600c400483a70076044c08680371b36029c04d88ab261e018c2e780758296038201dc5e300ca076c00f8579009a38b423380310ad6002c02b85890a0e48bc21284950d8600ec543807500c601ee8008ed3206614b48324075803e104c09f80df0d161e7c2d540658062007c2b5800b00ae16240048d2302c23be40d38093081e0be4089810b074e36140db86d9014a029c28386490f7206a410e89f113f6281c2e9899e809b00c400f80d9009a10442f1801f0822102c20980091df209cc2c480651b3614ac17e865f04a101960ed806300ca2a1c062406580c6007c1fa80090a8e25e4456898d12fe24d44c381e90bb614fc1f8876327f5013601880d9009a0d4c00f80090b4210542068d9b00ee0e9c19e8d5f00c6019403a8969116605444ea80211d9501d61a983e704fe01c45d380c508ba01ce1f1835b148501c62e3903280d7018c004807706a607e42a38ba70b8e11aa032cd5f003e103419e880b0bfe06dc0e0404d8bc6000c01880d904e608bc18f81db150e013480080c515f90136031879f0b561ae42ae89688063007c09181330192032c1a980e700ca0c2c2d08bef0bc6076c543804d00d644748328031238101ae0ed8a8703e601cc620868b097e046437685ab07ce05d49a2806b20020904156406b86a601ac0188efb22160d6c238406b80064f047d9404d83b60d4c00f800b0012102c1d3806b03e6310429586ed009a400487b911f220617e4885406b8012007c20583a706aa447483291c123ca071c02083e50e59019606580c90b12199c09a813303ae039c6cd80cb06a6032400f800b00e2013403290052002401c7fb86dd150e29fc20881a280cb04cc06480cb01ce366c09a81d700e201341a980650082447477d90f703e600440748c41010e1bb4115811d221602cc239843502810136026806500d6071c039c9eb02a62732035c4371e8d01961a9801f00122a1c11481cd082210344f589db13be05441d383e90caa4692026c353003e00240268a870452104420683a700f6090481b81c902a101367699065202605ec120896e8063071c0a8402b836e073431b8b1d1339008e00f8099030a385a00fc057003e00c402680650046036407680dc80470134015801f01e201cc0ed8e3500460b8c2f181ff010d008e015807303b6015c026801f01e603dc18080650062008c2c486670aa2178c27b821100d602940538649188207cc09381d30e3a479a039c057009a007c07980f706020194018835300561624004807300fa043427b86670bd601d421c8a6f13be32ac4ab407580ca16240188057009a007c07980f7001201cc03e810d0cce17ac27b8075188218941808353005601ec26b806b006e01fc04287590b62184454385d9048e0904368408592322424120823f05dd01f602b804d003e03cc07b807300d60c04078806500620d4c015800b0b12042405585eb08662dc403d829900ea3104312807d0872021403f80890d2e143c28286c1123221cc97a8292811300c41a98589086610e418080651436030c120823f217101fe032802b0046288403f89e6810b01940158a2313d601fe120823f08f901f60188023153e249c5508a970d2e141203ac30100ca00c41a9802b03e617642458229063613a40cb900480e7015c026801f01e603dc07880230b120294053864900e603ec055854d1882022a039c5eb004616243248031085e0c04032801f0cce15446208103058e07cc0e9831b163d019602680310056007c01180570b12002413982e70bd6019412a82cf049e358432f82f905c2134c08580f7014a029c180809f0c92018c063938f00f9019600f80e7009b00c400f8589009a0194672865e80cb013401883530056007c011800b00ae1624004824b00ca01cc03a80f7060202ac03580d90226029408e824d0112135c32480870cbe0b9c06380630bd601ec03e9317261e) (ReplayFast.packedGroup 6 0x1a44349823f01c62f546e589f30e9d00b654381db0a36016400e800b00ae173c070851b060a15f436c802c8053063400f800b0012103c03d808d00522a1c1b7857d08ee024c08587d1005b11341244029803e063403d808d0115007600f8009037e00742ad80b500f22a1c04a807b011a00a4016818d00e100b600e801f001206fc03c80950ab602d402a807c8053007400f8009037e01e404a8413016a156c5438175063900760df8031003e15ac005801d10160464014805500ce0184034802d00e6104c035806302f6331c88f828f00c901ce02a8031003e15ac039807f00c601d40a2407f803e105410383c10b4d01ce00f85ab082a0e32035c031003e15ac00484130816018c1d3814500ea0222016c01d00ce00a40df801f101603140164069a6e6007a033c1bf150e073401481bf003e00744058009082210341d3833d00d10156018801f0af24b5c672827d042900a60df801f003a202c00483850052105420684b10c0e00cc1d3878102ea06dc06d8055039a052a014c01d003e0e140df880b006215e42d58067005201f2033c01d003e0e142d58175037e00cc06d8a8700ab06fc00f801d10160464018856b001600b40318123198e01941468055051e447a032ca2f00ce22ea02ac1bf003e00744058119047e0302016c1bf003e007440581190062002c1c4900120ce08fc147870302e100760df801d00a6179c0164053803e104420a84b1006609f4494402d823200740df8031003e15ac016840b081e00cc01a827d03160bf46b08201028a018c5438389200208fc156402d80120e9c08c801d037e00c400f8a8700a6105c1aa837d06ea0f9c02a802d0711015600c81c721ee18648814053837e2a1c00f8009074e104c1a8833d00f60234122814a805b000c2209000803b000c0df8031003e00240c680550bd6014c016841308160e9c00e806303f209fc1c48979131a25fc00883990bb640043c78118803b007c016840b082606fc02a80530bd6063401885790ad6051417d8a8725ae157403988ad0b9e259400e816c805b06fc02a80530bd60634018801f0af215ac016840f071a4b5c67282fb028a0f7a016c351037e015402985eb031a0cf41f3802d09cd014e2f5818d0062007c2bc856b0b1200242088415081a0e3419e92d719ca0bec1d48273028a044c330806b0df6014a02ac1bf003e1abc04080610bce1044206805480c300c40058ed31df63d2435b8ee680ab0d4401882f100120e9c19e810708a23bbc7788ec500320d6430c4031803e00c40328411082a10341a8833d0066058402a8603031a0e34030807f010a023c4b988ad12fe019c76583591d91023e042801f00ca1054018841100660584004840d074e0154301818d071a018403f81070bfe0cf41a882eb03be290c45e8a3f00ce38ea042c06100fe007c03284150062104401980550c0606341c68161075e3bda030c01f00ca10540b0803100c101fe00f8065082a00c4208803300aa180c0c6838d0bfe002420683a7067a0d44473896913b227544fe880d03be0a8a02ac009003e019420683a7082a0584018841100660d440ed805500fe0e3404089db12d221b430381b701c102060e6845c80ff015400f8065082a0584004840d074e10441a881db0d8600c40198209031209c413b83a904520dac1078c5b145d015600f8065082a0584004840d074e10441a881db0d8600c4019833d0016015c2c4808500fe12cc104818d031209c413b860706060ea425186d90f720154322892b0ff20204623407f803e019420a816103b6002420683a7006210440198351071a3b4c7938f3100fe0f944614085803e019420a816103b6002420683a7006210440198351040a02140478303031206dc03f86070aba22b2047c01f00ca10540b081db006210440198351081a00241d3808500c604d410281b5010e181c3a3855d011301fc456406580ca01ec0478a870111023e03285e30062076c23b831f01a1022600f8065011a00c42f1807d01122d4c045c55d00e301c44b24089803e019404680310bc601f4004840f074e104c1a885790016015c2c48207031a062c04a830301be0ea41388277265a1b6432287b901aa034433084a3043a2e2203ec009003e103c1d384130b56169c0ba820701be062404a81db150e01ec04684a300fa416c090904080fb002c0ed84a300fa113431e87d1015901f6002911480f7007c207809680cb178c018801f07ea002c004813102c2076c543806500e6163403d840b06e60e141d386c300fa0214031807f026a230c45688b311a6228c4648d4503ce151416a8269107a4b1c97a82990dd20a5c14488ba810b000c76990410022368a03fc01d13b625a460e8f2707ca3cc200ec06711f225fc00e81c71df501f62f18161003e00c40ed8a8700ca01cc03d8385268a08049a1407b806617ec2d54073800606940ed800b001201cc0c6855d115a25fc2a38067023240048338ed300220a3c0ca88de80e7007c5a982012686062a032c5e302c2076c5438031003e002c032807300f60634019840b0b9e128c2dc87d1089a416c88a91f903560054584407b83b6002c03d80330b4e3b4c77d8f0f1e92037c0e3828f031200dc4e8407b803e00241aa840b06e60dec1c283a70b9e3c9c78d8ed31e620d8c7a14075803e0bec17e81891c0e062a039c06502ea)))) (q (q (ReplayFast.packedGroup 6 0x78205ec009066d02ee00192228173000c35040b780060caa05ac00902a902ce0018330815b002437040ab80124efa054c0031cc1029e0018f0c814b000c74740a3800648aa050c0031d09027e0018cd2813b000c994409b8006210a04cc0032769025e004939c812b000c1db409380124d22048c0030df9023e0018704811b000c430408b80064872044c0030b09021e00192b8810b000c955408180121c6a03fc009261901f6001925080f7000c937407989ae350a03bc0031a2d01d641a928480e71a7c9138da080e30884250406b800606b4299932880d3000c0e4804524461eec34e835c801b00240064067851e0196001925c80c714e41f94061808a39b202fc3b5205e4e946bc405982f6090401d405788c6020a02ac4730d91014e0018cd30d6a0eb490f86348047088401140518006208a026c371272648c4026820704e2062a026c009261a03e476e402d8cd200b201dc00315f900de001926a806b00242c54033844200aa018c453271d00b691292130696336c0b8402b80062dea014c0030851008e0088e688043000c90c401f9bd203da00ec00324c5002e1c084e0801300240058021003e00a4205840f006a1034011801d006215ac01582fd03f605144f088b3150e018c6ad402b803e00a4016802b0042102c2078033006a09f4206801d0316021c0d9858d09de0b0c2bd85cd03b618f402a89e0805b002c0188023087d002e010801f0052102c2078035081a007400580570b62002401586d9005a07ec1009350805b015c2d8800b001200ac36c801f0052103400e81b5020a4d42015c021003e00a4205840f006600d413e82f9060a38d40c5858d00990026010801f0052102c2078035081a002403c80770bc605da014c01f0ad6002c02b8009074e00b401485b1036e113436c82bb0fa21b4c15a811111d6141a014c02d0056179c014802d00460074018800b0b9e3e547b88b5726963e02015c02d00460084018801f0016015c004802b03b6025403b82e30a3628ec18285cf0db211347ca8f711f023f7474a8fd6805700dc0158023003a22cc00f83f50042006c01689e103ee02445da8847036e16c45438d36805700b40048079003a008c01885cf005500de00e89db005a278401b8009074e008c0108031003e104c04a807b011a0d44251843f0bde00ea01bc02d0046008400e8031003e0e1420b809500f6023421f81db053d00b60118021003a00c400f80530c06181c01681b7016a00ae4ce81ad087d008e00e801f006e008c01584150c06181c01681b703dd008e010801f006e008c004840d081e014403c863300ed014600f840d020a008400f8037070a103c019840d0046163400e89e11166013416182f9036626740288913014a01564e5823d150e0074459814f03ee008400d801f0ad60fd45ec92c700c6096c15289cc809b007c206840f003a22cc4f08021003600c42b5814500c62a1c5ec403780420074018801f0ad6002c00480530056102c2078033006a09f40c582fd006e07ec4e880790bce05140318a8720260a3c833402b809a008400e801f005627646c28055012a041202accfb036e002c00485b900aa01dc07d875b1459015667d801d13b200c400f856b1bfa0a0c0b6404d80420074018801f0ad600241d683a7009a01ec0db84170b9636141ba82bf00f2179c36181b305fa00dc6b0814513a227340318a87051a08fc800404d875a00ac00480210036007c00585cf009a105c2dc837d0fa206ac4e189af116226ec02a805f00ee2c1c07d80fd0e66268c4db88030599015600e899d00120eb41d38031003e15ac3fe8dfd05010136010801d003e02540d58105133900ae0108031003e15ac0058057001216c40db844d0db21f4415a82f90b72042c04a81448043000c00f800900420134208840d0c0617fc1d3833d0056015402c83b9077e4fd4358917b035a00f4747405980aa00ac00f804d081a00842ff81b7035e26aa02ac01f009a105420680210c060634208858900aa22fc4bc847914810156015801f009a105420680210bfe06dc301818d08220cf41a881ad134e259443d827a8057007c0268009081a00842ff81b7074e180c0c68411067a0d44015404d8bc60082015c02b12e625e44b2851f03562c741ad8fa08057000c00e832b0f9100a66c281b68043007c00580570012008402a8029005616ac9fb841308160e9c02c81db012601dc09c851b14760c142e786d9089a1ee428f804d03563f5c3e4836e80b3002400f8021005200ac2d5840b074e104c02a8069003a25a403c8c1d0d862a1c030402b8052008402a858d003e07c4015841300fd00ae00e89e10062007c2b5800900ea22cc03c8145127a018c5438cb513d500a6010805500d2007400f80090bda104420a840d0c0e00b41d389db00f210ac36180610cba06dc070899d02ea00ac0b64021803a007c004818d0052104420a840d06a20cf41d3802d13b622cc4b489d500f200840ef803a805b007c20a800903b61dfc09c80768053063400e8031003e15e40048029005a15742a388ad12fe26340ed809300be01dc09c89711336146c51d82cb061635844b292d712de1d7c14e88e112f2097c205830f071a1b94787402d831a0dbc014818d0062007c2bc800b0b1207e412b8a870a36024c1858d6125ae00b42058351071a0fb45c8823307f6) (q (ReplayFast.packedGroup 6 0x2e40908f93019204cc7a940b9a25604f47c5402d80d644a47c8802d26c6454a053d34702660114053807d219a37946f18ff31eea06ac2ef83b511061dc43c6929500b6068413181c303960a6c3d792cf0d3e0a42053c07d00ff01ac869407da68e007c03e807f0032029c192809301963d62053c0270146029c7e2407f80fa007c0139185064a043404980a7203901f603e801f21c205441928f7b03562bc403f9105084202e4884407f866a393a02ec50500b901f600f806b21fd00ae0158076803f4d1c6d3801e809b071c05d402d82fa177a00fc01f005a0134192809326c60452026c133008a03fc0649028805b009c00fc04d00fa029406d802d1f120a3c26f8377008a01fc2b68ea5003e3e0a03ec0db01e202947c38f8909be0a3c03e40f181e202941928f7f1b76119c2108d911f0903c6078811f802e4c22078cf87097203c41438f8481e3021c40b801d103a02246c08695064a10847c2843b066a3644335928f19f20cbc29b84690c5e165c15384f081b701ac0528f7c809b013419285f7064a024c7fa804506ee01ac871863921de0a3c11b90e9003f3a8c00f811f0fe2488410f40cf83560682026c045064a3ddc0d5804d084243bc05cc28f01b5013603f90ed21d601349b18dd5019e439203ec01d250201f42ba80b8814b0114052406b812e01aa052c01701e101ae0a480a500d505260568325001a00e40a4810d00ed054e013907482a300648704149a45e05440dd81492612006427c415182924c240a7c011002a3aa20a6c0191ed6003c76f402b848200aa0a5c0111db50526035930901da369c9848147802a3dda0a2c28f01a1050e147807a80d30fa4034406ba68e114c924806b276e1e9c356831882833964044406b8ae201aa09dc001028104de1e48d888257006435840098652002205fc041017d029624992cd092606c4924406b823e109a026d0ed20e243ac7bb8243180d00ee0459221008a0ecc035923e804b05fc1b08d75004a1c1a016c3250bed009e01d802d002a00640268027014a4dac7cf40a5802a3f1a01dc02d007604aa016c0a5009a009c01680ad2612025c8e340a5826e02b40269309014a3eea09bc329026d04e60849152809b04e409d812b004e013201dc17d000200ea026c001009a317209dd3090276043c0a0c17d000504ee065813a825704e4095413f80720302095c12b2612009c0569127228e00647c780a5807a029209ec015007a2d3473f413b804e02b47de4139864604de049802c82670c94049412f847e00aa013c02d012e009a071c1ab076a0972062c011021d009e0168027008f011c0604027815a009c086801500320004062808701163e8c071922102b64aa2086c01500323e6a058c01500323e62013c0ad004e04340588076821b04340658eb0821b369c086411781963ada086cf2b021e00f475a40b182f6000a013d309005a011c006802701964b42013c12f015a04340588fbb035600f40508027010a08841df878d239a47247108117239502c601680ad2676032c087811b0432000c0ba8f6f0266039c91893d901620d5423387ee821b45147c781ab007a35cc04287c30ee21e340868e21229504be016804700fe02b40658faa8237001c2a441178bfa020c363843502ae172a088c221022104360d5802716960efc0ba9149253a17f41aa812f175a4532062c11b021501360be803b818e138c046803b041e064c92f8162805b045c0868011002a00640628f551d5201340168f5d02fa021c071810b1ec100b67ab936b1eb600b405a8f64809b4d8c3558f5d009a3d8c6a68f4e822f0434076c1c7022d03ae0768e6c805b11cc1208087005a03aa09ace3d019a3aa2086c0ad018a03bc984810d205639f47ac410d9eb20c9401e81ab0842043482140c5818a0054098cf53015a031409580151f1e005409880c91f2504c62ab81c7002a1e049b183ad1f1a08b41f2815b073904ae00a80191f15031609580c5201e05f40668f52818b04ac06280a91f2504be04186c70f56172a095d309015a402c056812b2296044c2bd9148825702b40e780b71f1d045e08b84e28123004400a8eb91d56353475f406d80da022203ac3eb039e01d2013c027012104a675b811d1e6d028e00a80a281e705ec008800300ed00ae015815d00750126024800c816700f407940a3807a06ac05981c70efa1e340b9819b041e028a093c04b0181048e00780768243005c03b411d839202da012c59b0a4a009208dc15b0041009e01380a28233412473f8f5a822f056c08341159f3e02a480f4113835a041a088cdbd02d1043611080a28217072427140a583560292054c015035602a2061c1c9018503160be80c4821305f4066410781a6344a082c2210141040e22a808281ff0a3c06340fb851e011406340cf844210d406740f9808a025207ac1ab252503ce00a807681e30ed46cb40c780a201dc38980c7034103be04d805081770a3c05d40ed80720032075cb43010d03a626f81bc81cb004403b40e3a4261da40b740e187c60742047c3a10fbe023a06fd3b3261d03760d680db8cca014206cc32301010356008930881a71c4c0284037847e00da068c1c90175000e0018194819f000c2af40cd80064f02065c0031d0503260018622818f000c0af4009801231a2062c0030621030e00192608183002496d40bf8006) (ReplayFast.packedGroup 6 0x74912925f249e0d2c0378e7f00d1014e02c805302690166002845300b20df498b4059800a0164229806b00e601d49248a2507b215c42978b23094d01d617f924880e7114c30f842f0e16120c2468af280e301ac0af872480b310740024053800a114c78086c5271e01c4065805900d6014a038c72506f6114c9c7930f088e1074a02839a80b301ac0398059227a01b4808405980e21aec7928059237901c682f905d00e23b42039d14923be3cbc03891e080df3e347d78fb51a9a3db201bd13f1e4e00dc8544069a36a44ec1d190a48047450c8e290af00463ca200dc03d008a3dba002c01b000a0324002801b07961c3c2f9826d0bc200e406f878100de01cc034814500e901be0378091051e031406980651d7d02462ab810e80df044c73680ed029d001603780050122027c07d91c702123eea04fc1391f2102468f681091f9d00161918093000901d67e58dcf02c101a68ab80c31e110016085806f000a45148e8903b23960a3c71892d50f0e01d48cd400580e601a4053828f02ba001406891ac80d3455c034900c80e747d408e8fce80df011c03780730e1e0eb4028809f01b501ce037801b02ba01cc05180ff228e04247c74073812201cc036905902123d9a048c17300e602447dc810923710246016817900a20364048807681b3155c04d901880df4b5408580dd08c603649c7811902a2038403791a10392041a08cc06f008a4b540a4405b9f1a44fc0e4805a81bb042c96a80dd00de468c89b8067234d0376085806f25aa04dc06e4113a386030c794410b8af6006a083cfab226e46940d58c7c81c33f1473e91a681bb02cc7dc40a3a2a2411c0518fc481930f2c98783a509ae10d41368ced020e06ac24f80c91f8d036e0ae80db02123d6434f8f6681b740f434f9058813f03b404d400581161f7c0ae80050f020eb404f811d27523eea04fd1cb00da4132037c17700de0e0c3c083ad008e022c3ef815d013e05d491880db023a4ea47b740dba16a01b47f6406f8b1a0c8c049817702ba027c0bd80db023a03440378ea881b73cc40368ed2813f0144953810b019a2b9c7b04005800a05ec0944005821641340028fca8037049c00d40638082061a010c22102c1006e00d802100c61c3c1d6809f22aa472407d91ee813f0224920809f027604247ee80ff02fe452204fd1d302fe47fa031c01b004201443ce8063027604247ee80ff1f29018e8ff915f02aa47ea010c09f0e1e0eb40c7835508c606b4046809d24be203c359802102fa058c2ce82190cd2192a010c11300c6008204fc1ad06460234028811324be4a9c04f927302c604ec08480dd041e024c7a9409f80c6476c8eb8543228d018e0898323008a03740499059051e403a010c0472079006e00d80510e2600848aa91ef019e3f22010c3230126006c04f8781075a04f4010401b813e0e0c0c78781075a0c8c046882d0036024c070401b8646024c04f8383031e04f42c68781075a044c0318177271e117c51283d902ba141c1fa840f01ba006c9c98b9880c706b4046882d0b7e022492080510e26036c0228b010556018c92240dba26e0c248d3409f827a027c06c818f06aa1c3c1d6804700a2021c3899225024a04641a485a901b6412c8aa81712391036e043922501b64e448f04125811a497c0d6811310ee3b1c76c81431dad027e09e8047013e014c0c18119024a0314797412581124904043922510c601cc8304119a27a40c402691be803705743c083ad036e006c010c05101b61c4c81f816f1a25006e3c083ad003616340d6811300a2037404e808d00421c4c150882d033e16fc0e28d4717b220f457b92cf0d360a42070c113072e04fa06dc183011249040bf85a91601027e02991c9209601b48d54053811a497c0d6811300a621dc0e48ecb01c23b32029c0510e260234408925f0b1a06b408988771daa3b646ab8ecd01b6027c02982ab080207ac11282230249041e046810724be046209ed34725aa0c8c0498135826a04f471e80cd1ebd04f608380c9027904d6046925f035a044c43b8134830f03b403b4185a14244dc8d38e952341060e0228041207d05fe26f924482f31e9c70a4177810e007494092250d11058600a8160828f00640a3415d80820572016c3950059000e000800282e70f446df4171838e13b207bc94f1ab203da06fc3cb01bd0136020804c825b10b41c384cb25bd0486281861c80df07341f5804101120b4c02881210e5e11bc389884b00de19ec3e682c91a9e04b20b7c1ab06c905b614780dc82d30c9c01a4167815a01f20b0c0cf0356341a0a4c14900ed057e268839082bb011493b415b87963a720abc019002a3ea20aac28f24b5054600a80111d69052600a8e00827f06b42e0409d835a027209ec1ab1fa104de022807282570a3c06940cf851e033a069c0d3019d048e9849184819f00f406741218a82021a08bc1c924d901261948048822b12544c240e981a603a2078c3cb249103a601e8e8681cb00f409140db811a1ad491640cb8e4a111c1bd813701ee12f424783468177014414781dc81730f341d3401f819602ec05c80a7027e0394013801f01d23d32065c0b9027e00ac05dc0b9027e154c0228077002a007c75640b9a612007c09540a781aa007c053806b022d029e03580151d6d01f603e802d01663e3a016d34700fa029c9b18045005a))) (q (ReplayFast.packedGroup 6 0x3c0426c80a11d59008e008802300ea3c0430d90e9004a012402a4025808a012a011c01104424c2405d807e80030014013801b001a00048cb8f1f039215bc022804923090006000800d051e0194069802300a63e92011c28f00ca03cc78d81170059006e006801b0046001476483e70ac6000c2b7402380c6006e00080230196006a011c00b001a0154036927f261100360188097001a006e1f380b71eed003604b8005004600ac000800d204e02a47d34001815a009400d806b069e01ac00d80251ef206ac02a800100b601d41108c07022201a4121828521fa048487d4025804a000200dc0010036009602d823f0066009c01491e9025e4c2200dc055008a01dc04a814680030004033801b1dc603947b7401b8036012401b401b800210740a6804900dd0006033806b0036428420e8009003601ac84b90ab0002429400d80510ee608846e880868003006c03590ab0002429c035801b07de150c8574001800201ac033801b21520104850401b80363c04033802502a6331405d90ba804b107400dc067003601544be809a8037006c0138037213e00ec7f4401b80ce0144055801b021a35ca000c001004a0004035811d1ed90006056806700f2000419480510e62024c7f58f6f039a0fac02780be80ff0154782804280f3025c01b806f01de019c20e8fea806f00dc3a9406f81de3fa2033cda700de41c4780936b00ea019c841406f808a009c07f80a280b7016c0228f01261200640a3806f004e03fc0ab405b9e0201540098079047e00a402d8027230901e602a832902a642ec048808121710136035807280970f8c0478d6d195d010e0598f888083027c057403f804e029a01dc04d002500b67a58f011e390096043906e803f1d4c86f4017804e01040128027003e43347ba8017005a0c9c74e83ad27aa108486d402d803e009c8668f75002e00fc02a4025804e007c016803b004a13fc0a38e7d1ef900ee01383ef21a500b6013802d007601fa016c02d219d01060568025803e051c02080251eed010602a8041020a01d2020c041010610d4363803b003e040c8718de119da01e48764041810610d4064403b805a007c0b3803b19b2002c020927f00ed00ee016801f02ce015493f80890266010c005402d803e437c01690f109fe3bd402a8435016a08840818074805b007c86f8695005a0154025803b1b1d00b600f90df0d2a02e401684351ef203261da8d788173007c86f8221087602d60718f78803f056c05a80b9000a0154066801f019208840508f788193001406440cd82b6001402a80b9219e01f406a8eec8173001405c40c980ae01d205cc15b012900fe01f8e18814b01b402a409580aa011e0238094813702ac007409580da002a03ac0b31f0901c6056805580aa43840238051001602e404d405f844203d202ac019004b2bc470c400f81de002e0058ff51ea202b408f8ff88017002c76280ad00be3fe2005c0951fee02b4060856d035600e4012805900ea3fe40078ffb00aa4c3c00583ad0d3e401a02ac02508c60162005d30f01060eb47ff800b00e100967fc8055200e003c7fd84df003a00947f94055868602d402a405f8022017a04ad2d5012a4d1c7624095814a3ff40448f5100a21dcc0c0809519d200e42f08ffe814b3fe4044934701f23b1202ad0051fee003c02a8ffa80eb003c7fd938f26c601d43c08383086a3fdc9418c6d1fca4e4c0738e6a80eb4d8c73a8ff680b3400c0028f6300b240d481280a5015a410a02cd00300a21c4c013906b00b2033c7b1405ba676004a007c8271ea2016c762800f1ff2017e908807680b7016c7fa805f017a01ac7fb84531cea1f2c392835500ea3754060405b9ff201ac7fb80891ea2484402d405f9ff2186c064805f1ea103267808ff4818b001408640c3800a3ea205cc0151ef502be0258501017241b409640a7800a40a2051c005213d027e02593028133009c8bb40918286004a045c13b01fe004a043d0730116021c83a408b81221bbc83d808b2632420a048c091015a41d2048c97d2611022e14780e91ed1021e1ca807d011204cc7f2814b008501d68028d531fc901c68008fff01323ff201dc435087600b687c808321f9004e059813100ea33640388013004e01d4043807d1e263c1c022869f076a3aba009c07500d6004c2f99144802701c4046880f00a24a9c0448ca90e42009c03a806b22ba0d0c016803b02f6030c8aa80cd09c6455c00981bf09ea454a043c17b0006050203ac05900e702cc7c6405980e201cc055805880e70064077807280b30164744407381663d4a038c00500df02cc7c54069808a1e2a02dc017265d00b689c802d1e1101660228e9880a71254154400d8652003408a84951bb1009614786808027004c0124037808200f47a74023808200f47aa4005804e0012005c0510e26302c0df808b103606bc1dc870c800b001404b80051e02114c035805324920f3c98b800b004600dc03883911c2602bc67a84c301fa035a01bc00500a649240b983cf01ee002c011848f0879008e0028453262e49241e7806b0182008c0388391015e130c08083468047001492483cb08a601ac0608039262e0d541e781731e0215ec07b84f7085a119c0458087244248941a58023006e06140a2805a801700142298053262e0d540b98f0100d64e3c00584f7085a119c2478087011a) (q (ReplayFast.packedGroup 4 0x17c03940098d2a001400581ab007a005431280570e1e43d41d6805100120272002c00b007a0014006875301310036006800b801602b47d5400b9ef20014058930880131ca402e40018016000404b8013035a0064004800f180a00fa004c0090016025c03180588003025c000800b004e003c80890610b76019402c861b02d2060c063400f80c6002e00e80970016003c036801a801f051c007401d801e00540358f78801f025c007401b883a015200cc1ad00260a3c0b6802900a2000c389801782d60672006c12b0025000605e806b002e0004026800d21fa04ac7bc400d8002013400b806b01663ee40a18fb6800300340098001001a006400e801b000f01443a992a7000e0664575401b8036005c0ab80ef20520124091401d80f6019400c8017065200d405e861b2411006605e857b051e022c069807b1fa90006006801b0002022c006801b0002005c04b816500c640a2000c001012e005c00c918d1cbe416200cc017012e000400c81c9016e00ec7ae4019a0ae00ec902400d803600348668019104e018402a400d802e010c147806500ea186c006801c80373c0400b806b0046006c0028075008600847bc4023812e013400280f1014a002a00dc00501e20252006c455005e0cfa000c329000200640754001801a006c00080231dde) (ReplayFast.packedGroup 3 0x9000200140448003001a0212002c005000202cc02887130f3a00340778077001e001c08d800b042d003e01c92d1001e03047cd400f8126049c7aa400d800202b4062400b82b2005a004c0050012000405980451b4e002c14780c28017031c0024009804e0002002c01300030024000800b00fa01540228077002a0012005c0090be60002004c34300e202cc00080450ea6011c7bb400580223ab2000c00b000a00f400f8001001a00140048043001600f4878870f219e04dc0b68055079643d2006c0050012010c0058075004201ca004c005001201d4005808d24be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38852 : (runProg 6 (evenMask 217) (s38852,get4 s38852 0) p38852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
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
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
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
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h18 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h89 h103 h114 h115 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s38852 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R Z7103 u83 83),(R u1 Z4 1)⟩,⟨(R u96 Z1238 96),Z4450,Z7837,(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z5413,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2870,(R Z6435 u83 83),Z2870,Z2870⟩⟩,⟨⟨Z354,Z3880,(R Z7330 u83 83),Z354⟩,⟨(R u96 Z1458 96),(R (R Z4647 u103 103) u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,Z5588,Z2217,Z2217⟩,⟨Z3088,Z6644,Z3088,Z3088⟩⟩,⟨⟨(R u77 Z653 77),Z4106,(R Z7607 u83 83),(R u77 Z653 77)⟩,⟨(R u96 Z1647 96),(R Z4868 u103 103),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u77 Z2339 77),(R Z5787 u127 127),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3319,(R Z6817 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u18 Z1005 18),(R Z4283 u103 103),Z7745,(R u18 Z1005 18)⟩,⟨Z1859,Z5193,Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R (R Z6049 u70 70) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3510,(R (R Z6966 u70 70) u83 83),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3773,Z7132,Z160⟩,⟨(R u18 Z1316 18),Z4506,(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5444,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2936 113),(R Z6524 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z404,(R Z3971 u127 127),Z7362,Z404⟩,⟨(R u32 Z1523 32),(R Z4690 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,(R Z5652 u127 127),Z2237,Z2237⟩,⟨(R (R Z3131 u53 53) u57 57),Z6703,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4158 u103 103),(R Z7630 u83 83),(R u74 Z716 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4927,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2376 112),(R Z5849 u127 127),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,Z6848,Z3357,Z3357⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4322,Z7772,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z1897 u53 53),Z5258,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2672,(R Z6092 u70 70),Z2672,Z2672⟩,⟨Z3564,(R Z6996 u70 70),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3828,Z7148,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1375,Z4556,Z1375,Z1375⟩,⟨(R Z2159 u10 10),Z5478,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2991,Z6552,Z2991,Z2991⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4015,Z7384,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R Z4720 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),Z5702,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R Z6729 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z768,Z4206,(R Z7703 u89 89),Z768⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z4990 u127 127),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2407 48),(R Z5870 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,Z6873,Z3428,Z3428⟩⟩,⟨⟨(R u21 Z1149 21),Z4359,Z7792,(R u21 Z1149 21)⟩,⟨Z1944,Z5347,Z1944,Z1944⟩,⟨(R (R Z2759 u50 50) u53 53),Z6153,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3639,(R Z7013 u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z302,Z3860,Z7166,Z302⟩,⟨(R u32 Z1420 32),Z4606,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2181 74),(R Z5508 u127 127),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3047 u115 115) u127 127),Z6596,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4058,(R Z7589 u83 83),(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),(R Z4767 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2316,Z5744,Z2316,Z2316⟩,⟨Z3224,Z6770,Z3224,Z3224⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z4246,(R Z7719 u89 89),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1834,(R Z5072 u127 127),Z1834,Z1834⟩,⟨(R u48 Z2467 48),(R Z5988 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3463,(R Z6897 u70 70),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4406,Z7810,(R (R Z1200 u83 83) u85 85)⟩,⟨Z1988,Z5379,Z1988,Z1988⟩,⟨(R (R Z2813 u51 51) u53 53),Z6292,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3668,(R Z7034 u70 70),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7119 u89 89),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z4463,Z7852,(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z5422,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2882,(R Z6444 u83 83),Z2882,Z2882⟩⟩,⟨⟨Z360,Z3884,(R Z7345 u89 89),Z360⟩,⟨Z1473,Z4659,Z1473,Z1473⟩,⟨Z2225,Z5602,Z2225,Z2225⟩,⟨Z3098,Z6660,Z3098,Z3098⟩⟩,⟨⟨(R u77 Z660 77),Z4122,(R Z7611 u83 83),(R u77 Z660 77)⟩,⟨(R u96 Z1651 96),Z4906,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2348,Z5803,Z2348,Z2348⟩,⟨Z3323,(R Z6832 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4294,Z7755,(R (R Z1036 u82 82) u83 83)⟩,⟨Z1865,(R Z5214 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2519 113),(R Z6061 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3521,(R (R Z6970 u70 70) u83 83),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z184,Z3797,Z7136,Z184⟩,⟨(R u74 Z1349 74),Z4514,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2121,(R Z5453 u127 127),Z2121,Z2121⟩,⟨Z2959,Z6533,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z501 74),Z3982,Z7366,(R u74 Z501 74)⟩,⟨(R u32 Z1533 32),Z4699,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2241,(R Z5662 u127 127),Z2241,Z2241⟩,⟨(R (R Z3152 u117 117) u127 127),(R Z6713 u70 70),(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩⟩,⟨⟨(R Z745 u13 13),Z4170,(R Z7690 u89 89),(R Z745 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4951 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2386 112),(R Z5856 u127 127),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3380,Z6855,Z3380,Z3380⟩⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z4332,Z7776,(R u21 (R u18 Z1100 18) 21)⟩,⟨(R Z1922 u117 117),Z5275,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6105,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3591,(R Z7000 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3832,Z7152,(R u65 Z233 65)⟩,⟨Z1385,Z4566,Z1385,Z1385⟩,⟨Z2165,(R (R Z5487 u103 103) u127 127),Z2165,Z2165⟩,⟨(R Z2997 u114 114),Z6561,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z544,Z4034,Z7395,Z544⟩,⟨(R u32 Z1575 32),(R Z4726 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),(R Z5707 u127 127),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,Z6738,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4214,(R Z7707 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z5055 u127 127),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2411 48),Z5922,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,Z6880,Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1161 21),(R Z4367 u127 127),Z7798,(R u21 Z1161 21)⟩,⟨Z1955,Z5357,Z1955,Z1955⟩,⟨Z2780,Z6166,Z2780,Z2780⟩,⟨Z3645,(R Z7017 u70 70),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z315,Z3864,Z7170,Z315⟩,⟨(R u32 Z1430 32),Z4614,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2192,(R Z5531 u127 127),Z2192,Z2192⟩,⟨Z3052,Z6604,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z594 74),Z4067,(R Z7593 u83 83),(R u74 Z594 74)⟩,⟨(R u32 Z1629 32),Z4771,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,(R Z5751 u127 127),Z2326,Z2326⟩,⟨Z3235,Z6776,Z3235,Z3235⟩⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u50 50),Z4258,(R Z7728 u89 89),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,⟨Z1844,Z5113,Z1844,Z1844⟩,⟨(R u112 Z2473 112),Z6002,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3488,(R (R Z6919 u70 70) u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1209 32),Z4416,Z7816,(R u32 Z1209 32)⟩,⟨Z1993,Z5384,Z1993,Z1993⟩,⟨(R (R (R Z2838 u103 103) u115 115) u127 127),(R Z6409 u83 83),(R (R (R Z2838 u103 103) u115 115) u127 127),(R (R (R Z2838 u103 103) u115 115) u127 127)⟩,⟨Z3682,Z7058,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3761,(R Z7123 u89 89),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4478,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2073 112),(R Z5430 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2890,(R Z6498 u89 89),Z2890,Z2890⟩⟩,⟨⟨Z379,Z3915,(R Z7349 u89 89),Z379⟩,⟨(R Z1489 u13 13),Z4667,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2229,Z5619,Z2229,Z2229⟩,⟨Z3103,Z6676,Z3103,Z3103⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4130,(R Z7619 u83 83),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1655 96),Z4912,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),(R Z5813 u127 127),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3327,(R Z6837 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R Z1041 u82 82),Z4302,Z7762,(R Z1041 u82 82)⟩,⟨Z1869,Z5226,Z1869,Z1869⟩,⟨Z2646,(R Z6070 u70 70),Z2646,Z2646⟩,⟨Z3536,(R (R Z6985 u70 70) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3816,Z7140,(R (R Z188 u66 66) u67 67)⟩,⟨Z1362,Z4526,Z1362,Z1362⟩,⟨(R Z2134 u73 73),Z5466,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6538,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3990,Z7370,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z4707 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z5670,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3157 u117 117) u127 127),(R Z6721 u70 70),(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩⟩,⟨⟨Z749,(R Z4186 u127 127),(R Z7694 u89 89),Z749⟩,⟨(R Z1733 u50 50),Z4960,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2390 112),(R Z5862 u127 127),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3390,Z6859,Z3390,Z3390⟩⟩,⟨⟨(R u18 Z1114 18),Z4342,Z7781,(R u18 Z1114 18)⟩,⟨Z1927,Z5296,Z1927,Z1927⟩,⟨Z2734,(R Z6120 u83 83),Z2734,Z2734⟩,⟨Z3615,(R Z7004 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3850,Z7156,Z261⟩,⟨(R (R Z1408 u83 83) u89 89),Z4578,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2170,Z5494,Z2170,Z2170⟩,⟨Z3006,Z6569,Z3006,Z3006⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4043,(R (R Z7580 u83 83) u89 89),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z4733,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),(R Z5716 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3202,Z6743,Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4222 u103 103),(R Z7711 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z5061,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R (R Z2453 u103 103) u127 127),Z5938,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3451,(R (R Z6888 u70 70) u83 83),Z3451,Z3451⟩⟩,⟨⟨Z1173,Z4378,Z7802,Z1173⟩,⟨Z1967,(R Z5362 u127 127),Z1967,Z1967⟩,⟨(R (R Z2785 u114 114) u117 117),Z6262,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3653,(R Z7022 u70 70),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z328,Z3870,(R Z7322 u83 83),Z328⟩,⟨(R u96 Z1444 96),(R Z4630 u103 103),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,(R Z5564 u103 103),Z2201,Z2201⟩,⟨Z3075,Z6616,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z605 74),Z4078,(R Z7598 u83 83),(R u74 Z605 74)⟩,⟨(R u32 Z1636 32),Z4799,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2331 77),(R Z5773 u127 127),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6809 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4270,Z7733,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z5139,Z1848,Z1848⟩,⟨(R u112 Z2477 112),Z6012,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3495,(R Z6927 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1216 32),Z4430,Z7827,(R u32 Z1216 32)⟩,⟨Z2001,Z5398,Z2001,Z2001⟩,⟨Z2852,(R Z6420 u83 83),Z2852,Z2852⟩,⟨Z3701,Z7067,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3765,(R Z7127 u89 89),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1307,Z4490,Z1307,Z1307⟩,⟨Z2083,Z5439,Z2083,Z2083⟩,⟨(R u113 Z2924 113),(R Z6512 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z398,(R Z3943 u103 103),Z7354,Z398⟩,⟨Z1519,Z4678,Z1519,Z1519⟩,⟨Z2233,(R Z5642 u127 127),Z2233,Z2233⟩,⟨Z3109,Z6692,Z3109,Z3109⟩⟩,⟨⟨(R Z695 u13 13),Z4142,(R Z7625 u83 83),(R Z695 u13 13)⟩,⟨Z1659,Z4922,Z1659,Z1659⟩,⟨(R u48 Z2362 48),(R Z5833 u103 103),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,Z6843,Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1056 21),Z4308,Z7768,(R u21 Z1056 21)⟩,⟨Z1875,Z5241,Z1875,Z1875⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6080 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3559,(R Z6992 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z194,Z3823,Z7144,Z194⟩,⟨Z1371,Z4542,Z1371,Z1371⟩,⟨Z2141,(R Z5473 u103 103),Z2141,Z2141⟩,⟨Z2982,Z6543,Z2982,Z2982⟩⟩,⟨⟨Z518,Z4003,Z7375,Z518⟩,⟨(R u96 Z1557 96),Z4715,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),Z5691,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3167,(R Z6725 u70 70),Z3167,Z3167⟩⟩,⟨⟨(R u77 Z764 77),Z4195,(R Z7698 u89 89),(R u77 Z764 77)⟩,⟨Z1749,Z4981,Z1749,Z1749⟩,⟨(R u48 Z2403 48),Z5866,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,Z6869,Z3397,Z3397⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4351,Z7786,(R (R Z1145 u70 70) u85 85)⟩,⟨Z1934,Z5318,Z1934,Z1934⟩,⟨Z2754,Z6138,Z2754,Z2754⟩,⟨Z3619,(R Z7008 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z267,Z3856,Z7162,Z267⟩,⟨Z1413,(R Z4586 u127 127),Z1413,Z1413⟩,⟨(R u74 Z2177 74),(R Z5502 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6580,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4052,(R (R Z7584 u83 83) u89 89),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),(R Z4743 u103 103),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2300,Z5739,Z2300,Z2300⟩,⟨Z3208,Z6747,Z3208,Z3208⟩⟩,⟨⟨(R u18 Z894 18),Z4234,(R Z7715 u89 89),(R u18 Z894 18)⟩,⟨Z1821,Z5066,Z1821,Z1821⟩,⟨(R u48 Z2460 48),Z5958,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3456,(R Z6893 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4386,Z7806,(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z1974 u70 70),(R Z5372 u127 127),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2796,Z6280,Z2796,Z2796⟩,⟨Z3660,(R Z7028 u70 70),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u103 103),Z3876,(R Z7326 u83 83),(R (R Z349 u67 67) u103 103)⟩,⟨(R u96 Z1451 96),(R Z4642 u103 103),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2208,Z5582,Z2208,Z2208⟩,⟨Z3081,Z6628,Z3081,Z3081⟩⟩,⟨⟨(R u77 Z646 77),(R Z4090 u103 103),(R Z7602 u83 83),(R u77 Z646 77)⟩,⟨(R u96 Z1643 96),Z4817,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2335,Z5777,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6813 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u18 Z991 18),Z4278,Z7741,(R u18 Z991 18)⟩,⟨Z1854,Z5181,Z1854,Z1854⟩,⟨(R u112 Z2481 112),(R Z6030 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3501,(R (R Z6962 u70 70) u83 83),Z3501,Z3501⟩⟩,⟨⟨(R u96 Z1229 96),(R Z4438 u103 103),Z7833,(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5405,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2865,(R Z6427 u83 83),Z2865,Z2865⟩,⟨Z3707,(R Z7099 u83 83),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7104 u83 83),(R u1 Z7 1)⟩,⟨(R u96 Z1241 96),Z4454,Z7838,(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R Z5414 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2872,(R Z6436 u83 83),Z2872,Z2872⟩⟩,⟨⟨Z356,Z3881,(R Z7331 u83 83),Z356⟩,⟨Z1463,Z4650,Z1463,Z1463⟩,⟨Z2218,Z5592,Z2218,Z2218⟩,⟨Z3092,Z6648,Z3092,Z3092⟩⟩,⟨⟨(R u77 Z654 77),Z4110,(R Z7608 u83 83),(R u77 Z654 77)⟩,⟨(R u96 Z1648 96),(R Z4900 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u77 Z2340 77),(R Z5788 u127 127),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3320,(R Z6829 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z1014,Z4286,Z7746,Z1014⟩,⟨Z1860,Z5208,Z1860,Z1860⟩,⟨(R u112 Z2487 112),(R (R Z6050 u70 70) u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3515,(R (R Z6967 u70 70) u83 83),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3774,Z7133,Z161⟩,⟨(R u18 Z1322 18),(R Z4510 u127 127),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5445,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2942 u89 89),(R Z6525 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z405 u70 70),Z3974,Z7363,(R Z405 u70 70)⟩,⟨(R u32 Z1530 32),(R Z4692 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2238,Z5654,Z2238,Z2238⟩,⟨Z3137,Z6704,Z3137,Z3137⟩⟩,⟨⟨Z724,(R Z4160 u103 103),(R Z7632 u83 83),Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4929 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),(R Z5852 u127 127),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,Z6850,Z3372,Z3372⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4326,Z7773,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1906,Z5259,Z1906,Z1906⟩,⟨Z2673,(R Z6096 u70 70),Z2673,Z2673⟩,⟨Z3566,(R Z6997 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3829,Z7149,(R u1 Z207 1)⟩,⟨Z1376,(R Z4558 u103 103),Z1376,Z1376⟩,⟨(R Z2160 u10 10),Z5479,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R Z2993 u114 114),Z6556,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4018 u103 103),Z7386,(R (R Z536 u3 3) u9 9)⟩,⟨Z1572,Z4722,Z1572,Z1572⟩,⟨(R u112 Z2273 112),Z5703,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z6732,Z3182,Z3182⟩⟩,⟨⟨Z769,Z4207,(R Z7704 u89 89),Z769⟩,⟨Z1765,(R Z5001 u127 127),Z1765,Z1765⟩,⟨(R u48 Z2408 48),(R Z5871 u127 127),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,Z6874,Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1151 21),Z4362,Z7793,(R u21 Z1151 21)⟩,⟨Z1950,(R Z5351 u127 127),Z1950,Z1950⟩,⟨Z2774,Z6155,Z2774,Z2774⟩,⟨Z3641,(R Z7014 u70 70),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z308,Z3861,Z7167,Z308⟩,⟨(R u32 Z1424 32),Z4607,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2182 74),(R Z5524 u103 103),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3049 u115 115),Z6600,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z590,Z4062,(R Z7590 u83 83),Z590⟩,⟨(R u96 Z1606 96),Z4768,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2317 u13 13),Z5748,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3232,Z6771,Z3232,Z3232⟩⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),(R Z4250 u127 127),(R Z7721 u89 89),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨Z1839,Z5088,Z1839,Z1839⟩,⟨(R u48 Z2469 48),Z5992,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3464,(R Z6898 u70 70),Z3464,Z3464⟩⟩,⟨⟨Z1201,Z4410,Z7811,Z1201⟩,⟨Z1989,(R Z5381 u127 127),Z1989,Z1989⟩,⟨(R (R (R (R Z2834 u103 103) u115 115) u117 117) u127 127),(R (R Z6405 u83 83) u89 89),(R (R (R (R Z2834 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2834 u103 103) u115 115) u117 117) u127 127)⟩,⟨Z3670,(R Z7036 u70 70),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7120 u89 89),(R u65 Z30 65)⟩,⟨(R u96 Z1247 96),(R Z4466 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z5423 u103 103),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2885,(R Z6448 u83 83),Z2885,Z2885⟩⟩,⟨⟨Z366,Z3885,(R Z7346 u89 89),Z366⟩,⟨(R u21 Z1477 21),Z4662,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2226,(R Z5607 u127 127),Z2226,Z2226⟩,⟨Z3099,Z6664,Z3099,Z3099⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4123,(R Z7614 u83 83),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1652 96),Z4907,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),Z5807,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,(R Z6833 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4295,Z7757,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1866,Z5215,Z1866,Z1866⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z6062 u70 70),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3522,(R (R Z6982 u70 70) u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z185,Z3800,Z7137,Z185⟩,⟨(R u74 Z1352 74),Z4516,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2130,Z5454,Z2130,Z2130⟩,⟨Z2962,Z6535,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z504 74),Z3984,Z7367,(R u74 Z504 74)⟩,⟨(R u32 Z1534 32),Z4702,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,Z5666,Z2242,Z2242⟩,⟨(R (R Z3153 u117 117) u127 127),(R Z6715 u70 70),(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩⟩,⟨⟨(R Z746 u13 13),Z4174,(R Z7691 u89 89),(R Z746 u13 13)⟩,⟨Z1712,Z4954,Z1712,Z1712⟩,⟨(R u112 Z2387 112),Z5857,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,Z6856,Z3384,Z3384⟩⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),Z4334,Z7777,(R u21 (R u18 Z1101 18) 21)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5277 u103 103),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6106,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3596,(R Z7001 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3842,Z7153,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1396,Z4570,Z1396,Z1396⟩,⟨(R u74 Z2166 74),Z5488,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2998 u114 114),Z6564,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z545,Z4038,Z7397,Z545⟩,⟨(R u32 Z1576 32),(R Z4727 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),(R Z5709 u103 103),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,Z6739,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4216,(R Z7708 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5056 u127 127),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),Z5926,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,Z6881,Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1162 21),Z4370,Z7799,(R u21 Z1162 21)⟩,⟨Z1956,Z5359,Z1956,Z1956⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6244 u83 83),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3649,(R Z7018 u70 70),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z320,Z3866,Z7171,Z320⟩,⟨(R u32 Z1431 32),Z4615,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2197,Z5555,Z2197,Z2197⟩,⟨Z3054,Z6606,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z595 74),Z4068,(R Z7594 u83 83),(R u74 Z595 74)⟩,⟨(R u32 Z1630 32),Z4773,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2327,Z5770,Z2327,Z2327⟩,⟨Z3236,Z6777,Z3236,Z3236⟩⟩,⟨⟨Z941,Z4260,(R Z7730 u89 89),Z941⟩,⟨Z1845,Z5131,Z1845,Z1845⟩,⟨(R u112 Z2474 112),Z6004,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3489,(R Z6922 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1210 32),(R Z4418 u127 127),Z7817,(R u32 Z1210 32)⟩,⟨Z1996,Z5385,Z1996,Z1996⟩,⟨(R (R (R (R Z2839 u103 103) u115 115) u117 117) u127 127),(R Z6412 u83 83),(R (R (R (R Z2839 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2839 u103 103) u115 115) u117 117) u127 127)⟩,⟨Z3684,Z7060,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3762,(R Z7124 u89 89),(R u1 Z39 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4482 u103 103),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5433,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,(R Z6502 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z385,Z3919,(R Z7350 u89 89),Z385⟩,⟨(R u77 Z1502 77),(R Z4670 u127 127),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2230,(R Z5624 u127 127),Z2230,Z2230⟩,⟨Z3104,Z6680,Z3104,Z3104⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4134,(R Z7621 u83 83),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1656 96),(R Z4913 u103 103),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2359 48),Z5814,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3328,(R Z6838 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u21 Z1044 21),Z4303,Z7763,(R u21 Z1044 21)⟩,⟨Z1870,Z5228,Z1870,Z1870⟩,⟨Z2647,(R Z6072 u70 70),Z2647,Z2647⟩,⟨Z3553,(R (R Z6986 u70 70) u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3817,Z7141,(R (R Z189 u66 66) u67 67)⟩,⟨Z1364,Z4530,Z1364,Z1364⟩,⟨(R Z2135 u73 73),Z5467,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6539,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3994,Z7372,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),Z4710,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R Z5671 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z6722 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z761 77),(R Z4188 u127 127),(R Z7695 u89 89),(R u77 Z761 77)⟩,⟨(R Z1735 u50 50),(R Z4971 u103 103),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2399,Z5863,Z2399,Z2399⟩,⟨Z3392,Z6860,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4344,Z7783,(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1930,Z5303,Z1930,Z1930⟩,⟨Z2748,(R Z6126 u89 89),Z2748,Z2748⟩,⟨Z3616,(R Z7005 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z262,Z3852,Z7157,Z262⟩,⟨(R Z1409 u89 89),Z4579,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u74 Z2171 74),Z5496,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3009,Z6572,Z3009,Z3009⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z4046 u127 127),(R (R Z7581 u83 83) u89 89),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z4734,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),Z5721,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3205,Z6744,Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4226,(R Z7712 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z5063,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u48 Z2456 48),Z5946,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,(R (R Z6890 u70 70) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1184,Z4379,Z7803,Z1184⟩,⟨Z1971,Z5363,Z1971,Z1971⟩,⟨(R Z2786 u114 114),Z6264,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3654,(R Z7023 u70 70),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z334,Z3873,(R Z7323 u83 83),Z334⟩,⟨(R u96 Z1445 96),(R Z4634 u103 103),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,(R (R Z5565 u103 103) u127 127),Z2203,Z2203⟩,⟨Z3077,Z6620,Z3077,Z3077⟩⟩,⟨⟨(R u74 Z606 74),Z4080,(R Z7599 u83 83),(R u74 Z606 74)⟩,⟨(R u32 Z1637 32),Z4804,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2332,Z5774,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6810 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4274,Z7734,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1850,Z5161,Z1850,Z1850⟩,⟨(R u112 Z2478 112),Z6020,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3496,(R Z6930 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1218 32),Z4432,Z7828,(R u32 Z1218 32)⟩,⟨Z2002,(R Z5402 u127 127),Z2002,Z2002⟩,⟨Z2861,(R Z6422 u83 83),Z2861,Z2861⟩,⟨Z3703,(R (R Z7096 u83 83) u89 89),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3767,Z7128,Z141⟩,⟨(R u18 Z1309 18),Z4494,(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨Z2084,Z5440,Z2084,Z2084⟩,⟨(R u113 Z2927 113),(R Z6514 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3951,Z7357,(R Z400 u70 70)⟩,⟨(R u32 Z1520 32),Z4682,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2234,Z5643,Z2234,Z2234⟩,⟨Z3115,Z6696,Z3115,Z3115⟩⟩,⟨⟨(R Z697 u10 10),Z4146,(R Z7627 u83 83),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4923,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2363 48),(R (R Z5836 u103 103) u127 127),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,Z6844,Z3337,Z3337⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z4310 u127 127),Z7769,(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1892 u53 53),Z5248,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6083 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3560,(R Z6993 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3824,Z7145,(R u1 Z195 1)⟩,⟨Z1372,Z4546,Z1372,Z1372⟩,⟨Z2144,Z5474,Z2144,Z2144⟩,⟨Z2984,Z6544,Z2984,Z2984⟩⟩,⟨⟨Z519,Z4006,Z7376,Z519⟩,⟨(R u96 Z1558 96),Z4716,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),(R Z5692 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,(R Z6726 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u77 Z765 77),Z4196,(R Z7699 u89 89),(R u77 Z765 77)⟩,⟨(R Z1759 u114 114),Z4982,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2404 48),(R Z5867 u127 127),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3422,Z6870,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4354,Z7787,(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1936,Z5321,Z1936,Z1936⟩,⟨(R (R Z2755 u50 50) u53 53),Z6140,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3620,(R Z7009 u70 70),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z270,Z3857,Z7163,Z270⟩,⟨(R u32 Z1414 32),(R Z4590 u103 103),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2178 74),Z5503,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6584,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4054,(R (R Z7585 u83 83) u89 89),Z565⟩,⟨(R u96 Z1600 96),Z4751,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2303,Z5741,Z2303,Z2303⟩,⟨Z3210,(R Z6766 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u18 Z895 18),Z4238,(R Z7716 u89 89),(R u18 Z895 18)⟩,⟨Z1822,Z5067,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R Z5977 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R Z6894 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z4390 u103 103),Z7807,(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z1975 u70 70),Z5375,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2797,Z6284,Z2797,Z2797⟩,⟨Z3661,(R Z7029 u70 70),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u103 103),Z3877,(R Z7327 u83 83),(R (R Z351 u67 67) u103 103)⟩,⟨(R u96 Z1452 96),(R Z4643 u103 103),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,(R Z5585 u127 127),Z2209,Z2209⟩,⟨Z3082,Z6632,Z3082,Z3082⟩⟩,⟨⟨(R u77 Z647 77),(R Z4091 u103 103),(R Z7603 u83 83),(R u77 Z647 77)⟩,⟨(R u96 Z1644 96),Z4847,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u77 Z2336 77),(R Z5778 u127 127),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6814 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u18 Z992 18),Z4279,Z7742,(R u18 Z992 18)⟩,⟨Z1856,Z5183,Z1856,Z1856⟩,⟨(R u112 Z2482 112),(R Z6032 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3503,(R (R Z6963 u70 70) u83 83),Z3503,Z3503⟩⟩,⟨⟨(R u96 Z1232 96),Z4442,Z7834,(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z5407 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2866,(R Z6428 u83 83),Z2866,Z2866⟩,⟨Z3708,(R Z7100 u83 83),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R Z7105 u83 83),(R u1 Z14 1)⟩,⟨(R u96 Z1242 96),Z4458,Z7839,(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z5416 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,(R Z6437 u83 83),Z2876,Z2876⟩⟩,⟨⟨Z357,Z3882,(R Z7343 u89 89),Z357⟩,⟨Z1466,Z4654,Z1466,Z1466⟩,⟨Z2219,(R Z5597 u127 127),Z2219,Z2219⟩,⟨Z3093,Z6652,Z3093,Z3093⟩⟩,⟨⟨(R u77 Z658 77),Z4114,(R Z7609 u83 83),(R u77 Z658 77)⟩,⟨(R u96 Z1649 96),(R Z4903 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u77 Z2341 77),(R Z5792 u103 103),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3321,(R Z6830 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z1034,Z4288,Z7747,Z1034⟩,⟨Z1863,Z5212,Z1863,Z1863⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6058 u70 70) u89 89),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3517,(R (R Z6968 u70 70) u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3793,Z7134,(R Z164 u3 3)⟩,⟨(R u18 Z1325 18),(R Z4511 u127 127),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2110,Z5447,Z2110,Z2110⟩,⟨Z2946,(R Z6528 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z497 74),Z3975,Z7364,(R u74 Z497 74)⟩,⟨(R u32 Z1531 32),Z4694,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2239,Z5656,Z2239,Z2239⟩,⟨Z3138,Z6708,Z3138,Z3138⟩⟩,⟨⟨Z741,Z4162,(R Z7688 u89 89),Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4940,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2378 112),Z5853,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3375,Z6851,Z3375,Z3375⟩⟩,⟨⟨Z1095,Z4327,Z7774,Z1095⟩,⟨(R (R Z1918 u103 103) u117 117),Z5261,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨Z2674,(R Z6098 u70 70),Z2674,Z2674⟩,⟨Z3575,(R Z6998 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3830,Z7150,(R u21 (R u1 Z213 1) 21)⟩,⟨Z1377,Z4562,Z1377,Z1377⟩,⟨(R Z2162 u10 10),(R Z5480 u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2994 u114 114),Z6558,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z537 u3 3),(R Z4019 u103 103),Z7393,(R Z537 u3 3)⟩,⟨(R u32 Z1573 32),Z4723,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2274 112),(R Z5704 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,(R Z6735 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z775,Z4210,(R Z7705 u89 89),Z775⟩,⟨Z1770,Z5047,Z1770,Z1770⟩,⟨(R u48 Z2409 48),(R Z5872 u127 127),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,Z6878,Z3432,Z3432⟩⟩,⟨⟨(R u21 Z1159 21),Z4363,Z7795,(R u21 Z1159 21)⟩,⟨Z1951,Z5352,Z1951,Z1951⟩,⟨Z2775,Z6156,Z2775,Z2775⟩,⟨Z3642,(R Z7015 u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z309,Z3862,Z7168,Z309⟩,⟨(R u32 Z1425 32),Z4610,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2183,Z5528,Z2183,Z2183⟩,⟨(R (R Z3050 u115 115) u127 127),Z6601,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4064,(R Z7591 u83 83),(R Z591 u10 10)⟩,⟨(R Z1624 u127 127),Z4769,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R Z2318 u13 13),(R Z5749 u127 127),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3233,Z6773,Z3233,Z3233⟩⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u50 50),Z4254,(R Z7725 u89 89),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,⟨Z1840,Z5106,Z1840,Z1840⟩,⟨(R u48 Z2471 48),Z5996,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,(R Z6899 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1203 32),Z4411,Z7813,(R u32 Z1203 32)⟩,⟨Z1990,(R Z5382 u103 103),Z1990,Z1990⟩,⟨(R (R (R Z2835 u115 115) u117 117) u127 127),(R (R Z6407 u83 83) u89 89),(R (R (R Z2835 u115 115) u117 117) u127 127),(R (R (R Z2835 u115 115) u117 117) u127 127)⟩,⟨Z3675,(R Z7055 u83 83),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3759,(R Z7121 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1250,Z4470,Z1250,Z1250⟩,⟨(R u112 Z2070 112),Z5427,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2887,(R Z6494 u89 89),Z2887,Z2887⟩⟩,⟨⟨Z377,Z3886,(R Z7347 u89 89),Z377⟩,⟨Z1479,Z4663,Z1479,Z1479⟩,⟨Z2227,Z5611,Z2227,Z2227⟩,⟨Z3100,Z6668,Z3100,Z3100⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4124,(R Z7616 u83 83),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1653 96),Z4910,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),Z5811,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,(R Z6834 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4298,Z7758,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1867,Z5218,Z1867,Z1867⟩,⟨Z2628,(R Z6064 u70 70),Z2628,Z2628⟩,⟨Z3524,(R (R Z6983 u70 70) u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z186,Z3810,Z7138,Z186⟩,⟨(R (R Z1355 u82 82) u89 89),Z4518,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2131 u73 73),Z5455,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3986,Z7368,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),Z4703,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z5668,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3155 u117 117) u127 127),(R (R Z6718 u70 70) u83 83),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨(R Z747 u13 13),Z4178,(R Z7692 u89 89),(R Z747 u13 13)⟩,⟨Z1723,Z4957,Z1723,Z1723⟩,⟨(R u112 Z2388 112),Z5858,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z6857,Z3385,Z3385⟩⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),Z4336,Z7778,(R u21 (R u18 Z1102 18) 21)⟩,⟨Z1924,Z5281,Z1924,Z1924⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6118 u83 83),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3613,(R Z7002 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z250,Z3847,Z7154,Z250⟩,⟨Z1405,Z4574,Z1405,Z1405⟩,⟨Z2167,Z5489,Z2167,Z2167⟩,⟨Z2999,Z6566,Z2999,Z2999⟩⟩,⟨⟨Z548,Z4039,(R (R Z7578 u83 83) u89 89),Z548⟩,⟨(R u32 Z1577 32),(R Z4730 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),Z5713,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,Z6740,Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4218,(R Z7709 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5057,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2431 112),Z5930,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,Z6883,Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1164 21),Z4374,Z7800,(R u21 Z1164 21)⟩,⟨Z1958,Z5360,Z1958,Z1958⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6252 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3651,(R Z7020 u70 70),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3868,Z7172,(R Z323 u3 3)⟩,⟨(R u32 Z1432 32),(R Z4618 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2199,(R Z5562 u103 103),Z2199,Z2199⟩,⟨Z3060,Z6608,Z3060,Z3060⟩⟩,⟨⟨Z600,Z4070,(R Z7595 u83 83),Z600⟩,⟨(R u32 Z1631 32),Z4775,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u77 Z2328 77),Z5771,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3264,(R (R Z6807 u83 83) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4262,(R Z7731 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨Z1846,Z5136,Z1846,Z1846⟩,⟨(R u112 Z2475 112),Z6005,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3491,(R Z6923 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1212 32),Z4422,Z7822,(R u32 Z1212 32)⟩,⟨Z1998,(R Z5389 u127 127),Z1998,Z1998⟩,⟨Z2840,(R Z6416 u83 83),Z2840,Z2840⟩,⟨Z3697,Z7064,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3763,(R Z7125 u89 89),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z4483 u103 103),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5434,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2892,(R Z6504 u89 89),Z2892,Z2892⟩⟩,⟨⟨Z386,Z3923,(R Z7351 u89 89),Z386⟩,⟨(R u77 Z1508 77),(R Z4671 u127 127),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2231,(R Z5637 u127 127),Z2231,Z2231⟩,⟨Z3105,Z6684,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4136,(R Z7623 u83 83),Z671⟩,⟨(R u96 Z1657 96),Z4915,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2360 48),(R Z5816 u127 127),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,Z6840,Z3331,Z3331⟩⟩,⟨⟨(R u21 Z1045 21),Z4306,Z7764,(R u21 Z1045 21)⟩,⟨Z1871,Z5233,Z1871,Z1871⟩,⟨Z2648,(R Z6074 u70 70),Z2648,Z2648⟩,⟨Z3555,(R (R Z6987 u70 70) u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3820,Z7142,(R (R Z190 u66 66) u67 67)⟩,⟨Z1368,Z4534,Z1368,Z1368⟩,⟨Z2136,Z5468,Z2136,Z2136⟩,⟨(R (R Z2971 u50 50) u57 57),Z6540,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3998,Z7373,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1549 96),Z4711,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),(R Z5679 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,(R Z6723 u70 70),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z762 77),Z4190,(R Z7696 u89 89),(R u77 Z762 77)⟩,⟨(R Z1736 u50 50),Z4979,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨Z3394,Z6863,Z3394,Z3394⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4346,Z7784,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1931,(R Z5309 u127 127),Z1931,Z1931⟩,⟨Z2749,Z6130,Z2749,Z2749⟩,⟨Z3617,(R Z7006 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z263,Z3854,Z7158,Z263⟩,⟨(R (R Z1410 u83 83) u89 89),Z4582,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u74 Z2172 74),(R Z5498 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3018,Z6574,Z3018,Z3018⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4047 u127 127),(R (R Z7582 u83 83) u89 89),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),Z4737,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2292,Z5734,Z2292,Z2292⟩,⟨Z3206,Z6745,Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4228,(R Z7713 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5064,Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R Z5956 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,(R Z6891 u70 70),Z3454,Z3454⟩⟩,⟨⟨Z1194,Z4382,Z7804,Z1194⟩,⟨(R Z1972 u70 70),Z5368,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2787,Z6266,Z2787,Z2787⟩,⟨Z3656,(R Z7025 u70 70),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3874,(R Z7324 u83 83),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),(R Z4638 u103 103),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2204,(R Z5571 u127 127),Z2204,Z2204⟩,⟨Z3078,Z6624,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z607 74),Z4082,(R Z7600 u83 83),(R u74 Z607 74)⟩,⟨(R u32 Z1639 32),(R Z4805 u103 103),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2333,Z5775,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6811 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z989,Z4275,Z7739,Z989⟩,⟨Z1851,(R Z5170 u103 103),Z1851,Z1851⟩,⟨(R u112 Z2479 112),Z6024,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3498,(R (R (R Z6960 u70 70) u83 83) u89 89),Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1219 32),Z4434,Z7829,(R u32 Z1219 32)⟩,⟨Z2030,Z5403,Z2030,Z2030⟩,⟨Z2862,(R Z6425 u83 83),Z2862,Z2862⟩,⟨Z3704,(R Z7097 u83 83),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3769,Z7129,Z158⟩,⟨(R u18 Z1312 18),Z4498,(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨(R Z2105 u9 9),Z5441,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 Z2930 113),(R Z6516 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3959,Z7360,(R Z401 u70 70)⟩,⟨(R u32 Z1521 32),Z4683,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2235,(R Z5646 u127 127),Z2235,Z2235⟩,⟨Z3121,Z6700,Z3121,Z3121⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4150,(R Z7628 u83 83),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4924,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2364 48),(R (R Z5837 u103 103) u127 127),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,Z6846,Z3339,Z3339⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4314,Z7770,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1894 u53 53),(R Z5250 u103 103),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6084 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3561,(R Z6994 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3826,Z7146,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1373,(R Z4550 u127 127),Z1373,Z1373⟩,⟨Z2157,Z5475,Z2157,Z2157⟩,⟨Z2985,Z6548,Z2985,Z2985⟩⟩,⟨⟨Z522,Z4010,Z7381,Z522⟩,⟨(R u96 Z1559 96),(R Z4718 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),(R Z5697 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,(R Z6727 u70 70),Z3179,Z3179⟩⟩,⟨⟨(R u77 Z766 77),Z4198,(R Z7700 u89 89),(R u77 Z766 77)⟩,⟨(R (R Z1761 u66 66) u114 114),Z4984,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2405 48),(R Z5868 u127 127),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,Z6871,Z3424,Z3424⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4355,Z7789,(R (R Z1147 u70 70) u82 82)⟩,⟨Z1937,Z5342,Z1937,Z1937⟩,⟨(R (R Z2756 u50 50) u53 53),Z6148,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3632,(R Z7010 u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z272,Z3858,Z7164,Z272⟩,⟨(R u32 Z1418 32),Z4598,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2179,(R Z5505 u127 127),Z2179,Z2179⟩,⟨Z3035,Z6588,Z3035,Z3035⟩⟩,⟨⟨Z574,Z4055,(R (R Z7586 u83 83) u89 89),Z574⟩,⟨(R u96 Z1601 96),Z4754,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2306,(R Z5742 u127 127),Z2306,Z2306⟩,⟨Z3222,(R Z6768 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R u18 Z897 18),Z4242,(R Z7717 u89 89),(R u18 Z897 18)⟩,⟨Z1824,Z5069,Z1824,Z1824⟩,⟨(R u48 Z2464 48),(R Z5978 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3460,(R Z6895 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R Z1198 u85 85),Z4394,Z7808,(R Z1198 u85 85)⟩,⟨(R Z1976 u70 70),Z5376,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2807,Z6285,Z2807,Z2807⟩,⟨Z3663,(R Z7030 u70 70),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z3878,(R Z7328 u83 83),(R (R Z352 u67 67) u103 103)⟩,⟨(R u96 Z1456 96),(R Z4644 u103 103),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2212,(R Z5586 u127 127),Z2212,Z2212⟩,⟨Z3086,Z6636,Z3086,Z3086⟩⟩,⟨⟨(R u77 Z648 77),Z4094,(R Z7604 u83 83),(R u77 Z648 77)⟩,⟨(R u96 Z1645 96),(R Z4848 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u77 Z2337 77),Z5784,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3317,(R Z6815 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u18 Z993 18),Z4280,Z7743,(R u18 Z993 18)⟩,⟨Z1857,(R Z5189 u127 127),Z1857,Z1857⟩,⟨(R u112 Z2483 112),(R Z6038 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3505,(R (R Z6964 u70 70) u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1235 96),Z4444,Z7835,(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z5410,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2867,(R Z6432 u83 83),Z2867,Z2867⟩,⟨Z3716,(R Z7101 u83 83),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3738,(R Z7106 u83 83),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1244 96),Z4462,Z7847,(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R Z5417 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2878,(R Z6440 u83 83),Z2878,Z2878⟩⟩,⟨⟨Z359,Z3883,(R Z7344 u89 89),Z359⟩,⟨(R u21 Z1471 21),Z4658,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2223,Z5598,Z2223,Z2223⟩,⟨Z3094,Z6656,Z3094,Z3094⟩⟩,⟨⟨(R u77 Z659 77),(R Z4118 u127 127),(R Z7610 u83 83),(R u77 Z659 77)⟩,⟨(R u96 Z1650 96),Z4904,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,(R Z5794 u103 103),Z2342,Z2342⟩,⟨Z3322,(R Z6831 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z1035,Z4290,Z7752,Z1035⟩,⟨Z1864,Z5213,Z1864,Z1864⟩,⟨(R u113 Z2518 113),(R (R Z6060 u70 70) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3519,(R (R Z6969 u70 70) u83 83),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3794,Z7135,(R Z165 u3 3)⟩,⟨(R Z1330 u10 10),(R Z4512 u127 127),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2115,Z5449,Z2115,Z2115⟩,⟨Z2958,(R Z6532 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z498 74),Z3978,Z7365,(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),Z4698,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2240,Z5658,Z2240,Z2240⟩,⟨Z3141,Z6712,Z3141,Z3141⟩⟩,⟨⟨Z742,Z4166,(R Z7689 u89 89),Z742⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4946,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2385 112),Z5855,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3378,Z6852,Z3378,Z3378⟩⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z4330,Z7775,(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5271,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6100 u70 70),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3589,(R Z6999 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3831,Z7151,(R u77 (R u65 Z231 65) 77)⟩,⟨Z1380,Z4563,Z1380,Z1380⟩,⟨Z2164,(R Z5484 u103 103),Z2164,Z2164⟩,⟨(R Z2996 u114 114),Z6560,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4026,Z7394,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z4724,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2275 112),(R Z5706 u127 127),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3189,(R Z6737 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z777,Z4212,(R Z7706 u89 89),Z777⟩,⟨(R Z1787 u3 3),(R Z5053 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2410 48),Z5914,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,Z6879,Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1160 21),(R Z4366 u127 127),Z7797,(R u21 Z1160 21)⟩,⟨Z1953,Z5353,Z1953,Z1953⟩,⟨Z2776,Z6160,Z2776,Z2776⟩,⟨Z3644,(R Z7016 u70 70),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z310,Z3863,Z7169,Z310⟩,⟨(R u32 Z1426 32),Z4611,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z5530,Z2189,Z2189⟩,⟨(R (R Z3051 u115 115) u127 127),Z6603,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z593 74),Z4066,(R Z7592 u83 83),(R u74 Z593 74)⟩,⟨(R u32 Z1628 32),Z4770,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2319 u13 13),Z5750,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3234,Z6775,Z3234,Z3234⟩⟩,⟨⟨(R (R u18 (R Z907 u17 17) 18) u50 50),Z4255,(R Z7726 u89 89),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,⟨Z1843,(R Z5107 u103 103),Z1843,Z1843⟩,⟨(R u112 Z2472 112),Z5998,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3467,(R Z6900 u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1206 32),Z4414,Z7815,(R u32 Z1206 32)⟩,⟨Z1992,Z5383,Z1992,Z1992⟩,⟨(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R Z6408 u83 83) u89 89),(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨Z3680,(R Z7057 u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R Z7122 u89 89),(R u1 Z36 1)⟩,⟨Z1255,Z4474,Z1255,Z1255⟩,⟨(R u112 Z2071 112),Z5429,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2888,(R Z6496 u89 89),Z2888,Z2888⟩⟩,⟨⟨Z378,Z3903,(R Z7348 u89 89),Z378⟩,⟨(R u21 Z1484 21),Z4666,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2228,(R Z5616 u127 127),Z2228,Z2228⟩,⟨Z3101,Z6672,Z3101,Z3101⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4126,(R Z7618 u83 83),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1654 96),Z4911,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),Z5812,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R Z6835 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4299,Z7760,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1868,Z5225,Z1868,Z1868⟩,⟨Z2645,(R Z6068 u70 70),Z2645,Z2645⟩,⟨Z3525,(R (R Z6984 u70 70) u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z187,Z3813,Z7139,Z187⟩,⟨Z1360,(R Z4522 u103 103),Z1360,Z1360⟩,⟨(R Z2133 u73 73),(R Z5463 u127 127),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6537,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3987,Z7369,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),(R Z4706 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z5669,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3156 u117 117),(R (R Z6720 u70 70) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z748 u13 13),Z4182,(R Z7693 u89 89),(R Z748 u13 13)⟩,⟨Z1725,Z4959,Z1725,Z1725⟩,⟨(R u112 Z2389 112),(R Z5859 u127 127),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,Z6858,Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1105 21),(R Z4338 u103 103),Z7780,(R u21 Z1105 21)⟩,⟨Z1925,(R Z5290 u103 103),Z1925,Z1925⟩,⟨(R Z2679 u115 115),(R Z6119 u83 83),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3614,(R Z7003 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z259,Z3848,Z7155,Z259⟩,⟨(R (R Z1407 u83 83) u89 89),Z4575,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u74 Z2169 74),(R Z5493 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3005,Z6568,Z3005,Z3005⟩⟩,⟨⟨Z557,Z4042,(R (R Z7579 u83 83) u89 89),Z557⟩,⟨(R u32 Z1578 32),(R Z4732 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z5714,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3201,Z6742,Z3201,Z3201⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4220,(R Z7710 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1812 u103 103) u115 115),Z5058,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u112 Z2434 112),Z5934,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R Z6885 u70 70),Z3439,Z3439⟩⟩,⟨⟨Z1167,Z4375,Z7801,Z1167⟩,⟨Z1962,Z5361,Z1962,Z1962⟩,⟨(R (R Z2783 u114 114) u117 117),Z6254,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3652,(R Z7021 u70 70),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3869,(R (R Z7321 u83 83) u89 89),(R Z326 u3 3)⟩,⟨(R u96 Z1440 96),(R Z4626 u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2200,(R Z5563 u103 103),Z2200,Z2200⟩,⟨Z3066,Z6612,Z3066,Z3066⟩⟩,⟨⟨Z601,Z4074,(R Z7596 u83 83),Z601⟩,⟨(R u32 Z1635 32),Z4782,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u77 Z2330 77),Z5772,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6808 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4266,(R Z7732 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1847,(R Z5137 u127 127),Z1847,Z1847⟩,⟨(R u112 Z2476 112),Z6008,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3493,(R Z6924 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1215 32),Z4426,Z7826,(R u32 Z1215 32)⟩,⟨Z1999,Z5397,Z1999,Z1999⟩,⟨Z2841,(R Z6418 u83 83),Z2841,Z2841⟩,⟨Z3699,Z7066,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7126 u89 89),(R u1 Z42 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4486,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2079 u103 103),Z5437,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u113 Z2921 113),(R Z6508 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z389,Z3927,Z7353,Z389⟩,⟨(R (R Z1514 u85 85) u89 89),Z4674,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2232,Z5638,Z2232,Z2232⟩,⟨Z3108,Z6688,Z3108,Z3108⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4138,(R Z7624 u83 83),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1658 96),Z4916,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),(R Z5832 u103 103),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,Z6842,Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1050 21),Z4307,Z7765,(R u21 Z1050 21)⟩,⟨Z1873,Z5235,Z1873,Z1873⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6076 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3557,(R (R Z6990 u70 70) u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3821,Z7143,(R (R Z191 u66 66) u67 67)⟩,⟨Z1369,Z4538,Z1369,Z1369⟩,⟨Z2138,(R Z5472 u127 127),Z2138,Z2138⟩,⟨Z2973,Z6542,Z2973,Z2973⟩⟩,⟨⟨Z512,Z4002,Z7374,Z512⟩,⟨(R u96 Z1556 96),Z4714,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),(R Z5685 u103 103),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3166,(R Z6724 u70 70),Z3166,Z3166⟩⟩,⟨⟨(R u77 Z763 77),Z4194,(R Z7697 u89 89),(R u77 Z763 77)⟩,⟨(R Z1737 u50 50),Z4980,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2402 48),(R Z5865 u127 127),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,Z6865,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4350,Z7785,(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z1932,(R Z5312 u127 127),Z1932,Z1932⟩,⟨Z2750,Z6136,Z2750,Z2750⟩,⟨Z3618,(R Z7007 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z265,Z3855,Z7159,Z265⟩,⟨(R (R Z1412 u83 83) u89 89),Z4583,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2176,Z5500,Z2176,Z2176⟩,⟨(R (R Z3020 u51 51) u57 57),Z6576,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4050,(R (R Z7583 u83 83) u89 89),(R Z563 u67 67)⟩,⟨(R u32 Z1582 32),Z4742,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨Z3207,Z6746,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4230,(R Z7714 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,(R Z5065 u103 103),Z1819,Z1819⟩,⟨(R u48 Z2458 48),Z5957,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,(R Z6892 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4384,Z7805,(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1973 u70 70),Z5371,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2795,Z6272,Z2795,Z2795⟩,⟨Z3658,(R Z7027 u70 70),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u103 103),Z3875,(R Z7325 u83 83),(R (R Z348 u67 67) u103 103)⟩,⟨(R u96 Z1450 96),(R Z4639 u103 103),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2205,Z5581,Z2205,Z2205⟩,⟨Z3080,Z6626,Z3080,Z3080⟩⟩,⟨⟨Z616,Z4086,(R Z7601 u83 83),Z616⟩,⟨(R u32 Z1642 32),Z4808,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2334 77),Z5776,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6812 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u18 Z990 18),Z4276,Z7740,(R u18 Z990 18)⟩,⟨Z1853,Z5179,Z1853,Z1853⟩,⟨(R u112 Z2480 112),Z6028,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3500,(R (R Z6961 u70 70) u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1221 32),Z4436,Z7832,(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z5404,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2864,(R Z6426 u83 83),Z2864,Z2864⟩,⟨Z3706,(R Z7098 u83 83),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3771,Z7131,Z159⟩,⟨Z1314,Z4502,Z1314,Z1314⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5442 u127 127),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2933 113),(R Z6520 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3967,Z7361,(R Z403 u70 70)⟩,⟨(R u32 Z1522 32),Z4686,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,(R Z5649 u127 127),Z2236,Z2236⟩,⟨(R (R Z3130 u53 53) u57 57),Z6701,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4154,(R Z7629 u83 83),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4926,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2375 112),Z5848,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,Z6847,Z3352,Z3352⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4318,Z7771,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1896 u53 53),Z5256,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2671,(R Z6088 u70 70),Z2671,Z2671⟩,⟨Z3563,(R Z6995 u70 70),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3827,Z7147,(R u1 Z201 1)⟩,⟨Z1374,Z4554,Z1374,Z1374⟩,⟨(R Z2158 u10 10),Z5476,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2988,Z6550,Z2988,Z2988⟩⟩,⟨⟨Z531,Z4014,Z7382,Z531⟩,⟨(R u96 Z1560 96),(R Z4719 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),(R Z5701 u127 127),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,(R Z6728 u70 70),Z3180,Z3180⟩⟩,⟨⟨Z767,Z4202,(R Z7701 u89 89),Z767⟩,⟨(R (R Z1762 u66 66) u114 114),Z4985,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2406 48),Z5869,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,Z6872,Z3427,Z3427⟩⟩,⟨⟨Z1148,Z4358,Z7790,Z1148⟩,⟨Z1943,Z5343,Z1943,Z1943⟩,⟨(R (R Z2757 u50 50) u53 53),Z6152,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3635,(R Z7011 u70 70),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z300,Z3859,Z7165,Z300⟩,⟨(R u32 Z1419 32),Z4602,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2180 74),(R Z5507 u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3046 u115 115) u127 127),Z6592,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4056,(R Z7588 u83 83),(R Z586 u10 10)⟩,⟨(R u96 Z1603 96),(R Z4760 u103 103),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z5743,Z2312,Z2312⟩,⟨Z3223,Z6769,Z3223,Z3223⟩⟩,⟨⟨(R u18 Z900 18),Z4243,(R Z7718 u89 89),(R u18 Z900 18)⟩,⟨Z1828,Z5071,Z1828,Z1828⟩,⟨(R u48 Z2465 48),(R Z5980 u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3462,(R Z6896 u70 70),Z3462,Z3462⟩⟩,⟨⟨(R Z1199 u83 83),Z4398,Z7809,(R Z1199 u83 83)⟩,⟨Z1978,Z5377,Z1978,Z1978⟩,⟨(R (R Z2810 u51 51) u53 53),Z6288,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3665,(R Z7032 u70 70),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z353,Z3879,(R Z7329 u83 83),Z353⟩,⟨(R u96 Z1457 96),(R (R Z4646 u103 103) u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2214,Z5587,Z2214,Z2214⟩,⟨Z3087,Z6640,Z3087,Z3087⟩⟩,⟨⟨(R u77 Z652 77),Z4098,(R Z7605 u83 83),(R u77 Z652 77)⟩,⟨(R u96 Z1646 96),Z4850,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,(R Z5785 u127 127),Z2338,Z2338⟩,⟨Z3318,(R Z6816 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z999,(R Z4282 u103 103),Z7744,Z999⟩,⟨Z1858,(R Z5192 u127 127),Z1858,Z1858⟩,⟨(R u112 Z2484 112),(R Z6040 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3506,(R (R Z6965 u70 70) u83 83),Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1236 96),Z4446,Z7836,(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R Z5411 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2869,(R Z6433 u83 83),Z2869,Z2869⟩,⟨Z3719,(R Z7102 u83 83),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38852 ok38852)
